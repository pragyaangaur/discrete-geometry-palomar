module

public import DiscreteGeometry.Item15Sine
public import DiscreteGeometry.Item15TwoStep

@[expose] public section
namespace DiscreteGeometry.Sine
open MeasureTheory Set Real SimpleGraph
variable {V : Type*} {k : ℕ}

lemma trace_connected (G : SimpleGraph V) (h : G.Connected)
    (c : V → Fin 2 → ℝ) (a b : G.edgeSet → V)
    (hab : ∀ e, s(a e,b e) = e.val) :
    IsPreconnected (⋃ e, segment ℝ (c (a e)) (c (b e))) := by
  let U := ⋃ e, segment ℝ (c (a e)) (c (b e))
  have sub {x y : V} (hxy : G.Adj x y) : segment ℝ (c x) (c y) ⊆ U := by
    let e : G.edgeSet := ⟨s(x,y),hxy⟩
    have he : s(a e,b e) = s(x,y) := hab e
    have hs := subset_iUnion (fun e => segment ℝ (c (a e)) (c (b e))) e
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
    · rwa [← h1,← h2]
    · rw [segment_symm,← h1,← h2]; exact hs
  let r := h.nonempty.some
  have path (x y : V) (p : G.Walk x y) (hy : c y ∈ U) :
      ∃ t, t ⊆ U ∧ c x ∈ t ∧ c y ∈ t ∧ IsPreconnected t := by
    induction p with
    | nil => exact ⟨_,singleton_subset_iff.mpr hy,rfl,rfl,isPreconnected_singleton⟩
    | @cons x z y hx p ih =>
      obtain ⟨t,ht,hz,hy',hp⟩ := ih hy
      exact ⟨_,union_subset (sub hx) ht,Or.inl (left_mem_segment ℝ _ _),Or.inr hy',
        (convex_segment (c x) (c z)).isPreconnected.union (c z) (right_mem_segment ℝ _ _) hz hp⟩
  apply isPreconnected_of_forall (c r)
  intro y hy
  obtain ⟨e,he⟩ := mem_iUnion.mp hy
  have hs := subset_iUnion (fun e => segment ℝ (c (a e)) (c (b e))) e
  obtain ⟨p⟩ := h r (a e)
  obtain ⟨t,ht,hr,ha,hp⟩ := path r (a e) p (hs (left_mem_segment ℝ _ _))
  exact ⟨_,union_subset ht hs,Or.inl hr,Or.inr he,
    hp.union (c (a e)) ha (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩


theorem colour_hull [Fintype V] (G : SimpleGraph V) (A : Set V) [Nontrivial A]
    (hG : G.Connected) (hA : TwoStep.Alternates G A)
    (c : V → Fin 2 → ℝ) (hk : 5 ≤ k) (odd : Odd k) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (step : ∀ x ∈ A, ∀ y, G.Adj x y → ∃ i : Fin k,
      (c y 0-c x 0,c y 1-c x 1) = (2*ρ) • normal (π/k) i) :
    volume (convexHull ℝ (c '' A)) ≤
      ENNReal.ofReal (4*ρ^2*cos (π/(2*k))^2 *
        (cot (π/(2*k))/k*((Nat.card A:ℝ)-1)^2)) := by
  classical
  have hn : A.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  obtain ⟨T,hle,ht,hcard⟩ := TwoStep.exists_tree_card G A hG hA hn
  letI := Fintype.ofFinite T.edgeSet
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  obtain ⟨y,hxy⟩ := ht.connected.preconnected.exists_adj_of_nontrivial x
  haveI : Nonempty T.edgeSet := ⟨⟨s(x,y),hxy⟩⟩
  have rep (e : T.edgeSet) : ∃ a b : A, s(a,b) = e.val :=
    Sym2.inductionOn (f := fun z => ∃ a b : A, s(a,b) = z) e.val (fun a b => ⟨a,b,rfl⟩)
  choose a b hab using rep
  let q (e : T.edgeSet) := c (a e)
  let v (e : T.edgeSet) := c (b e) - c (a e)
  have hv (e : T.edgeSet) : ∃ i j : Fin k, (v e 0,v e 1) =
      (2*ρ) • (normal (π/k) i - normal (π/k) j) := by
    have had : T.Adj (a e) (b e) := by
      change s(a e,b e) ∈ T.edgeSet
      rw [hab]; exact e.property
    obtain ⟨_,z,haz,hzb⟩ := hle had
    obtain ⟨i,hi⟩ := step _ (a e).property z haz
    obtain ⟨j,hj⟩ := step _ (b e).property z hzb.symm
    refine ⟨i,j,?_⟩
    rw [smul_sub,← hi,← hj]
    ext <;> simp [v] <;> ring
  have he (e : T.edgeSet) : q e + v e = c (b e) := add_sub_cancel _ _
  have hc : IsPreconnected (⋃ e, segment ℝ (q e) (q e + v e)) := by
    simp_rw [he]
    exact trace_connected T ht.connected (fun x => c x) a b hab
  have hs : c '' A ⊆ ⋃ e, segment ℝ (q e) (q e + v e) := by
    rintro _ ⟨u,hu,rfl⟩
    let w : A := ⟨u,hu⟩
    obtain ⟨z,hz⟩ := ht.connected.preconnected.exists_adj_of_nontrivial w
    let e : T.edgeSet := ⟨s(w,z),hz⟩
    refine mem_iUnion.mpr ⟨e,?_⟩
    rw [he]
    have hp : s(a e,b e) = s(w,z) := hab e
    change c w ∈ segment ℝ (c (a e)) (c (b e))
    rcases Sym2.eq_iff.mp hp with ⟨h,_⟩|⟨_,h⟩
    · rw [h]; exact left_mem_segment ℝ _ _
    · rw [h]; exact right_mem_segment ℝ _ _
  have h := centre_bound hk odd ρ hρ q v hc hv
  rw [Nat.card_eq_fintype_card] at hcard
  rw [← hcard,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact (measure_mono (convexHull_mono hs)).trans h
end DiscreteGeometry.Sine
