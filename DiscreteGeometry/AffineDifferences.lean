module

public import DiscreteGeometry.AffineAvoiders

/-! Construction of affine avoiders by deleting a subspace from a larger
subspace, as in Contribution 08, Proposition 08.2. -/

@[expose] public section

namespace DiscreteGeometry.AffineAvoiders

open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem card_subspacePoints (U : Submodule (ZMod 2) V) :
    (subspacePoints U).card = 2 ^ Module.finrank (ZMod 2) U := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hpts : subspacePoints U = (U : Set V).toFinset := by ext x; simp
  rw [hpts, Set.toFinset_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rfl

theorem card_subspace_difference (E F : Submodule (ZMod 2) V) (hFE : F ≤ E) :
    (subspacePoints E \ subspacePoints F).card =
      2 ^ Module.finrank (ZMod 2) E - 2 ^ Module.finrank (ZMod 2) F := by
  classical
  have hsub : subspacePoints F ⊆ subspacePoints E := by
    intro x hx
    exact (mem_subspacePoints E x).mpr (hFE ((mem_subspacePoints F x).mp hx))
  rw [Finset.card_sdiff_of_subset hsub, card_subspacePoints, card_subspacePoints]

/-- Deleting a subspace from one of dimension at least `n-k+2`
produces an affine avoider. -/
theorem subspace_difference_avoider {k : ℕ} (E F : Submodule (ZMod 2) V)
    (hdim : Module.finrank (ZMod 2) V + 2 ≤ Module.finrank (ZMod 2) E + k) :
    IsAvoider k (subspacePoints E \ subspacePoints F) := by
  classical
  intro x hx W hW
  have hxE : x ∈ E := by simpa using (Finset.mem_sdiff.mp hx).1
  have hxF : x ∉ F := by simpa using (Finset.mem_sdiff.mp hx).2
  let P := E ⊓ W
  have hrank := E.finrank_sup_add_finrank_inf_eq W
  have hsup := Submodule.finrank_le (E ⊔ W)
  have hP : 2 ≤ Module.finrank (ZMod 2) P := by
    change 2 ≤ Module.finrank (ZMod 2) (E ⊓ W : Submodule (ZMod 2) V)
    omega
  have hPne : P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hP
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
  have hnotle : ¬ P ≤ Submodule.span (ZMod 2) {v} := by
    intro h
    have h := Submodule.finrank_mono h
    rw [finrank_span_singleton hv0] at h
    omega
  have hwex : ∃ w : V, w ∈ P ∧ w ∉ Submodule.span (ZMod 2) {v} := by
    by_contra! hn
    exact hnotle (fun w hw => hn w hw)
  obtain ⟨w, hw, hwspan⟩ := hwex
  have hw0 : w ≠ 0 := by
    intro h
    exact hwspan (h.symm ▸ (Submodule.span (ZMod 2) {v}).zero_mem)
  have hvw0 : v + w ≠ 0 := by
    intro h
    apply hwspan
    have heq : w = -v := by
      calc
        w = (v+w) - v := by abel
        _ = -v := by simp [h]
    rw [heq]
    exact (Submodule.span (ZMod 2) {v}).neg_mem (Submodule.mem_span_singleton_self v)
  by_contra! hn
  have hmem : ∀ a ∈ P, a ≠ 0 → x + a ∈ F := by
    intro a ha ha0
    by_contra hnF
    have haE : a ∈ E := ha.1
    have haW : a ∈ W := ha.2
    have hxa : x+a ∈ subspacePoints E \ subspacePoints F := by
      simp [E.add_mem hxE haE, hnF]
    have hne : x+a ≠ x := by simpa using ha0
    have hdiff : x+a-x ∈ W := by convert haW using 1; abel
    exact hn (x+a) hxa hne hdiff
  have hsum := F.sub_mem (F.add_mem (hmem v hv hv0) (hmem w hw hw0))
    (hmem (v+w) (P.add_mem hv hw) hvw0)
  apply hxF
  convert hsum using 1
  abel

omit [Fintype V] in
/-- Translation preserves the affine avoider property. -/
theorem translate_avoider {k : ℕ} {S : Finset V} (hS : IsAvoider k S) (a : V) :
    IsAvoider k (S.image (fun x => a + x)) := by
  classical
  intro x hx W hW
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, hne, hyW⟩ := hS x₀ hx₀ W hW
  refine ⟨a+y₀, Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩, ?_, ?_⟩
  · intro h
    exact hne (add_left_cancel h)
  · convert hyW using 1
    abel

/-- The difference of nested affine flats with a common origin has the
avoidance property and the claimed cardinality. -/
theorem affine_difference_avoider {k : ℕ} (a : V) (E F : Submodule (ZMod 2) V)
    (hFE : F ≤ E)
    (hdim : Module.finrank (ZMod 2) V + 2 ≤ Module.finrank (ZMod 2) E + k) :
    IsAvoider k ((subspacePoints E \ subspacePoints F).image (fun x => a+x)) ∧
    ((subspacePoints E \ subspacePoints F).image (fun x => a+x)).card =
      2 ^ Module.finrank (ZMod 2) E - 2 ^ Module.finrank (ZMod 2) F := by
  classical
  refine ⟨translate_avoider (subspace_difference_avoider E F hdim) a, ?_⟩
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  exact card_subspace_difference E F hFE

/-- Every cardinality `2^(n-k+2)-2^j` with `0 ≤ j ≤ n-k+1` occurs for
`2 ≤ k ≤ n`. -/
theorem exists_avoider_of_difference_size {k j : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ Module.finrank (ZMod 2) V)
    (hj : j ≤ Module.finrank (ZMod 2) V - k + 1) :
    ∃ S : Finset V, S.Nonempty ∧ IsAvoider k S ∧
      S.card = 2 ^ (Module.finrank (ZMod 2) V - k + 2) - 2 ^ j := by
  classical
  let n := Module.finrank (ZMod 2) V
  obtain ⟨E, hE⟩ := exists_subspace_rank (V := V) (n-k+2) (by omega)
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨T, hT⟩ := exists_subspace_rank (V := E) j (by omega)
  let F := T.map E.subtype
  have hFE : F ≤ E := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
    exact y.property
  have hF : Module.finrank (ZMod 2) F = j := by
    change Module.finrank (ZMod 2) (T.map E.subtype) = j
    rw [Submodule.finrank_map_subtype_eq, hT]
  have hdim : Module.finrank (ZMod 2) V + 2 ≤ Module.finrank (ZMod 2) E + k := by omega
  have hcard := card_subspace_difference E F hFE
  rw [hE, hF] at hcard
  refine ⟨subspacePoints E \ subspacePoints F, ?_, subspace_difference_avoider E F hdim, hcard⟩
  rw [← Finset.card_pos, hcard]
  apply Nat.sub_pos_of_lt
  apply Nat.pow_lt_pow_right (by decide)
  omega

end DiscreteGeometry.AffineAvoiders
