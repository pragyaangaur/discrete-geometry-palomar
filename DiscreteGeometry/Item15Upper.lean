module

public import DiscreteGeometry.Item15Centre
public import DiscreteGeometry.Item15Thickening

@[expose] public section
namespace DiscreteGeometry.Sine
open MeasureTheory Set Real SimpleGraph
open scoped Pointwise
variable {V : Type*} {k : ℕ}
abbrev Plane := Fin 2 → ℝ
def xy (x : Plane) := (x 0,x 1)

lemma xy_area (A : Set Plane) :
    volume (convexHull ℝ (xy '' A)) = volume (convexHull ℝ A) := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  change volume (convexHull ℝ (e.toLinearEquiv.toLinearMap '' A)) = _
  rw [← LinearMap.image_convexHull]
  change volume (e.toEquiv '' convexHull ℝ A) = _
  rw [Equiv.image_eq_preimage_symm]
  have hm := (volume_preserving_finTwoArrow ℝ).symm
  change volume ((MeasurableEquiv.finTwoArrow).symm ⁻¹' convexHull ℝ A) = _
  rw [← MeasurableEquiv.map_apply,hm.map_eq]

lemma thicken {A P : Set Plane} (hf : A.Finite) (d L : ℝ) (hd : 0 < d) (hl : 0 ≤ L)
    (o : Plane) (hw : ∀ a ∈ A, ∀ i, |a i-o i| ≤ L)
    (hcover : ∀ p ∈ P, ∃ a ∈ A, ∀ i, |p i-a i| ≤ d) :
    volume (convexHull ℝ P) ≤ volume (convexHull ℝ A) + ENNReal.ofReal (4*d*(2*L)+4*d^2) := by
  let F := xy '' A
  let B := convexHull ℝ F + segment ℝ 0 (2*d,0) + segment ℝ 0 (0,2*d)
  have hb : Convex ℝ B := ((convex_convexHull ℝ F).add (convex_segment _ _)).add (convex_segment _ _)
  have sub : (d,d) +ᵥ (xy '' P) ⊆ B := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨a,ha,hh⟩ := hcover p hp
    have h0 := abs_le.mp (hh 0)
    have h1 := abs_le.mp (hh 1)
    refine ⟨xy a + (d+p 0-a 0,0),⟨xy a,subset_convexHull ℝ F ⟨a,ha,rfl⟩,
      (d+p 0-a 0,0),?_,rfl⟩,(0,d+p 1-a 1),?_,?_⟩
    · rw [segment_eq_image]
      refine ⟨(d+p 0-a 0)/(2*d),⟨div_nonneg (by linarith) (by positivity),
        (div_le_iff₀ (by positivity)).mpr (by linarith)⟩,?_⟩
      ext <;> simp <;> field_simp
    · rw [segment_eq_image]
      refine ⟨(d+p 1-a 1)/(2*d),⟨div_nonneg (by linarith) (by positivity),
        (div_le_iff₀ (by positivity)).mpr (by linarith)⟩,?_⟩
      ext <;> simp <;> field_simp
    · ext <;> simp [xy] <;> ring
  have h := measure_mono (μ := volume) (convexHull_min sub hb)
  rw [convexHull_vadd,measure_vadd,xy_area] at h
  refine h.trans ?_
  rw [← xy_area A]
  exact PolygonThickening.square_bound (hf.image xy) hd (by positivity : 0 ≤ 2*L)
    (xlo := o 0-L) (xhi := o 0+L) (ylo := o 1-L) (yhi := o 1+L)
    (by rintro _ ⟨a,ha,rfl⟩; have := abs_le.mp (hw a ha 0); simp only [xy]; constructor <;> linarith)
    (by rintro _ ⟨a,ha,rfl⟩; have := abs_le.mp (hw a ha 1); simp only [xy]; constructor <;> linarith)
    (by linarith) (by linarith)

lemma coordinate_range [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (c : V → Plane) (M : ℝ) (hm : 0 ≤ M)
    (edge : ∀ x y, G.Adj x y → ∀ i, |c y i-c x i| ≤ M) (x y : V) (i : Fin 2) :
    |c y i-c x i| ≤ Fintype.card V*M := by
  obtain ⟨p,hp⟩ := hG.exists_isPath x y
  have aux (a b : V) (w : G.Walk a b) : |c b i-c a i| ≤ w.length*M := by
    induction w with
    | nil => simp
    | @cons a z b h w ih =>
      rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_sub_le _ (c z i) _).trans (add_le_add ih (edge a z h i))
  have h := hp.length_lt_natCard
  rw [Nat.card_eq_fintype_card] at h
  exact (aux x y p).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) hm)

theorem upper [Fintype V] (G : SimpleGraph V) (A : Set V) [Nontrivial A]
    (hG : G.Connected) (hA : TwoStep.Alternates G A)
    (c : V → Plane) (hk : 5 ≤ k) (odd : Odd k) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (step : ∀ x ∈ A, ∀ y, G.Adj x y → ∃ i : Fin k,
      (c y 0-c x 0,c y 1-c x 1) = (2*ρ) • normal (π/k) i)
    (P : Set Plane) (cells : ∀ p ∈ P, ∃ x, ∀ i, |p i-c x i| ≤ R) :
    volume (convexHull ℝ P) ≤
      ENNReal.ofReal (4*ρ^2*cos (π/(2*k))^2 *
        (cot (π/(2*k))/k*((Nat.card A:ℝ)-1)^2)) +
      ENNReal.ofReal (4*(R+2*ρ)*(2*(Fintype.card V*(2*ρ)))+4*(R+2*ρ)^2) := by
  have one (x : V) (hx : x ∈ A) (y : V) (h : G.Adj x y) (i : Fin 2) :
      |c y i-c x i| ≤ 2*ρ := by
    obtain ⟨j,hj⟩ := step x hx y h
    have hj0 := congrArg Prod.fst hj
    have hj1 := congrArg Prod.snd hj
    simp only [normal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hj0 hj1
    fin_cases i
    · change |c y 0-c x 0| ≤ _
      rw [hj0,abs_mul,abs_of_pos (by positivity : 0 < 2*ρ)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    · change |c y 1-c x 1| ≤ _
      rw [hj1,abs_mul,abs_of_pos (by positivity : 0 < 2*ρ)]
      exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have edge (x y : V) (h : G.Adj x y) (i : Fin 2) : |c y i-c x i| ≤ 2*ρ := by
    by_cases hx : x ∈ A
    · exact one x hx y h i
    rw [abs_sub_comm]
    exact one y ((hA h.symm).mpr hx) x h.symm i
  have hn : A.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  obtain ⟨o,ho⟩ := (show A.Nonempty from hn)
  have cover (p : Plane) (hp : p ∈ P) : ∃ a ∈ c '' A, ∀ i, |p i-a i| ≤ R+2*ρ := by
    obtain ⟨x,hx⟩ := cells p hp
    by_cases h : x ∈ A
    · exact ⟨c x,⟨x,h,rfl⟩,fun i => (hx i).trans (by linarith)⟩
    obtain ⟨y,hy,hyx⟩ := TwoStep.neighbour_in_class G A hG hA ⟨o,ho⟩ h
    exact ⟨c y,⟨y,hy,rfl⟩,fun i => (abs_sub_le _ (c x i) _).trans
      (add_le_add (hx i) (edge y x hyx.symm i))⟩
  have h := thicken ((Set.toFinite A).image c) (R+2*ρ) (Fintype.card V*(2*ρ))
    (by positivity) (by positivity) (c o) (by
      rintro _ ⟨x,_,rfl⟩ i
      exact coordinate_range G hG c _ (by positivity) edge o x i) cover
  exact h.trans (add_le_add (colour_hull G A hG hA c hk odd ρ hρ.le step) le_rfl)

theorem smaller_upper [Fintype V] (G : SimpleGraph V) (A : Set V) [Nontrivial A]
    (hG : G.Connected) (hA : TwoStep.Alternates G A) (small : 2*Nat.card A ≤ Fintype.card V)
    (c : V → Plane) (hk : 5 ≤ k) (odd : Odd k) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (step : ∀ x ∈ A, ∀ y, G.Adj x y → ∃ i : Fin k,
      (c y 0-c x 0,c y 1-c x 1) = (2*ρ) • normal (π/k) i)
    (P : Set Plane) (cells : ∀ p ∈ P, ∃ x, ∀ i, |p i-c x i| ≤ R) :
    volume (convexHull ℝ P) ≤ ENNReal.ofReal
      (ρ^2*cos (π/(2*k))^2 * (cot (π/(2*k))/k)*(Fintype.card V:ℝ)^2 +
       16*ρ*(R+2*ρ)*Fintype.card V+4*(R+2*ρ)^2) := by
  have hk0 : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < k := by linarith
  have ht : π/(2*k) < π/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hc : 0 < cot (π/(2*k)) := by
    rw [cot_eq_cos_div_sin]
    exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [show 0 < π/(2*k) by positivity,pi_pos],ht⟩)
      (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))
  have hs : 2*(Nat.card A:ℝ) ≤ Fintype.card V := by exact_mod_cast small
  have ha : (1:ℝ) ≤ Nat.card A := by exact_mod_cast (Nat.card_pos (α := A))
  have hs' : 4*((Nat.card A:ℝ)-1)^2 ≤ (Fintype.card V:ℝ)^2 := by
    nlinarith [sq_nonneg ((Fintype.card V:ℝ)-2*Nat.card A),
      mul_nonneg (sub_nonneg.mpr hs) (show (0:ℝ) ≤ Fintype.card V+2*Nat.card A by positivity)]
  refine (upper G A hG hA c hk odd ρ R hρ hR step P cells).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith [mul_le_mul_of_nonneg_left hs' (show 0 ≤ ρ^2*cos (π/(2*k))^2*(cot (π/(2*k))/k) by positivity)]

/-- A singleton retained class puts every cell within a fixed box. -/
theorem singleton_upper (G : SimpleGraph V) (A : Set V) [Subsingleton A]
    (hG : G.Connected) (hA : TwoStep.Alternates G A) (hn : A.Nonempty)
    (c : V → Plane) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (step : ∀ x ∈ A, ∀ y, G.Adj x y → ∃ i : Fin k,
      (c y 0-c x 0,c y 1-c x 1) = (2*ρ) • normal (π/k) i)
    (P : Set Plane) (cells : ∀ p ∈ P, ∃ x, ∀ i, |p i-c x i| ≤ R) :
    volume (convexHull ℝ P) ≤ ENNReal.ofReal (4*(R+2*ρ)^2) := by
  obtain ⟨o,ho⟩ := hn
  have unique (x : V) (hx : x ∈ A) : x = o :=
    congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : A) ⟨o,ho⟩)
  have cover (p : Plane) (hp : p ∈ P) : ∃ a ∈ ({c o} : Set Plane), ∀ i, |p i-a i| ≤ R+2*ρ := by
    obtain ⟨x,hx⟩ := cells p hp
    refine ⟨c o,rfl,fun i => (abs_sub_le _ (c x i) _).trans (add_le_add (hx i) ?_)⟩
    by_cases h : x ∈ A
    · rw [unique x h,sub_self,abs_zero]; positivity
    obtain ⟨y,hy,hyx⟩ := TwoStep.neighbour_in_class G A hG hA ⟨o,ho⟩ h
    rw [unique y hy] at hyx
    obtain ⟨j,hj⟩ := step o ho x hyx.symm
    have hj0 := congrArg Prod.fst hj
    have hj1 := congrArg Prod.snd hj
    simp only [normal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hj0 hj1
    fin_cases i
    · change |c x 0-c o 0| ≤ _
      rw [hj0,abs_mul,abs_of_pos (by positivity : 0 < 2*ρ)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    · change |c x 1-c o 1| ≤ _
      rw [hj1,abs_mul,abs_of_pos (by positivity : 0 < 2*ρ)]
      exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  simpa using thicken (finite_singleton (c o)) (R+2*ρ) 0 (by positivity) le_rfl
    (c o) (by simp) cover
end DiscreteGeometry.Sine
