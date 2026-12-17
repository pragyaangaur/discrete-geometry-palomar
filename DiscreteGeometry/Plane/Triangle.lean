module

public import DiscreteGeometry.Plane.Squares

@[expose] public section

/-!
# Areas of triangles, for lower bounds

`tri a b c` is the closed triangle with vertices `a, b, c`, written as the image of the standard
triangle `T0 = {x ≥ 0, y ≥ 0, x + y ≤ 1}` under `p ↦ a + p₁ (b - a) + p₂ (c - a)`. We prove that
its area is `|det(b - a, c - a)| / 2`, that it lies in every convex set containing `a, b, c`, and
that lines have measure zero. Together these give exact lower bounds for areas of convex hulls by
cutting a polygon into triangles.

The map `spanMap` and its determinant are copied from `PolyhexHull/HexArea.lean` of the
Polyhex-Hull project (same author, MIT licence).
-/

namespace HullPlane

open MeasureTheory Set
open scoped Pointwise

/-- A line `a x + b y = c` with `(a, b) ≠ 0` has measure zero. -/
lemma volume_line {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  rcases hab with ha | hb
  · have hmeas : MeasurableSet {p : ℝ × ℝ | a * p.1 + b * p.2 = c} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
    have : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × ℝ | a * p.1 + b * p.2 = c}) = 0 := by
      intro y
      have : (fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = {(c - b * y) / a} := by
        ext x
        simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro h; field_simp; linarith
        · intro h; rw [h]; field_simp; ring
      rw [this, measure_singleton]
    exact (lintegral_congr fun y => this y).trans lintegral_zero
  · have hmeas : MeasurableSet {p : ℝ × ℝ | a * p.1 + b * p.2 = c} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
    have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | a * p.1 + b * p.2 = c}) = 0 := by
      intro x
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = {(c - a * x) / b} := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro h; field_simp; linarith
        · intro h; rw [h]; field_simp; ring
      rw [this, measure_singleton]
    exact (lintegral_congr fun x => this x).trans lintegral_zero

/-- Two sets on opposite sides of a line meet in a null set. -/
lemma volume_inter_halfplanes {A B : Set (ℝ × ℝ)} {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hA : ∀ p ∈ A, a * p.1 + b * p.2 ≤ c) (hB : ∀ p ∈ B, c ≤ a * p.1 + b * p.2) :
    volume (A ∩ B) = 0 :=
  measure_mono_null (fun p hp => le_antisymm (hA p hp.1) (hB p hp.2)) (volume_line hab)

/-- The standard triangle. -/
def T0 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma isClosed_T0 : IsClosed T0 := by
  have : T0 = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2} ∩ {p | p.1 + p.2 ≤ 1}) := by
    ext p; simp [T0]
  rw [this]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le (by fun_prop) continuous_const))

lemma volume_usq : volume usq = 1 := by
  rw [usq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; simp

theorem volume_T0 : volume T0 = 1 / 2 := by
  set R : Set (ℝ × ℝ) := (fun p => ((1 : ℝ), (1 : ℝ)) - p) '' T0
  have hR : volume R = volume T0 := by
    have : R = (fun p => ((1 : ℝ), (1 : ℝ)) + p) '' ((fun p => -p) '' T0) := by
      simp only [R, image_image]; congr 1
    rw [this, image_add_left, measure_preimage_add, image_neg_eq_neg, Measure.measure_neg]
  have hcup : T0 ∪ R = usq := by
    ext p
    simp only [T0, R, usq, mem_union, mem_ofPred_eq, mem_image, mem_prod, mem_Icc]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨q, ⟨h1, h2, h3⟩, rfl⟩)
      · exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
      · simp only [Prod.fst_sub, Prod.snd_sub]; exact ⟨⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      by_cases h : p.1 + p.2 ≤ 1
      · exact Or.inl ⟨h1, h3, h⟩
      · right
        refine ⟨((1 : ℝ), (1 : ℝ)) - p, ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
        simp
  have hnull : volume (T0 ∩ R) = 0 := by
    refine volume_inter_halfplanes (a := 1) (b := 1) (c := 1) (Or.inl one_ne_zero)
      (fun p hp => by simp only [T0, mem_ofPred_eq] at hp; linarith) ?_
    rintro _ ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    simp only [Prod.fst_sub, Prod.snd_sub]; linarith
  have hRm : MeasurableSet R := by
    have : R = (fun p => ((1 : ℝ), (1 : ℝ)) - p) ⁻¹' T0 := by
      ext p; simp only [R, mem_image, mem_preimage]
      constructor
      · rintro ⟨q, hq, rfl⟩; simpa using hq
      · intro hp; exact ⟨_, hp, by simp⟩
    rw [this]; exact isClosed_T0.measurableSet.preimage (by fun_prop)
  have h2 : volume T0 + volume T0 = 1 := by
    rw [← volume_usq, ← hcup, measure_union₀ hRm.nullMeasurableSet hnull, hR]
  have hfin : volume T0 ≠ ⊤ := by
    intro h; rw [h] at h2; simp at h2
  have : 2 * volume T0 = 1 := by rw [two_mul]; exact h2
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  exact this

/-- The linear map `(s, t) ↦ s u + t w`. -/
noncomputable def spanMap (u w : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight w

lemma spanMap_det (u w : ℝ × ℝ) : LinearMap.det (spanMap u w) = u.1 * w.2 - u.2 * w.1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, spanMap, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  ring

/-- The closed triangle with vertices `a, b, c`. -/
def tri (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => a + p.1 • (b - a) + p.2 • (c - a)) '' T0

theorem volume_tri (a b c : ℝ × ℝ) :
    volume (tri a b c) = ENNReal.ofReal (|det2 (b - a) (c - a)| / 2) := by
  have : tri a b c = (fun p => a + p) '' (spanMap (b - a) (c - a) '' T0) := by
    rw [tri, image_image]
    congr 1
    funext p
    simp [spanMap, add_assoc]
  rw [this, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, spanMap_det,
    volume_T0]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp only [det2, ENNReal.ofReal_ofNat]
  rw [mul_one_div]

lemma isCompact_tri (a b c : ℝ × ℝ) : IsCompact (tri a b c) := by
  apply IsCompact.image _ (by fun_prop)
  apply Metric.isCompact_of_isClosed_isBounded isClosed_T0
  refine (Metric.isBounded_Icc (0 : ℝ × ℝ) (1, 1)).subset ?_
  rintro p ⟨h1, h2, h3⟩
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩ <;> simp <;> linarith

lemma measurableSet_tri (a b c : ℝ × ℝ) : MeasurableSet (tri a b c) :=
  (isCompact_tri a b c).isClosed.measurableSet

/-- A triangle lies in every convex set that contains its vertices. -/
lemma tri_subset {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {a b c : ℝ × ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∈ K) : tri a b c ⊆ K := by
  rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩
  have := hK.sum_mem (t := Finset.univ) (w := ![1 - p.1 - p.2, p.1, p.2]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i <;> simpa)
  convert this using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul]
  abel

/-- A triangle lies in a closed half-plane that contains its vertices. -/
lemma tri_halfplane_le {a b c : ℝ × ℝ} {α β γ : ℝ}
    (ha : α * a.1 + β * a.2 ≤ γ) (hb : α * b.1 + β * b.2 ≤ γ) (hc : α * c.1 + β * c.2 ≤ γ) :
    ∀ p ∈ tri a b c, α * p.1 + β * p.2 ≤ γ := by
  have hK : Convex ℝ {p : ℝ × ℝ | α * p.1 + β * p.2 ≤ γ} := by
    have : {p : ℝ × ℝ | α * p.1 + β * p.2 ≤ γ}
        = {p | (α • LinearMap.fst ℝ ℝ ℝ + β • LinearMap.snd ℝ ℝ ℝ) p ≤ γ} := by
      ext p; simp
    rw [this]; exact convex_halfSpace_le (LinearMap.isLinear _) γ
  exact fun p hp => tri_subset hK ha hb hc hp

lemma tri_halfplane_ge {a b c : ℝ × ℝ} {α β γ : ℝ}
    (ha : γ ≤ α * a.1 + β * a.2) (hb : γ ≤ α * b.1 + β * b.2) (hc : γ ≤ α * c.1 + β * c.2) :
    ∀ p ∈ tri a b c, γ ≤ α * p.1 + β * p.2 := by
  have := tri_halfplane_le (α := -α) (β := -β) (γ := -γ) (a := a) (b := b) (c := c)
    (by linarith) (by linarith) (by linarith)
  intro p hp; have := this p hp; linarith

/-- Three measurable sets with null pairwise intersections: the measure of the union is the sum. -/
lemma volume_union3 {A B C : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : volume (A ∩ B) = 0) (hAC : volume (A ∩ C) = 0) (hBC : volume (B ∩ C) = 0) :
    volume (A ∪ B ∪ C) = volume A + volume B + volume C := by
  rw [measure_union₀ hC.nullMeasurableSet, measure_union₀ hB.nullMeasurableSet hAB]
  refine measure_mono_null ?_ (measure_union_null hAC hBC)
  rw [union_inter_distrib_right]

end HullPlane
