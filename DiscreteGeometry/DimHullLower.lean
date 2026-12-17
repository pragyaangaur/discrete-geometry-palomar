module

public import DiscreteGeometry.DimSimplex
public import DiscreteGeometry.DimPropC

@[expose] public section

/-!
# Lower bounds for hull volumes by simplices

Tools to compute hull volumes of explicit finite point sets in `ℝ^k` from below.

* `volume_simplex`: the simplex with apex `p` and edge vectors the columns of a matrix `V` has
  volume `|det V| / k!`.
* `volume_hyperplane`: a hyperplane `{x | ∑ wⱼ xⱼ = c}` with `w ≠ 0` is a null set.
* `simplices_le`: if finitely many such simplices lie in the hull of `X` and any two of them are
  separated by a hyperplane, the hull of `X` has volume at least the sum of their volumes.
* `volume_hull_proj_eq'`: the hull volume of a coordinate projection `π_J`, read in `ℝ^k` through
  any bijection `Fin k ≃ J`, which lets one pick a convenient order of the coordinates.
-/

open MeasureTheory Set
open scoped Pointwise

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

/-- The vertices `p` and `p + Vₘ` (the columns of `V`) of a simplex. -/
def simplexV (p : Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ) : Set (Fin k → ℝ) :=
  insert p (range fun m => p + fun j => V j m)

lemma forall_mem_simplexV {p : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    {P : (Fin k → ℝ) → Prop} :
    (∀ x ∈ simplexV p V, P x) ↔ P p ∧ ∀ m, P (p + fun j => V j m) := by
  simp [simplexV]

/-- **Volume of a simplex.** -/
theorem volume_simplex (p : Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ) :
    volume (convexHull ℝ (simplexV p V)) = ENNReal.ofReal (|V.det| / k.factorial) := by
  have himg : simplexV p V = (fun y => p + y) '' (Matrix.toLin' V '' vtx k) := by
    rw [simplexV, vtx, image_insert_eq, image_insert_eq, map_zero, add_zero, ← range_comp,
      ← range_comp]
    congr 2
    funext m
    simp only [Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  have htr : ∀ A : Set (Fin k → ℝ), convexHull ℝ ((fun y => p + y) '' A)
      = (fun y => p + y) '' convexHull ℝ A := fun A => convexHull_vadd p A
  rw [himg, htr, image_add_left, measure_preimage_add, ← LinearMap.image_convexHull,
    MeasureTheory.Measure.addHaar_image_linearMap,
    show convexHull ℝ (vtx k) = stdSimp k from rfl, volume_stdSimp, LinearMap.det_toLin',
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

/-- The linear form `x ↦ ∑ wⱼ xⱼ`. -/
noncomputable def dotL (w : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, w j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Hyperplanes are null sets.** -/
lemma volume_hyperplane {w : Fin k → ℝ} (hw : w ≠ 0) (c : ℝ) :
    volume {x : Fin k → ℝ | ∑ j, w j * x j = c} = 0 := by
  obtain ⟨j0, hj0⟩ : ∃ j, w j ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  set f := dotL w
  have hf : ∀ x, f x = ∑ j, w j * x j := fun x => rfl
  set x0 : Fin k → ℝ := (c / w j0) • Pi.single j0 1
  have hx0 : f x0 = c := by
    rw [hf]
    simp only [x0, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (by simp)]
    simp; field_simp
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    have : Pi.single j0 (1 : ℝ) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hf, Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (by simp)]
      at this
    simp at this; exact hj0 this
  have hsub : {x : Fin k → ℝ | ∑ j, w j * x j = c}
      ⊆ (fun y => x0 + y) '' (LinearMap.ker f : Set (Fin k → ℝ)) := by
    intro x hx
    refine ⟨x - x0, ?_, by simp⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hx0]
    rw [mem_ofPred_eq, ← hf] at hx
    rw [hx, sub_self]
  refine measure_mono_null hsub ?_
  rw [image_add_left, measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hker

/-- Two sets separated by a hyperplane meet in a null set. -/
lemma aedisjoint_of_sep {A B : Set (Fin k → ℝ)} {w : Fin k → ℝ} (hw : w ≠ 0) {c : ℝ}
    (hA : ∀ x ∈ A, ∑ j, w j * x j ≤ c) (hB : ∀ x ∈ B, c ≤ ∑ j, w j * x j) :
    AEDisjoint volume A B := by
  refine measure_mono_null (fun x hx => ?_) (volume_hyperplane hw c)
  exact le_antisymm (hA x hx.1) (hB x hx.2)

/-- A half-space contains the hull of a set it contains. -/
lemma hull_le_of_le {A : Set (Fin k → ℝ)} {w : Fin k → ℝ} {c : ℝ}
    (hA : ∀ x ∈ A, ∑ j, w j * x j ≤ c) : ∀ x ∈ convexHull ℝ A, ∑ j, w j * x j ≤ c := by
  intro x hx
  have : convexHull ℝ A ⊆ {x | dotL w x ≤ c} :=
    convexHull_min (fun y hy => hA y hy) ((convex_halfSpace_le (dotL w).isLinear c))
  exact this hx

lemma hull_ge_of_ge {A : Set (Fin k → ℝ)} {w : Fin k → ℝ} {c : ℝ}
    (hA : ∀ x ∈ A, c ≤ ∑ j, w j * x j) : ∀ x ∈ convexHull ℝ A, c ≤ ∑ j, w j * x j := by
  intro x hx
  have : convexHull ℝ A ⊆ {x | c ≤ dotL w x} :=
    convexHull_min (fun y hy => hA y hy) ((convex_halfSpace_ge (dotL w).isLinear c))
  exact this hx

/-- Two simplices are separated when some nonzero linear form is at most `c` on the vertices of
the first and at least `c` on the vertices of the second. -/
def Separated (A B : Set (Fin k → ℝ)) : Prop :=
  ∃ w : Fin k → ℝ, w ≠ 0 ∧ ∃ c : ℝ, (∀ x ∈ A, ∑ j, w j * x j ≤ c) ∧ (∀ x ∈ B, c ≤ ∑ j, w j * x j)

/-- **Simplices in a hull.** If the simplices `(pₜ, Vₜ)` lie in the hull of `X` and any two of
them are separated by a hyperplane, the hull of `X` has volume at least `∑ₜ |det Vₜ| / k!`. -/
theorem simplices_le {r : ℕ} (X : Set (Fin k → ℝ)) (p : Fin r → Fin k → ℝ)
    (V : Fin r → Matrix (Fin k) (Fin k) ℝ) (hX : ∀ t, simplexV (p t) (V t) ⊆ convexHull ℝ X)
    (hsep : ∀ t s, t < s → Separated (simplexV (p t) (V t)) (simplexV (p s) (V s))) :
    ENNReal.ofReal (∑ t, |(V t).det| / k.factorial) ≤ volume (convexHull ℝ X) := by
  set A : Fin r → Set (Fin k → ℝ) := fun t => convexHull ℝ (simplexV (p t) (V t))
  have hAc : ∀ t, IsCompact (A t) := fun t =>
    ((finite_range _).insert (p t)).isCompact_convexHull ℝ
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) A) := by
    intro t s hts
    rcases lt_or_gt_of_ne hts with h | h
    · obtain ⟨w, hw, c, h1, h2⟩ := hsep t s h
      exact aedisjoint_of_sep hw (hull_le_of_le h1) (hull_ge_of_ge h2)
    · obtain ⟨w, hw, c, h1, h2⟩ := hsep s t h
      exact (aedisjoint_of_sep hw (hull_le_of_le h1) (hull_ge_of_ge h2)).symm
  have hU := measure_iUnion₀ hdisj fun t => (hAc t).isClosed.measurableSet.nullMeasurableSet
  rw [tsum_fintype] at hU
  have hsub : (⋃ t, A t) ⊆ convexHull ℝ X := iUnion_subset fun t =>
    convexHull_min (hX t) (convex_convexHull ℝ X)
  refine le_trans ?_ ((le_of_eq hU.symm).trans (measure_mono hsub))
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => by positivity)]
  exact Finset.sum_le_sum fun t _ => (volume_simplex (p t) (V t)).ge

/-- One simplex in a hull. -/
theorem simplex_le (X : Set (Fin k → ℝ)) (p : Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (hX : simplexV p V ⊆ convexHull ℝ X) :
    ENNReal.ofReal (|V.det| / k.factorial) ≤ volume (convexHull ℝ X) :=
  (volume_simplex p V).ge.trans (measure_mono (convexHull_min hX (convex_convexHull ℝ X)))

variable {d : ℕ}

/-- The hull volume of a coordinate projection, read through any bijection `e : Fin k ≃ J`. -/
lemma volume_hull_proj_eq' (J : Finset (Fin d)) (e : Fin k ≃ {j // j ∈ J})
    (A : Set (Fin d → ℝ)) :
    volume (convexHull ℝ (proj J '' A))
      = volume (convexHull ℝ (sel (Subtype.val ∘ e) '' A)) := by
  set ψ := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  have hψ : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm
  have hψe : ∀ g : {j // j ∈ J} → ℝ, ψ g = fun m => g (e m) := by
    intro g
    funext m
    have := Equiv.piCongrLeft_apply_apply (P := fun _ => ℝ) e.symm g (e m)
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using this
  have hlin : ⇑ψ = LinearMap.funLeft ℝ ℝ e := by
    funext g; rw [hψe]; rfl
  have himg : sel (Subtype.val ∘ e) '' A = ψ '' (proj J '' A) := by
    rw [image_image]
    refine image_congr fun x _ => ?_
    rw [hψe]; rfl
  rw [himg, hlin, ← LinearMap.image_convexHull, ← hlin, MeasurableEquiv.image_eq_preimage_symm,
    hψ.symm.measure_preimage_equiv]

end DiscreteGeometry.Dim

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {d k : ℕ}

/-! ### Simplices spanned by cells

For a set of cells `P` and coordinates `σ : Fin k → Fin d`, the simplex with vertex cells `c₀` and
`c₁, …, c_k` has the projected lower corners `sel σ c` as vertices. Its edge matrix is an integer
matrix, so its volume and the separating hyperplanes are checked in `ℤ`. -/

/-- The integer edge matrix of the simplex with vertex cells `c₀` and `cs`. -/
def edgeZ (σ : Fin k → Fin d) (c0 : Fin d → ℤ) (cs : Fin k → Fin d → ℤ) :
    Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun j m => cs m (σ j) - c0 (σ j)

/-- The value of an integer linear form on a projected cell. -/
def formZ (σ : Fin k → Fin d) (w : Fin k → ℤ) (c : Fin d → ℤ) : ℤ := ∑ j, w j * c (σ j)

lemma simplexV_cells (σ : Fin k → Fin d) (c0 : Fin d → ℤ) (cs : Fin k → Fin d → ℤ) :
    simplexV (sel σ (Cubes.toRd c0)) ((edgeZ σ c0 cs).map (Int.cast : ℤ → ℝ))
      = insert (sel σ (Cubes.toRd c0)) (range fun m => sel σ (Cubes.toRd (cs m))) := by
  rw [simplexV]
  congr 2
  funext m j
  simp [edgeZ, sel, Cubes.toRd]

lemma sep_cells {σ : Fin k → Fin d} {c0 c0' : Fin d → ℤ} {cs cs' : Fin k → Fin d → ℤ}
    (w : Fin k → ℤ) (hw : w ≠ 0) (c : ℤ)
    (h1 : formZ σ w c0 ≤ c ∧ ∀ m, formZ σ w (cs m) ≤ c)
    (h2 : c ≤ formZ σ w c0' ∧ ∀ m, c ≤ formZ σ w (cs' m)) :
    Separated (simplexV (sel σ (Cubes.toRd c0)) ((edgeZ σ c0 cs).map (Int.cast : ℤ → ℝ)))
      (simplexV (sel σ (Cubes.toRd c0')) ((edgeZ σ c0' cs').map (Int.cast : ℤ → ℝ))) := by
  have hform : ∀ x : Fin d → ℤ, ∑ j, ((w j : ℤ) : ℝ) * sel σ (Cubes.toRd x) j
      = ((formZ σ w x : ℤ) : ℝ) := by
    intro x; simp [formZ, sel, Cubes.toRd]
  refine ⟨fun j => (w j : ℝ), fun h => hw (funext fun j => by
    have := congrFun h j; simpa using this), (c : ℝ), ?_, ?_⟩
  · rw [simplexV_cells]
    rintro x (rfl | ⟨m, rfl⟩)
    · rw [hform]; exact_mod_cast h1.1
    · rw [hform]; exact_mod_cast h1.2 m
  · rw [simplexV_cells]
    rintro x (rfl | ⟨m, rfl⟩)
    · rw [hform]; exact_mod_cast h2.1
    · rw [hform]; exact_mod_cast h2.2 m

/-- **Simplices spanned by cells.** If the simplices with vertex cells `c₀ t` and `cs t` (all in
`P`) are pairwise separated by the integer forms `W t s`, the hull of the projected lower
corners has volume at least `∑ₜ |det|/k!`. -/
theorem cells_le (σ : Fin k → Fin d) (P : Finset (Fin d → ℤ)) {r : ℕ} (c0 : Fin r → Fin d → ℤ)
    (cs : Fin r → Fin k → Fin d → ℤ) (hmem : ∀ t, c0 t ∈ P ∧ ∀ m, cs t m ∈ P)
    (W : Fin r → Fin r → (Fin k → ℤ) × ℤ)
    (hW : ∀ t s, t < s → (W t s).1 ≠ 0 ∧
      (formZ σ (W t s).1 (c0 t) ≤ (W t s).2 ∧ ∀ m, formZ σ (W t s).1 (cs t m) ≤ (W t s).2) ∧
      ((W t s).2 ≤ formZ σ (W t s).1 (c0 s) ∧ ∀ m, (W t s).2 ≤ formZ σ (W t s).1 (cs s m))) :
    ENNReal.ofReal (((∑ t, |(edgeZ σ (c0 t) (cs t)).det| : ℤ) : ℝ) / k.factorial)
      ≤ volume (convexHull ℝ (sel σ '' (Cubes.toRd '' (P : Set (Fin d → ℤ))))) := by
  have := simplices_le (sel σ '' (Cubes.toRd '' (P : Set (Fin d → ℤ))))
    (fun t => sel σ (Cubes.toRd (c0 t))) (fun t => (edgeZ σ (c0 t) (cs t)).map (Int.cast : ℤ → ℝ))
    (fun t => by
      rw [simplexV_cells]
      refine (insert_subset_iff.mpr ⟨?_, range_subset_iff.mpr fun m => ?_⟩).trans
        (subset_convexHull ℝ _)
      · exact ⟨_, ⟨c0 t, (hmem t).1, rfl⟩, rfl⟩
      · exact ⟨_, ⟨cs t m, (hmem t).2 m, rfl⟩, rfl⟩)
    (fun t s h => by
      obtain ⟨hw, h1, h2⟩ := hW t s h
      exact sep_cells _ hw _ h1 h2)
  refine le_trans (le_of_eq ?_) this
  congr 1
  push_cast
  rw [Finset.sum_div]

/-- A bijection `Fin k ≃ J` from an explicit list of coordinates. -/
noncomputable def finEquiv (J : Finset (Fin d)) (σ : Fin k → Fin d) (h : ∀ m, σ m ∈ J)
    (hb : Function.Bijective (fun m => (⟨σ m, h m⟩ : {j // j ∈ J}))) : Fin k ≃ {j // j ∈ J} :=
  Equiv.ofBijective _ hb

/-- **A projected term of Lemma B from below**, through explicit coordinates `σ` of `J`. -/
theorem proj_cells_le (J : Finset (Fin d)) (σ : Fin k → Fin d) (h : ∀ m, σ m ∈ J)
    (hb : Function.Bijective (fun m => (⟨σ m, h m⟩ : {j // j ∈ J}))) (P : Finset (Fin d → ℤ))
    {r : ℕ} (c0 : Fin r → Fin d → ℤ)
    (cs : Fin r → Fin k → Fin d → ℤ) (hmem : ∀ t, c0 t ∈ P ∧ ∀ m, cs t m ∈ P)
    (W : Fin r → Fin r → (Fin k → ℤ) × ℤ)
    (hW : ∀ t s, t < s → (W t s).1 ≠ 0 ∧
      (formZ σ (W t s).1 (c0 t) ≤ (W t s).2 ∧ ∀ m, formZ σ (W t s).1 (cs t m) ≤ (W t s).2) ∧
      ((W t s).2 ≤ formZ σ (W t s).1 (c0 s) ∧ ∀ m, (W t s).2 ≤ formZ σ (W t s).1 (cs s m))) :
    ENNReal.ofReal (((∑ t, |(edgeZ σ (c0 t) (cs t)).det| : ℤ) : ℝ) / k.factorial)
      ≤ volume (convexHull ℝ (proj J '' (Cubes.toRd '' (P : Set (Fin d → ℤ))))) := by
  rw [volume_hull_proj_eq' J (finEquiv J σ h hb)]
  exact cells_le σ P c0 cs hmem W hW

end DiscreteGeometry.Dim
