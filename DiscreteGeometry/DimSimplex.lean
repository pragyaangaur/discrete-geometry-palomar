module

public import DiscreteGeometry.DimLemmaA
public import DiscreteGeometry.DimLemma1

@[expose] public section

/-!
# Volumes of coordinate simplices

**Theorem (`volume_coordSimplex`).** For `c : Fin k → ℝ` with `c ≥ 0`, the simplex with vertices
`0` and `cₘ eₘ` has volume `c₁ ⋯ c_k / k!`.

Proof. The standard simplex in `ℝ^(n+1)` is the cone of `volume_cone` with apex `e₀` over the
standard simplex of `ℝ^n` placed at height `0`, so its volume is `1 / (n + 1)` times that of the
smaller simplex. A diagonal linear map scales it by `c₁ ⋯ c_k`.
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

/-- The vertices `0, e₁, …, e_k`. -/
def vtx (k : ℕ) : Set (Fin k → ℝ) := insert 0 (range fun m => Pi.single m (1 : ℝ))

/-- The standard simplex. -/
def stdSimp (k : ℕ) : Set (Fin k → ℝ) := convexHull ℝ (vtx k)

lemma vtx_finite (k : ℕ) : (vtx k).Finite := (finite_range _).insert 0

/-- The embedding `y ↦ (0, y)`. -/
noncomputable def embed0 (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y := Fin.cons 0 y
  map_add' y z := by
    funext j; induction j using Fin.cases with
    | zero => simp
    | succ m => simp
  map_smul' c y := by
    funext j; induction j using Fin.cases with
    | zero => simp
    | succ m => simp

lemma embed0_apply_zero (n : ℕ) (y : Fin n → ℝ) : embed0 n y 0 = 0 := rfl

lemma embed0_single (n : ℕ) (m : Fin n) :
    embed0 n (Pi.single m 1) = Pi.single m.succ 1 := by
  funext j; induction j using Fin.cases with
  | zero => simp [embed0, Pi.single_apply, Fin.succ_ne_zero]
  | succ m' => simp [embed0, Pi.single_apply]

lemma vtx_succ (n : ℕ) : vtx (n + 1) = insert (Pi.single 0 1) (embed0 n '' vtx n) := by
  ext x
  simp only [vtx, mem_insert_iff, mem_range, mem_image]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inr ⟨0, Or.inl rfl, map_zero _⟩
    · induction j using Fin.cases with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr ⟨Pi.single m 1, Or.inr ⟨m, rfl⟩, embed0_single n m⟩
  · rintro (rfl | ⟨y, rfl | ⟨m, rfl⟩, rfl⟩)
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl (map_zero _)
    · exact Or.inr ⟨m.succ, (embed0_single n m).symm⟩

lemma volume_stdSimp : ∀ k : ℕ, volume (stdSimp k) = ENNReal.ofReal (1 / k.factorial)
  | 0 => by
    have : stdSimp 0 = univ := by
      ext x
      simp only [mem_univ, iff_true]
      have hx : x = 0 := Subsingleton.elim _ _
      rw [hx]; exact subset_convexHull ℝ _ (mem_insert _ _)
    rw [this, volume_univ_fin_zero]; simp
  | n + 1 => by
    set Y := embed0 n '' stdSimp n
    have hYc : IsCompact Y :=
      ((vtx_finite n).isCompact_convexHull ℝ).image (embed0 n).continuous_of_finiteDimensional
    have hbase : base 0 Y = Y := by
      ext x
      simp only [base, mem_image]
      constructor
      · rintro ⟨c, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        funext j; by_cases hj : j = 0
        · subst hj; simp [embed0_apply_zero]
        · simp [Function.update_of_ne hj]
      · rintro ⟨y, hy, rfl⟩
        refine ⟨embed0 n y, ⟨y, hy, rfl⟩, ?_⟩
        funext j; by_cases hj : j = 0
        · subst hj; simp [embed0_apply_zero]
        · simp [Function.update_of_ne hj]
    have hapex : Function.update (0 : Fin (n + 1) → ℝ) 0 1 = Pi.single 0 1 := by
      funext j; by_cases hj : j = 0
      · subst hj; simp
      · simp [Function.update_of_ne hj, hj]
    have hS : stdSimp (n + 1) = cone 0 Y 0 1 := by
      rw [cone, hbase, hapex, stdSimp, vtx_succ, convexHull_insert (show (embed0 n '' vtx n).Nonempty from (Set.insert_nonempty _ _).image _)]
      rw [← LinearMap.image_convexHull]; rfl
    have hπ : (fun x : Fin (n + 1) → ℝ => fun m => x ((0 : Fin (n + 1)).succAbove m)) '' Y
        = stdSimp n := by
      rw [image_image]
      convert image_id (stdSimp n) using 2
      funext m; simp [embed0]
    rw [hS, volume_cone hYc 0 0 one_ne_zero, hπ, volume_stdSimp n, abs_one, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ]; push_cast; field_simp

/-- The diagonal linear map. -/
noncomputable def diagL {k : ℕ} (c : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  Matrix.toLin' (Matrix.diagonal c)

lemma diagL_apply {k : ℕ} (c x : Fin k → ℝ) : diagL c x = fun m => c m * x m := by
  funext m; simp [diagL, Matrix.mulVec_diagonal]

/-- **The volume of a coordinate simplex.** -/
theorem volume_coordSimplex {k : ℕ} (c : Fin k → ℝ) (hc : 0 ≤ c) :
    volume (convexHull ℝ (insert 0 (range fun m => Pi.single m (c m))))
      = ENNReal.ofReal ((∏ m, c m) / k.factorial) := by
  have himg : insert 0 (range fun m => Pi.single m (c m)) = diagL c '' vtx k := by
    rw [vtx, image_insert_eq, map_zero, ← range_comp]
    congr 2
    funext m
    simp only [Function.comp_apply, diagL_apply]
    funext j; by_cases hj : j = m
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  rw [himg, ← LinearMap.image_convexHull, MeasureTheory.Measure.addHaar_image_linearMap]
  rw [show convexHull ℝ (vtx k) = stdSimp k from rfl, volume_stdSimp, diagL,
    LinearMap.det_toLin', Matrix.det_diagonal, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_nonneg (Finset.prod_nonneg fun m _ => hc m)]
  congr 1; ring

end DiscreteGeometry.Dim
