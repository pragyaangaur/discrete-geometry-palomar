module

public import DiscreteGeometry.DimLemmaA

@[expose] public section

/-!
# Lemma 1 of Bezdek, Braß and Harborth

**Theorem (`lemma1`).** Let `S ⊆ ℝ^d` be a finite set of points grown from one point by adding,
one at a time, a point `q + t eᵢ` with `q` already present, and let `lᵢ` be the total of the `|t|`
over the steps along `eᵢ`. Then `vol(conv S) ≤ l₁ ⋯ l_d / d!`.

A connected union of finitely many axis-parallel segments has the same hull as its set of
endpoints, and a spanning tree of the endpoints, taken leaf by leaf, grows that set in this way.
So this is Lemma 1 of Bezdek, Braß and Harborth, in the form used for Proposition C.

Proof (Source, II.4). Induction on `d` and then on the number of steps. A step `q + t eᵢ` adds at
most `|t| / d · vol(πᵢ conv S)` by Lemma A, and `πᵢ S` is grown in `ℝ^(d-1)` with lengths
`lⱼ` for `j ≠ i` (steps along `eᵢ` collapse to points).
-/

open MeasureTheory Set
open scoped Pointwise

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

/-- `Grown S l`: the finite set `S` is grown from one point by steps `q ↦ q + t eᵢ`, with total
step length `lᵢ` along `eᵢ`. -/
inductive Grown {d : ℕ} : Finset (Fin d → ℝ) → (Fin d → ℝ) → Prop
  | single (p : Fin d → ℝ) : Grown {p} 0
  | step {S : Finset (Fin d → ℝ)} {l : Fin d → ℝ} (h : Grown S l) {q : Fin d → ℝ} (hq : q ∈ S)
      (i : Fin d) (t : ℝ) :
      Grown (insert (q + t • Pi.single i (1 : ℝ)) S) (l + Pi.single i |t|)

/-- The coordinates selected by `σ`. -/
def sel {d k : ℕ} (σ : Fin k → Fin d) (x : Fin d → ℝ) : Fin k → ℝ := fun m => x (σ m)

lemma Grown.nonneg {d : ℕ} {S : Finset (Fin d → ℝ)} {l : Fin d → ℝ} (h : Grown S l) : 0 ≤ l := by
  induction h with
  | single p => exact le_rfl
  | step h hq i t ih =>
    intro j
    simp only [Pi.add_apply, Pi.zero_apply]
    have := ih j
    by_cases hj : j = i
    · subst hj; simp only [Pi.single_eq_same]; simp at this; linarith [abs_nonneg t]
    · simp [Pi.single_eq_of_ne hj]; simpa using this

lemma Grown.nonempty {d : ℕ} {S : Finset (Fin d → ℝ)} {l : Fin d → ℝ} (h : Grown S l) :
    S.Nonempty := by
  cases h with
  | single p => exact Finset.singleton_nonempty p
  | step h hq i t => exact Finset.insert_nonempty _ _

/-- Selecting coordinates by an injective `σ` keeps a grown set grown, with lengths `l ∘ σ`. -/
lemma Grown.select {d k : ℕ} {σ : Fin k → Fin d} (hσ : Function.Injective σ)
    {S : Finset (Fin d → ℝ)} {l : Fin d → ℝ} (h : Grown S l) :
    Grown (S.image (sel σ)) (l ∘ σ) := by
  induction h with
  | single p => simpa using Grown.single (sel σ p)
  | @step S l h q hq i t ih =>
    rw [Finset.image_insert]
    by_cases hi : ∃ m, σ m = i
    · obtain ⟨m, rfl⟩ := hi
      have h1 : sel σ (q + t • Pi.single (σ m) (1 : ℝ)) = sel σ q + t • Pi.single m (1 : ℝ) := by
        funext m'
        by_cases hm : m' = m
        · subst hm; simp [sel]
        · simp [sel, hσ.ne hm, hm]
      have h2 : (l + Pi.single (σ m) |t|) ∘ σ = l ∘ σ + Pi.single m |t| := by
        funext m'
        by_cases hm : m' = m
        · subst hm; simp
        · simp [hσ.ne hm, hm]
      rw [h1, h2]
      exact ih.step (Finset.mem_image_of_mem _ hq) m t
    · push Not at hi
      have h1 : sel σ (q + t • Pi.single i (1 : ℝ)) = sel σ q := by
        funext m'; simp [sel, hi m']
      have h2 : (l + Pi.single i |t|) ∘ σ = l ∘ σ := by
        funext m'; simp [hi m']
      rw [h1, h2, Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hq)]
      exact ih

/-- The selection map as a linear map. -/
noncomputable def selL {d k : ℕ} (σ : Fin k → Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.funLeft ℝ ℝ σ

lemma selL_eq {d k : ℕ} (σ : Fin k → Fin d) : ⇑(selL σ) = sel σ := rfl

lemma volume_univ_fin_zero : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
  rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp

/-- **Lemma 1 of Bezdek, Braß and Harborth.** -/
theorem lemma1 : ∀ (d : ℕ) {S : Finset (Fin d → ℝ)} {l : Fin d → ℝ}, Grown S l →
    volume (convexHull ℝ (S : Set (Fin d → ℝ))) ≤ ENNReal.ofReal ((∏ i, l i) / d.factorial)
  | 0, S, l, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one,
      div_one, ENNReal.ofReal_one]
    exact (measure_mono (subset_univ _)).trans volume_univ_fin_zero.le
  | n + 1, S, l, h => by
    induction h with
    | single p =>
      rw [Finset.coe_singleton, convexHull_singleton, measure_singleton]; exact zero_le
    | @step S l h q hq i t ih =>
      have hl := h.nonneg
      have hYc : IsCompact (convexHull ℝ (S : Set (Fin (n + 1) → ℝ))) :=
        S.finite_toSet.isCompact_convexHull ℝ
      have hqY : q ∈ convexHull ℝ (S : Set (Fin (n + 1) → ℝ)) := subset_convexHull ℝ _ hq
      have hπ : (fun x : Fin (n + 1) → ℝ => fun m => x (i.succAbove m)) ''
          convexHull ℝ (S : Set (Fin (n + 1) → ℝ))
          = convexHull ℝ ((S.image (sel i.succAbove) : Finset _) : Set (Fin n → ℝ)) := by
        rw [Finset.coe_image, ← selL_eq, ← LinearMap.image_convexHull]; rfl
      have hproj := lemma1 n (h.select (Fin.succAbove_right_injective (p := i)))
      rw [← hπ] at hproj
      have hA := lemmaA (convex_convexHull ℝ (S : Set (Fin (n + 1) → ℝ))) hYc hqY i t
      have h1 : volume (convexHull ℝ ((insert (q + t • Pi.single i (1 : ℝ)) S :
          Finset (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ)))
          ≤ volume (convexHull ℝ (insert (q + t • Pi.single i (1 : ℝ))
              (convexHull ℝ (S : Set (Fin (n + 1) → ℝ))))) := by
        rw [Finset.coe_insert]
        exact measure_mono (convexHull_mono (insert_subset_insert (subset_convexHull ℝ _)))
      refine h1.trans (hA.trans ((add_le_add ih (mul_le_mul_right hproj _)).trans (le_of_eq ?_)))
      have hP : 0 ≤ ∏ m, (l ∘ i.succAbove) m := Finset.prod_nonneg fun m _ => hl _
      have hli : 0 ≤ l i := hl i
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (div_nonneg (Finset.prod_nonneg fun j _ => hl j) (by positivity))
        (mul_nonneg (by positivity) (div_nonneg hP (by positivity)))]
      congr 1
      rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
      have hs : ∀ m, (l + Pi.single i |t| : Fin (n + 1) → ℝ) (i.succAbove m) = l (i.succAbove m) := by
        intro m; simp [Fin.succAbove_ne i m]
      simp only [hs, Pi.add_apply, Pi.single_eq_same, Function.comp_apply]
      rw [Nat.factorial_succ]
      push_cast
      field_simp

end DiscreteGeometry.Dim
