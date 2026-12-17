module

public import DiscreteGeometry.Item03
public import DiscreteGeometry.DimDistinct

@[expose] public section

/-!
# Item 3: necessity for small `n` through the polycube bound

For `d = 3` the polycube bound (`DiscreteGeometry.Dim.polycube_bound`) gives `vol conv P ≤ F(⌊(n − 1 + i)/3⌋)`,
which is `1`, `2` and `7/2` for `n = 1, 2, 3`. So a polycube with at most three cells has
`m = 6 vol(conv P) − 6n ≤ 3`.

* `excess_le_three`: `vol conv P ≤ n + 1/2` for every polycube with `1 ≤ n ≤ 3` cells.
* `m6_iff`: `m = 6` occurs for `n` cells exactly when `n ≥ 4` (with `m6_occurs` of `Item03.lean`).
* `m9_small`: `m = 9` does not occur for `n ≤ 3`.
* `m9_four`: `m = 9` does not occur for `n = 4`. A tetracube is grown with `a = (a₀, a₁, a₂)`,
  `a₀ + a₁ + a₂ = 3`. If every `aᵢ ≤ 1` then `a = (1, 1, 1)` and its spanning tree has edges on
  three distinct axes, so `vol = F(1, 1, 1) = 34/6` exactly (`DiscreteGeometry.Dim.distinct_axes_eq`).
  Otherwise some `aᵢ ≥ 2` and `vol ≤ F(a) ≤ F(2, 1, 0) = 5`. Neither is `4 + 9/6`.
* `m9_iff`: `m = 9` occurs for `n` cells exactly when `n ≥ 5`.
-/

open MeasureTheory Set DiscreteGeometry.Cubes

namespace DiscreteGeometry.Item03

lemma int3 (a b c : ℤ) (h : |a| + |b| + |c| = 1) :
    ((a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1) ∧ c = 0) ∨
      (a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1)) := by
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [ha, hb, hc] at h <;> omega

/-- Face adjacency in the sense of `cubeGraph` is face adjacency in the sense of `cellGraph`. -/
lemma cubeGraph_le : cubeGraph ≤ DiscreteGeometry.Dim.cellGraph 3 := by
  intro x y h
  have h' : ∑ i, |x i - y i| = 1 := h
  rw [Fin.sum_univ_three] at h'
  refine ⟨cubeGraph.ne_of_adj h, ?_⟩
  have key : ∀ i : Fin 3, (y i = x i + 1 ∧ ∀ j, j ≠ i → y j = x j) ∨
      (x i = y i + 1 ∧ ∀ j, j ≠ i → y j = x j) → (∃ i, y = x + Pi.single i 1) ∨
        (∃ i, x = y + Pi.single i 1) := by
    intro i hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj, h2 j hj]
    · right; refine ⟨i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj, h2 j hj]
  have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases int3 _ _ _ h' with ⟨h0 | h0, h1, h2⟩ | ⟨h0, h1 | h1, h2⟩ | ⟨h0, h1, h2 | h2⟩ <;>
  first
  | exact key 0 (Or.inl ⟨by omega, fun j hj => by
      rcases hfin j with rfl | rfl | rfl <;> first | exact absurd rfl hj | omega⟩)
  | exact key 0 (Or.inr ⟨by omega, fun j hj => by
      rcases hfin j with rfl | rfl | rfl <;> first | exact absurd rfl hj | omega⟩)
  | exact key 1 (Or.inl ⟨by omega, fun j hj => by
      rcases hfin j with rfl | rfl | rfl <;> first | exact absurd rfl hj | omega⟩)
  | exact key 1 (Or.inr ⟨by omega, fun j hj => by
      rcases hfin j with rfl | rfl | rfl <;> first | exact absurd rfl hj | omega⟩)
  | exact key 2 (Or.inl ⟨by omega, fun j hj => by
      rcases hfin j with rfl | rfl | rfl <;> first | exact absurd rfl hj | omega⟩)
  | exact key 2 (Or.inr ⟨by omega, fun j hj => by
      rcases hfin j with rfl | rfl | rfl <;> first | exact absurd rfl hj | omega⟩)

lemma isPolycube_dim {S : Finset (Fin 3 → ℤ)} (hS : IsPolycube S) : DiscreteGeometry.Dim.IsPolycube S :=
  hS.2.mono fun _ _ h => cubeGraph_le h

/-- `F` in three dimensions. -/
lemma F_three (a : Fin 3 → ℝ) :
    DiscreteGeometry.Dim.F a = 1 + (a 0 + a 1 + a 2) + (a 0 * a 1 + a 0 * a 2 + a 1 * a 2) / 2
      + a 0 * a 1 * a 2 / 6 := by
  rw [DiscreteGeometry.Dim.F_expand a (show (0 : Fin 3) ≠ 1 by decide)]
  have hR : (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} := by decide
  rw [hR, show ({2} : Finset (Fin 3)).powerset = {∅, {2}} by decide, Finset.sum_pair (by decide)]
  simp [Nat.factorial]
  ring

/-- **A polycube with one to three cells has hull volume at most `n + 1/2`.** -/
theorem excess_le_three {S : Finset (Fin 3 → ℤ)} (hS : IsPolycube S) (hn : S.card ≤ 3) :
    volume (convexHull ℝ (cregion S)) ≤ ENNReal.ofReal ((S.card : ℝ) + 1 / 2) := by
  refine (DiscreteGeometry.Dim.polycube_bound (by norm_num) (isPolycube_dim hS)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS.1
  rw [F_three]
  simp only [DiscreteGeometry.Dim.bal, Fin.val_zero, Fin.val_one, Fin.val_two]
  interval_cases h : S.card <;> norm_num

/-- **Item 3, `m = 6`.** A 3-dimensional polycube with `n` cells and `m = 6 vol − 6n = 6` exists
if and only if `n ≥ 4`. -/
theorem m6_iff (n : ℕ) :
    (∃ P : Finset (Fin 3 → ℤ), IsPolycube P ∧ P.card = n ∧
      volume (convexHull ℝ (cregion P)) = ENNReal.ofReal ((n : ℝ) + 6 / 6)) ↔ 4 ≤ n := by
  refine ⟨fun ⟨P, hP, hc, hv⟩ => ?_, m6_occurs n⟩
  by_contra hlt
  have hle := excess_le_three hP (by omega)
  rw [hv, hc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  linarith

/-- **Item 3, `m = 9` for small `n`.** No polycube with at most three cells has `m = 9`. -/
theorem m9_small (n : ℕ) (hn : n ≤ 3) :
    ¬ ∃ P : Finset (Fin 3 → ℤ), IsPolycube P ∧ P.card = n ∧
      volume (convexHull ℝ (cregion P)) = ENNReal.ofReal ((n : ℝ) + 9 / 6) := by
  rintro ⟨P, hP, hc, hv⟩
  have hle := excess_le_three hP (by omega)
  rw [hv, hc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  linarith

/-- **Item 3, `m = 9` for `n = 4`.** No tetracube has hull volume `4 + 9/6`. -/
theorem m9_four :
    ¬ ∃ P : Finset (Fin 3 → ℤ), IsPolycube P ∧ P.card = 4 ∧
      volume (convexHull ℝ (cregion P)) = ENNReal.ofReal ((4 : ℕ) + 9 / 6 : ℝ) := by
  rintro ⟨P, hP, hc, hv⟩
  obtain ⟨a, ha⟩ := DiscreteGeometry.Dim.polycube_grown (isPolycube_dim hP)
  have hsum : a 0 + a 1 + a 2 = 3 := by
    have := ha.card; rw [hc, Fin.sum_univ_three] at this; omega
  have hF := DiscreteGeometry.Dim.propC_F ha
  rw [F_three] at hF
  by_cases hall : ∀ i, a i ≤ 1
  · have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    have e0 : a 0 = 1 := by omega
    have e1 : a 1 = 1 := by omega
    have e2 : a 2 = 1 := by omega
    have heq := DiscreteGeometry.Dim.distinct_axes_eq ha hall
    rw [F_three, hv, e0, e1, e2] at heq
    have := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp heq
    norm_num at this
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [hv, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hF
    have hb0 : a 0 ≤ 3 := by omega
    have hb1 : a 1 ≤ 3 := by omega
    have hb2 : a 2 ≤ 3 := by omega
    have hfin : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hfin with rfl | rfl | rfl <;>
    · interval_cases h0 : a 0 <;> interval_cases h1 : a 1 <;> interval_cases h2 : a 2 <;>
        first | omega | (norm_num at hF)

/-- **Item 3, `m = 9`.** A 3-dimensional polycube with `n` cells and `m = 6 vol − 6n = 9` exists
if and only if `n ≥ 5`. -/
theorem m9_iff (n : ℕ) :
    (∃ P : Finset (Fin 3 → ℤ), IsPolycube P ∧ P.card = n ∧
      volume (convexHull ℝ (cregion P)) = ENNReal.ofReal ((n : ℝ) + 9 / 6)) ↔ 5 ≤ n := by
  refine ⟨fun hex => ?_, m9_occurs n⟩
  by_contra hlt
  rcases (show n ≤ 3 ∨ n = 4 by omega) with h | rfl
  · exact m9_small n h hex
  · exact m9_four hex

end DiscreteGeometry.Item03
