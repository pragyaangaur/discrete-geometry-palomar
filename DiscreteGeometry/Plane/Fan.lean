module

public import DiscreteGeometry.Plane.Triangle

@[expose] public section

/-!
# Fan triangulations and the shoelace lower bound

For points `p 0, p 1, …, p m` with `det(p i - p 0, p j - p 0) ≥ 0` whenever `1 ≤ i < j ≤ m` (the
points `p 1, …, p m` are met in counterclockwise order as seen from `p 0`), the triangles
`(p 0, p i, p (i+1))` have pairwise null intersections. So the area of any convex set that contains
all the points is at least `½ ∑ det(p i - p 0, p (i+1) - p 0)`.
-/

namespace HullPlane

open MeasureTheory Set

lemma det2_sub_self (u : ℝ × ℝ) : det2 u u = 0 := by simp [det2]; ring

lemma det2_anti (u w : ℝ × ℝ) : det2 w u = -det2 u w := by simp [det2]; ring

/-- `det(q, x - p) = α x₁ + β x₂ - γ` for the line through `p` in direction `q`. -/
lemma det2_line (q p x : ℝ × ℝ) :
    det2 q (x - p) = (-q.2) * x.1 + q.1 * x.2 - (q.1 * p.2 - q.2 * p.1) := by
  simp [det2]; ring

theorem fan_volume (p : ℕ → ℝ × ℝ) (m : ℕ)
    (hdet : ∀ i j, 1 ≤ i → i < j → j ≤ m → 0 ≤ det2 (p i - p 0) (p j - p 0))
    (hne : ∀ i, 1 ≤ i → i ≤ m → p i ≠ p 0) :
    volume (⋃ i ∈ Finset.Ico 1 m, tri (p 0) (p i) (p (i + 1)))
      = ∑ i ∈ Finset.Ico 1 m, ENNReal.ofReal (det2 (p i - p 0) (p (i + 1) - p 0) / 2) := by
  rw [measure_biUnion_finset₀]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    rw [volume_tri, abs_of_nonneg (hdet i (i + 1) hi.1 (by omega) (by omega))]
  · -- separation of two triangles `i < j` by the line through `p 0` and `p (i+1)`
    have sep : ∀ i j, 1 ≤ i → i < j → j < m →
        volume (tri (p 0) (p i) (p (i + 1)) ∩ tri (p 0) (p j) (p (j + 1))) = 0 := by
      intro i j hi hij hj
      obtain ⟨q, hqd⟩ : ∃ q, q = p (i + 1) - p 0 := ⟨_, rfl⟩
      have hq : q ≠ 0 := by rw [hqd]; exact sub_ne_zero.mpr (hne (i + 1) (by omega) (by omega))
      have hab : -q.2 ≠ 0 ∨ q.1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hq (Prod.ext h.2 (by simpa using h.1))
      set γ := q.1 * (p 0).2 - q.2 * (p 0).1
      have val : ∀ x, (-q.2) * x.1 + q.1 * x.2 = det2 q (x - p 0) + γ := by
        intro x; rw [det2_line]; ring
      have v0 : (-q.2) * (p 0).1 + q.1 * (p 0).2 = γ := by
        rw [val, sub_self]; simp [det2]
      have vi1 : (-q.2) * (p (i + 1)).1 + q.1 * (p (i + 1)).2 = γ := by
        rw [val, ← hqd, det2_sub_self, zero_add]
      have vi : (-q.2) * (p i).1 + q.1 * (p i).2 ≤ γ := by
        have := hdet i (i + 1) hi (by omega) (by omega)
        rw [val, hqd, det2_anti]; linarith
      have vj : γ ≤ (-q.2) * (p j).1 + q.1 * (p j).2 := by
        rcases (show j = i + 1 ∨ i + 1 < j by omega) with h | h
        · subst h; exact vi1.ge
        · have := hdet (i + 1) j (by omega) h (by omega)
          rw [val, hqd]; linarith
      have vj1 : γ ≤ (-q.2) * (p (j + 1)).1 + q.1 * (p (j + 1)).2 := by
        have := hdet (i + 1) (j + 1) (by omega) (by omega) (by omega)
        rw [val, hqd]; linarith
      exact volume_inter_halfplanes hab (tri_halfplane_le v0.le vi vi1.le)
        (tri_halfplane_ge v0.ge vj vj1)
    intro i hi j hj hij
    simp only [Finset.coe_Ico, mem_Ico] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact sep i j hi.1 h hj.2
    · show volume (_ ∩ _) = 0
      rw [inter_comm]; exact sep j i hj.1 h hi.2
  · intro i _; exact (measurableSet_tri _ _ _).nullMeasurableSet

/-- **Shoelace lower bound.** A convex set containing `p 0, …, p m` (in counterclockwise order as
seen from `p 0`) has area at least `½ ∑_{1 ≤ i < m} det(p i - p 0, p (i+1) - p 0)`. -/
theorem fan_le_volume {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (p : ℕ → ℝ × ℝ) (m : ℕ)
    (hmem : ∀ i ≤ m, p i ∈ K)
    (hdet : ∀ i j, 1 ≤ i → i < j → j ≤ m → 0 ≤ det2 (p i - p 0) (p j - p 0))
    (hne : ∀ i, 1 ≤ i → i ≤ m → p i ≠ p 0) :
    ENNReal.ofReal ((∑ i ∈ Finset.Ico 1 m, det2 (p i - p 0) (p (i + 1) - p 0)) / 2) ≤ volume K := by
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun i hi => by
    simp only [Finset.mem_Ico] at hi
    have := hdet i (i + 1) hi.1 (by omega) (by omega); positivity), ← fan_volume p m hdet hne]
  apply measure_mono
  refine iUnion₂_subset fun i hi => tri_subset hK (hmem 0 (by omega)) (hmem i ?_) (hmem (i + 1) ?_)
  · simp only [Finset.mem_Ico] at hi; omega
  · simp only [Finset.mem_Ico] at hi; omega

end HullPlane
