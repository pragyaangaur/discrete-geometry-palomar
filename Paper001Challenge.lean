module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Real SimpleGraph Finset Filter
open scoped Pointwise Topology BigOperators

/-! For every positive integer n the maximum area of the convex hull of a king-connected union of n unit grid squares is n + floor(n²/4). The theorem includes an attaining construction for every n. -/

namespace HullPlane

def cell (c : ℤ × ℤ) : Set (ℝ × ℝ) := Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Icc (c.2 : ℝ) (c.2 + 1)

def region (S : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) := ⋃ c ∈ S, cell c

end HullPlane

namespace DiscreteGeometry

open HullPlane
def kingGraph : SimpleGraph (ℤ × ℤ) where
  Adj x y := x ≠ y ∧ |x.1 - y.1| ≤ 1 ∧ |x.2 - y.2| ≤ 1
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1,
    by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

def IsPolyplet (S : Finset (ℤ × ℤ)) : Prop :=
  S.Nonempty ∧ (kingGraph.induce (S : Set (ℤ × ℤ))).Connected
theorem polyplet_max (n : ℕ) (hn : 1 ≤ n) :
    (∀ S : Finset (ℤ × ℤ), IsPolyplet S → S.card = n →
      volume (convexHull ℝ (region S)) ≤ ENNReal.ofReal ((n : ℝ) + ((n * n / 4 : ℕ) : ℝ))) ∧
    ∃ S : Finset (ℤ × ℤ), IsPolyplet S ∧ S.card = n ∧
      volume (convexHull ℝ (region S)) = ENNReal.ofReal ((n : ℝ) + ((n * n / 4 : ℕ) : ℝ)) := by
  sorry

end DiscreteGeometry
