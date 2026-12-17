module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set SimpleGraph Finset Filter
open scoped Pointwise Topology BigOperators

/-! For a finite union of n closed lattice unit squares with preconnected complement, the hull area is at least n+r/2, where r counts points incident to three occupied squares. Without the complement hypothesis the bound n+r/4 holds. -/

namespace HullPlane

def cell (c : ℤ × ℤ) : Set (ℝ × ℝ) := Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Icc (c.2 : ℝ) (c.2 + 1)

def region (S : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) := ⋃ c ∈ S, cell c

end HullPlane

namespace DiscreteGeometry

open HullPlane
/-- The four cells with corner `v`. -/
def cellsAt (v : ℤ × ℤ) : Finset (ℤ × ℤ) := {v - (1, 1), v - (1, 0), v - (0, 1), v}

/-- The four corners of the cell `d`. -/
def cornersOf (d : ℤ × ℤ) : Finset (ℤ × ℤ) := {d, d + (1, 0), d + (0, 1), d + (1, 1)}

/-- `v` is a reflex point: exactly three of the four cells with corner `v` are in `S`. -/
def IsReflexPt (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : Prop := ((cellsAt v).filter (· ∈ S)).card = 3

instance (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : Decidable (IsReflexPt S v) := by
  unfold IsReflexPt; infer_instance

/-- The reflex points, as a finite set. -/
def reflexPts (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S.biUnion cornersOf).filter (IsReflexPt S)

theorem reflex_bound (S : Finset (ℤ × ℤ)) (hS : IsPreconnected (region S)ᶜ) :
    ENNReal.ofReal ((S.card : ℝ) + ((reflexPts S).card : ℝ) / 2)
      ≤ volume (convexHull ℝ (region S)) := by
  sorry
theorem reflex_bound_with_holes (S : Finset (ℤ × ℤ)) :
    ENNReal.ofReal ((S.card : ℝ) + ((reflexPts S).card : ℝ) / 4)
      ≤ volume (convexHull ℝ (region S)) := by
  sorry

end DiscreteGeometry
