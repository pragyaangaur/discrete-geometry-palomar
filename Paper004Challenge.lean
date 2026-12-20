module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set SimpleGraph Finset Filter
open scoped Pointwise Topology BigOperators

/-! For each positive integer t, an explicit three-arm polyhex with n=3t+1 edge-connected cells has convex-hull area 3t²/2+3t+1 in cell-area units. The compared general upper-bound theorem shows that every edge-connected n-cell polyhex has hull area at most ceil(n²+14n/3)/6. The explicit family lies exactly t/3 below this upper bound, so its deficit from the true maximum is at most t/3 and its leading area coefficient is optimal. After scaling coordinates by 1/t its hulls converge in Hausdorff distance to a triangle; separately, the original unscaled hull area divided by the square of the cell count tends to 1/6. No affine image of the limit triangle equals the comparison quadrilateral. -/

/-! This Challenge module contains intentional `sorry` statement placeholders required by
Palomar Comparator. The corresponding definitions and fully proved theorems are imported
by `Paper004Solution.lean` from the existing Lean proof development. In particular,
`Polyhex.source_conjecture_sharp` is proved in `DiscreteGeometry/Polyhex/Main.lean`. -/

namespace Polyhex

abbrev Cell := ℤ × ℤ

def units : Finset Cell := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

lemma neg_mem_units {e : Cell} (h : e ∈ units) : -e ∈ units := by
  simp only [units, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with h | h | h | h | h | h <;> subst h <;> decide

def hexGraph : SimpleGraph Cell where
  Adj x y := y - x ∈ units
  symm := ⟨fun x y (h : y - x ∈ units) => by simpa using neg_mem_units h⟩
  loopless := ⟨fun x (h : x - x ∈ units) => by
    simp only [sub_self, units, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h
    norm_num at h⟩

def toPlane (c : Cell) : ℝ × ℝ := ((c.1 : ℝ), (c.2 : ℝ))

def hexVertices : Set (ℝ × ℝ) :=
  {(1/3, 1/3), (-1/3, 2/3), (-2/3, 1/3), (-1/3, -1/3), (1/3, -2/3), (2/3, -1/3)}

def hexagon : Set (ℝ × ℝ) := convexHull ℝ hexVertices

def region (S : Finset Cell) : Set (ℝ × ℝ) := ⋃ c ∈ S, (toPlane c +ᵥ hexagon)

def IsPolyhex (S : Finset Cell) : Prop :=
  S.Nonempty ∧ (hexGraph.induce (S : Set Cell)).Connected

/-- The universal upper bound for every connected polyhex, used to establish
asymptotic optimality of the explicit three-arm family. -/
theorem source_conjecture_sharp (S : Finset Cell) (hS : IsPolyhex S) :
    volume (convexHull ℝ (region S))
      ≤ ENNReal.ofReal ((⌈(S.card : ℝ) ^ 2 + 14 / 3 * S.card⌉ : ℝ) / 6) := by
  sorry

end Polyhex

namespace HullPlane

def T0 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def tri (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => a + p.1 • (b - a) + p.2 • (c - a)) '' T0

end HullPlane

namespace DiscreteGeometry.HexArms

open HullPlane
def pt (t j : ℕ) : Polyhex.Cell :=
  if j ≤ t then (j,0)
  else if j ≤ 2*t then (0,-((j : ℤ)-t))
  else (-((j : ℤ)-2*t),(j : ℤ)-2*t)

def cells (t : ℕ) : Finset Polyhex.Cell := (range (3*t+1)).image (pt t)

def limitTriangle : Set (ℝ × ℝ) := HullPlane.tri (1,0) (0,-1) (-1,1)

noncomputable def normalizedHull (t : ℕ) : Set (ℝ × ℝ) :=
  (1/(t : ℝ)) • convexHull ℝ (Polyhex.region (cells t))

def halfHexagon : Set (ℝ × ℝ) := convexHull ℝ {(0,0),(0,1),(1,1),(2,0)}
theorem cells_polyhex (t : ℕ) : Polyhex.IsPolyhex (cells t) := by
  sorry

theorem card_cells (t : ℕ) : (cells t).card = 3*t+1 := by
  sorry

theorem hull_area (t : ℕ) (ht : 0 < t) :
    volume (convexHull ℝ (Polyhex.region (cells t))) =
      ENNReal.ofReal (3*(t : ℝ)^2/2+3*t+1) := by
  sorry

theorem area_deficit (t : ℕ) (ht : 0 < t) :
    (⌈((cells t).card : ℝ)^2 + 14/3*((cells t).card : ℝ)⌉ : ℝ)/6 -
      (volume (convexHull ℝ (Polyhex.region (cells t)))).toReal = (t : ℝ)/3 := by
  sorry

theorem normalized_hull_tendsto :
    Tendsto (fun t : ℕ => Metric.hausdorffDist (normalizedHull t) limitTriangle) atTop (𝓝 0) := by
  sorry

theorem normalized_area_tendsto :
    Tendsto (fun t : ℕ => (volume (convexHull ℝ (Polyhex.region (cells t)))).toReal /
      ((cells t).card : ℝ)^2) atTop (𝓝 (1/6 : ℝ)) := by
  sorry

theorem affine_limit_ne_halfHexagon (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) :
    f '' limitTriangle ≠ halfHexagon := by
  sorry

end DiscreteGeometry.HexArms
