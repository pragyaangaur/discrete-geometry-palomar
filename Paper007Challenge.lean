module

public import Mathlib

@[expose] public section

/-! Paper 007: for every n ≥ 1, each integer cell area between n and
⌊(n²+10n+4)/12⌋ occurs as the convex hull of an edge-connected system of n
triangles. Lattice coordinates scale all areas by the same factor, with
one triangle having Lebesgue area 1/2. -/

open MeasureTheory

namespace HullPlane

def T0 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def tri (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => a + p.1 • (b - a) + p.2 • (c - a)) '' T0

/-- The cells of the triangular tiling. -/
abbrev TCell := ℤ × ℤ × Fin 2

/-- `upDown c d`: `c` is an up cell and `d` a down cell sharing an edge with it. -/
def upDown (c d : TCell) : Prop :=
  c.2.2 = 0 ∧ d.2.2 = 1 ∧
    ((d.1 = c.1 ∧ d.2.1 = c.2.1) ∨ (d.1 = c.1 - 1 ∧ d.2.1 = c.2.1) ∨
      (d.1 = c.1 ∧ d.2.1 = c.2.1 - 1))

/-- Edge adjacency of triangular cells. -/
def iamondGraph : SimpleGraph TCell := SimpleGraph.fromRel upDown

/-- A polyiamond: a nonempty finite set of cells, connected through shared edges. -/
def IsPolyiamond (S : Finset TCell) : Prop :=
  S.Nonempty ∧ (iamondGraph.induce (S : Set TCell)).Connected

/-- The triangle of a cell, in lattice coordinates. -/
noncomputable def tcell (c : TCell) : Set (ℝ × ℝ) :=
  if c.2.2 = 0 then tri ((c.1 : ℝ), (c.2.1 : ℝ)) ((c.1 : ℝ) + 1, (c.2.1 : ℝ)) ((c.1 : ℝ), (c.2.1 : ℝ) + 1)
  else tri ((c.1 : ℝ) + 1, (c.2.1 : ℝ)) ((c.1 : ℝ), (c.2.1 : ℝ) + 1) ((c.1 : ℝ) + 1, (c.2.1 : ℝ) + 1)

/-- The union of the cells of `S`. -/
noncomputable def tregion (S : Finset TCell) : Set (ℝ × ℝ) := ⋃ c ∈ S, tcell c

end HullPlane

namespace DiscreteGeometry.Item10

open HullPlane MeasureTheory

/-- Every integer area in the asserted interval occurs in the lattice model. -/
theorem item10a (n a : ℕ) (hn : 1 ≤ n) (ha : n ≤ a)
    (hA : (a : ℤ) ≤ ((n : ℤ) ^ 2 + 10 * n + 4) / 12) :
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = n ∧
      volume (convexHull ℝ (tregion S)) = ENNReal.ofReal ((a : ℝ) / 2) := by
  sorry

end DiscreteGeometry.Item10
