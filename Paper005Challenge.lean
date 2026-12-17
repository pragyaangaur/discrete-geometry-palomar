module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set SimpleGraph Finset Filter
open scoped Pointwise Topology BigOperators

/-! For every t ≥ 0, a connected arrangement of 3t+2 hexagonal cells cannot have hull area (9t²+26t+13)/6 in cell-area units, the value one sixth below the sharp maximum. -/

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

end Polyhex

namespace DiscreteGeometry.PolyhexGap

def top (t : ℤ) : ℤ := 9*t^2 + 26*t + 14
theorem missing_one_polyhex {S : Finset Polyhex.Cell} (hS : Polyhex.IsPolyhex S)
    (t : ℕ) (hn : S.card = 3*t+2) :
    volume (convexHull ℝ (Polyhex.region S)) ≠
      ENNReal.ofReal (((top (t : ℤ) : ℝ)-1)/6) := by
  sorry

end DiscreteGeometry.PolyhexGap
