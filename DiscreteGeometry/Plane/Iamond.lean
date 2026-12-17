module

public import DiscreteGeometry.Plane.Triangle

@[expose] public section

/-!
# A model of polyiamonds

The triangular tiling is described in lattice coordinates: the point `(x, y)` stands for
`x u₁ + y u₂` with `u₁, u₂` two unit vectors at 60 degrees. The cell `(x, y, 0)` is the up
triangle with corners `(x, y)`, `(x+1, y)`, `(x, y+1)` and the cell `(x, y, 1)` is the down
triangle with corners `(x+1, y)`, `(x, y+1)`, `(x+1, y+1)`. These are Source's cell coordinates.

The linear map from lattice coordinates to the Euclidean plane multiplies every area by the
same factor, so ratios of areas are preserved. A cell has area `1/2` in lattice coordinates, so
an area measured in cells is twice the Lebesgue measure in lattice coordinates.

Two cells share an edge exactly when one is an up cell `(x, y, 0)` and the other is one of the
down cells `(x, y, 1)`, `(x-1, y, 1)`, `(x, y-1, 1)`; this is the adjacency `iamondGraph`.
-/

open MeasureTheory

namespace HullPlane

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

lemma tri_mem_a (a b c : ℝ × ℝ) : a ∈ tri a b c :=
  ⟨(0, 0), by simp [T0], by simp⟩

lemma tri_mem_b (a b c : ℝ × ℝ) : b ∈ tri a b c :=
  ⟨(1, 0), by simp [T0], by simp⟩

lemma tri_mem_c (a b c : ℝ × ℝ) : c ∈ tri a b c :=
  ⟨(0, 1), by simp [T0], by simp⟩

lemma upDown_adj {c d : TCell} (h : upDown c d) : iamondGraph.Adj c d := by
  refine ⟨?_, Or.inl h⟩
  rintro rfl
  have := h.1; have := h.2.1; simp_all

lemma upDown_adj' {c d : TCell} (h : upDown c d) : iamondGraph.Adj d c :=
  (upDown_adj h).symm

/-- The corners of an up cell lie in the region. -/
lemma up_corners {S : Finset TCell} {x y : ℤ} (h : (x, y, (0 : Fin 2)) ∈ S) :
    ((x : ℝ), (y : ℝ)) ∈ tregion S ∧ ((x : ℝ) + 1, (y : ℝ)) ∈ tregion S ∧
      ((x : ℝ), (y : ℝ) + 1) ∈ tregion S := by
  simp only [tregion, Set.mem_iUnion]
  refine ⟨⟨_, h, ?_⟩, ⟨_, h, ?_⟩, ⟨_, h, ?_⟩⟩ <;> simp only [tcell, if_pos rfl]
  · exact tri_mem_a _ _ _
  · exact tri_mem_b _ _ _
  · exact tri_mem_c _ _ _

/-- The corners of a down cell lie in the region. -/
lemma down_corners {S : Finset TCell} {x y : ℤ} (h : (x, y, (1 : Fin 2)) ∈ S) :
    ((x : ℝ) + 1, (y : ℝ)) ∈ tregion S ∧ ((x : ℝ), (y : ℝ) + 1) ∈ tregion S ∧
      ((x : ℝ) + 1, (y : ℝ) + 1) ∈ tregion S := by
  simp only [tregion, Set.mem_iUnion]
  have h10 : ((1 : Fin 2) = 0) = False := by simp
  refine ⟨⟨_, h, ?_⟩, ⟨_, h, ?_⟩, ⟨_, h, ?_⟩⟩ <;> simp only [tcell, h10, if_false]
  · exact tri_mem_a _ _ _
  · exact tri_mem_b _ _ _
  · exact tri_mem_c _ _ _

end HullPlane
