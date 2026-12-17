module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set SimpleGraph Finset Filter
open scoped Pointwise Topology BigOperators

/-! For every dimension d ≥ 1, maximizers with d+2 cells are exactly those grown with one step per axis except for a doubled axis with extent two. Up to signed coordinate permutations and translation, they correspond to abstract trees on d+2 vertices with an unordered marked pair of distinct edges. The four compared declarations give the extremal characterization, the equivalence by marked graph isomorphism, and realization of every marked tree. -/

namespace DiscreteGeometry.Cubes

variable {d : ℕ}
def toRd (c : Fin d → ℤ) : Fin d → ℝ := fun i => (c i : ℝ)

def ccell (c : Fin d → ℤ) : Set (Fin d → ℝ) := Icc (toRd c) (toRd c + 1)

def cregion (S : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) := ⋃ c ∈ S, ccell c

end DiscreteGeometry.Cubes

namespace DiscreteGeometry.Dim

variable {d : ℕ}
def cellGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) :=
  SimpleGraph.fromRel fun c c' => ∃ i, c' = c + Pi.single i 1

def IsPolycube (S : Finset (Fin d → ℤ)) : Prop :=
  ((cellGraph d).induce (S : Set (Fin d → ℤ))).Connected
inductive GrownZ : Finset (Fin d → ℤ) → (Fin d → ℕ) → Prop
  | single (c : Fin d → ℤ) : GrownZ {c} 0
  | step {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) {q : Fin d → ℤ} (hq : q ∈ S)
      (i : Fin d) (s : ℤ) (hs : s = 1 ∨ s = -1) (hnew : q + s • Pi.single i 1 ∉ S) :
      GrownZ (insert (q + s • Pi.single i 1) S) (a + Pi.single i 1)

noncomputable def F (a : Fin d → ℝ) : ℝ :=
  ∑ J : Finset (Fin d), (∏ j ∈ J, a j) / (J.card.factorial : ℝ)

def bal (d N : ℕ) : Fin d → ℕ := fun i => (N + i) / d
abbrev adjG (S : Finset (Fin d → ℤ)) : SimpleGraph (S : Set (Fin d → ℤ)) :=
  (cellGraph d).induce (S : Set (Fin d → ℤ))

def IsSym (g : (Fin d → ℤ) → (Fin d → ℤ)) : Prop :=
  ∃ (π : Equiv.Perm (Fin d)) (σ : Fin d → ℤ) (t : Fin d → ℤ), (∀ j, σ j = 1 ∨ σ j = -1) ∧
    ∀ x j, g x j = σ j * x (π j) + t j

def IsMax (S : Finset (Fin d → ℤ)) (n : ℕ) : Prop :=
  IsPolycube S ∧ S.card = n ∧
    MeasureTheory.volume (convexHull ℝ (Cubes.cregion S))
      = ENNReal.ofReal (F fun i => (bal d (n - 1) i : ℝ))
def Shape7 (S : Finset (Fin d → ℤ)) (i0 : Fin d) : Prop :=
  ∃ a, GrownZ S a ∧ a i0 = 2 ∧ (∀ j, j ≠ i0 → a j = 1) ∧ ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2

def Marked {S T : Finset (Fin d → ℤ)} (i0 k0 : Fin d) (φ : adjG S ≃g adjG T) : Prop :=
  ∀ x y, (adjG S).Adj x y →
    ((x : Fin d → ℤ) i0 ≠ (y : Fin d → ℤ) i0 ↔ (φ x : Fin d → ℤ) k0 ≠ (φ y : Fin d → ℤ) k0)
theorem dplus2_iff (hd : 0 < d) {S : Finset (Fin d → ℤ)} (hS : IsPolycube S)
    (hn : S.card = d + 2) :
    volume (convexHull ℝ (Cubes.cregion S))
        = ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)) ↔
      ∃ a i0, GrownZ S a ∧ a i0 = 2 ∧ (∀ j, j ≠ i0 → a j = 1) ∧
        ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2 := by
  sorry
theorem isMax_iff_shape7 (hd : 0 < d) (S : Finset (Fin d → ℤ)) :
    IsMax S (d + 2) ↔ S.card = d + 2 ∧ ∃ i0, Shape7 S i0 := by
  sorry

theorem sym_iff_marked (hd : 0 < d) {S T : Finset (Fin d → ℤ)} {i0 k0 : Fin d}
    (hS : Shape7 S i0) (hT : Shape7 T k0) :
    (∃ g, IsSym g ∧ S.image g = T) ↔ ∃ φ : adjG S ≃g adjG T, Marked i0 k0 φ := by
  sorry

theorem exists_of_marked (hd : 0 < d) (V : Type) [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (hV : Fintype.card V = d + 2) (a b a' b' : V) (hab : G.Adj a b) (hab' : G.Adj a' b')
    (hne : s(a, b) ≠ s(a', b')) :
    ∃ S : Finset (Fin d → ℤ), ∃ i0, Shape7 S i0 ∧ ∃ ψ : G ≃g adjG S, ∀ x y, G.Adj x y →
      ((s(x, y) = s(a, b) ∨ s(x, y) = s(a', b')) ↔
        (ψ x : Fin d → ℤ) i0 ≠ (ψ y : Fin d → ℤ) i0) := by
  sorry

end DiscreteGeometry.Dim
