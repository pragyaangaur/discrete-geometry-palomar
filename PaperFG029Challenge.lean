module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.AffineAvoiders

section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

def IsAvoider (k : ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ W : Submodule (ZMod 2) V, Module.finrank (ZMod 2) W = k →
    ∃ y ∈ S, y ≠ x ∧ y - x ∈ W

end

abbrev F := ZMod 2
section
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

def AffineSpans (S : Finset V) : Prop :=
  Submodule.span F (Set.range (fun x : S => ((x : V), (1 : F)))) = ⊤

theorem affineSpans_iff_no_constant {S : Finset V} (hS : S.Nonempty) :
    AffineSpans S ↔ ¬ ∃ (g : V →ₗ[F] F), g ≠ 0 ∧ ∃ b ∈ S, ∀ y ∈ S, g y = g b := by
  sorry

end

abbrev Coord (n : ℕ) := Fin n → F

theorem spanning_hyperplane_minimum (n : ℕ) (hn : 2≤n) :
    let m := if Even n then n+2 else n+3
    (∀ S : Finset (Coord n), AffineSpans S → IsAvoider (n-1) S → m≤S.card) ∧
    (∃ S : Finset (Coord n), AffineSpans S ∧ IsAvoider (n-1) S ∧ S.card=m) := by
  sorry

end DiscreteGeometry.AffineAvoiders
