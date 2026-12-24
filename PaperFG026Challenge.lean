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
universe u
variable {V : Type u} [AddCommGroup V] [Module F V] [Fintype V]

theorem low_spectrum {k : ℕ} (hk : 2≤k) (hkn : k≤Module.finrank F V) (m : ℕ)
    (hm : 0<m) (hupper : m<2^(Module.finrank F V-k+2)) :
    (∃ S : Finset V, S.Nonempty ∧ IsAvoider k S ∧ S.card=m) ↔
      ∃ j : ℕ, j≤Module.finrank F V-k+1 ∧ m=2^(Module.finrank F V-k+2)-2^j := by
  sorry

end DiscreteGeometry.AffineAvoiders
