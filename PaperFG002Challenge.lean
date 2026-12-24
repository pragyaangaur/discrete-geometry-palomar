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

theorem card_lower_bound {k : ℕ} {S : Finset V} (hk : k ≤ Module.finrank (ZMod 2) V)
    (hS : S.Nonempty) (havoid : IsAvoider k S) :
    2 ^ (Module.finrank (ZMod 2) V - k + 1) ≤ S.card := by
  sorry

theorem exists_min_card_avoider {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank (ZMod 2) V) :
    ∃ S : Finset V, S.Nonempty ∧ IsAvoider k S ∧
      S.card = 2 ^ (Module.finrank (ZMod 2) V - k + 1) := by
  sorry

theorem minimum_is_affine_flat {k : ℕ} {S : Finset V}
    (hk : 1 ≤ k) (hkn : k ≤ Module.finrank (ZMod 2) V)
    (hS : IsAvoider k S) (hcard : S.card = 2^(Module.finrank (ZMod 2) V-k+1))
    {x : V} (hx : x ∈ S) :
    ∃ U : Submodule (ZMod 2) V, Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V-k+1 ∧
      ∀ y : V, y ∈ S ↔ y-x ∈ U := by
  sorry

end

abbrev F := ZMod 2
section
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

theorem strict_gap_is_flat {k : ℕ} {S : Finset V} (hk : 1≤k) (hkn : k≤Module.finrank F V)
    (hS : S.Nonempty) (ha : IsAvoider k S)
    (hsmall : S.card < 3*2^(Module.finrank F V-k)) :
    ∃ (b : V) (W : Submodule F V), Module.finrank F W=Module.finrank F V-k+1 ∧
      ∀ y : V, y∈S ↔ y-b∈W := by
  sorry

theorem second_avoider_size {k : ℕ} (hk : 2≤k) (hkn : k≤Module.finrank F V) :
    (∃ S : Finset V, S.Nonempty ∧ IsAvoider k S ∧ S.card=3*2^(Module.finrank F V-k)) ∧
    ∀ S : Finset V, S.Nonempty → IsAvoider k S →
      S.card≠2^(Module.finrank F V-k+1) → 3*2^(Module.finrank F V-k)≤S.card := by
  sorry

end
end DiscreteGeometry.AffineAvoiders
