module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.SaturationLower

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
variable [FiniteDimensional K F]

theorem binary_lower (U : Submodule K (F × F × F))
    (hK : Fintype.card K=2) (hd : Module.finrank K F=5)
    (hs : (∀ v : F × F × F, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F, v = a • x + b • y)) : 5≤Module.finrank K U := by
  sorry

theorem nonbinary_lower (U : Submodule K (F × F × F))
    (hK : 3≤Fintype.card K) (hd : Module.finrank K F=5)
    (hs : (∀ v : F × F × F, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F, v = a • x + b • y)) : 5≤Module.finrank K U := by
  sorry

theorem saturation_exact (hd : Module.finrank K F=5) :
    (∃ U : Submodule K (F × F × F), Module.finrank K U=5 ∧
      (∀ v : F × F × F, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F, v = a • x + b • y) ∧ ¬ (∀ v : F × F × F, ∃ x ∈ U, ∃ a : F, v = a • x)) ∧
    (∀ U : Submodule K (F × F × F), (∀ v : F × F × F, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F, v = a • x + b • y) → 5≤Module.finrank K U) := by
  sorry

end DiscreteGeometry.SaturationLower
