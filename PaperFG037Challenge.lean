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

universe resultU resultV

variable {K₀ : Type resultU} {F₀ : Type resultV}
variable [baseField : Field K₀] [extensionField : Field F₀] [extensionAlgebra : Algebra K₀ F₀]
variable [baseFinite : Fintype K₀] [extensionFinite : Fintype F₀]
variable [baseDecidable : DecidableEq K₀] [extensionDecidable : DecidableEq F₀]
variable [extensionDimension : FiniteDimensional K₀ F₀]

theorem binary_lower (U : Submodule K₀ (F₀ × F₀ × F₀))
    (hK : Fintype.card K₀=2) (hd : Module.finrank K₀ F₀=5)
    (hs : (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F₀, v = a • x + b • y)) : 5≤Module.finrank K₀ U := by
  sorry

theorem nonbinary_lower (U : Submodule K₀ (F₀ × F₀ × F₀))
    (hK : 3≤Fintype.card K₀) (hd : Module.finrank K₀ F₀=5)
    (hs : (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F₀, v = a • x + b • y)) : 5≤Module.finrank K₀ U := by
  sorry

theorem saturation_exact (hd : Module.finrank K₀ F₀=5) :
    (∃ U : Submodule K₀ (F₀ × F₀ × F₀), Module.finrank K₀ U=5 ∧
      (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F₀, v = a • x + b • y) ∧ ¬ (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ a : F₀, v = a • x)) ∧
    (∀ U : Submodule K₀ (F₀ × F₀ × F₀), (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F₀, v = a • x + b • y) → 5≤Module.finrank K₀ U) := by
  sorry

end DiscreteGeometry.SaturationLower
