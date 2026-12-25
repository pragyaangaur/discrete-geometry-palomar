module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.SaturationFive

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
variable [FiniteDimensional K F]

def RankTwoSaturating (U : Submodule K (F × F × F)) : Prop :=
  ∀ v : F × F × F, ∃ u ∈ U, ∃ w ∈ U, ∃ a b : F, v = a • u + b • w

def RankOneSaturating (U : Submodule K (F × F × F)) : Prop :=
  ∀ v : F × F × F, ∃ u ∈ U, ∃ a : F, v = a • u

end DiscreteGeometry.SaturationFive

namespace DiscreteGeometry.SaturationLower

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
variable [FiniteDimensional K F]

abbrev V (F : Type*) := F × F × F

theorem binary_lower (U : Submodule K (V F))
    (hK : Fintype.card K=2) (hd : Module.finrank K F=5)
    (hs : SaturationFive.RankTwoSaturating U) : 5≤Module.finrank K U := by
  sorry

theorem nonbinary_lower (U : Submodule K (V F))
    (hK : 3≤Fintype.card K) (hd : Module.finrank K F=5)
    (hs : SaturationFive.RankTwoSaturating U) : 5≤Module.finrank K U := by
  sorry

theorem saturation_exact (hd : Module.finrank K F=5) :
    (∃ U : Submodule K (V F), Module.finrank K U=5 ∧
      SaturationFive.RankTwoSaturating U ∧ ¬ SaturationFive.RankOneSaturating U) ∧
    (∀ U : Submodule K (V F), SaturationFive.RankTwoSaturating U → 5≤Module.finrank K U) := by
  sorry

end DiscreteGeometry.SaturationLower
