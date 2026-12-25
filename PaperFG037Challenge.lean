module

public import DiscreteGeometry.SaturationFive
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Projectivization.Subspace

@[expose] public section

namespace DiscreteGeometry.SaturationLower

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
variable [FiniteDimensional K F]

theorem binary_lower (U : Submodule K (F × F × F))
    (hK : Fintype.card K=2) (hd : Module.finrank K F=5)
    (hs : SaturationFive.RankTwoSaturating U) : 5≤Module.finrank K U := by
  sorry

theorem nonbinary_lower (U : Submodule K (F × F × F))
    (hK : 3≤Fintype.card K) (hd : Module.finrank K F=5)
    (hs : SaturationFive.RankTwoSaturating U) : 5≤Module.finrank K U := by
  sorry

theorem saturation_exact (hd : Module.finrank K F=5) :
    (∃ U : Submodule K (F × F × F), Module.finrank K U=5 ∧
      SaturationFive.RankTwoSaturating U ∧ ¬ SaturationFive.RankOneSaturating U) ∧
    (∀ U : Submodule K (F × F × F), SaturationFive.RankTwoSaturating U → 5≤Module.finrank K U) := by
  sorry

end DiscreteGeometry.SaturationLower
