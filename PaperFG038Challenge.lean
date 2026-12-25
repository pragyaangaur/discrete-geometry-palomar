module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RankMetricExactBoundary

variable (K : Type*) [Field K] [Fintype K]
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option linter.unusedSectionVars false

abbrev I := Option K
abbrev Domain := K × K × K
abbrev Target := I K → K

theorem sharp_both_column_dimension (hq : 3≤Fintype.card K) :
    ∃ (u : Option (I K) → Domain K →ₗ[K] K) (v : Option (I K) → Target K)
      (C' : Submodule K (Domain K →ₗ[K] Target K))
      (Ψ : C' →ₗ[K] (Domain K →ₗ[K] Target K)),
      (∀ i, u i≠0 ∧ v i≠0) ∧
      C' = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))) ∧
      Module.finrank K C'=Fintype.card K+2 ∧
      Module.finrank K (Submodule.span K (Set.range v))=Fintype.card K+1 ∧
      (∀ c : C', LinearMap.ker (Ψ c)=LinearMap.ker c.val ∧
        LinearMap.range (Ψ c)=LinearMap.range c.val) ∧
      (¬ ∃ A : Target K ≃ₗ[K] Target K, ∀ c : C', Ψ c=A.toLinearMap.comp c.val) ∧
      (∃ B : Domain K ≃ₗ[K] Domain K, ∀ c : C', Ψ c=c.val.comp B.toLinearMap) := by
  sorry

end
end DiscreteGeometry.RankMetricExactBoundary
