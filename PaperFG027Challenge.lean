module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RankMetricSharp

variable (K : Type*) [Field K]

abbrev Domain := K × K
abbrev Target := K → K
theorem sharp_kernel_only [Fintype K] (hq : 3≤Fintype.card K) :
    ∃ (u : Option K → Domain K →ₗ[K] K) (v : Option K → Target K)
      (C' : Submodule K (Domain K →ₗ[K] Target K))
      (Ψ : C' ≃ₗ[K] C'),
      (∀ i, u i≠0 ∧ v i≠0) ∧
      C'=Submodule.span K (Set.range (fun i => (u i).smulRight (v i))) ∧
      Module.finrank K C'=Fintype.card K+1 ∧
      Module.finrank K (Submodule.span K (Set.range v))=Fintype.card K ∧
      (∀ c : C', LinearMap.ker (Ψ c).val=LinearMap.ker c.val) ∧
      (∀ c : C', Module.finrank K (LinearMap.range (Ψ c).val)=Module.finrank K (LinearMap.range c.val)) ∧
      (∃ c : C', LinearMap.range (Ψ c).val ≠ LinearMap.range c.val) ∧
      ¬ ∃ (A : Target K ≃ₗ[K] Target K) (B : Domain K ≃ₗ[K] Domain K), ∀ c : C',
        (Ψ c).val=A.toLinearMap.comp (c.val.comp B.toLinearMap) := by
  sorry

end DiscreteGeometry.RankMetricSharp
