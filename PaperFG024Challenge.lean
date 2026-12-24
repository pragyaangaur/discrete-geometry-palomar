module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RankMetricExtension

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem extension_of_common_evaluation {ι : Type*}
    (u : ι → U →ₗ[K] K) (v : ι → V)
    (C : Submodule K (U →ₗ[K] V))
    (hC : C = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))))
    (ψ : C →ₗ[K] (U →ₗ[K] V))
    (hker : ∀ c : C, LinearMap.ker (ψ c) = LinearMap.ker c.val)
    (x : U) (hx : ∀ i, u i x ≠ 0) :
    ∃ A : V ≃ₗ[K] V, ∀ c : C, ψ c = A.toLinearMap.comp c.val := by
  sorry

theorem extension_large_field [Fintype K] {ι : Type*} [Fintype ι]
    (u : ι → U →ₗ[K] K) (v : ι → V)
    (hu : ∀ i, u i ≠ 0) (hq : Fintype.card ι < Fintype.card K)
    (C : Submodule K (U →ₗ[K] V))
    (hC : C = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))))
    (ψ : C →ₗ[K] (U →ₗ[K] V))
    (hker : ∀ c : C, LinearMap.ker (ψ c) = LinearMap.ker c.val) :
    ∃ A : V ≃ₗ[K] V, ∀ c : C, ψ c = A.toLinearMap.comp c.val := by
  sorry

theorem extension_field_at_least_generators [Fintype K] {ι : Type*} [Fintype ι]
    (u : ι → U →ₗ[K] K) (v : ι → V)
    (hu : ∀ i, u i ≠ 0) (hq : Fintype.card ι ≤ Fintype.card K)
    (C : Submodule K (U →ₗ[K] V))
    (hC : C = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))))
    (ψ : C →ₗ[K] (U →ₗ[K] V))
    (hker : ∀ c : C, LinearMap.ker (ψ c) = LinearMap.ker c.val) :
    ∃ A : V ≃ₗ[K] V, ∀ c : C, ψ c = A.toLinearMap.comp c.val := by
  sorry

theorem extension_column_span_dimension [Fintype K] {ι : Type*}
    (u : ι → U →ₗ[K] K) (v : ι → V) (hu : ∀ i, u i ≠ 0)
    (hq : Module.finrank K (Submodule.span K (Set.range v)) + 1 ≤ Fintype.card K)
    (C : Submodule K (U →ₗ[K] V))
    (hC : C = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))))
    (ψ : C →ₗ[K] (U →ₗ[K] V))
    (hker : ∀ c : C, LinearMap.ker (ψ c) = LinearMap.ker c.val) :
    ∃ A : V ≃ₗ[K] V, ∀ c : C, ψ c = A.toLinearMap.comp c.val := by
  sorry

end DiscreteGeometry.RankMetricExtension
