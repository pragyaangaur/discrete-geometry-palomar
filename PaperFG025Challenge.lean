module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RankMetricCounterexample

variable (K : Type*) [Field K] [Fintype K]

noncomputable section

local instance : DecidableEq K := Classical.decEq K

/-! A square rank-one-generated matrix code over any finite field of order
q > 2 can admit a linear isometry preserving each row and column space yet
admitting no extension of either ambient two-sided matrix form. These small
coordinate definitions specify the square ambient space and actual transpose. -/

abbrev I := Option K
abbrev Space := (I K → K) × K

def e (i : I K) : Space K := by classical exact (Pi.single i 1,0)
def t : Space K := (0,1)

def coord (i : I K) : Space K →ₗ[K] K where
  toFun x := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def basisVector (i : Option (I K)) : Space K := match i with
  | none => t K
  | some j => e K j

def basisCoord (i : Option (I K)) : Space K →ₗ[K] K := match i with
  | none => LinearMap.snd K _ _
  | some j => coord K j

theorem exists_rank_metric_counterexample (hq : 3 ≤ Fintype.card K) :
    ∃ (D : Submodule K (Space K →ₗ[K] Space K)) (Ψ T : D ≃ₗ[K] D)
      (u : I K ⊕ I K → Space K →ₗ[K] K) (v : I K ⊕ I K → Space K),
      Module.finrank K (Space K) = Fintype.card K + 2 ∧
      Module.finrank K D = 2 * (Fintype.card K + 1) ∧
      (∀ i, u i ≠ 0 ∧ v i ≠ 0) ∧
      D = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))) ∧
      (∀ c : D, LinearMap.ker (Ψ c).val = LinearMap.ker c.val) ∧
      (∀ c : D, LinearMap.range (Ψ c).val = LinearMap.range c.val) ∧
      (∀ c : D, Module.finrank K (LinearMap.range (Ψ c).val) = Module.finrank K (LinearMap.range c.val)) ∧
      (∀ (c : D) (j k : Option (I K)),
        basisCoord K j ((T c).val (basisVector K k)) = basisCoord K k (c.val (basisVector K j))) ∧
      (¬ ∃ A B : Space K ≃ₗ[K] Space K, ∀ c : D,
        (Ψ c).val = A.toLinearMap.comp (c.val.comp B.toLinearMap)) ∧
      (¬ ∃ A B : Space K ≃ₗ[K] Space K, ∀ c : D,
        (Ψ c).val = A.toLinearMap.comp ((T c).val.comp B.toLinearMap)) := by
  sorry

end
end DiscreteGeometry.RankMetricCounterexample
