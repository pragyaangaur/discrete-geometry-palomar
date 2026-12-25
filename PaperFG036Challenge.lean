module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic
open scoped BigOperators
set_option linter.unusedSectionVars false
@[expose] public section

namespace DiscreteGeometry.SaturationFive
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]

def coeff (α : F) (a b : K) : F :=
  algebraMap K F a + algebraMap K F b * α

def coeffMap (α : F) : K × K →ₗ[K] F where
  toFun p := coeff α p.1 p.2
  map_add' p q := by simp [coeff, add_mul]; ring
  map_smul' c p := by simp [coeff, Algebra.smul_def]; ring

def W (α : F) : Submodule K F := (coeffMap (K := K) α).range

def Independent (α : F) : Prop :=
  LinearIndependent K (fun i : Fin 4 => α ^ (i : ℕ))

variable [FiniteDimensional K F]

def scalarSpace : Submodule K F := (Algebra.linearMap K F).range

def candidate (α : F) : Submodule K (F × F × F) :=
  (W (K := K) α).prod ((W (K := K) α).prod (scalarSpace (K := K)))

def RankTwoSaturating (U : Submodule K (F × F × F)) : Prop :=
  ∀ v : F × F × F, ∃ u ∈ U, ∃ w ∈ U, ∃ a b : F, v = a • u + b • w

def RankOneSaturating (U : Submodule K (F × F × F)) : Prop :=
  ∀ v : F × F × F, ∃ u ∈ U, ∃ a : F, v = a • u

theorem dim_candidate {α : F} (h : Independent (K := K) α) :
    Module.finrank K (candidate (K := K) α) = 5 := by
  sorry

theorem candidate_saturating {α : F} (h : Independent (K := K) α)
    (hd : Module.finrank K F = 5) : RankTwoSaturating (candidate (K := K) α) := by
  sorry

theorem candidate_not_rank_one {α : F} (h : Independent (K := K) α)
    (hd : Module.finrank K F = 5) : ¬ RankOneSaturating (candidate (K := K) α) := by
  sorry

theorem saturation_dimension_five (hd : Module.finrank K F = 5) :
    ∃ U : Submodule K (F × F × F), Module.finrank K U = 5 ∧ RankTwoSaturating U ∧ ¬ RankOneSaturating U := by
  sorry

end DiscreteGeometry.SaturationFive
