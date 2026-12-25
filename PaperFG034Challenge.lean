module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RegulusCompletion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

abbrev Index (K : Type*) := Option K

abbrev Vec (K : Type*) := K × K

abbrev Mat (K : Type*) := Vec K × Vec K

def rep : Index K → Vec K
  | none => (0,1)
  | some a => (1,a)

def cross (x y : Vec K) : K := x.1 * y.2 - x.2 * y.1

def outer (u v : Index K) : Mat K := ((rep u).1 • rep v,(rep u).2 • rep v)

def left (u : Index K) (M : Mat K) : Vec K := -(rep u).2 • M.1+(rep u).1 • M.2

def right (v : Index K) (M : Mat K) : Vec K := (cross M.1 (rep v),cross M.2 (rep v))

def plane (u v : Index K) : Mat K →ₗ[K] K where
  toFun M := cross (left u M) (rep v)
  map_add' M N := by simp [left,cross,Prod.smul_mk]; ring
  map_smul' a M := by simp [left,cross,Prod.smul_mk,smul_eq_mul]; ring

def Cutting (B : Finset (Mat K)) : Prop :=
  ∀ H : Submodule K (Mat K), Module.finrank K H=3 →
    Submodule.span K {M | M∈B ∧ M∈H}=H

def wholeLines (R : Finset (Index K)) : Finset (Mat K) :=
  (R ×ˢ (Finset.univ : Finset (Index K))).image fun uv => outer uv.1 uv.2

def missingLines (R : Finset (Index K)) : Finset (Index K) := Finset.univ\R

def extraPoints (B : Finset (Mat K)) (R : Finset (Index K)) : Finset (Mat K) := B\wholeLines R

def Normalized (M : Mat K) : Prop := M.1.1=1 ∨
  (M.1.1=0 ∧ M.1.2=1) ∨
  (M.1.1=0 ∧ M.1.2=0 ∧ M.2.1=1) ∨
  (M.1.1=0 ∧ M.1.2=0 ∧ M.2.1=0 ∧ M.2.2=1)

noncomputable def optimalCompletions (R : Finset (Index K)) : Finset (Finset (Mat K)) := by
  classical
  exact Finset.univ.filter fun B => Cutting B ∧ wholeLines R⊆B ∧ (∀ M∈B, Normalized M) ∧
    B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1

theorem cutting_of_flags (B : Finset (Mat K)) (R : Finset (Index K)) (hR : 3≤R.card)
    (hsub : wholeLines R⊆B)
    (hflag : ∀ u v : Index K, ∃ M∈B, plane u v M=0 ∧ right v M≠0) : Cutting B := by
  sorry

theorem ruling_minimum (R : Finset (Index K)) (hR : 3≤R.card) (hq : R.card≤Fintype.card K) :
    (∀ B : Finset (Mat K), Cutting B → wholeLines R⊆B → R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1≤B.card) ∧
    (∃ B : Finset (Mat K), Cutting B ∧ wholeLines R⊆B ∧ (∀ M∈B, Normalized M) ∧
      B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1) := by
  sorry

theorem optimal_completion_count (R : Finset (Index K)) (hR : 3≤R.card) (hq : R.card+1≤Fintype.card K) :
    (optimalCompletions R).card=Fintype.card K*(Fintype.card K+1)*(Fintype.card K-1) := by
  sorry

end DiscreteGeometry.RegulusCompletion
