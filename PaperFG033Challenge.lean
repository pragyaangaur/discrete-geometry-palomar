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

theorem ruling_lower (B : Finset (Mat K)) (R : Finset (Index K)) (hR : 1≤R.card)
    (hq : R.card≤Fintype.card K) (hB : Cutting B) (hsub : wholeLines R⊆B) :
    R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1≤B.card := by
  sorry

theorem three_ruling_lower (B : Finset (Mat K)) (R : Finset (Index K)) (hR : R.card=3)
    (hq : 3≤Fintype.card K) (hB : Cutting B) (hsub : wholeLines R⊆B) :
    4*Fintype.card K+2≤B.card := by
  sorry

theorem ruling_equality_normalized (B : Finset (Mat K)) (R : Finset (Index K))
    (hR : 2≤R.card) (hq : R.card+1≤Fintype.card K)
    (hB : Cutting B) (hsub : wholeLines R⊆B) (hn : ∀ M∈B, Normalized M)
    (hcard : B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1) :
    ∃ X₀ : Mat K, ∃ v : missingLines R → Index K,
      X₀∈extraPoints B R ∧ (∀ a : Index K, left a X₀≠0) ∧
      (∀ u : missingLines R, plane (u:Index K) (v u) X₀=0 ∧
        ∀ w, plane (u:Index K) w X₀=0 → w=v u) ∧
      extraPoints B R=insert X₀ ((missingLines R).attach.image fun (u : missingLines R) => outer (u:Index K) (v u)) := by
  sorry

end DiscreteGeometry.RegulusCompletion
