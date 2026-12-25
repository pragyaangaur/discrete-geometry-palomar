module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Tactic

open scoped BigOperators LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
@[expose] public section

namespace DiscreteGeometry.PerfectSumRank
abbrev K := ZMod 2
abbrev Mat := Matrix (Fin 2) (Fin 2) K
abbrev SyndSix := Fin 6 → K

def RankOne (A : Mat) : Prop :=
  A ≠ 0 ∧ A 0 0 * A 1 1 = A 0 1 * A 1 0

instance (A : Mat) : Decidable (RankOne A) := inferInstanceAs (Decidable (_ ∧ _))

def bits (n : ℕ) : SyndSix := fun i => if n / 2^i.val % 2 = 0 then 0 else 1

def seedColumns : Fin 7 → Fin 4 → ℕ :=
  ![![1,2,12,6],![5,11,27,45],![7,8,19,32],![16,33,34,48],
    ![21,42,43,61],![24,44,47,53],![28,37,39,58]]

def seedValue (i : Fin 7) (A : Mat) : SyndSix := fun j =>
  A 0 0 * bits (seedColumns i 0) j + A 0 1 * bits (seedColumns i 1) j +
    A 1 0 * bits (seedColumns i 2) j + A 1 1 * bits (seedColumns i 3) j

def seedMap (i : Fin 7) : Mat →ₗ[K] SyndSix where
  toFun := seedValue i
  map_add' A B := by ext j; simp [seedValue,add_mul]; ring
  map_smul' c A := by ext j; simp [seedValue]; ring

variable {L : Type*} [Field L] [Algebra K L]

abbrev Syndrome (L : Type*) (m : ℕ) := Fin m → L
abbrev Pt (L : Type*) [Field L] (m : ℕ) := ℙ L (Syndrome L m)
abbrev BlockIndex (L : Type*) [Field L] (m : ℕ) := Pt L m × Fin 7

noncomputable def spreadEmbed {m : ℕ} (p : Pt L m) : L →ₗ[K] Syndrome L m where
  toFun z := z • p.rep
  map_add' z t := add_smul z t p.rep
  map_smul' c z := smul_assoc c z p.rep

noncomputable def liftedMap {m : ℕ} (e : SyndSix ≃ₗ[K] L) (i : BlockIndex L m) :
    Mat →ₗ[K] Syndrome L m :=
  (spreadEmbed i.1).comp (e.toLinearMap.comp (seedMap i.2))

section Ball
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def weight (v : I → Mat) : ℕ := ∑ i, (v i).rank

def Perfect (C : Set (I → Mat)) : Prop :=
  ∀ v : I → Mat, ∃! c : I → Mat, c∈C ∧ weight (v-c)≤1

end Ball

local instance primeTwoFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev F64 := GaloisField 2 6

noncomputable def seedEquiv : SyndSix ≃ₗ[K] F64 :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fintype_fun_eq_card,GaloisField.finrank 2 (by decide)]
    simp)

theorem positive_perfect_lengths (t : ℕ) (ht : 0<t) :
    (∃ C : Set (Fin t → Mat), Perfect C) ↔
      ∃ m : ℕ, 0<m ∧ t=(2^(6*m)-1)/9 := by
  sorry

theorem perfect_at_length_dimension (m : ℕ) :
    ∃ C : Submodule K (Fin ((2^(6*m)-1)/9) → Mat),
      Perfect (C : Set (Fin ((2^(6*m)-1)/9) → Mat)) ∧
      Module.finrank K C + 6*m = 4*((2^(6*m)-1)/9) := by
  sorry

theorem nonprojective_all_positive_lengths (m : ℕ) (hm : 0<m) :
    ¬ ∃ J : Syndrome F64 m →ₗ[K] Syndrome F64 m,
      (∀ x, J (J x)+J x+x=0) ∧
      (∀ i : BlockIndex F64 m, ∀ A : Mat, RankOne A →
        ∃ B : Mat, RankOne B ∧ J (liftedMap seedEquiv i A)=liftedMap seedEquiv i B) := by
  sorry

end DiscreteGeometry.PerfectSumRank
