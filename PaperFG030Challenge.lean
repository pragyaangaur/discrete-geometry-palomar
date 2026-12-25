module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace DiscreteGeometry.AsymmetricCover

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Codewords are supports. A target is covered by an upper support differing in at most two positions. -/
def Covers (A : Finset ι) (C : Finset (Finset ι)) : Prop :=
  (∀ c ∈ C, c ⊆ A) ∧ ∀ x ⊆ A, ∃ c ∈ C, x ⊆ c ∧ c.card ≤ x.card+2

theorem rank_inequality {A : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) (r : ℕ) :
    A.card.choose r ≤ ∑ c ∈ C, if c.card≤r+2 then c.card.choose r else 0 := by
  sorry

theorem puncture_inequality {A : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) (j d : ℕ)
    (hmin : ∀ J ∈ A.powersetCard j, ∀ D, Covers (A\J) D → d≤D.card) :
    A.card.choose j*d ≤ ∑ c∈C, c.card.choose j := by
  sorry

theorem minimum3 : (∃ C : Finset (Finset (Fin 3)), Covers Finset.univ C ∧ C.card=2) ∧
    (∀ C : Finset (Finset (Fin 3)), Covers Finset.univ C → 2≤C.card) := by
  sorry

theorem minimum4 : (∃ C : Finset (Finset (Fin 4)), Covers Finset.univ C ∧ C.card=3) ∧
    (∀ C : Finset (Finset (Fin 4)), Covers Finset.univ C → 3≤C.card) := by
  sorry

theorem minimum5 : (∃ C : Finset (Finset (Fin 5)), Covers Finset.univ C ∧ C.card=5) ∧
    (∀ C : Finset (Finset (Fin 5)), Covers Finset.univ C → 5≤C.card) := by
  sorry

theorem minimum6 : (∃ C : Finset (Finset (Fin 6)), Covers Finset.univ C ∧ C.card=8) ∧
    (∀ C : Finset (Finset (Fin 6)), Covers Finset.univ C → 8≤C.card) := by
  sorry

theorem lower7_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=7) (hC : Covers A C) : 13≤C.card := by
  sorry

theorem lower8_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=8) (hC : Covers A C) : 20≤C.card := by
  sorry

theorem lower9_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=9) (hC : Covers A C) : 33≤C.card := by
  sorry

theorem upper7 : ∃ C : Finset (Finset (Fin 7)), Covers Finset.univ C ∧ C.card=14 := by
  sorry

theorem upper8 : ∃ C : Finset (Finset (Fin 8)), Covers Finset.univ C ∧ C.card=23 := by
  sorry

theorem upper9 : ∃ C : Finset (Finset (Fin 9)), Covers Finset.univ C ∧ C.card=40 := by
  sorry

theorem lower8_from7 {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=8) (hC : Covers A C)
    (h7 : ∀ B : Finset ι, B.card=7 → ∀ D, Covers B D → 14≤D.card)
    : 22≤C.card := by
  sorry

theorem lower9_from7 {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=9) (hC : Covers A C)
    (h7 : ∀ B : Finset ι, B.card=7 → ∀ D, Covers B D → 14≤D.card)
    : 35≤C.card := by
  sorry

theorem lower9_conditional {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=9) (hC : Covers A C)
    (h8 : ∀ B : Finset ι, B.card=8 → ∀ D, Covers B D → 23≤D.card)
    (h7 : ∀ B : Finset ι, B.card=7 → ∀ D, Covers B D → 14≤D.card)
    : 36≤C.card := by
  sorry

end DiscreteGeometry.AsymmetricCover
