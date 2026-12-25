module

public import Mathlib

open scoped BigOperators
@[expose] public section

namespace DiscreteGeometry.SpecialDirections
local instance primeThirteenFact : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev K := ZMod 13
abbrev Point := K × K
abbrev Dir := Option K

def form (d : Dir) (p : Point) : K :=
  match d with
  | none => p.1
  | some m => p.2-m*p.1

def counts (S : Finset Point) (d : Dir) (b : K) : ℕ :=
  (S.filter (fun p => form d p=b)).card

def profile (S : Finset Point) (d : Dir) (b : K) : K :=
  counts S d b

def special (S : Finset Point) (n : ℕ) : Finset Dir :=
  Finset.univ.filter (fun d => ¬ ∀ b : K, counts S d b=n)

def ParallelUnion (S : Finset Point) : Prop :=
  ∃ d : Dir, ∃ B : Finset K, S=Finset.univ.filter (fun p => form d p∈B)

theorem exact26_no_parallel :
    (∃ S : Finset Point, S.card=26 ∧ ¬ParallelUnion S ∧ (special S 2).card=7) ∧
    ∀ S : Finset Point, S.card=26 → ¬ParallelUnion S → 7≤(special S 2).card := by
  sorry

theorem exact39_no_parallel :
    (∃ S : Finset Point, S.card=39 ∧ ¬ParallelUnion S ∧ (special S 3).card=6) ∧
    ∀ S : Finset Point, S.card=39 → ¬ParallelUnion S → 6≤(special S 3).card := by
  sorry

end DiscreteGeometry.SpecialDirections
