module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.CubicBlocking

theorem exists_nine_blocking_sets_order27 :
    ∃ (K : Type) (f : Field K) (ft : Fintype K),
      letI : Field K := f
      letI : Fintype K := ft
      Fintype.card K = 27 ∧ ∃ B : Fin 9 → Finset (K×K×K),
        (∀ i, (B i).card = 37 ∧
          (∀ a : K×K×K, a ≠ 0 → ∃ p ∈ B i, a.1*p.1+a.2.1*p.2.1+a.2.2*p.2.2 = 0) ∧
          ∀ p ∈ B i, p.1=1 ∨ (p.1=0 ∧ p.2.1=1) ∨ (p.1=0 ∧ p.2.1=0 ∧ p.2.2=1)) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  sorry

end DiscreteGeometry.CubicBlocking
