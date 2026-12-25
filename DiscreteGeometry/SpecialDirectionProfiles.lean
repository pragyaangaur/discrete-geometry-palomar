module

public import Mathlib
open scoped BigOperators
@[expose] public section

namespace DiscreteGeometry.SpecialDirections
local instance tablePrimeThirteenFact : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev K := ZMod 13
def poly4 (a b c d e : K) (t : K) : K :=
  a+b*t+c*t^2+d*t^3+e*t^4

def sumVal (f : K→K) : ℕ := ∑ t : K, (f t).val
def sumSquare (f : K→K) : ℕ := ∑ t : K, (f t).val^2

def natVal (a b c d e t : ℕ) : ℕ :=
  (a+b*t+c*t^2+d*t^3+e*t^4)%13

def natSum (a b c d e : ℕ) : ℕ :=
  ∑ t∈Finset.range 13, natVal a b c d e t

def natSquare (a b c d e : ℕ) : ℕ :=
  ∑ t∈Finset.range 13, (natVal a b c d e t)^2

theorem val_poly4 (a b c d e t : K) :
    (poly4 a b c d e t).val=natVal a.val b.val c.val d.val e.val t.val := by
  have h : poly4 a b c d e t=((a.val+b.val*t.val+c.val*t.val^2+d.val*t.val^3+e.val*t.val^4:ℕ):K) := by
    simp only [poly4,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]
  rw [h,ZMod.val_natCast]
  rfl

theorem sumVal_nat (a b c d e : K) :
    sumVal (poly4 a b c d e)=natSum a.val b.val c.val d.val e.val := by
  unfold sumVal natSum
  simp only [val_poly4]
  exact Fin.sum_univ_eq_sum_range _ _

theorem sumSquare_nat (a b c d e : K) :
    sumSquare (poly4 a b c d e)=natSquare a.val b.val c.val d.val e.val := by
  unfold sumSquare natSquare
  simp only [val_poly4]
  exact Fin.sum_univ_eq_sum_range (fun t : ℕ => (natVal a.val b.val c.val d.val e.val t)^2) 13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem nat_quadratic : ∀ (a b c : Fin 13), b.val≠0∨c.val≠0 →
    39<natSum a.val b.val c.val 0 0 := by
  decide

theorem small_quadratic (a b c : K) (h : b≠0∨c≠0) :
    39<sumVal (poly4 a b c 0 0) := by
  rw [sumVal_nat]
  have hv : b.val≠0∨c.val≠0 := by
    rcases h with hb|hc
    · exact Or.inl (fun he => hb ((ZMod.val_eq_zero b).mp he))
    · exact Or.inr (fun he => hc ((ZMod.val_eq_zero c).mp he))
  exact nat_quadratic a b c hv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem nat_cubic : ∀ (a b d : Fin 13), d.val≠0 →
    natSum a.val b.val 0 d.val 0≤39 →
    natSum a.val b.val 0 d.val 0=39 ∧ natSquare a.val b.val 0 d.val 0=195 ∧
    b.val=0 ∧ (a.val=3∨a.val=9) := by
  decide

theorem small_centered_cubic (a b d : K) (hd : d≠0)
    (hs : sumVal (poly4 a b 0 d 0)≤39) :
    sumVal (poly4 a b 0 d 0)=39 ∧ sumSquare (poly4 a b 0 d 0)=195 ∧
    b=0 ∧ (a=3∨a=9) := by
  simp only [sumVal_nat,sumSquare_nat,ZMod.val_zero] at hs ⊢
  obtain ⟨h1,h2,hb,ha⟩ := nat_cubic a b d (fun he => hd ((ZMod.val_eq_zero d).mp he)) hs
  refine ⟨h1,h2,(ZMod.val_eq_zero b).mp hb,?_⟩
  rcases ha with h|h
  · exact Or.inl (ZMod.val_injective 13 h)
  · exact Or.inr (ZMod.val_injective 13 h)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_0 : ∀ (b c : Fin 13),
    natSum 0 b.val c.val 0 1≤26 →
    natSum 0 b.val c.val 0 1=26 ∧ natSquare 0 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_1 : ∀ (b c : Fin 13),
    natSum 1 b.val c.val 0 1≤26 →
    natSum 1 b.val c.val 0 1=26 ∧ natSquare 1 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_2 : ∀ (b c : Fin 13),
    natSum 2 b.val c.val 0 1≤26 →
    natSum 2 b.val c.val 0 1=26 ∧ natSquare 2 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_3 : ∀ (b c : Fin 13),
    natSum 3 b.val c.val 0 1≤26 →
    natSum 3 b.val c.val 0 1=26 ∧ natSquare 3 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_4 : ∀ (b c : Fin 13),
    natSum 4 b.val c.val 0 1≤26 →
    natSum 4 b.val c.val 0 1=26 ∧ natSquare 4 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_5 : ∀ (b c : Fin 13),
    natSum 5 b.val c.val 0 1≤26 →
    natSum 5 b.val c.val 0 1=26 ∧ natSquare 5 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_6 : ∀ (b c : Fin 13),
    natSum 6 b.val c.val 0 1≤26 →
    natSum 6 b.val c.val 0 1=26 ∧ natSquare 6 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_7 : ∀ (b c : Fin 13),
    natSum 7 b.val c.val 0 1≤26 →
    natSum 7 b.val c.val 0 1=26 ∧ natSquare 7 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_8 : ∀ (b c : Fin 13),
    natSum 8 b.val c.val 0 1≤26 →
    natSum 8 b.val c.val 0 1=26 ∧ natSquare 8 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_9 : ∀ (b c : Fin 13),
    natSum 9 b.val c.val 0 1≤26 →
    natSum 9 b.val c.val 0 1=26 ∧ natSquare 9 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_10 : ∀ (b c : Fin 13),
    natSum 10 b.val c.val 0 1≤26 →
    natSum 10 b.val c.val 0 1=26 ∧ natSquare 10 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_11 : ∀ (b c : Fin 13),
    natSum 11 b.val c.val 0 1≤26 →
    natSum 11 b.val c.val 0 1=26 ∧ natSquare 11 b.val c.val 0 1=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_1_12 : ∀ (b c : Fin 13),
    natSum 12 b.val c.val 0 1≤26 →
    natSum 12 b.val c.val 0 1=26 ∧ natSquare 12 b.val c.val 0 1=104 := by
  decide

private theorem quartic_nat_1 (a b c : Fin 13)
    (h : natSum a.val b.val c.val 0 1≤26) :
    natSum a.val b.val c.val 0 1=26 ∧ natSquare a.val b.val c.val 0 1=104 := by
  fin_cases a
  · exact quartic_nat_1_0 b c h
  · exact quartic_nat_1_1 b c h
  · exact quartic_nat_1_2 b c h
  · exact quartic_nat_1_3 b c h
  · exact quartic_nat_1_4 b c h
  · exact quartic_nat_1_5 b c h
  · exact quartic_nat_1_6 b c h
  · exact quartic_nat_1_7 b c h
  · exact quartic_nat_1_8 b c h
  · exact quartic_nat_1_9 b c h
  · exact quartic_nat_1_10 b c h
  · exact quartic_nat_1_11 b c h
  · exact quartic_nat_1_12 b c h

theorem centered_quartic_1 (a b c : K) (h : sumVal (poly4 a b c 0 1)≤26) :
    sumVal (poly4 a b c 0 1)=26 ∧ sumSquare (poly4 a b c 0 1)=104 := by
  simp only [sumVal_nat,sumSquare_nat,ZMod.val_zero] at h ⊢
  exact quartic_nat_1 a b c h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_0 : ∀ (b c : Fin 13),
    natSum 0 b.val c.val 0 2≤26 →
    natSum 0 b.val c.val 0 2=26 ∧ natSquare 0 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_1 : ∀ (b c : Fin 13),
    natSum 1 b.val c.val 0 2≤26 →
    natSum 1 b.val c.val 0 2=26 ∧ natSquare 1 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_2 : ∀ (b c : Fin 13),
    natSum 2 b.val c.val 0 2≤26 →
    natSum 2 b.val c.val 0 2=26 ∧ natSquare 2 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_3 : ∀ (b c : Fin 13),
    natSum 3 b.val c.val 0 2≤26 →
    natSum 3 b.val c.val 0 2=26 ∧ natSquare 3 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_4 : ∀ (b c : Fin 13),
    natSum 4 b.val c.val 0 2≤26 →
    natSum 4 b.val c.val 0 2=26 ∧ natSquare 4 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_5 : ∀ (b c : Fin 13),
    natSum 5 b.val c.val 0 2≤26 →
    natSum 5 b.val c.val 0 2=26 ∧ natSquare 5 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_6 : ∀ (b c : Fin 13),
    natSum 6 b.val c.val 0 2≤26 →
    natSum 6 b.val c.val 0 2=26 ∧ natSquare 6 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_7 : ∀ (b c : Fin 13),
    natSum 7 b.val c.val 0 2≤26 →
    natSum 7 b.val c.val 0 2=26 ∧ natSquare 7 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_8 : ∀ (b c : Fin 13),
    natSum 8 b.val c.val 0 2≤26 →
    natSum 8 b.val c.val 0 2=26 ∧ natSquare 8 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_9 : ∀ (b c : Fin 13),
    natSum 9 b.val c.val 0 2≤26 →
    natSum 9 b.val c.val 0 2=26 ∧ natSquare 9 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_10 : ∀ (b c : Fin 13),
    natSum 10 b.val c.val 0 2≤26 →
    natSum 10 b.val c.val 0 2=26 ∧ natSquare 10 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_11 : ∀ (b c : Fin 13),
    natSum 11 b.val c.val 0 2≤26 →
    natSum 11 b.val c.val 0 2=26 ∧ natSquare 11 b.val c.val 0 2=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_2_12 : ∀ (b c : Fin 13),
    natSum 12 b.val c.val 0 2≤26 →
    natSum 12 b.val c.val 0 2=26 ∧ natSquare 12 b.val c.val 0 2=104 := by
  decide

private theorem quartic_nat_2 (a b c : Fin 13)
    (h : natSum a.val b.val c.val 0 2≤26) :
    natSum a.val b.val c.val 0 2=26 ∧ natSquare a.val b.val c.val 0 2=104 := by
  fin_cases a
  · exact quartic_nat_2_0 b c h
  · exact quartic_nat_2_1 b c h
  · exact quartic_nat_2_2 b c h
  · exact quartic_nat_2_3 b c h
  · exact quartic_nat_2_4 b c h
  · exact quartic_nat_2_5 b c h
  · exact quartic_nat_2_6 b c h
  · exact quartic_nat_2_7 b c h
  · exact quartic_nat_2_8 b c h
  · exact quartic_nat_2_9 b c h
  · exact quartic_nat_2_10 b c h
  · exact quartic_nat_2_11 b c h
  · exact quartic_nat_2_12 b c h

theorem centered_quartic_2 (a b c : K) (h : sumVal (poly4 a b c 0 2)≤26) :
    sumVal (poly4 a b c 0 2)=26 ∧ sumSquare (poly4 a b c 0 2)=104 := by
  simp only [sumVal_nat,sumSquare_nat,ZMod.val_zero] at h ⊢
  exact quartic_nat_2 a b c h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_0 : ∀ (b c : Fin 13),
    natSum 0 b.val c.val 0 4≤26 →
    natSum 0 b.val c.val 0 4=26 ∧ natSquare 0 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_1 : ∀ (b c : Fin 13),
    natSum 1 b.val c.val 0 4≤26 →
    natSum 1 b.val c.val 0 4=26 ∧ natSquare 1 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_2 : ∀ (b c : Fin 13),
    natSum 2 b.val c.val 0 4≤26 →
    natSum 2 b.val c.val 0 4=26 ∧ natSquare 2 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_3 : ∀ (b c : Fin 13),
    natSum 3 b.val c.val 0 4≤26 →
    natSum 3 b.val c.val 0 4=26 ∧ natSquare 3 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_4 : ∀ (b c : Fin 13),
    natSum 4 b.val c.val 0 4≤26 →
    natSum 4 b.val c.val 0 4=26 ∧ natSquare 4 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_5 : ∀ (b c : Fin 13),
    natSum 5 b.val c.val 0 4≤26 →
    natSum 5 b.val c.val 0 4=26 ∧ natSquare 5 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_6 : ∀ (b c : Fin 13),
    natSum 6 b.val c.val 0 4≤26 →
    natSum 6 b.val c.val 0 4=26 ∧ natSquare 6 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_7 : ∀ (b c : Fin 13),
    natSum 7 b.val c.val 0 4≤26 →
    natSum 7 b.val c.val 0 4=26 ∧ natSquare 7 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_8 : ∀ (b c : Fin 13),
    natSum 8 b.val c.val 0 4≤26 →
    natSum 8 b.val c.val 0 4=26 ∧ natSquare 8 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_9 : ∀ (b c : Fin 13),
    natSum 9 b.val c.val 0 4≤26 →
    natSum 9 b.val c.val 0 4=26 ∧ natSquare 9 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_10 : ∀ (b c : Fin 13),
    natSum 10 b.val c.val 0 4≤26 →
    natSum 10 b.val c.val 0 4=26 ∧ natSquare 10 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_11 : ∀ (b c : Fin 13),
    natSum 11 b.val c.val 0 4≤26 →
    natSum 11 b.val c.val 0 4=26 ∧ natSquare 11 b.val c.val 0 4=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_4_12 : ∀ (b c : Fin 13),
    natSum 12 b.val c.val 0 4≤26 →
    natSum 12 b.val c.val 0 4=26 ∧ natSquare 12 b.val c.val 0 4=104 := by
  decide

private theorem quartic_nat_4 (a b c : Fin 13)
    (h : natSum a.val b.val c.val 0 4≤26) :
    natSum a.val b.val c.val 0 4=26 ∧ natSquare a.val b.val c.val 0 4=104 := by
  fin_cases a
  · exact quartic_nat_4_0 b c h
  · exact quartic_nat_4_1 b c h
  · exact quartic_nat_4_2 b c h
  · exact quartic_nat_4_3 b c h
  · exact quartic_nat_4_4 b c h
  · exact quartic_nat_4_5 b c h
  · exact quartic_nat_4_6 b c h
  · exact quartic_nat_4_7 b c h
  · exact quartic_nat_4_8 b c h
  · exact quartic_nat_4_9 b c h
  · exact quartic_nat_4_10 b c h
  · exact quartic_nat_4_11 b c h
  · exact quartic_nat_4_12 b c h

theorem centered_quartic_4 (a b c : K) (h : sumVal (poly4 a b c 0 4)≤26) :
    sumVal (poly4 a b c 0 4)=26 ∧ sumSquare (poly4 a b c 0 4)=104 := by
  simp only [sumVal_nat,sumSquare_nat,ZMod.val_zero] at h ⊢
  exact quartic_nat_4 a b c h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_0 : ∀ (b c : Fin 13),
    natSum 0 b.val c.val 0 8≤26 →
    natSum 0 b.val c.val 0 8=26 ∧ natSquare 0 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_1 : ∀ (b c : Fin 13),
    natSum 1 b.val c.val 0 8≤26 →
    natSum 1 b.val c.val 0 8=26 ∧ natSquare 1 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_2 : ∀ (b c : Fin 13),
    natSum 2 b.val c.val 0 8≤26 →
    natSum 2 b.val c.val 0 8=26 ∧ natSquare 2 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_3 : ∀ (b c : Fin 13),
    natSum 3 b.val c.val 0 8≤26 →
    natSum 3 b.val c.val 0 8=26 ∧ natSquare 3 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_4 : ∀ (b c : Fin 13),
    natSum 4 b.val c.val 0 8≤26 →
    natSum 4 b.val c.val 0 8=26 ∧ natSquare 4 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_5 : ∀ (b c : Fin 13),
    natSum 5 b.val c.val 0 8≤26 →
    natSum 5 b.val c.val 0 8=26 ∧ natSquare 5 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_6 : ∀ (b c : Fin 13),
    natSum 6 b.val c.val 0 8≤26 →
    natSum 6 b.val c.val 0 8=26 ∧ natSquare 6 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_7 : ∀ (b c : Fin 13),
    natSum 7 b.val c.val 0 8≤26 →
    natSum 7 b.val c.val 0 8=26 ∧ natSquare 7 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_8 : ∀ (b c : Fin 13),
    natSum 8 b.val c.val 0 8≤26 →
    natSum 8 b.val c.val 0 8=26 ∧ natSquare 8 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_9 : ∀ (b c : Fin 13),
    natSum 9 b.val c.val 0 8≤26 →
    natSum 9 b.val c.val 0 8=26 ∧ natSquare 9 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_10 : ∀ (b c : Fin 13),
    natSum 10 b.val c.val 0 8≤26 →
    natSum 10 b.val c.val 0 8=26 ∧ natSquare 10 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_11 : ∀ (b c : Fin 13),
    natSum 11 b.val c.val 0 8≤26 →
    natSum 11 b.val c.val 0 8=26 ∧ natSquare 11 b.val c.val 0 8=104 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quartic_nat_8_12 : ∀ (b c : Fin 13),
    natSum 12 b.val c.val 0 8≤26 →
    natSum 12 b.val c.val 0 8=26 ∧ natSquare 12 b.val c.val 0 8=104 := by
  decide

private theorem quartic_nat_8 (a b c : Fin 13)
    (h : natSum a.val b.val c.val 0 8≤26) :
    natSum a.val b.val c.val 0 8=26 ∧ natSquare a.val b.val c.val 0 8=104 := by
  fin_cases a
  · exact quartic_nat_8_0 b c h
  · exact quartic_nat_8_1 b c h
  · exact quartic_nat_8_2 b c h
  · exact quartic_nat_8_3 b c h
  · exact quartic_nat_8_4 b c h
  · exact quartic_nat_8_5 b c h
  · exact quartic_nat_8_6 b c h
  · exact quartic_nat_8_7 b c h
  · exact quartic_nat_8_8 b c h
  · exact quartic_nat_8_9 b c h
  · exact quartic_nat_8_10 b c h
  · exact quartic_nat_8_11 b c h
  · exact quartic_nat_8_12 b c h

theorem centered_quartic_8 (a b c : K) (h : sumVal (poly4 a b c 0 8)≤26) :
    sumVal (poly4 a b c 0 8)=26 ∧ sumSquare (poly4 a b c 0 8)=104 := by
  simp only [sumVal_nat,sumSquare_nat,ZMod.val_zero] at h ⊢
  exact quartic_nat_8 a b c h
theorem leading_scale : ∀ (e : K), e≠0 → ∃ s : K, s≠0 ∧
    (e*s^4=1∨e*s^4=2∨e*s^4=4∨e*s^4=8) := by decide

theorem small_centered_quartic (e a b c : K) (he : e≠0)
    (hs : sumVal (poly4 a b c 0 e)≤26) :
    sumVal (poly4 a b c 0 e)=26 ∧ sumSquare (poly4 a b c 0 e)=104 := by
  obtain ⟨s,hs0,hlead⟩ := leading_scale e he
  let E : K ≃ K :=
    { toFun := fun x => s*x
      invFun := fun x => s⁻¹*x
      left_inv := fun x => by dsimp; rw [← mul_assoc,inv_mul_cancel₀ hs0,one_mul]
      right_inv := fun x => by dsimp; rw [← mul_assoc,mul_inv_cancel₀ hs0,one_mul] }
  have hpoly : (fun t => poly4 a b c 0 e (s*t))=poly4 a (b*s) (c*s^2) 0 (e*s^4) := by
    funext t
    simp [poly4]
    ring
  have hsum : sumVal (fun t => poly4 a b c 0 e (s*t))=sumVal (poly4 a b c 0 e) :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  have hsq : sumSquare (fun t => poly4 a b c 0 e (s*t))=sumSquare (poly4 a b c 0 e) :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  rw [hpoly] at hsum hsq
  have hb : sumVal (poly4 a (b*s) (c*s^2) 0 (e*s^4))≤26 := hsum.trans_le hs
  have H : sumVal (poly4 a (b*s) (c*s^2) 0 (e*s^4))=26 ∧
      sumSquare (poly4 a (b*s) (c*s^2) 0 (e*s^4))=104 := by
    rcases hlead with h|h|h|h <;> rw [h] at hb ⊢
    · exact centered_quartic_1 _ _ _ hb
    · exact centered_quartic_2 _ _ _ hb
    · exact centered_quartic_4 _ _ _ hb
    · exact centered_quartic_8 _ _ _ hb
  exact ⟨hsum.symm.trans H.1,hsq.symm.trans H.2⟩

end DiscreteGeometry.SpecialDirections
