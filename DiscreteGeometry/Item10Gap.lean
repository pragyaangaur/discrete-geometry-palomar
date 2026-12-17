module

public import DiscreteGeometry.Polyhex.Main

@[expose] public section

/-! Integer deficit lemmas for the polyhex spectrum. The geometric bridge is separate. -/
namespace DiscreteGeometry.PolyhexGap

def score (a b c : ℤ) : ℤ := 3 * (a*b+b*c+c*a) + 6 + 6*(a+b+c) + 2*c
def top (t : ℤ) : ℤ := 9*t^2 + 26*t + 14

theorem near_top_counts (a b c t : ℤ) (ha : a ≤ c) (hb : b ≤ c)
    (hs : a+b+c = 3*t+1) (hnear : top t - 1 ≤ score a b c) :
    a = t ∧ b = t ∧ c = t+1 := by
  let x := c-a
  let y := c-b
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have hxp : 0 ≤ (x-1)*(3*x-1) := by
    rcases (show x=0 ∨ 1≤x by omega) with h | h
    · rw [h]; norm_num
    · exact mul_nonneg (by omega) (by omega)
  have hyp : 0 ≤ (y-1)*(3*y-1) := by
    rcases (show y=0 ∨ 1≤y by omega) with h | h
    · rw [h]; norm_num
    · exact mul_nonneg (by omega) (by omega)
  have hid : 2*(3*(top t-score a b c)) =
      3*(x-y)^2+(x-1)*(3*x-1)+(y-1)*(3*y-1) := by
    dsimp [x,y,top,score]
    linear_combination -2*(9*t+3*(a+b+c)+23)*hs
  have hxx : x ≤ 2 := by
    by_contra h
    have : 0 ≤ (x-3)*(3*x+5) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (x-y)]
  have hyy : y ≤ 2 := by
    by_contra h
    have : 0 ≤ (y-3)*(3*y+5) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (x-y)]
  have hc : 3*c-x-y=3*t+1 := by dsimp [x,y]; omega
  have hxy : x=1 ∧ y=1 := by
    interval_cases x <;> interval_cases y <;> norm_num at hid <;> omega
  dsimp [x,y] at hxy
  omega

/-- The integer deficit model cannot realize one unit below the maximum. -/
theorem missing_one (a b c t z w : ℤ) (ha : a ≤ c) (hb : b ≤ c)
    (hs : a+b+c=3*t+1) (hz : z ≤ a*b+b*c+c*a)
    (hw : w ≤ 3*(a+b+c)+c) : 3*z+6+2*w ≠ top t-1 := by
  intro heq
  have hnear : top t-1 ≤ score a b c := by dsimp [score]; linarith
  obtain ⟨hae,hbe,hce⟩ := near_top_counts a b c t ha hb hs hnear
  rw [hae,hbe,hce] at hz hw
  dsimp [top] at heq
  have hz' : z ≤ 3*t^2+2*t := by nlinarith
  have hw' : w ≤ 10*t+4 := by omega
  omega


/-- A symmetric version, so no direction ordering is built into the model. -/
theorem missing_one_any (a b c t z w : ℤ)
    (hs : a+b+c=3*t+1) (hz : z ≤ a*b+b*c+c*a)
    (hw : w ≤ 3*(a+b+c)+max a (max b c)) :
    3*z+6+2*w ≠ top t-1 := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | (have hm : max a (max b c) = c := by omega
       rw [hm] at hw
       exact missing_one a b c t z w (by omega) (by omega) hs hz hw)
    | (have hm : max a (max b c) = b := by omega
       rw [hm] at hw
       exact missing_one a c b t z w (by omega) (by omega) (by omega)
         (by nlinarith) (by omega))
    | (have hm : max a (max b c) = a := by omega
       rw [hm] at hw
       exact missing_one b c a t z w (by omega) (by omega) (by omega)
         (by nlinarith) (by omega))

/-- The geometric theorem after supplying an exact integer area/width decomposition.
The decomposition is an explicit hypothesis, not an axiom or a proved geometric bridge. -/
theorem missing_area_of_decomposition (a b c t z w : ℤ) (area : ℝ)
    (hs : a+b+c=3*t+1) (hz : z ≤ a*b+b*c+c*a)
    (hw : w ≤ 3*(a+b+c)+max a (max b c))
    (harea : 6*area = (3*z+6+2*w : ℤ)) :
    area ≠ ((top t : ℝ)-1)/6 := by
  intro h
  have he : 3*z+6+2*w = top t-1 := by
    have heR : ((3*z+6+2*w : ℤ) : ℝ) = ((top t-1 : ℤ) : ℝ) := by
      push_cast
      push_cast at harea
      rw [h] at harea
      linarith
    exact_mod_cast heR
  exact missing_one_any a b c t z w hs hz hw he


/-- Near-optimal integer scores force all direction counts into two consecutive levels. -/
theorem near_top_levels (a b c t : ℤ) (hs : a+b+c=3*t+1)
    (hnear : top t-1 ≤ 3*(a*b+b*c+c*a)+6+6*(a+b+c)+2*max a (max b c)) :
    (a=t ∨ a=t+1) ∧ (b=t ∨ b=t+1) ∧ (c=t ∨ c=t+1) := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | (have hm : max a (max b c) = c := by omega
       rw [hm] at hnear
       have h := near_top_counts a b c t (by omega) (by omega) hs hnear
       omega)
    | (have hm : max a (max b c) = b := by omega
       rw [hm] at hnear
       have h := near_top_counts a c b t (by omega) (by omega) (by omega)
         (by dsimp [score]; nlinarith)
       omega)
    | (have hm : max a (max b c) = a := by omega
       rw [hm] at hnear
       have h := near_top_counts b c a t (by omega) (by omega) (by omega)
         (by dsimp [score]; nlinarith)
       omega)

/-- An unconditional geometric necessary condition. Every growth tree of a polyhex
whose area is at least one sixth below the maximum has balanced direction counts.
No area decomposition is assumed in this theorem. -/
theorem near_top_growth_levels {S : Finset Polyhex.Cell} (g : Polyhex.Growth S) (t : ℕ)
    (hn : S.card = 3*t+2)
    (hv : ENNReal.ofReal (((top (t : ℤ) : ℝ)-1)/6) ≤
      MeasureTheory.volume (convexHull ℝ (Polyhex.region S))) :
    ∀ k : Fin 3, g.count k = t ∨ g.count k = t+1 := by
  have hcard := g.card_eq
  have hs := g.count_sum
  have hsi : (g.count 0 : ℤ)+g.count 1+g.count 2=3*(t : ℤ)+1 := by
    have hsN : g.count 0+g.count 1+g.count 2=3*t+1 := by omega
    exact_mod_cast hsN
  have hupper := hv.trans (Polyhex.volume_hull_le_growth g)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hupper
  have hp : g.pairs g.s = g.count 0*g.count 1+g.count 1*g.count 2+g.count 2*g.count 0 := rfl
  rw [hp, ← hs] at hreal
  have hi : top (t : ℤ)-1 ≤
      3*((g.count 0 : ℤ)*g.count 1+g.count 1*g.count 2+g.count 2*g.count 0)+6+
      6*((g.count 0 : ℤ)+g.count 1+g.count 2)+2*max (g.count 0 : ℤ) (max (g.count 1 : ℤ) (g.count 2 : ℤ)) := by
    have hr : ((top (t : ℤ)-1 : ℤ) : ℝ) ≤
        ((3*((g.count 0 : ℤ)*g.count 1+g.count 1*g.count 2+g.count 2*g.count 0)+6+
        6*((g.count 0 : ℤ)+g.count 1+g.count 2)+2*max (g.count 0 : ℤ) (max (g.count 1 : ℤ) (g.count 2 : ℤ)) : ℤ) : ℝ) := by
      push_cast at hreal ⊢
      linarith
    exact_mod_cast hr
  obtain ⟨ha,hb,hc⟩ := near_top_levels _ _ _ _ hsi hi
  intro k
  fin_cases k
  · change g.count 0 = t ∨ g.count 0 = t+1
    exact_mod_cast ha
  · change g.count 1 = t ∨ g.count 1 = t+1
    exact_mod_cast hb
  · change g.count 2 = t ∨ g.count 2 = t+1
    exact_mod_cast hc

end DiscreteGeometry.PolyhexGap
