module

public import DiscreteGeometry.Item08Hull

@[expose] public section

/-!
# Item 8: the maximum hull area of a polyplet

For a polyplet with `n` cells the largest hull area is `n + ⌊n²/4⌋`.

The upper bound sharpens `polyplet_hull_le`. Let `C` be the set of lower left corners, with a
king spanning tree of `N = n - 1` edges, of which `a` are horizontal, `b` vertical, `c` diagonal
and `e` antidiagonal. The old bound used `X ≤ a + c + e` and `Y ≤ b + c + e` for the ranges of
the two coordinates. The new step is `X + Y ≤ N + max c e` (`range_sum_le`). It comes from an
invariant of the growth order (`quad_bound`): for any four cells `p, q, r, t` the quantity
`(x q - x p) + (y t - y r)` is at most `N + max c e`, at most `N + c` when `q = t` or `p = r`,
and at most `N + e` when `q = r` or `p = t`. With the tree bound
`2 area(conv C) ≤ ab + (a+b)(c+e) + 2ce` the integer inequality `polyplet_arith_max` finishes the
proof.

* `polyplet_hull_le_max`: every polyplet with `n` cells has hull area at most `n + ⌊n²/4⌋`.
* `polyplet_max`: this value is the maximum for every `n ≥ 1`.
-/

namespace DiscreteGeometry

open HullPlane MeasureTheory

/-- The arithmetic core of the sharp polyplet bound. -/
theorem polyplet_arith_max (a b c e : ℕ) :
    a * b + (a + b) * (c + e) + 2 * c * e + 2 * max c e
      ≤ 2 * ((a + b + c + e + 1) * (a + b + c + e + 1) / 4) := by
  -- reduce to `e ≤ c`
  wlog hce : e ≤ c generalizing c e
  · have := this e c (by omega)
    rw [max_comm] at this
    have h1 : a + b + e + c + 1 = a + b + c + e + 1 := by omega
    rw [h1] at this
    calc a * b + (a + b) * (c + e) + 2 * c * e + 2 * max c e
        = a * b + (a + b) * (e + c) + 2 * e * c + 2 * max c e := by ring
      _ ≤ _ := this
  rw [max_eq_left hce]
  rcases Nat.even_or_odd (a + b + c + e + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h4 : (a + b + c + e + 1) * (a + b + c + e + 1) / 4 = q * q := by
      rw [hq, show (q + q) * (q + q) = 4 * (q * q) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h4]
    have hq' : (a : ℤ) + b + c + e + 1 = 2 * q := by
      exact_mod_cast (by omega : a + b + c + e + 1 = 2 * q)
    zify
    rcases Nat.lt_or_ge c (a + b + e) with hs | hs
    · have hs' : (c : ℤ) + 1 ≤ a + b + e := by exact_mod_cast hs
      nlinarith [sq_nonneg ((c : ℤ) - e), sq_nonneg ((a : ℤ)), sq_nonneg ((b : ℤ)),
        Nat.zero_le a, Nat.zero_le b, Nat.zero_le c, Nat.zero_le e]
    · have hs' : (a : ℤ) + b + e ≤ c := by exact_mod_cast hs
      have h1 : (a : ℤ) * b + (a + b) * e ≤ c * (a + b) := by
        nlinarith [mul_le_mul_of_nonneg_right hs' (by positivity : (0 : ℤ) ≤ a + b),
          Nat.zero_le a, Nat.zero_le b, Nat.zero_le e]
      nlinarith [sq_nonneg ((q : ℤ) - c)]
  · have h4 : (a + b + c + e + 1) * (a + b + c + e + 1) / 4 = q * q + q := by
      rw [hq, show (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 by ring]
      omega
    rw [h4]
    have hq' : (a : ℤ) + b + c + e + 1 = 2 * q + 1 := by exact_mod_cast hq
    zify
    rcases Nat.lt_or_ge c (a + b + e) with hs | hs
    · have hs' : (c : ℤ) + 1 ≤ a + b + e := by exact_mod_cast hs
      nlinarith [sq_nonneg ((c : ℤ) - e), sq_nonneg ((a : ℤ)), sq_nonneg ((b : ℤ)),
        Nat.zero_le a, Nat.zero_le b, Nat.zero_le c, Nat.zero_le e]
    · have hs' : (a : ℤ) + b + e ≤ c := by exact_mod_cast hs
      have h1 : (a : ℤ) * b + (a + b) * e ≤ c * (a + b) := by
        nlinarith [mul_le_mul_of_nonneg_right hs' (by positivity : (0 : ℤ) ≤ a + b),
          Nat.zero_le a, Nat.zero_le b, Nat.zero_le e]
      rcases Nat.lt_or_ge c (q + 1) with hc | hc
      · have hc' : (c : ℤ) ≤ q := by exact_mod_cast (by omega : c ≤ q)
        nlinarith [mul_nonneg (sub_nonneg.mpr hc') (Nat.cast_nonneg (α := ℤ) c)]
      · have hc' : (q : ℤ) + 1 ≤ c := by exact_mod_cast hc
        nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr (show (q : ℤ) ≤ c by linarith))]

namespace KingGrowth

variable {S : Finset (ℤ × ℤ)} (g : Growth kingGraph S)

/-- The value `(x q - x p) + (y t - y r)` for four points of the growth order. -/
def quadVal (p q r t : ℕ) : ℤ := ((g.pt q).1 - (g.pt p).1) + ((g.pt t).2 - (g.pt r).2)

/-- The invariant of the growth order behind `X + Y ≤ N + max c e`. -/
lemma quad_bound (j : ℕ) (hj : j ≤ g.s) : ∀ p q r t : ℕ, p ≤ j → q ≤ j → r ≤ j → t ≤ j →
    (quadVal g p q r t ≤ j + cnt g dg j ∨ quadVal g p q r t ≤ j + cnt g ad j) ∧
    ((q = t ∨ p = r) → quadVal g p q r t ≤ j + cnt g dg j) ∧
    ((q = r ∨ p = t) → quadVal g p q r t ≤ j + cnt g ad j) := by
  induction j with
  | zero =>
    intro p q r t hp hq hr ht
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : t = 0 := by omega
    simp [quadVal, cnt]
  | succ j ih =>
    intro p q r t hp hq hr ht
    have hpar := g.par_lt (j + 1) (by omega) hj
    have he := e_king g (i := j + 1) (by omega) hj
    set P0 := g.par (j + 1) with hP0
    set σ : ℕ → ℕ := fun i => if i = j + 1 then P0 else i with hσ
    have hσle : ∀ i, i ≤ j + 1 → σ i ≤ j := by
      intro i hi; simp only [hσ]; split_ifs <;> omega
    have hpt : ∀ i, g.pt i = g.pt (σ i) + (if i = j + 1 then g.e (j + 1) else 0) := by
      intro i
      by_cases h : i = j + 1
      · have h' : σ i = P0 := by simp [hσ, h]
        rw [h', h]; simp only [ite_true]; exact g.pt_eq (j + 1)
      · have h' : σ i = i := by simp [hσ, h]
        rw [h']; simp [h]
    obtain ⟨IH1, IH2, IH3⟩ := ih (by omega) (σ p) (σ q) (σ r) (σ t)
      (hσle p hp) (hσle q hq) (hσle r hr) (hσle t ht)
    have IH2' : (q = t ∨ p = r) → quadVal g (σ p) (σ q) (σ r) (σ t) ≤ j + cnt g dg j := by
      rintro (h | h) <;> apply IH2 <;> simp [h]
    have IH3' : (q = r ∨ p = t) → quadVal g (σ p) (σ q) (σ r) (σ t) ≤ j + cnt g ad j := by
      rintro (h | h) <;> apply IH3 <;> simp [h]
    have hval : quadVal g p q r t = quadVal g (σ p) (σ q) (σ r) (σ t)
        + ((if q = j + 1 then (g.e (j + 1)).1 else 0) - (if p = j + 1 then (g.e (j + 1)).1 else 0))
        + ((if t = j + 1 then (g.e (j + 1)).2 else 0) - (if r = j + 1 then (g.e (j + 1)).2 else 0)) := by
      simp only [quadVal]
      rw [hpt p, hpt q, hpt r, hpt t]
      simp only [Prod.fst_add, Prod.snd_add, apply_ite Prod.fst, apply_ite Prod.snd,
        Prod.fst_zero, Prod.snd_zero]
      ring
    rw [hval, cnt_succ, cnt_succ]
    clear_value σ P0
    clear hval hpt IH2 IH3
    generalize g.e (j + 1) = E at he ⊢
    obtain ⟨u, w⟩ := E
    obtain ⟨h1, h2, h3⟩ := king_cases he
    simp only at h1 h2 h3
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      (try exact absurd ⟨rfl, rfl⟩ h3) <;> norm_num [dg, ad] <;> split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- `X + Y ≤ N + max c e` for the ranges of the two coordinates. -/
lemma range_sum_le : ∃ xlo xhi ylo yhi : ℤ,
    (∀ c ∈ S, xlo ≤ c.1 ∧ c.1 ≤ xhi) ∧ (∀ c ∈ S, ylo ≤ c.2 ∧ c.2 ≤ yhi) ∧
    (xhi - xlo) + (yhi - ylo) ≤ g.s + max (cnt g dg g.s) (cnt g ad g.s) := by
  have hne : (Finset.range (g.s + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨p, hp, hpm⟩ := Finset.exists_min_image _ (fun i => (g.pt i).1) hne
  obtain ⟨q, hq, hqm⟩ := Finset.exists_max_image _ (fun i => (g.pt i).1) hne
  obtain ⟨r, hr, hrm⟩ := Finset.exists_min_image _ (fun i => (g.pt i).2) hne
  obtain ⟨t, ht, htm⟩ := Finset.exists_max_image _ (fun i => (g.pt i).2) hne
  simp only [Finset.mem_range] at hp hq hr ht
  refine ⟨(g.pt p).1, (g.pt q).1, (g.pt r).2, (g.pt t).2, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hc
    exact ⟨hpm i (by simp; omega), hqm i (by simp; omega)⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hc
    exact ⟨hrm i (by simp; omega), htm i (by simp; omega)⟩
  · have := (quad_bound g g.s le_rfl p q r t (by omega) (by omega) (by omega) (by omega)).1
    simp only [quadVal] at this
    rcases this with h | h
    · exact h.trans (by push_cast; linarith [le_max_left ((cnt g dg g.s : ℕ) : ℤ) (cnt g ad g.s)])
    · exact h.trans (by push_cast; linarith [le_max_right ((cnt g dg g.s : ℕ) : ℤ) (cnt g ad g.s)])

end KingGrowth

/-- **Sharp upper bound.** A polyplet with `n` cells has hull area at most `n + ⌊n²/4⌋`. -/
theorem polyplet_hull_le_max (S : Finset (ℤ × ℤ)) (hS : IsPolyplet S) :
    volume (convexHull ℝ (region S))
      ≤ ENNReal.ofReal ((S.card : ℝ) + ((S.card * S.card / 4 : ℕ) : ℝ)) := by
  obtain ⟨g⟩ := exists_growth hS.1 hS.2
  obtain ⟨xlo, xhi, ylo, yhi, hx, hy, hxy⟩ := KingGrowth.range_sum_le g
  have hreg := volume_hull_region_le S hx hy
  have htree := g.volume_hull_le
  rw [KingGrowth.pairSum_eq g g.s le_rfl] at htree
  have htot := KingGrowth.cnt_total g
  set a := KingGrowth.cnt g hz g.s
  set b := KingGrowth.cnt g vt g.s
  set c := KingGrowth.cnt g dg g.s
  set e := KingGrowth.cnt g ad g.s
  have hcard : S.card = a + b + c + e + 1 := by have := g.card_eq; omega
  have ar := polyplet_arith_max a b c e
  have hx0 : xlo ≤ xhi := by
    obtain ⟨c, hc⟩ := hS.1; exact (hx c hc).1.trans (hx c hc).2
  have hy0 : ylo ≤ yhi := by
    obtain ⟨c, hc⟩ := hS.1; exact (hy c hc).1.trans (hy c hc).2
  refine hreg.trans ?_
  refine (add_le_add (add_le_add htree le_rfl) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by exact_mod_cast sub_nonneg.mpr hy0),
    ← ENNReal.ofReal_add (by positivity) (by
      have : (0 : ℝ) ≤ ((xhi - xlo : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hx0
      linarith)]
  apply ENNReal.ofReal_le_ofReal
  rw [hcard]
  have ar' : ((a * b + (a + b) * (c + e) + 2 * c * e + 2 * max c e : ℕ) : ℝ)
      ≤ ((2 * ((a + b + c + e + 1) * (a + b + c + e + 1) / 4) : ℕ) : ℝ) := by
    exact_mod_cast ar
  have hs : g.s = a + b + c + e := by omega
  have hxy' : ((xhi - xlo : ℤ) : ℝ) + ((yhi - ylo : ℤ) : ℝ)
      ≤ ((a + b + c + e : ℕ) : ℝ) + ((max c e : ℕ) : ℝ) := by
    rw [← hs]
    exact_mod_cast hxy
  push_cast at ar' hxy' ⊢
  linarith

/-- **Item 8.** For every `n ≥ 1` the largest hull area of a polyplet with `n` cells is
`n + ⌊n²/4⌋`: no polyplet exceeds it and the bent diagonal staircase attains it. -/
theorem polyplet_max (n : ℕ) (hn : 1 ≤ n) :
    (∀ S : Finset (ℤ × ℤ), IsPolyplet S → S.card = n →
      volume (convexHull ℝ (region S)) ≤ ENNReal.ofReal ((n : ℝ) + ((n * n / 4 : ℕ) : ℝ))) ∧
    ∃ S : Finset (ℤ × ℤ), IsPolyplet S ∧ S.card = n ∧
      volume (convexHull ℝ (region S)) = ENNReal.ofReal ((n : ℝ) + ((n * n / 4 : ℕ) : ℝ)) := by
  refine ⟨fun S hS hc => hc ▸ polyplet_hull_le_max S hS, ?_⟩
  obtain ⟨S, hS, hc, hge⟩ := polyplet_hull_ge n hn
  exact ⟨S, hS, hc, le_antisymm (hc ▸ polyplet_hull_le_max S hS) hge⟩

end DiscreteGeometry
