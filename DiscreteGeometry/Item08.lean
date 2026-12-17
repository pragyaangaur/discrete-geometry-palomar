module

public import Mathlib

@[expose] public section

/-!
# Item 8: the arithmetic step of the polyplet upper bound

A king spanning tree of a polyplet with `n = N + 1` cells has `a` horizontal,
`b` vertical, `c` diagonal and `e` antidiagonal edges, `a + b + c + e = N`.
The tree bound gives `2 * area(conv C) ≤ a*b + (a+b)*(c+e) + 2*c*e`, and the
ranges satisfy `X ≤ a + c + e`, `Y ≤ b + c + e`. The statement below is the
integer inequality that turns these into

  `area(conv C) + X + Y ≤ ⌊N^2/4⌋ + 2N`,

hence `area(conv P) ≤ ⌊(n-1)^2/4⌋ + 2n - 1` (see the argument for item 08).
-/

namespace DiscreteGeometry

/-- The arithmetic core of the polyplet bound of item 8. -/
theorem polyplet_arith (a b c e : ℕ) :
    a * b + (a + b) * (c + e) + 2 * c * e + 2 * ((a + c + e) + (b + c + e))
      ≤ 2 * ((a + b + c + e) * (a + b + c + e) / 4) + 4 * (a + b + c + e) := by
  rcases Nat.even_or_odd (a + b + c + e) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h4 : (a + b + c + e) * (a + b + c + e) / 4 = q * q := by
      rw [hq]
      have : (q + q) * (q + q) = 4 * (q * q) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h4]
    have hq' : (a : ℤ) + b + c + e = 2 * q := by exact_mod_cast (by omega : a + b + c + e = 2 * q)
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - e), sq_nonneg ((a : ℤ) + b),
      Nat.zero_le a, Nat.zero_le b, Nat.zero_le c, Nat.zero_le e]
  · have h4 : (a + b + c + e) * (a + b + c + e) / 4 = q * q + q := by
      rw [hq]
      have : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
      rw [this]
      omega
    rw [h4]
    have hq' : (a : ℤ) + b + c + e = 2 * q + 1 := by exact_mod_cast hq
    zify
    rcases Nat.lt_or_ge (a + b) 2 with hs | hs
    · rcases (by omega : a + b = 0 ∨ a + b = 1) with h0 | h1
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha hb
        -- c + e is odd, so c ≠ e and (c - e)^2 ≥ 1
        have hne : (c : ℤ) - e ≠ 0 := by omega
        have habs : 1 ≤ |(c : ℤ) - e| := Int.one_le_abs hne
        have hce : 1 ≤ ((c : ℤ) - e) ^ 2 := by
          nlinarith [abs_mul_abs_self ((c : ℤ) - e), abs_nonneg ((c : ℤ) - e)]
        nlinarith [hce]
      · have h1' : (a : ℤ) + b = 1 := by exact_mod_cast h1
        nlinarith [sq_nonneg ((c : ℤ) - e), sq_nonneg ((a : ℤ) - b), Nat.zero_le c, Nat.zero_le e,
          Nat.zero_le a, Nat.zero_le b]
    · have hs' : (2 : ℤ) ≤ a + b := by exact_mod_cast hs
      nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - e), hs',
        Nat.zero_le a, Nat.zero_le b, Nat.zero_le c, Nat.zero_le e]

end DiscreteGeometry
