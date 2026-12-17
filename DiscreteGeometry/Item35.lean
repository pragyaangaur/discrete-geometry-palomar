module

public import Mathlib

@[expose] public section

/-!
# Item 35: Proposition P1 of Source II.8 (arithmetic of the polyiamond potential)

For a polyiamond with `n ≥ 1` cells, `n_U` up and `n_D` down cells, `ι = n_U - n_D`, and a spanning
tree with `a₁, a₂, a₃` edges of the three classes (`a₁ + a₂ + a₃ = s = n - 1`), Source defines

  `Ψ = n + Q(a) - ¼ ((n-1)² - 1 + ι²)`,  `Q(a) = a₁a₂ + a₁a₃ + a₂a₃`.

Proposition P1: `Ψ ≤ B(n) - ι²/4` with `B(n) = (n² + 10n + 4)/12`; `Ψ` is an integer;
`Ψ ≤ F(n) = ⌊B(n)⌋`; and `Ψ = F(n)` if and only if `(a₁, a₂, a₃)` is a permutation of
`(⌊s/3⌋, ⌊(s+1)/3⌋, ⌊(s+2)/3⌋)` and `|ι| = n mod 2`.

The only fact used about `ι` is `ι ≡ n (mod 2)`, which holds because `n_U + n_D = n`. Below,
`P = 4Ψ` is an integer expression and `Ψ = P / 4`.
-/

namespace DiscreteGeometry

/-- Four times the potential. -/
def fourPsi (n a b c ι : ℤ) : ℤ := 4 * n + 4 * (a * b + a * c + b * c) - ((n - 1) ^ 2 - 1 + ι ^ 2)

/-- The triple is a permutation of `(⌊s/3⌋, ⌊(s+1)/3⌋, ⌊(s+2)/3⌋)`. -/
def IsBalanced (s a b c : ℤ) : Prop :=
  let x := s / 3; let y := (s + 1) / 3; let z := (s + 2) / 3
  (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨ (a = y ∧ b = x ∧ c = z) ∨
  (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x)

lemma sq_sub_self_nonneg (d : ℤ) : 0 ≤ d ^ 2 - d := by
  rcases le_or_gt d 0 with h | h
  · nlinarith
  · nlinarith

lemma sq_sub_self_eq_zero {d : ℤ} (h : d ^ 2 - d = 0) : d = 0 ∨ d = 1 := by
  have : d * (d - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma balanced_of_d (s a b c : ℤ) (hs : a + b + c = s) (h0 : a - s / 3 = 0 ∨ a - s / 3 = 1)
    (h1 : b - s / 3 = 0 ∨ b - s / 3 = 1) (h2 : c - s / 3 = 0 ∨ c - s / 3 = 1) :
    IsBalanced s a b c := by
  simp only [IsBalanced]
  rcases (by omega : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2) with hr | hr | hr <;>
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
  first
    | (exfalso; omega)
    | (left; omega)
    | (right; left; omega)
    | (right; right; left; omega)
    | (right; right; right; left; omega)
    | (right; right; right; right; left; omega)
    | (right; right; right; right; right; omega)

lemma d_of_balanced (s a b c : ℤ) (hs : a + b + c = s) (h : IsBalanced s a b c) :
    (a - s / 3 = 0 ∨ a - s / 3 = 1) ∧ (b - s / 3 = 0 ∨ b - s / 3 = 1) ∧
      (c - s / 3 = 0 ∨ c - s / 3 = 1) := by
  simp only [IsBalanced] at h
  rcases h with h | h | h | h | h | h <;> omega

theorem propP1 (n a b c ι : ℤ) (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = n - 1) (hι : (ι - n) % 2 = 0) :
    -- `Ψ ≤ B(n) - ι²/4`
    12 * fourPsi n a b c ι ≤ 4 * (n ^ 2 + 10 * n + 4) - 12 * ι ^ 2 ∧
    -- `Ψ` is an integer
    4 ∣ fourPsi n a b c ι ∧
    -- `Ψ ≤ F(n)`
    fourPsi n a b c ι / 4 ≤ (n ^ 2 + 10 * n + 4) / 12 ∧
    -- the cases of equality
    (fourPsi n a b c ι / 4 = (n ^ 2 + 10 * n + 4) / 12 ↔
      IsBalanced (n - 1) a b c ∧ |ι| = n % 2) := by
  set s := n - 1 with hsdef
  set E := a ^ 2 + b ^ 2 + c ^ 2 - (a * b + a * c + b * c) with hE
  have hE0 : 0 ≤ E := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  -- `n² + 10n + 4 - 12Ψ = 4E + 3ι²`
  have hkey : (n ^ 2 + 10 * n + 4) * 4 - 12 * fourPsi n a b c ι = 4 * (4 * E + 3 * ι ^ 2) := by
    simp only [fourPsi, hE]
    have : n = a + b + c + 1 := by linarith
    subst this; ring
  have hdiv : 4 ∣ fourPsi n a b c ι := by
    have h1 : ((n - 1) ^ 2 - 1 + ι ^ 2) % 4 = 0 := by
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
      · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j, ι = 2 * j := ⟨ι / 2, by omega⟩
        rw [hk, hj]; ring_nf; omega
      · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j, ι = 2 * j + 1 := ⟨ι / 2, by omega⟩
        rw [hk, hj]; ring_nf; omega
    obtain ⟨m, hm⟩ : ∃ m, (n - 1) ^ 2 - 1 + ι ^ 2 = 4 * m := ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)).symm⟩
    exact ⟨n + (a * b + a * c + b * c) - m, by simp only [fourPsi]; rw [hm]; ring⟩
  obtain ⟨P, hP⟩ := hdiv
  have hPdiv : fourPsi n a b c ι / 4 = P := by rw [hP]; omega
  refine ⟨by nlinarith [sq_nonneg ι], ⟨P, hP⟩, ?_, ?_⟩
  · rw [hPdiv, Int.le_ediv_iff_mul_le (by norm_num)]
    nlinarith [sq_nonneg ι]
  · rw [hPdiv]
    -- write `a, b, c` as `q + d` with `q = s / 3`, `r = s % 3`
    set q := s / 3 with hqdef
    set r := s % 3 with hrdef
    have hqr : s = 3 * q + r := by omega
    have hr : 0 ≤ r ∧ r < 3 := ⟨by omega, by omega⟩
    set da := a - q
    set db := b - q
    set dc := c - q
    have hd : da + db + dc = r := by omega
    -- `E - E_bal = (3/2) ∑ (d² - d)` and `E_bal = r (2 - r) + r(r-1)/2 ...`; we use `2E` directly
    have h2E : 2 * E = 3 * ((da ^ 2 - da) + (db ^ 2 - db) + (dc ^ 2 - dc)) + 3 * r - r ^ 2 := by
      simp only [hE, da, db, dc]
      have : a + b + c = 3 * q + r := by omega
      nlinarith [this]
    have hT0 := sq_sub_self_nonneg da
    have hT1 := sq_sub_self_nonneg db
    have hT2 := sq_sub_self_nonneg dc
    -- `ι² ≥ (n mod 2)²` and `ι² ≡ (n mod 2)² (mod 8)` is not needed; we use `ι² ≥ ι₀²`
    have hι0 : (n % 2) ^ 2 ≤ ι ^ 2 := by
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
      · rw [h]; positivity
      · rw [h]
        have : ι ≠ 0 := by omega
        have := Int.one_le_abs this
        nlinarith [sq_abs ι]
    -- the value of `(n² + 10n + 4) / 12` in terms of `r` and `n mod 2`
    have hF : 12 * ((n ^ 2 + 10 * n + 4) / 12) = n ^ 2 + 10 * n + 4
        - (2 * (3 * r - r ^ 2) + 3 * (n % 2) ^ 2) := by
      obtain ⟨k, j, hj0, hj6, hnk⟩ : ∃ k j : ℤ, 0 ≤ j ∧ j < 6 ∧ n = 6 * k + j :=
        ⟨n / 6, n % 6, by omega, by omega, by omega⟩
      have hexp : n ^ 2 + 10 * n + 4 = 12 * (3 * k ^ 2 + k * j + 5 * k) + (j ^ 2 + 10 * j + 4) := by
        rw [hnk]; ring
      rw [hexp]
      interval_cases j
      · have h1 : r = 2 := by omega
        have h2 : n % 2 = 0 := by omega
        rw [h1, h2]; omega
      · have h1 : r = 0 := by omega
        have h2 : n % 2 = 1 := by omega
        rw [h1, h2]; omega
      · have h1 : r = 1 := by omega
        have h2 : n % 2 = 0 := by omega
        rw [h1, h2]; omega
      · have h1 : r = 2 := by omega
        have h2 : n % 2 = 1 := by omega
        rw [h1, h2]; omega
      · have h1 : r = 0 := by omega
        have h2 : n % 2 = 0 := by omega
        rw [h1, h2]; omega
      · have h1 : r = 1 := by omega
        have h2 : n % 2 = 1 := by omega
        rw [h1, h2]; omega
    constructor
    · intro heq
      -- equality forces both slacks to vanish
      have h12 : 12 * P = 12 * ((n ^ 2 + 10 * n + 4) / 12) := by rw [heq]
      rw [hF] at h12
      have : 4 * E + 3 * ι ^ 2 = 2 * (3 * r - r ^ 2) + 3 * (n % 2) ^ 2 := by
        have := hkey; rw [hP] at this; linarith
      have hsum0 : (da ^ 2 - da) + (db ^ 2 - db) + (dc ^ 2 - dc) = 0 := by
        linarith only [this, h2E, hT0, hT1, hT2, hι0]
      have hι2 : ι ^ 2 = (n % 2) ^ 2 := by linarith only [this, h2E, hT0, hT1, hT2, hι0]
      have e0 := sq_sub_self_eq_zero (by linarith only [hsum0, hT0, hT1, hT2] : da ^ 2 - da = 0)
      have e1 := sq_sub_self_eq_zero (by linarith only [hsum0, hT0, hT1, hT2] : db ^ 2 - db = 0)
      have e2 := sq_sub_self_eq_zero (by linarith only [hsum0, hT0, hT1, hT2] : dc ^ 2 - dc = 0)
      refine ⟨?_, ?_⟩
      · exact balanced_of_d s a b c (by omega) e0 e1 e2
      · have : |ι| ^ 2 = (n % 2) ^ 2 := by rw [sq_abs]; exact hι2
        have h0 : 0 ≤ n % 2 := by omega
        exact (pow_left_inj₀ (abs_nonneg ι) h0 two_ne_zero).mp this
    · rintro ⟨hbal, hιa⟩
      have hι2 : ι ^ 2 = (n % 2) ^ 2 := by rw [← sq_abs, hιa]
      have hdd : (da ^ 2 - da) + (db ^ 2 - db) + (dc ^ 2 - dc) = 0 := by
        obtain ⟨h0', h1', h2'⟩ := d_of_balanced s a b c (by omega) hbal
        have h0 : da = 0 ∨ da = 1 := h0'
        have h1 : db = 0 ∨ db = 1 := h1'
        have h2 : dc = 0 ∨ dc = 1 := h2'
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          rw [h0, h1, h2] <;> norm_num
      have h12 : 12 * P = 12 * ((n ^ 2 + 10 * n + 4) / 12) := by
        rw [hF]
        have := hkey; rw [hP] at this; linarith
      linarith

end DiscreteGeometry
