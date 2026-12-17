module

public import DiscreteGeometry.Item08
public import DiscreteGeometry.Item22
public import DiscreteGeometry.Plane.Fan

@[expose] public section

/-!
# Item 8: bounds for polyplets (squares joined at edges or corners)

A polyplet here is a finite nonempty set of unit squares of the square grid that is connected
when two squares count as adjacent if they share an edge or a corner (the king graph). This is
unrelated to the hyperbolic `{4,5}` polyplets of OEIS A390200.

* `polyplet_hull_le`: every polyplet with `n` cells has hull area at most
  `⌊(n-1)²/4⌋ + 2n - 1`.
* `polyplet_hull_ge`: for every `n ≥ 1` some polyplet with `n` cells has hull area at least
  `n + ⌊n²/4⌋` (the bent diagonal staircase).

The conjecture of the argument for item 08 is that `n + ⌊n²/4⌋` is the maximum; the two bounds differ
by `⌈n/2⌉ - 1`.
-/

namespace DiscreteGeometry

open HullPlane MeasureTheory

/-- Adjacency of squares sharing an edge or a corner. -/
def kingGraph : SimpleGraph (ℤ × ℤ) where
  Adj x y := x ≠ y ∧ |x.1 - y.1| ≤ 1 ∧ |x.2 - y.2| ≤ 1
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1,
    by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- A polyplet: a finite nonempty king-connected set of cells. -/
def IsPolyplet (S : Finset (ℤ × ℤ)) : Prop :=
  S.Nonempty ∧ (kingGraph.induce (S : Set (ℤ × ℤ))).Connected

/-- The four direction classes of a king step, as indicators. -/
def hz (e : ℤ × ℤ) : ℕ := if e.2 = 0 then 1 else 0
def vt (e : ℤ × ℤ) : ℕ := if e.1 = 0 then 1 else 0
def dg (e : ℤ × ℤ) : ℕ := if e.1 ≠ 0 ∧ e.1 = e.2 then 1 else 0
def ad (e : ℤ × ℤ) : ℕ := if e.1 ≠ 0 ∧ e.1 = -e.2 then 1 else 0

/-- A king step is one of eight vectors. -/
def IsKing (e : ℤ × ℤ) : Prop := e ≠ 0 ∧ |e.1| ≤ 1 ∧ |e.2| ≤ 1

lemma king_cases {e : ℤ × ℤ} (h : IsKing e) :
    (e.1 = 1 ∨ e.1 = 0 ∨ e.1 = -1) ∧ (e.2 = 1 ∨ e.2 = 0 ∨ e.2 = -1) ∧ ¬ (e.1 = 0 ∧ e.2 = 0) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨by rcases abs_le.mp h1 with ⟨a, b⟩; omega, by rcases abs_le.mp h2 with ⟨a, b⟩; omega,
    fun hh => h0 (Prod.ext hh.1 hh.2)⟩

lemma king_ind {e : ℤ × ℤ} (h : IsKing e) :
    (hz e = 1 ∧ vt e = 0 ∧ dg e = 0 ∧ ad e = 0) ∨ (hz e = 0 ∧ vt e = 1 ∧ dg e = 0 ∧ ad e = 0) ∨
    (hz e = 0 ∧ vt e = 0 ∧ dg e = 1 ∧ ad e = 0) ∨ (hz e = 0 ∧ vt e = 0 ∧ dg e = 0 ∧ ad e = 1) := by
  obtain ⟨h1, h2, h3⟩ := king_cases h
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    simp_all [hz, vt, dg, ad]

lemma king_abs_idet {e e' : ℤ × ℤ} (h : IsKing e) (h' : IsKing e') :
    |idet e e'| = (hz e * (vt e' + dg e' + ad e') + vt e * (hz e' + dg e' + ad e')
      + dg e * (hz e' + vt e' + 2 * ad e') + ad e * (hz e' + vt e' + 2 * dg e') : ℕ) := by
  obtain ⟨a1, a2, a3⟩ := king_cases h
  obtain ⟨b1, b2, b3⟩ := king_cases h'
  unfold idet
  rcases a1 with a1 | a1 | a1 <;> rcases a2 with a2 | a2 | a2 <;>
    rcases b1 with b1 | b1 | b1 <;> rcases b2 with b2 | b2 | b2 <;>
    simp_all [hz, vt, dg, ad]

lemma king_abs_fst {e : ℤ × ℤ} (h : IsKing e) : |e.1| = (hz e + dg e + ad e : ℕ) := by
  obtain ⟨a1, a2, a3⟩ := king_cases h
  rcases a1 with a1 | a1 | a1 <;> rcases a2 with a2 | a2 | a2 <;> simp_all [hz, vt, dg, ad]

lemma king_abs_snd {e : ℤ × ℤ} (h : IsKing e) : |e.2| = (vt e + dg e + ad e : ℕ) := by
  obtain ⟨a1, a2, a3⟩ := king_cases h
  rcases a1 with a1 | a1 | a1 <;> rcases a2 with a2 | a2 | a2 <;> simp_all [hz, vt, dg, ad]

namespace KingGrowth

variable {S : Finset (ℤ × ℤ)} (g : Growth kingGraph S)

lemma e_king {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ g.s) : IsKing (g.e i) := by
  have hadj := g.adj i h1 h2
  refine ⟨g.e_ne_zero h1 h2, ?_, ?_⟩
  · have := hadj.2.1; simp only [Growth.e, Prod.fst_sub]; rw [abs_sub_comm]; exact this
  · have := hadj.2.2; simp only [Growth.e, Prod.snd_sub]; rw [abs_sub_comm]; exact this

/-- Counts of tree edges in the four classes among edges `1..j`. -/
def cnt (f : ℤ × ℤ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 j, f (g.e i)

lemma cnt_succ (f : ℤ × ℤ → ℕ) (j : ℕ) : cnt g f (j + 1) = cnt g f j + f (g.e (j + 1)) := by
  unfold cnt
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), add_comm]

lemma pairSum_eq (j : ℕ) (hj : j ≤ g.s) :
    g.pairSum j = ((cnt g hz j * cnt g vt j + (cnt g hz j + cnt g vt j) * (cnt g dg j + cnt g ad j)
      + 2 * cnt g dg j * cnt g ad j : ℕ) : ℤ) := by
  induction j with
  | zero => simp [Growth.pairSum, cnt]
  | succ j ih =>
    rw [g.pairSum_succ, ih (by omega)]
    have he := e_king g (i := j + 1) (by omega) hj
    have hsum : ∑ i ∈ Finset.Icc 1 j, |idet (g.e (j + 1)) (g.e i)|
        = ((hz (g.e (j + 1)) * (cnt g vt j + cnt g dg j + cnt g ad j)
          + vt (g.e (j + 1)) * (cnt g hz j + cnt g dg j + cnt g ad j)
          + dg (g.e (j + 1)) * (cnt g hz j + cnt g vt j + 2 * cnt g ad j)
          + ad (g.e (j + 1)) * (cnt g hz j + cnt g vt j + 2 * cnt g dg j) : ℕ) : ℤ) := by
      have hsumN : ∑ i ∈ Finset.Icc 1 j, (hz (g.e (j + 1)) * (vt (g.e i) + dg (g.e i) + ad (g.e i))
          + vt (g.e (j + 1)) * (hz (g.e i) + dg (g.e i) + ad (g.e i))
          + dg (g.e (j + 1)) * (hz (g.e i) + vt (g.e i) + 2 * ad (g.e i))
          + ad (g.e (j + 1)) * (hz (g.e i) + vt (g.e i) + 2 * dg (g.e i)))
          = hz (g.e (j + 1)) * (cnt g vt j + cnt g dg j + cnt g ad j)
          + vt (g.e (j + 1)) * (cnt g hz j + cnt g dg j + cnt g ad j)
          + dg (g.e (j + 1)) * (cnt g hz j + cnt g vt j + 2 * cnt g ad j)
          + ad (g.e (j + 1)) * (cnt g hz j + cnt g vt j + 2 * cnt g dg j) := by
        simp only [cnt, ← Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i hi => king_abs_idet he
        (e_king g (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)),
        ← Nat.cast_sum, hsumN]
    rw [hsum, cnt_succ, cnt_succ, cnt_succ, cnt_succ]
    rcases king_ind he with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4] <;> push_cast <;> ring

lemma cnt_total : cnt g hz g.s + cnt g vt g.s + cnt g dg g.s + cnt g ad g.s = g.s := by
  simp only [cnt, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
  · simp
  · intro i hi
    rcases king_ind (e_king g (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2) with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      simp [h1, h2, h3, h4]

lemma sum_abs_fst : ∑ i ∈ Finset.Icc 1 g.s, |(g.e i).1|
    = ((cnt g hz g.s + cnt g dg g.s + cnt g ad g.s : ℕ) : ℤ) := by
  rw [Finset.sum_congr rfl fun i hi => king_abs_fst (e_king g (Finset.mem_Icc.mp hi).1
    (Finset.mem_Icc.mp hi).2)]
  simp only [cnt]; push_cast; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

lemma sum_abs_snd : ∑ i ∈ Finset.Icc 1 g.s, |(g.e i).2|
    = ((cnt g vt g.s + cnt g dg g.s + cnt g ad g.s : ℕ) : ℤ) := by
  rw [Finset.sum_congr rfl fun i hi => king_abs_snd (e_king g (Finset.mem_Icc.mp hi).1
    (Finset.mem_Icc.mp hi).2)]
  simp only [cnt]; push_cast; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

end KingGrowth

/-- **Upper bound.** A polyplet with `n` cells has hull area at most `⌊(n-1)²/4⌋ + 2n - 1`. -/
theorem polyplet_hull_le (S : Finset (ℤ × ℤ)) (hS : IsPolyplet S) :
    volume (convexHull ℝ (region S))
      ≤ ENNReal.ofReal ((((S.card - 1) * (S.card - 1) / 4 : ℕ) : ℝ) + 2 * S.card - 1) := by
  obtain ⟨g⟩ := exists_growth hS.1 hS.2
  obtain ⟨xlo, xhi, hxw, hx⟩ := g.range_le_all (fun c => c.1) (fun a b => rfl)
  obtain ⟨ylo, yhi, hyw, hy⟩ := g.range_le_all (fun c => c.2) (fun a b => rfl)
  have hreg := volume_hull_region_le S hx hy
  have htree := g.volume_hull_le
  rw [KingGrowth.pairSum_eq g g.s le_rfl] at htree
  rw [KingGrowth.sum_abs_fst] at hxw
  rw [KingGrowth.sum_abs_snd] at hyw
  have htot := KingGrowth.cnt_total g
  set a := KingGrowth.cnt g hz g.s
  set b := KingGrowth.cnt g vt g.s
  set c := KingGrowth.cnt g dg g.s
  set e := KingGrowth.cnt g ad g.s
  have hcard : S.card = a + b + c + e + 1 := by have := g.card_eq; omega
  have ar := polyplet_arith a b c e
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
  have e1 : a + b + c + e + 1 - 1 = a + b + c + e := by omega
  rw [e1]
  have ar' : ((a * b + (a + b) * (c + e) + 2 * c * e + 2 * ((a + c + e) + (b + c + e)) : ℕ) : ℝ)
      ≤ ((2 * ((a + b + c + e) * (a + b + c + e) / 4) + 4 * (a + b + c + e) : ℕ) : ℝ) := by
    exact_mod_cast ar
  have hxw'' : ((xhi - xlo : ℤ) : ℝ) ≤ ((a + c + e : ℕ) : ℝ) := by exact_mod_cast hxw
  have hyw'' : ((yhi - ylo : ℤ) : ℝ) ≤ ((b + c + e : ℕ) : ℝ) := by exact_mod_cast hyw
  push_cast at ar' hxw'' hyw'' ⊢
  linarith

/-- The bent diagonal staircase: `(0,0), (1,1), …, (c,c)` and then `(c+1,c-1), …, (c+e,c-e)`. -/
def staircase (c e : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (c + 1)).image (fun i : ℕ => ((i : ℤ), (i : ℤ)))
    ∪ (Finset.Icc 1 e).image (fun j : ℕ => ((c : ℤ) + j, (c : ℤ) - j))

lemma staircase_card (c e : ℕ) : (staircase c e).card = c + e + 1 := by
  rw [staircase, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (by
      intro a b hab; simpa using hab), Finset.card_image_of_injective _ (by
      intro a b hab; simp only [Prod.mk.injEq] at hab; omega)]
  · simp; omega
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, hji⟩ := hq
    simp only [Prod.mk.injEq] at hji
    omega

lemma staircase_mem_d {c e i : ℕ} (hi : i ≤ c) : ((i : ℤ), (i : ℤ)) ∈ staircase c e := by
  simp only [staircase, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl ⟨i, by omega, rfl⟩

lemma staircase_mem_a {c e j : ℕ} (hj : j ≤ e) :
    ((c : ℤ) + j, (c : ℤ) - j) ∈ staircase c e := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using staircase_mem_d (c := c) (e := e) (i := c) le_rfl
  simp only [staircase, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  exact Or.inr ⟨j, ⟨hj0, hj⟩, rfl⟩

lemma staircase_polyplet (c e : ℕ) : IsPolyplet (staircase c e) := by
  refine ⟨⟨_, staircase_mem_d (e := e) (Nat.zero_le c)⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)), staircase_mem_d (e := e) (Nat.zero_le c)⟩, ?_⟩
  have dia : ∀ i (hi : i ≤ c), (kingGraph.induce (staircase c e : Set (ℤ × ℤ))).Reachable
      ⟨(((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)), staircase_mem_d (e := e) (Nat.zero_le c)⟩
      ⟨((i : ℤ), (i : ℤ)), staircase_mem_d hi⟩ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      refine ⟨by simp, ?_, ?_⟩ <;> simp
  have anti : ∀ j (hj : j ≤ e), (kingGraph.induce (staircase c e : Set (ℤ × ℤ))).Reachable
      ⟨(((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)), staircase_mem_d (e := e) (Nat.zero_le c)⟩
      ⟨((c : ℤ) + j, (c : ℤ) - j), staircase_mem_a hj⟩ := by
    intro j hj
    induction j with
    | zero => simpa using dia c le_rfl
    | succ j ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      refine ⟨by simp, ?_, ?_⟩ <;> push_cast <;> simp [abs_le] <;> constructor <;> linarith
  rintro ⟨p, hp⟩
  simp only [staircase, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.coe_range, Set.mem_Iio, Finset.coe_Icc, Set.mem_Icc] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact dia i (by omega)
  · exact anti j hj.2

/-- The hexagon-like hull of the staircase, listed counterclockwise from the origin. -/
noncomputable def stairPt (c e : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (c + e + 1, c - e)
  | 3 => (c + e + 1, c - e + 1)
  | 4 => (c + 1, c + 1)
  | 5 => (c, c + 1)
  | _ => (0, 1)

/-- **Lower bound.** For `n ≥ 1` the staircase polyplet with `n` cells has hull area at least
`n + ⌊n²/4⌋`. -/
theorem polyplet_hull_ge (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset (ℤ × ℤ), IsPolyplet S ∧ S.card = n ∧
      ENNReal.ofReal ((n : ℝ) + ((n * n / 4 : ℕ) : ℝ)) ≤ volume (convexHull ℝ (region S)) := by
  set c := n / 2
  set e := (n - 1) / 2
  refine ⟨staircase c e, staircase_polyplet c e, by rw [staircase_card]; omega, ?_⟩
  have hK : Convex ℝ (convexHull ℝ (region (staircase c e))) := convex_convexHull ℝ _
  have hce : e ≤ c ∧ c ≤ e + 1 := by omega
  have hc' : (e : ℝ) ≤ c ∧ (c : ℝ) ≤ e + 1 := by
    constructor <;> exact_mod_cast (by omega : _)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hmem : ∀ i ≤ 6, stairPt c e i ∈ convexHull ℝ (region (staircase c e)) := by
    intro i hi
    apply subset_convexHull
    have m00 := staircase_mem_d (c := c) (e := e) (i := 0) (Nat.zero_le _)
    have mcc := staircase_mem_d (c := c) (e := e) (i := c) le_rfl
    have mce := staircase_mem_a (c := c) (e := e) (j := e) le_rfl
    interval_cases i
    · exact mem_region m00 (by simp [stairPt]) (by simp [stairPt])
    · exact mem_region m00 (by simp [stairPt]) (by simp [stairPt])
    · exact mem_region mce (by simp [stairPt]) (by simp [stairPt])
    · exact mem_region mce (by simp [stairPt]) (by simp [stairPt])
    · exact mem_region mcc (by simp [stairPt]) (by simp [stairPt])
    · exact mem_region mcc (by simp [stairPt]) (by simp [stairPt])
    · exact mem_region m00 (by simp [stairPt]) (by simp [stairPt])
  have hdet : ∀ i j, 1 ≤ i → i < j → j ≤ 6 →
      0 ≤ det2 (stairPt c e i - stairPt c e 0) (stairPt c e j - stairPt c e 0) := by
    intro i j hi hij hj
    have hi5 : i ≤ 5 := by omega
    interval_cases i <;> interval_cases j <;> simp [stairPt, det2] <;> nlinarith
  have hne : ∀ i, 1 ≤ i → i ≤ 6 → stairPt c e i ≠ stairPt c e 0 := by
    intro i hi hi6
    interval_cases i <;> simp [stairPt, Prod.ext_iff] <;> intros <;> linarith
  have hf := fan_le_volume hK (stairPt c e) 6 hmem hdet hne
  refine le_trans (le_of_eq ?_) hf
  congr 1
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, stairPt, det2]
  -- `n + ⌊n²/4⌋ = ce + 2c + e + 1` with `c = ⌊n/2⌋`, `e = ⌊(n-1)/2⌋`
  have key : n + n * n / 4 = c * e + 2 * c + e + 1 := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : c = k := by omega
      have h2 : e = k - 1 := by omega
      have h3 : n * n / 4 = k * k := by
        rw [hk]; rw [show (k + k) * (k + k) = 4 * (k * k) by ring]; omega
      rw [h1, h2, h3, hk]
      rcases k with _ | k
      · omega
      · simp; ring
    · have h1 : c = k := by omega
      have h2 : e = k := by omega
      have h3 : n * n / 4 = k * k + k := by
        rw [hk]; rw [show (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 by ring]; omega
      rw [h1, h2, h3, hk]; ring
  have key' : ((n : ℝ) + ((n * n / 4 : ℕ) : ℝ)) = (c : ℝ) * e + 2 * c + e + 1 := by
    have : ((n + n * n / 4 : ℕ) : ℝ) = ((c * e + 2 * c + e + 1 : ℕ) : ℝ) := by rw [key]
    push_cast at this; linarith
  rw [key']
  ring

end DiscreteGeometry
