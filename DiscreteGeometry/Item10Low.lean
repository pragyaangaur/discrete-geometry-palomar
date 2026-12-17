module

public import DiscreteGeometry.Item26
public import DiscreteGeometry.Item23Star

@[expose] public section

/-!
# Item 10: hull areas of polyiamonds, the lower band

Areas are measured in cells, so the hull area of a polyiamond is twice the Lebesgue measure of
its hull in lattice coordinates. Write `h = ⌊n/2⌋` and `B(n) = ⌊h/2⌋ ⌈h/2⌉`.

* `low_band`: for every `n ≥ 1` and every `e ≤ B(n)` some polyiamond with `n` cells has hull area
  exactly `n + e`.

The families are a straight strip (`e = 0`), two rows with a missing corner (`e = 1`, `n` even)
and a bracket: a row of `2X + 2` cells with two parallel arms at its ends (`famC`), with one
extra cell below the row for even `n` (`famC'`). For `n = 2X + 2k + 3` the bracket with arms of
`j` and `2k + 1 - j` cells has hull area `n + X(k + 1) - j` for `0 ≤ j ≤ k`.
-/

namespace DiscreteGeometry.Item10

open HullPlane DiscreteGeometry.Item26 MeasureTheory

/-! ### Exact hull areas of polyiamonds -/

/-- The polygon condition with integer vertices. -/
def IPoly (q : ℕ → ℤ × ℤ) (m : ℕ) (z : ℤ × ℤ) : Prop :=
  0 ≤ idet (q 0 - q m) (z - q m) ∧ ∀ i < m, 0 ≤ idet (q (i + 1) - q i) (z - q i)

lemma polyCond_of_IPoly {q : ℕ → ℤ × ℤ} {m : ℕ} {z : ℤ × ℤ} (h : IPoly q m z) :
    PolyCond (fun i => toR (q i)) m (toR z) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [edge, det2_toR_sub]; exact_mod_cast h1
  · simp only [edge, det2_toR_sub]; exact_mod_cast h2 i hi

/-- A point of a convex piece whose vertices lie in a convex polygon lies in the polygon. -/
lemma polyCond_of_piece {q : ℕ → ℤ × ℤ} {m : ℕ} (P : ℕ → ℤ × ℤ) (k : ℕ) (hk : 2 ≤ k)
    (hPpos : ∀ i, 1 ≤ i → i < k → 0 < idet (P i - P 0) (P (i + 1) - P 0))
    (hPq : ∀ i ≤ k, IPoly q m (P i)) :
    ∀ z, IPoly P k z → PolyCond (fun i => toR (q i)) m (toR z) := by
  intro z hz
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hcov := fan_cover (fun i => toR (P i)) k
    (fun i h1 h2 => by simp only [det2_toR_sub]; exact_mod_cast hPpos i h1 h2) (toR z)
    (polyCond_of_IPoly hz)
  simp only [Set.mem_iUnion] at hcov
  obtain ⟨i, hi, hx⟩ := hcov
  simp only [Finset.mem_Ico] at hi
  have hK := convex_polyCond (fun i => toR (q i)) m
  exact tri_subset hK (polyCond_of_IPoly (hPq 0 (by omega)))
    (polyCond_of_IPoly (hPq i (by omega))) (polyCond_of_IPoly (hPq (i + 1) (by omega))) hx

/-- **Exact hull area of a polyiamond.** If the lattice polygon `q 0, …, q m` has its vertices
among the cell corners and contains every cell corner, the hull has twice the measure given by
the shoelace sum of `q`. -/
theorem thull_exact (S : Finset TCell) (q : ℕ → ℤ × ℤ) (m : ℕ) (hm : 2 ≤ m)
    (hpos : ∀ i, 1 ≤ i → i < m → 0 < idet (q i - q 0) (q (i + 1) - q 0))
    (hconv : ∀ i j, 1 ≤ i → i < j → j ≤ m → 0 ≤ idet (q i - q 0) (q j - q 0))
    (hne : ∀ i, 1 ≤ i → i ≤ m → q i ≠ q 0)
    (hvert : ∀ i ≤ m, ∃ v ∈ S, q i ∈ corners v)
    (hin : ∀ v ∈ S, ∀ z ∈ corners v, PolyCond (fun i => toR (q i)) m (toR z))
    (V : ℤ) (hV : ∑ i ∈ Finset.Ico 1 m, idet (q i - q 0) (q (i + 1) - q 0) = V) :
    volume (convexHull ℝ (tregion S)) = ENNReal.ofReal ((V : ℝ) / 2) := by
  rw [hull_tregion]
  unfold hullI
  apply le_antisymm
  · refine (volume_le_polygon (fun i => toR (q i)) m hm
      (fun i h1 h2 => by simp only [det2_toR_sub]; exact_mod_cast hpos i h1 h2)
      (F := (((verts S).image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) ?_).trans (le_of_eq ?_)
    · intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
      exact hin v hv z hzv
    · congr 1
      simp only [det2_toR_sub]; rw [← hV]; push_cast; ring
  · refine le_trans (le_of_eq ?_) (fan_le_volume (convex_convexHull ℝ _) (fun i => toR (q i)) m
      (fun i hi => ?_) (fun i j h1 h2 h3 => by
        simp only [det2_toR_sub]; exact_mod_cast hconv i j h1 h2 h3)
      (fun i h1 h2 h => hne i h1 h2 (by simpa [toR, Prod.ext_iff] using h)))
    · congr 1; simp only [det2_toR_sub]; rw [← hV]; push_cast; ring
    · obtain ⟨v, hv, hz⟩ := hvert i hi
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem toR (corners_subset_verts hv hz)))

lemma mem_corners {v : TCell} {z : ℤ × ℤ} (hz : z ∈ corners v) :
    (v.2.2 = 0 ∧ (z = (v.1, v.2.1) ∨ z = (v.1 + 1, v.2.1) ∨ z = (v.1, v.2.1 + 1))) ∨
    (v.2.2 = 1 ∧ (z = (v.1 + 1, v.2.1) ∨ z = (v.1, v.2.1 + 1) ∨ z = (v.1 + 1, v.2.1 + 1))) := by
  obtain ⟨x, y, o⟩ := v
  fin_cases o <;> simp_all [corners]

lemma up_corner {S : Finset TCell} {x y : ℤ} (h : (x, y, (0 : Fin 2)) ∈ S) {z : ℤ × ℤ}
    (hz : z = (x, y) ∨ z = (x + 1, y) ∨ z = (x, y + 1)) : ∃ v ∈ S, z ∈ corners v :=
  ⟨_, h, by rcases hz with rfl | rfl | rfl <;> simp [corners]⟩

lemma down_corner {S : Finset TCell} {x y : ℤ} (h : (x, y, (1 : Fin 2)) ∈ S) {z : ℤ × ℤ}
    (hz : z = (x + 1, y) ∨ z = (x, y + 1) ∨ z = (x + 1, y + 1)) : ∃ v ∈ S, z ∈ corners v :=
  ⟨_, h, by rcases hz with rfl | rfl | rfl <;> simp [corners]⟩

/-- Checks a point against a polygon given by a list of vertices. -/
macro "ichk" : tactic => `(tactic| (refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
  simp [pt, idet] <;> (try ring_nf) <;> omega))

/-! ### Connectivity by descent -/

lemma polyiamond_of_descent (S : Finset TCell) {r : TCell} (hr : r ∈ S) (φ : TCell → ℕ)
    (h : ∀ c ∈ S, c ≠ r → ∃ d ∈ S, iamondGraph.Adj c d ∧ φ d < φ c) : IsPolyiamond S := by
  refine ⟨⟨r, hr⟩, ?_⟩
  have reach : ∀ N, ∀ c (hc : c ∈ S), φ c ≤ N →
      (iamondGraph.induce (S : Set TCell)).Reachable ⟨r, hr⟩ ⟨c, hc⟩ := by
    intro N
    induction N with
    | zero =>
      intro c hc hN
      by_cases hcr : c = r
      · subst hcr; rfl
      · obtain ⟨d, _, _, hd⟩ := h c hc hcr; omega
    | succ N ih =>
      intro c hc hN
      by_cases hcr : c = r
      · subst hcr; rfl
      · obtain ⟨d, hd, hadj, hlt⟩ := h c hc hcr
        exact (ih d hd (by omega)).trans (SimpleGraph.Adj.reachable (G := iamondGraph.induce _)
          (show iamondGraph.Adj d c from hadj.symm))
  have : Nonempty (S : Set TCell) := ⟨⟨r, hr⟩⟩
  exact ⟨fun x y => by
    obtain ⟨x, hx⟩ := x; obtain ⟨y, hy⟩ := y
    exact (reach _ x hx le_rfl).symm.trans (reach _ y hy le_rfl)⟩

/-- Adjacency of an up cell with the down cell to its right, left or below. -/
lemma adj_same (x y : ℤ) : iamondGraph.Adj ((x, y, 0) : TCell) (x, y, 1) :=
  upDown_adj ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
lemma adj_left (x y : ℤ) : iamondGraph.Adj ((x, y, 0) : TCell) (x - 1, y, 1) :=
  upDown_adj ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
lemma adj_below (x y : ℤ) : iamondGraph.Adj ((x, y, 0) : TCell) (x, y - 1, 1) :=
  upDown_adj ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-! ### The bracket -/

/-- A row of `2X + 2` cells, `(x, 0, 0)` and `(x, 0, 1)` for `0 ≤ x ≤ X`. -/
def rowF (X : ℤ) : Finset TCell := Finset.Icc 0 X ×ˢ (({0} : Finset ℤ) ×ˢ Finset.univ)

/-- A straight arm in the strip `x0 ≤ x ≤ x0 + 1` above the row: up cells `(x0, y, 0)` for
`1 ≤ y ≤ u` and down cells `(x0, y, 1)` for `1 ≤ y ≤ d`. -/
def armF (x0 u d : ℤ) : Finset TCell :=
  {x0} ×ˢ (Finset.Icc 1 u ×ˢ {0}) ∪ {x0} ×ˢ (Finset.Icc 1 d ×ˢ {1})

/-- The bracket: the row with an arm at each end. -/
def famC (X u1 d1 u2 d2 : ℤ) : Finset TCell := rowF X ∪ armF 0 u1 d1 ∪ armF X u2 d2

lemma mem_famC {X u1 d1 u2 d2 : ℤ} {c : TCell} : c ∈ famC X u1 d1 u2 d2 ↔
    (c.2.1 = 0 ∧ 0 ≤ c.1 ∧ c.1 ≤ X) ∨
    (c.1 = 0 ∧ 1 ≤ c.2.1 ∧ ((c.2.2 = 0 ∧ c.2.1 ≤ u1) ∨ (c.2.2 = 1 ∧ c.2.1 ≤ d1))) ∨
    (c.1 = X ∧ 1 ≤ c.2.1 ∧ ((c.2.2 = 0 ∧ c.2.1 ≤ u2) ∨ (c.2.2 = 1 ∧ c.2.1 ≤ d2))) := by
  obtain ⟨x, y, o⟩ := c
  simp only [famC, rowF, armF, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, Finset.mem_univ, and_true]
  tauto

section Bracket
variable {X u1 d1 u2 d2 : ℤ}

lemma card_famC (hX : 0 ≤ X) (hX' : 1 ≤ X ∨ (u2 = 0 ∧ d2 = 0)) (hu1 : 0 ≤ u1) (hd1 : 0 ≤ d1) (hu2 : 0 ≤ u2) (hd2 : 0 ≤ d2) :
    ((famC X u1 d1 u2 d2).card : ℤ) = 2 * (X + 1) + u1 + d1 + u2 + d2 := by
  have dj : ∀ A B : Finset TCell, (∀ c ∈ A, c ∈ B → False) → Disjoint A B :=
    fun A B h => Finset.disjoint_left.mpr fun {a} ha hb => h a ha hb
  rw [famC, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [rowF, armF]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · simp only [Finset.card_product, Int.card_Icc, Finset.card_singleton, Finset.card_univ,
        Fintype.card_fin]
      push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega)]
      ring
    all_goals
      apply dj
      rintro ⟨x, y, o⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      simp_all
  all_goals
    apply dj
    rintro ⟨x, y, o⟩ h1 h2
    simp only [rowF, armF, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_Icc, Finset.mem_univ, and_true] at h1 h2
    omega

/-- The potential used for connectivity. -/
def phiC (c : TCell) : ℕ := (2 * c.1 + c.2.2.val).toNat + 2 * (2 * c.2.1 + c.2.2.val - 1).toNat

lemma famC_root (hX : 0 ≤ X) : ((0, 0, 0) : TCell) ∈ famC X u1 d1 u2 d2 :=
  mem_famC.mpr (Or.inl ⟨rfl, le_rfl, show (0 : ℤ) ≤ X by omega⟩)

lemma famC_step (hX : 0 ≤ X) (h1 : d1 ≤ u1) (h1' : u1 ≤ d1 + 1) (h2 : d2 ≤ u2)
    (h2' : u2 ≤ d2 + 1) : ∀ c ∈ famC X u1 d1 u2 d2, c ≠ (0, 0, 0) →
      ∃ d ∈ famC X u1 d1 u2 d2, iamondGraph.Adj c d ∧ phiC d < phiC c := by
  unfold phiC
  rintro ⟨x, y, o⟩ hc hne
  rw [mem_famC] at hc
  fin_cases o
  · simp only [Fin.zero_eta, Fin.isValue, Nat.cast_zero, add_zero] at hc hne ⊢
    rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, ⟨-, hy'⟩ | ⟨h, -⟩⟩ | ⟨hxX, hy, ⟨-, hy'⟩ | ⟨h, -⟩⟩
    · have : x ≠ 0 := fun h => hne (by rw [h])
      refine ⟨(x - 1, 0, 1), mem_famC.mpr (Or.inl ⟨rfl, show (0 : ℤ) ≤ x - 1 by omega,
        show x - 1 ≤ X by omega⟩), adj_left x 0, ?_⟩
      simp; omega
    · refine ⟨(0, y - 1, 1), ?_, adj_below 0 y, ?_⟩
      · rw [mem_famC]
        rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | hy2
        · exact Or.inl ⟨rfl, le_rfl, show (0 : ℤ) ≤ X by omega⟩
        · exact Or.inr (Or.inl ⟨rfl, show (1 : ℤ) ≤ y - 1 by omega,
            Or.inr ⟨rfl, show y - 1 ≤ d1 by omega⟩⟩)
      · simp; omega
    · exact absurd h (by decide)
    · subst x
      refine ⟨(X, y - 1, 1), ?_, adj_below X y, ?_⟩
      · rw [mem_famC]
        rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | hy2
        · exact Or.inl ⟨rfl, show (0 : ℤ) ≤ X by omega, le_rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, show (1 : ℤ) ≤ y - 1 by omega,
            Or.inr ⟨rfl, show y - 1 ≤ d2 by omega⟩⟩)
      · simp; omega
    · exact absurd h (by decide)
  · simp only [Fin.mk_one, Fin.isValue, Nat.cast_one] at hc hne ⊢
    rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, ⟨h, -⟩ | ⟨-, hy'⟩⟩ | ⟨hxX, hy, ⟨h, -⟩ | ⟨-, hy'⟩⟩
    · refine ⟨(x, 0, 0), mem_famC.mpr (Or.inl ⟨rfl, h0, hx⟩), (adj_same x 0).symm, ?_⟩
      simp; omega
    · exact absurd h (by decide)
    · refine ⟨(0, y, 0), mem_famC.mpr (Or.inr (Or.inl ⟨rfl, hy, Or.inl ⟨rfl, show y ≤ u1 by omega⟩⟩)),
        (adj_same 0 y).symm, ?_⟩
      simp; omega
    · exact absurd h (by decide)
    · subst x
      refine ⟨(X, y, 0), mem_famC.mpr (Or.inr (Or.inr ⟨rfl, hy, Or.inl ⟨rfl, show y ≤ u2 by omega⟩⟩)),
        (adj_same X y).symm, ?_⟩
      simp; omega

lemma famC_polyiamond (hX : 0 ≤ X) (h1 : d1 ≤ u1) (h1' : u1 ≤ d1 + 1) (h2 : d2 ≤ u2)
    (h2' : u2 ≤ d2 + 1) : IsPolyiamond (famC X u1 d1 u2 d2) :=
  polyiamond_of_descent _ (famC_root hX) phiC (famC_step hX h1 h1' h2 h2')

/-- The bracket with one extra cell below the left end of the row. -/
def famC' (X u1 d1 u2 d2 : ℤ) : Finset TCell := insert (0, -1, 1) (famC X u1 d1 u2 d2)

lemma mem_famC' {c : TCell} :
    c ∈ famC' X u1 d1 u2 d2 ↔ c = (0, -1, 1) ∨ c ∈ famC X u1 d1 u2 d2 := Finset.mem_insert

lemma mem_famC'_of {c : TCell} (h : c ∈ famC X u1 d1 u2 d2) : c ∈ famC' X u1 d1 u2 d2 :=
  mem_famC'.mpr (Or.inr h)

lemma mem_famC'_self : ((0, -1, 1) : TCell) ∈ famC' X u1 d1 u2 d2 := mem_famC'.mpr (Or.inl rfl)

lemma famC'_polyiamond (hX : 0 ≤ X) (h1 : d1 ≤ u1) (h1' : u1 ≤ d1 + 1) (h2 : d2 ≤ u2)
    (h2' : u2 ≤ d2 + 1) : IsPolyiamond (famC' X u1 d1 u2 d2) := by
  refine polyiamond_of_descent _ (Finset.mem_insert_of_mem (famC_root hX)) phiC ?_
  intro c hc hne
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact ⟨(0, 0, 0), Finset.mem_insert_of_mem (famC_root hX), (adj_below 0 0).symm,
      by decide⟩
  · obtain ⟨d, hd, had, hlt⟩ := famC_step hX h1 h1' h2 h2' c hc hne
    exact ⟨d, Finset.mem_insert_of_mem hd, had, hlt⟩

lemma card_famC' (hX : 1 ≤ X) (hu1 : 0 ≤ u1) (hd1 : 0 ≤ d1) (hu2 : 0 ≤ u2) (hd2 : 0 ≤ d2) :
    ((famC' X u1 d1 u2 d2).card : ℤ) = 2 * (X + 1) + u1 + d1 + u2 + d2 + 1 := by
  rw [famC', Finset.card_insert_of_notMem (fun h => by rw [mem_famC] at h; simp at h)]
  push_cast; rw [card_famC (by omega) (Or.inl hX) hu1 hd1 hu2 hd2]

/-- Case of an even left arm: `famC X u u (v + 1) v` with `u ≤ v` has hull area
`(X+1)(v+1) + (X + v + 2) + X(u+1)` cells. -/
lemma famC_hull_even {X u v : ℤ} (hX : 1 ≤ X) (hu : 0 ≤ u) (huv : u ≤ v) :
    volume (convexHull ℝ (tregion (famC X u u (v + 1) v)))
      = ENNReal.ofReal ((((X + 1) * (v + 1) + (X + v + 2) + X * (u + 1) : ℤ) : ℝ) / 2) := by
  set q := pt [(0, 0), (X + 1, 0), (X + 1, v + 1), (X, v + 2), (0, u + 1)] with hq
  have hR := polyCond_of_piece (q := q) (m := 4) (pt [(0, 0), (X + 1, 0), (X + 1, 1), (0, 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hL := polyCond_of_piece (q := q) (m := 4) (pt [(0, 0), (1, 0), (1, u + 1), (0, u + 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hT := polyCond_of_piece (q := q) (m := 4)
    (pt [(X, 0), (X + 1, 0), (X + 1, v + 1), (X, v + 2)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  refine thull_exact _ q 4 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet] <;> nlinarith
  · intro i j h1 h2 h3
    have : i ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> simp [hq, pt, idet] <;> nlinarith
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, Prod.ext_iff] <;> omega
  · intro i hi
    interval_cases i
    · exact up_corner (x := 0) (y := 0)
        (mem_famC.mpr (Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩)) (by simp [hq, pt])
    · exact up_corner (x := X) (y := 0)
        (mem_famC.mpr (Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩)) (by simp [hq, pt])
    · exact up_corner (x := X) (y := v + 1)
        (mem_famC.mpr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, Or.inl ⟨rfl, le_rfl⟩⟩))) (by simp [hq, pt])
    · exact up_corner (x := X) (y := v + 1)
        (mem_famC.mpr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, Or.inl ⟨rfl, le_rfl⟩⟩)))
        (by simp [hq, pt]; ring)
    · rcases (show u = 0 ∨ 1 ≤ u by omega) with h0 | h1
      · exact down_corner (x := 0) (y := 0)
          (mem_famC.mpr (Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩)) (by simp [hq, pt, h0])
      · exact down_corner (x := 0) (y := u)
          (mem_famC.mpr (Or.inr (Or.inl ⟨rfl, h1, Or.inr ⟨rfl, le_rfl⟩⟩))) (by simp [hq, pt])
  · rintro ⟨x, y, o⟩ hc z hz
    rw [mem_famC] at hc
    have hz' := mem_corners hz
    fin_cases o <;> simp at hc hz' <;>
      rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy, hy'⟩ <;>
      rcases hz' with rfl | rfl | rfl
    all_goals first
      | (apply hR; ichk)
      | (apply hL; ichk)
      | (apply hT; ichk)
  · simp [hq, pt, idet, Finset.sum_Ico_succ_top]; ring

/-- Case of an odd left arm: `famC X (u + 1) u v v` with `u + 1 ≤ v` has hull area
`(X+1)(v+1) + (v + 1) + X(u+2)` cells. -/
lemma famC_hull_odd {X u v : ℤ} (hX : 1 ≤ X) (hu : 0 ≤ u) (huv : u + 1 ≤ v) :
    volume (convexHull ℝ (tregion (famC X (u + 1) u v v)))
      = ENNReal.ofReal ((((X + 1) * (v + 1) + (v + 1) + X * (u + 2) : ℤ) : ℝ) / 2) := by
  set q := pt [(0, 0), (X + 1, 0), (X + 1, v + 1), (X, v + 1), (0, u + 2)] with hq
  have hR := polyCond_of_piece (q := q) (m := 4) (pt [(0, 0), (X + 1, 0), (X + 1, 1), (0, 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hL := polyCond_of_piece (q := q) (m := 4) (pt [(0, 0), (1, 0), (1, u + 1), (0, u + 2)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hT := polyCond_of_piece (q := q) (m := 4)
    (pt [(X, 0), (X + 1, 0), (X + 1, v + 1), (X, v + 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  refine thull_exact _ q 4 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet] <;> nlinarith
  · intro i j h1 h2 h3
    have : i ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> simp [hq, pt, idet] <;> nlinarith
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, Prod.ext_iff] <;> omega
  · intro i hi
    interval_cases i
    · exact up_corner (x := 0) (y := 0)
        (mem_famC.mpr (Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩)) (by simp [hq, pt])
    · exact up_corner (x := X) (y := 0)
        (mem_famC.mpr (Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩)) (by simp [hq, pt])
    · exact down_corner (x := X) (y := v)
        (mem_famC.mpr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, Or.inr ⟨rfl, le_rfl⟩⟩))) (by simp [hq, pt])
    · exact down_corner (x := X) (y := v)
        (mem_famC.mpr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, Or.inr ⟨rfl, le_rfl⟩⟩))) (by simp [hq, pt])
    · exact up_corner (x := 0) (y := u + 1)
        (mem_famC.mpr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega, Or.inl ⟨rfl, le_rfl⟩⟩)))
        (by simp [hq, pt]; ring)
  · rintro ⟨x, y, o⟩ hc z hz
    rw [mem_famC] at hc
    have hz' := mem_corners hz
    fin_cases o <;> simp at hc hz' <;>
      rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy, hy'⟩ <;>
      rcases hz' with rfl | rfl | rfl
    all_goals first
      | (apply hR; ichk)
      | (apply hL; ichk)
      | (apply hT; ichk)
  · simp [hq, pt, idet, Finset.sum_Ico_succ_top]; ring


/-- With the extra cell, case of an even left arm: `famC X u u (v + 1) v` with `u ≤ v` has hull area
`(X+1)(v+1) + (X + v + 2) + X(u+1)` cells. -/
lemma famC'_hull_even {X u v : ℤ} (hX : 1 ≤ X) (hu : 0 ≤ u) (huv : u ≤ v) :
    volume (convexHull ℝ (tregion (famC' X u u (v + 1) v)))
      = ENNReal.ofReal ((((X + 1) * (v + 1) + (X + v + 2) + X * (u + 1) + (X + 1) : ℤ) : ℝ) / 2) := by
  set q := pt [(0, 0), (1, -1), (X + 1, 0), (X + 1, v + 1), (X, v + 2), (0, u + 1)] with hq
  have hR := polyCond_of_piece (q := q) (m := 5) (pt [(0, 0), (X + 1, 0), (X + 1, 1), (0, 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hL := polyCond_of_piece (q := q) (m := 5) (pt [(0, 0), (1, 0), (1, u + 1), (0, u + 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hT := polyCond_of_piece (q := q) (m := 5)
    (pt [(X, 0), (X + 1, 0), (X + 1, v + 1), (X, v + 2)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hE := polyCond_of_piece (q := q) (m := 5) (pt [(0, 0), (1, -1), (1, 0)]) 2
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet])
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  refine thull_exact _ q 5 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet] <;> nlinarith
  · intro i j h1 h2 h3
    have : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [hq, pt, idet] <;> nlinarith
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, Prod.ext_iff] <;> omega
  · intro i hi
    interval_cases i
    · exact up_corner (x := 0) (y := 0)
        (mem_famC'_of <| mem_famC.mpr (Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩))
        (by simp [hq, pt])
    · exact down_corner (x := 0) (y := -1) mem_famC'_self (by simp [hq, pt])
    · exact up_corner (x := X) (y := 0)
        (mem_famC'_of <| mem_famC.mpr (Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩))
        (by simp [hq, pt])
    · exact up_corner (x := X) (y := v + 1)
        (mem_famC'_of <| mem_famC.mpr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, Or.inl ⟨rfl, le_rfl⟩⟩))) (by simp [hq, pt])
    · exact up_corner (x := X) (y := v + 1)
        (mem_famC'_of <| mem_famC.mpr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, Or.inl ⟨rfl, le_rfl⟩⟩)))
        (by simp [hq, pt]; ring)
    · rcases (show u = 0 ∨ 1 ≤ u by omega) with h0 | h1
      · exact down_corner (x := 0) (y := 0)
          (mem_famC'_of <| mem_famC.mpr (Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩)) (by simp [hq, pt, h0])
      · exact down_corner (x := 0) (y := u)
          (mem_famC'_of <| mem_famC.mpr (Or.inr (Or.inl ⟨rfl, h1, Or.inr ⟨rfl, le_rfl⟩⟩))) (by simp [hq, pt])
  · rintro ⟨x, y, o⟩ hc z hz
    rcases mem_famC'.mp hc with hc | hc
    · simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      rcases mem_corners hz with ⟨ho, -⟩ | ⟨-, hz'⟩
      · exact absurd ho (by decide)
      · simp at hz'
        rcases hz' with rfl | rfl | rfl <;> apply hE <;> ichk
    rw [mem_famC] at hc
    have hz' := mem_corners hz
    fin_cases o <;> simp at hc hz' <;>
      rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy, hy'⟩ <;>
      rcases hz' with rfl | rfl | rfl
    all_goals first
      | (apply hR; ichk)
      | (apply hL; ichk)
      | (apply hT; ichk)
  · simp [hq, pt, idet, Finset.sum_Ico_succ_top]; ring


/-- With the extra cell, case of an odd left arm: `famC X (u + 1) u v v` with `u + 1 ≤ v` has hull area
`(X+1)(v+1) + (v + 1) + X(u+2)` cells. -/
lemma famC'_hull_odd {X u v : ℤ} (hX : 1 ≤ X) (hu : 0 ≤ u) (huv : u + 1 ≤ v) :
    volume (convexHull ℝ (tregion (famC' X (u + 1) u v v)))
      = ENNReal.ofReal ((((X + 1) * (v + 1) + (v + 1) + X * (u + 2) + (X + 1) : ℤ) : ℝ) / 2) := by
  set q := pt [(0, 0), (1, -1), (X + 1, 0), (X + 1, v + 1), (X, v + 1), (0, u + 2)] with hq
  have hR := polyCond_of_piece (q := q) (m := 5) (pt [(0, 0), (X + 1, 0), (X + 1, 1), (0, 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hL := polyCond_of_piece (q := q) (m := 5) (pt [(0, 0), (1, 0), (1, u + 1), (0, u + 2)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hT := polyCond_of_piece (q := q) (m := 5)
    (pt [(X, 0), (X + 1, 0), (X + 1, v + 1), (X, v + 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> nlinarith)
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  have hE := polyCond_of_piece (q := q) (m := 5) (pt [(0, 0), (1, -1), (1, 0)]) 2
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet])
    (fun i hi => by
      interval_cases i <;> refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
        simp [hq, pt, idet] <;> nlinarith)
  refine thull_exact _ q 5 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet] <;> nlinarith
  · intro i j h1 h2 h3
    have : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [hq, pt, idet] <;> nlinarith
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, Prod.ext_iff] <;> omega
  · intro i hi
    interval_cases i
    · exact up_corner (x := 0) (y := 0)
        (mem_famC'_of <| mem_famC.mpr (Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩))
        (by simp [hq, pt])
    · exact down_corner (x := 0) (y := -1) mem_famC'_self (by simp [hq, pt])
    · exact up_corner (x := X) (y := 0)
        (mem_famC'_of <| mem_famC.mpr (Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩))
        (by simp [hq, pt])
    · exact down_corner (x := X) (y := v)
        (mem_famC'_of <| mem_famC.mpr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, Or.inr ⟨rfl, le_rfl⟩⟩))) (by simp [hq, pt])
    · exact down_corner (x := X) (y := v)
        (mem_famC'_of <| mem_famC.mpr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, Or.inr ⟨rfl, le_rfl⟩⟩))) (by simp [hq, pt])
    · exact up_corner (x := 0) (y := u + 1)
        (mem_famC'_of <| mem_famC.mpr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega, Or.inl ⟨rfl, le_rfl⟩⟩)))
        (by simp [hq, pt]; ring)
  · rintro ⟨x, y, o⟩ hc z hz
    rcases mem_famC'.mp hc with hc | hc
    · simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      rcases mem_corners hz with ⟨ho, -⟩ | ⟨-, hz'⟩
      · exact absurd ho (by decide)
      · simp at hz'
        rcases hz' with rfl | rfl | rfl <;> apply hE <;> ichk
    rw [mem_famC] at hc
    have hz' := mem_corners hz
    fin_cases o <;> simp at hc hz' <;>
      rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy, hy'⟩ <;>
      rcases hz' with rfl | rfl | rfl
    all_goals first
      | (apply hR; ichk)
      | (apply hL; ichk)
      | (apply hT; ichk)
  · simp [hq, pt, idet, Finset.sum_Ico_succ_top]; ring

end Bracket

/-! ### Two rows -/

/-- Up to two rows of cells, each given by an interval of up cells and an interval of down
cells. -/
def quad (a0 b0 a1 b1 c0 d0 c1 d1 : ℤ) : Finset TCell :=
  Finset.Icc a0 b0 ×ˢ (({0} : Finset ℤ) ×ˢ {0}) ∪ Finset.Icc a1 b1 ×ˢ (({0} : Finset ℤ) ×ˢ {1}) ∪
    Finset.Icc c0 d0 ×ˢ (({1} : Finset ℤ) ×ˢ {0}) ∪ Finset.Icc c1 d1 ×ˢ (({1} : Finset ℤ) ×ˢ {1})

section Quad
variable {a0 b0 a1 b1 c0 d0 c1 d1 : ℤ}

lemma mem_quad {c : TCell} : c ∈ quad a0 b0 a1 b1 c0 d0 c1 d1 ↔
    (c.2.1 = 0 ∧ c.2.2 = 0 ∧ a0 ≤ c.1 ∧ c.1 ≤ b0) ∨ (c.2.1 = 0 ∧ c.2.2 = 1 ∧ a1 ≤ c.1 ∧ c.1 ≤ b1) ∨
    (c.2.1 = 1 ∧ c.2.2 = 0 ∧ c0 ≤ c.1 ∧ c.1 ≤ d0) ∨
    (c.2.1 = 1 ∧ c.2.2 = 1 ∧ c1 ≤ c.1 ∧ c.1 ≤ d1) := by
  obtain ⟨x, y, o⟩ := c
  simp only [quad, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
  tauto

lemma card_quad : ((quad a0 b0 a1 b1 c0 d0 c1 d1).card : ℤ) =
    ((b0 + 1 - a0).toNat + (b1 + 1 - a1).toNat + (d0 + 1 - c0).toNat + (d1 + 1 - c1).toNat : ℕ) := by
  have dj : ∀ A B : Finset TCell, (∀ c ∈ A, c ∈ B → False) → Disjoint A B :=
    fun A B h => Finset.disjoint_left.mpr fun {a} ha hb => h a ha hb
  rw [quad, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Int.card_Icc, Finset.card_singleton, mul_one]
  all_goals
    apply dj
    rintro ⟨x, y, o⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_Icc] at h1 h2
    omega

end Quad

lemma adj_right (x y : ℤ) : iamondGraph.Adj ((x, y, 1) : TCell) (x + 1, y, 0) := by
  simpa using (adj_left (x + 1) y).symm

/-- Checks a cell corner against a polygon whose edges are linear in the parameters. -/
macro "zchk" : tactic => `(tactic| (apply polyCond_of_IPoly; refine ⟨?_, fun j hj => ?_⟩ <;>
  (try interval_cases j) <;> simp [pt, idet] <;> (try ring_nf) <;> (first | omega | nlinarith)))

/-- The parallelogram of `2X + 2` cells has hull area `2X + 2`. -/
lemma strip_even {X : ℤ} (hX : 0 ≤ X) :
    volume (convexHull ℝ (tregion (famC X 0 0 0 0)))
      = ENNReal.ofReal ((((2 * X + 2) : ℤ) : ℝ) / 2) := by
  set q := pt [(0, 0), (X + 1, 0), (X + 1, 1), (0, 1)] with hq
  have hr : ∀ x, 0 ≤ x → x ≤ X → ∀ o, ((x, 0, o) : TCell) ∈ famC X 0 0 0 0 :=
    fun x h1 h2 o => mem_famC.mpr (Or.inl ⟨rfl, h1, h2⟩)
  refine thull_exact _ q 3 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet] <;> nlinarith
  · intro i j h1 h2 h3
    have : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> simp [hq, pt, idet] <;> nlinarith
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, Prod.ext_iff] <;> omega
  · intro i hi
    interval_cases i
    · exact up_corner (x := 0) (y := 0) (hr 0 le_rfl hX 0) (by simp [hq, pt])
    · exact up_corner (x := X) (y := 0) (hr X hX le_rfl 0) (by simp [hq, pt])
    · exact down_corner (x := X) (y := 0) (hr X hX le_rfl 1) (by simp [hq, pt])
    · exact up_corner (x := 0) (y := 0) (hr 0 le_rfl hX 0) (by simp [hq, pt])
  · simp only [hq]
    rintro ⟨x, y, o⟩ hc z hz
    rw [mem_famC] at hc
    have hz' := mem_corners hz
    obtain rfl : y = 0 := by simp at hc; omega
    have hx : 0 ≤ x ∧ x ≤ X := by simp at hc; omega
    fin_cases o <;> simp at hz' <;> rcases hz' with rfl | rfl | rfl <;> zchk
  · simp [hq, pt, idet, Finset.sum_Ico_succ_top]; ring

/-- The parallelogram with one more cell at its right end. -/
def stripO (X : ℤ) : Finset TCell := insert (X + 1, 0, 0) (famC X 0 0 0 0)

lemma mem_stripO {X : ℤ} {c : TCell} :
    c ∈ stripO X ↔ c = (X + 1, 0, 0) ∨ c ∈ famC X 0 0 0 0 := Finset.mem_insert

lemma stripO_polyiamond {X : ℤ} (hX : 0 ≤ X) : IsPolyiamond (stripO X) := by
  refine polyiamond_of_descent _ (mem_stripO.mpr (Or.inr (famC_root hX))) phiC ?_
  intro c hc hne
  rcases mem_stripO.mp hc with rfl | hc
  · refine ⟨(X, 0, 1), mem_stripO.mpr (Or.inr (mem_famC.mpr (Or.inl ⟨rfl, hX, le_rfl⟩))),
      by simpa using adj_left (X + 1) 0, ?_⟩
    simp [phiC]; omega
  · obtain ⟨d, hd, had, hlt⟩ := famC_step hX le_rfl (by omega) le_rfl (by omega) c hc hne
    exact ⟨d, mem_stripO.mpr (Or.inr hd), had, hlt⟩

lemma card_stripO {X : ℤ} (hX : 0 ≤ X) : ((stripO X).card : ℤ) = 2 * X + 3 := by
  rw [stripO, Finset.card_insert_of_notMem (fun h => by rw [mem_famC] at h; simp at h)]
  push_cast; rw [card_famC hX (Or.inr ⟨rfl, rfl⟩) le_rfl le_rfl le_rfl le_rfl]; ring

lemma strip_odd {X : ℤ} (hX : 0 ≤ X) :
    volume (convexHull ℝ (tregion (stripO X)))
      = ENNReal.ofReal ((((2 * X + 3) : ℤ) : ℝ) / 2) := by
  set q := pt [(0, 0), (X + 2, 0), (X + 1, 1), (0, 1)] with hq
  have hr : ∀ x, 0 ≤ x → x ≤ X → ∀ o, ((x, 0, o) : TCell) ∈ stripO X :=
    fun x h1 h2 o => mem_stripO.mpr (Or.inr (mem_famC.mpr (Or.inl ⟨rfl, h1, h2⟩)))
  refine thull_exact _ q 3 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet] <;> nlinarith
  · intro i j h1 h2 h3
    have : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> simp [hq, pt, idet] <;> nlinarith
  · intro i h1 h2; interval_cases i <;> simp [hq, pt, Prod.ext_iff] <;> omega
  · intro i hi
    interval_cases i
    · exact up_corner (x := 0) (y := 0) (hr 0 le_rfl hX 0) (by simp [hq, pt])
    · exact up_corner (x := X + 1) (y := 0) (mem_stripO.mpr (Or.inl rfl))
        (by simp [hq, pt] <;> ring)
    · exact down_corner (x := X) (y := 0) (hr X hX le_rfl 1) (by simp [hq, pt])
    · exact up_corner (x := 0) (y := 0) (hr 0 le_rfl hX 0) (by simp [hq, pt])
  · simp only [hq]
    rintro ⟨x, y, o⟩ hc z hz
    have hz' := mem_corners hz
    rcases mem_stripO.mp hc with hc | hc
    · simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      simp at hz'
      rcases hz' with rfl | rfl | rfl <;> zchk
    rw [mem_famC] at hc
    obtain rfl : y = 0 := by simp at hc; omega
    have hx : 0 ≤ x ∧ x ≤ X := by simp at hc; omega
    fin_cases o <;> simp at hz' <;> rcases hz' with rfl | rfl | rfl <;> zchk
  · simp [hq, pt, idet, Finset.sum_Ico_succ_top]; ring

section QuadConn
variable {a0 b0 a1 b1 c0 d0 c1 d1 : ℤ}

lemma quad_polyiamond {r : TCell} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hr : r ∈ quad a0 b0 a1 b1 c0 d0 c1 d1)
    (h1 : ∀ x, a0 ≤ x → x ≤ b0 → ((x, 0, 0) : TCell) ≠ r → a1 ≤ x - 1 ∧ x - 1 ≤ b1)
    (h2 : ∀ x, a1 ≤ x → x ≤ b1 → ((x, 0, 1) : TCell) ≠ r → a0 ≤ x ∧ x ≤ b0)
    (h3 : ∀ x, c0 ≤ x → x ≤ d0 → a1 ≤ x ∧ x ≤ b1)
    (h4 : ∀ x, c1 ≤ x → x ≤ d1 → c0 ≤ x + 1 ∧ x + 1 ≤ d0) :
    IsPolyiamond (quad a0 b0 a1 b1 c0 d0 c1 d1) := by
  refine polyiamond_of_descent _ hr phiC ?_
  rintro ⟨x, y, o⟩ hc hne
  rw [mem_quad] at hc
  simp only at hc
  rcases hc with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩
  · obtain ⟨h, h'⟩ := h1 x hx.1 hx.2 hne
    exact ⟨(x - 1, 0, 1), mem_quad.mpr (Or.inr (Or.inl ⟨rfl, rfl, h, h'⟩)), adj_left x 0,
      by simp [phiC]; omega⟩
  · obtain ⟨h, h'⟩ := h2 x hx.1 hx.2 hne
    exact ⟨(x, 0, 0), mem_quad.mpr (Or.inl ⟨rfl, rfl, h, h'⟩), (adj_same x 0).symm,
      by simp [phiC]; omega⟩
  · obtain ⟨h, h'⟩ := h3 x hx.1 hx.2
    exact ⟨(x, 0, 1), mem_quad.mpr (Or.inr (Or.inl ⟨rfl, rfl, h, h'⟩)),
      by simpa using adj_below x 1, by simp [phiC]; omega⟩
  · obtain ⟨h, h'⟩ := h4 x hx.1 hx.2
    exact ⟨(x + 1, 1, 0), mem_quad.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h, h'⟩))),
      adj_right x 1, by simp [phiC]; omega⟩

end QuadConn

/-- The single cell. -/
lemma single_cell : IsPolyiamond (quad 0 0 0 (-1) 1 0 1 0) ∧
    (quad 0 0 0 (-1) 1 0 1 0).card = 1 ∧
    volume (convexHull ℝ (tregion (quad 0 0 0 (-1) 1 0 1 0)))
      = ENNReal.ofReal (((1 : ℤ) : ℝ) / 2) := by
  have hr : ((0, 0, 0) : TCell) ∈ quad 0 0 0 (-1) 1 0 1 0 := mem_quad.mpr (Or.inl ⟨rfl, rfl, le_rfl, le_rfl⟩)
  refine ⟨quad_polyiamond le_rfl le_rfl hr (fun x h h' hne => absurd (by rw [show x = 0 by omega]) hne)
    (fun x h h' _ => by omega) (fun x h h' => by omega) (fun x h h' => by omega), ?_, ?_⟩
  · have := card_quad (a0 := 0) (b0 := 0) (a1 := 0) (b1 := -1) (c0 := 1) (d0 := 0) (c1 := 1)
      (d1 := 0)
    norm_num at this; exact_mod_cast this
  · set q := pt [(0, 0), (1, 0), (0, 1)] with hq
    refine thull_exact _ q 2 le_rfl ?_ ?_ ?_ ?_ ?_ _ ?_
    · intro i h1 h2; interval_cases i; simp [hq, pt, idet]
    · intro i j h1 h2 h3
      have : i ≤ 1 := by omega
      interval_cases i; interval_cases j; simp [hq, pt, idet]
    · intro i h1 h2; interval_cases i <;> simp [hq, pt]
    · intro i hi; interval_cases i <;> exact up_corner (x := 0) (y := 0) hr (by simp [hq, pt])
    · simp only [hq]
      rintro ⟨x, y, o⟩ hc z hz
      have hz' := mem_corners hz
      rw [mem_quad] at hc
      simp only at hc
      rcases hc with ⟨rfl, rfl, hx⟩ | ⟨-, -, hx⟩ | ⟨-, -, hx⟩ | ⟨-, -, hx⟩
      · obtain rfl : x = 0 := by omega
        simp at hz'
        rcases hz' with rfl | rfl | rfl <;> zchk
      all_goals omega
    · simp [hq, pt, idet, Finset.sum_Ico_succ_top]

/-- Two rows with hull area one more than the number of cells, `4a + 2` cells. -/
lemma famE_hull {a : ℤ} (ha : 1 ≤ a) : IsPolyiamond (quad 0 a 0 a 1 a 0 (a - 1)) ∧
    ((quad 0 a 0 a 1 a 0 (a - 1)).card : ℤ) = 4 * a + 2 ∧
    volume (convexHull ℝ (tregion (quad 0 a 0 a 1 a 0 (a - 1))))
      = ENNReal.ofReal ((((4 * a + 3) : ℤ) : ℝ) / 2) := by
  have hm : ∀ {x y : ℤ} {o : Fin 2}, ((x, y, o) : TCell) ∈ quad 0 a 0 a 1 a 0 (a - 1) ↔ _ :=
    fun {x y o} => mem_quad (c := (x, y, o))
  have hr : ((0, 0, 0) : TCell) ∈ quad 0 a 0 a 1 a 0 (a - 1) :=
    mem_quad.mpr (Or.inl ⟨rfl, rfl, le_rfl, by omega⟩)
  refine ⟨quad_polyiamond le_rfl le_rfl hr (fun x h h' hne => ?_) (fun x h h' _ => ⟨h, h'⟩)
    (fun x h h' => ⟨by omega, h'⟩) (fun x h h' => ⟨by omega, by omega⟩), ?_, ?_⟩
  · have : x ≠ 0 := fun e => hne (by rw [e])
    omega
  · rw [card_quad]; push_cast; omega
  · set q := pt [(0, 0), (a + 1, 0), (a + 1, 1), (a, 2), (0, 2)] with hq
    refine thull_exact _ q 4 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
    · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet] <;> nlinarith
    · intro i j h1 h2 h3
      have : i ≤ 3 := by omega
      interval_cases i <;> interval_cases j <;> simp [hq, pt, idet] <;> nlinarith
    · intro i h1 h2; interval_cases i <;> simp [hq, pt, Prod.ext_iff] <;> omega
    · intro i hi
      interval_cases i
      · exact up_corner (x := 0) (y := 0) hr (by simp [hq, pt])
      · exact up_corner (x := a) (y := 0) (hm.mpr (Or.inl ⟨rfl, rfl, by omega, le_rfl⟩))
          (by simp [hq, pt])
      · exact down_corner (x := a) (y := 0)
          (hm.mpr (Or.inr (Or.inl ⟨rfl, rfl, by omega, le_rfl⟩))) (by simp [hq, pt])
      · exact up_corner (x := a) (y := 1)
          (hm.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha, le_rfl⟩)))) (by simp [hq, pt] <;> ring)
      · exact down_corner (x := 0) (y := 1)
          (hm.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, le_rfl, by omega⟩)))) (by simp [hq, pt] <;> ring)
    · simp only [hq]
      rintro ⟨x, y, o⟩ hc z hz
      have hz' := mem_corners hz
      rw [mem_quad] at hc
      simp only at hc
      rcases hc with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ <;>
        simp at hz' <;> rcases hz' with rfl | rfl | rfl <;> zchk
    · simp [hq, pt, idet, Finset.sum_Ico_succ_top]; ring

/-- Two rows with hull area one more than the number of cells, `4a` cells. -/
lemma famE'_hull {a : ℤ} (ha : 1 ≤ a) : IsPolyiamond (quad 1 a 0 a 1 a 1 (a - 1)) ∧
    ((quad 1 a 0 a 1 a 1 (a - 1)).card : ℤ) = 4 * a ∧
    volume (convexHull ℝ (tregion (quad 1 a 0 a 1 a 1 (a - 1))))
      = ENNReal.ofReal ((((4 * a + 1) : ℤ) : ℝ) / 2) := by
  have hm : ∀ {x y : ℤ} {o : Fin 2}, ((x, y, o) : TCell) ∈ quad 1 a 0 a 1 a 1 (a - 1) ↔ _ :=
    fun {x y o} => mem_quad (c := (x, y, o))
  have hr : ((0, 0, 1) : TCell) ∈ quad 1 a 0 a 1 a 1 (a - 1) :=
    mem_quad.mpr (Or.inr (Or.inl ⟨rfl, rfl, le_rfl, by omega⟩))
  refine ⟨quad_polyiamond (by norm_num) le_rfl hr (fun x h h' _ => ⟨by omega, by omega⟩)
    (fun x h h' hne => ?_)
    (fun x h h' => ⟨by omega, h'⟩) (fun x h h' => ⟨by omega, by omega⟩), ?_, ?_⟩
  · have : x ≠ 0 := fun e => hne (by rw [e])
    omega
  · rw [card_quad]; push_cast; omega
  rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha2
  · set q := pt [(0, 1), (1, 0), (2, 0), (2, 1), (1, 2)] with hq
    refine thull_exact _ q 4 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
    · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet]
    · intro i j h1 h2 h3
      have : i ≤ 3 := by omega
      interval_cases i <;> interval_cases j <;> simp [hq, pt, idet]
    · intro i h1 h2; interval_cases i <;> simp [hq, pt]
    · intro i hi
      interval_cases i
      · exact down_corner (x := 0) (y := 0) hr (by simp [hq, pt])
      · exact down_corner (x := 0) (y := 0) hr (by simp [hq, pt])
      · exact up_corner (x := 1) (y := 0) (hm.mpr (Or.inl ⟨rfl, rfl, le_rfl, le_rfl⟩))
          (by simp [hq, pt] <;> norm_num)
      · exact down_corner (x := 1) (y := 0)
          (hm.mpr (Or.inr (Or.inl ⟨rfl, rfl, by norm_num, le_rfl⟩))) (by simp [hq, pt] <;> norm_num)
      · exact up_corner (x := 1) (y := 1)
          (hm.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, le_rfl, le_rfl⟩)))) (by simp [hq, pt] <;> norm_num)
    · simp only [hq]
      rintro ⟨x, y, o⟩ hc z hz
      have hz' := mem_corners hz
      rw [mem_quad] at hc
      simp only at hc
      rcases hc with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ <;>
        simp at hz' <;> rcases hz' with rfl | rfl | rfl <;> zchk
    · simp [hq, pt, idet, Finset.sum_Ico_succ_top]
  · set q := pt [(0, 1), (1, 0), (a + 1, 0), (a + 1, 1), (a, 2), (1, 2)] with hq
    refine thull_exact _ q 5 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
    · intro i h1 h2; interval_cases i <;> simp [hq, pt, idet] <;> nlinarith
    · intro i j h1 h2 h3
      have : i ≤ 4 := by omega
      interval_cases i <;> interval_cases j <;> simp [hq, pt, idet] <;> nlinarith
    · intro i h1 h2; interval_cases i <;> simp [hq, pt, Prod.ext_iff] <;> omega
    · intro i hi
      interval_cases i
      · exact down_corner (x := 0) (y := 0) hr (by simp [hq, pt])
      · exact down_corner (x := 0) (y := 0) hr (by simp [hq, pt])
      · exact up_corner (x := a) (y := 0) (hm.mpr (Or.inl ⟨rfl, rfl, by omega, le_rfl⟩))
          (by simp [hq, pt])
      · exact down_corner (x := a) (y := 0)
          (hm.mpr (Or.inr (Or.inl ⟨rfl, rfl, by omega, le_rfl⟩))) (by simp [hq, pt])
      · exact up_corner (x := a) (y := 1)
          (hm.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha, le_rfl⟩)))) (by simp [hq, pt] <;> ring)
      · exact up_corner (x := 1) (y := 1)
          (hm.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, le_rfl, ha⟩)))) (by simp [hq, pt] <;> ring)
    · simp only [hq]
      rintro ⟨x, y, o⟩ hc z hz
      have hz' := mem_corners hz
      rw [mem_quad] at hc
      simp only at hc
      rcases hc with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ <;>
        simp at hz' <;> rcases hz' with rfl | rfl | rfl <;> zchk
    · simp [hq, pt, idet, Finset.sum_Ico_succ_top]; ring

/-! ### The bracket in natural parameters -/

lemma vol_nat {S : Finset TCell} {V : ℤ} (h : volume (convexHull ℝ (tregion S))
    = ENNReal.ofReal ((V : ℝ) / 2)) (N : ℕ) (hN : V = N) :
    volume (convexHull ℝ (tregion S)) = ENNReal.ofReal ((N : ℝ) / 2) := by
  rw [h, hN, Int.cast_natCast]

/-- For `0 ≤ j ≤ k` the bracket with arms of `j` and `2k + 1 - j` cells has `2X + 2k + 3` cells
and hull area `X(k + 1) - j` above that. -/
lemma bracket (X k j e : ℕ) (hX : 1 ≤ X) (hj : j ≤ k) (hej : e + j = X * (k + 1)) :
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = 2 * X + 2 * k + 3 ∧
      volume (convexHull ℝ (tregion S)) = ENNReal.ofReal (((2 * X + 2 * k + 3 + e : ℕ) : ℝ) / 2) := by
  have hz : (e : ℤ) + j = X * (k + 1) := by exact_mod_cast hej
  have hX' : (1 : ℤ) ≤ X := by exact_mod_cast hX
  rcases Nat.even_or_odd' j with ⟨u, rfl | rfl⟩
  · obtain ⟨v, rfl⟩ : ∃ v, k = u + v := ⟨k - u, by omega⟩
    refine ⟨famC X u u (v + 1) v, famC_polyiamond (by omega) le_rfl (by omega) (by omega) le_rfl,
      ?_, vol_nat (famC_hull_even hX' (by positivity) (by omega)) _ ?_⟩
    · have h := card_famC (X := X) (u1 := u) (d1 := u) (u2 := v + 1) (d2 := v) (by omega)
        (Or.inl hX') (by positivity) (by positivity) (by positivity) (by positivity)
      omega
    · push_cast at hz ⊢; linear_combination -hz
  · obtain ⟨v, rfl⟩ : ∃ v, k = u + v := ⟨k - u, by omega⟩
    refine ⟨famC X (u + 1) u v v, famC_polyiamond (by omega) (by omega) le_rfl le_rfl (by omega),
      ?_, vol_nat (famC_hull_odd hX' (by positivity) (by omega)) _ ?_⟩
    · have h := card_famC (X := X) (u1 := u + 1) (d1 := u) (u2 := v) (d2 := v) (by omega)
        (Or.inl hX') (by positivity) (by positivity) (by positivity) (by positivity)
      omega
    · push_cast at hz ⊢; linear_combination -hz

/-- The bracket with the extra cell: `2X + 2k + 4` cells and excess `X(k + 2) - j`. -/
lemma bracket' (X k j e : ℕ) (hX : 1 ≤ X) (hj : j ≤ k) (hej : e + j = X * (k + 2)) :
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = 2 * X + 2 * k + 4 ∧
      volume (convexHull ℝ (tregion S)) = ENNReal.ofReal (((2 * X + 2 * k + 4 + e : ℕ) : ℝ) / 2) := by
  have hz : (e : ℤ) + j = X * (k + 2) := by exact_mod_cast hej
  have hX' : (1 : ℤ) ≤ X := by exact_mod_cast hX
  rcases Nat.even_or_odd' j with ⟨u, rfl | rfl⟩
  · obtain ⟨v, rfl⟩ : ∃ v, k = u + v := ⟨k - u, by omega⟩
    refine ⟨famC' X u u (v + 1) v, famC'_polyiamond (by omega) le_rfl (by omega) (by omega) le_rfl,
      ?_, vol_nat (famC'_hull_even hX' (by positivity) (by omega)) _ ?_⟩
    · have h := card_famC' (X := X) (u1 := u) (d1 := u) (u2 := v + 1) (d2 := v) hX'
        (by positivity) (by positivity) (by positivity) (by positivity)
      omega
    · push_cast at hz ⊢; linear_combination -hz
  · obtain ⟨v, rfl⟩ : ∃ v, k = u + v := ⟨k - u, by omega⟩
    refine ⟨famC' X (u + 1) u v v, famC'_polyiamond (by omega) (by omega) le_rfl le_rfl (by omega),
      ?_, vol_nat (famC'_hull_odd hX' (by positivity) (by omega)) _ ?_⟩
    · have h := card_famC' (X := X) (u1 := u + 1) (d1 := u) (u2 := v) (d2 := v) hX'
        (by positivity) (by positivity) (by positivity) (by positivity)
      omega
    · push_cast at hz ⊢; linear_combination -hz

/-! ### Covering the lower band -/

lemma cover_odd (s e : ℕ) (he : 1 ≤ e) (hB : e ≤ (s + 1) / 2 * (s + 1 - (s + 1) / 2)) :
    ∃ X k j, 1 ≤ X ∧ j ≤ k ∧ X + k = s ∧ e + j = X * (k + 1) := by
  classical
  have hex : ∃ X, e ≤ X * (s + 1 - X) := ⟨_, hB⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ (s + 1) / 2 := Nat.find_min' hex hB
  have hmin : ∀ m < Nat.find hex, ¬ e ≤ m * (s + 1 - m) := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = X at hspec hle hmin
  have hX1 : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; simp at hspec; omega
    · exact h
  have hXs : X ≤ s := by omega
  obtain ⟨k, rfl⟩ : ∃ k, s = X + k := ⟨s - X, by omega⟩
  obtain ⟨X', rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
  have h1 : e ≤ (X' + 1) * (k + 1) := by
    rw [show X' + 1 + k + 1 - (X' + 1) = k + 1 by omega] at hspec; exact hspec
  have h2 : X' * (k + 2) < e := by
    have := hmin X' (by omega)
    rw [show X' + 1 + k + 1 - X' = k + 2 by omega] at this; omega
  have hP : (X' + 1) * (k + 1) = X' * (k + 1) + k + 1 := by ring
  have hQ : X' * (k + 2) = X' * (k + 1) + X' := by ring
  refine ⟨X' + 1, k, (X' + 1) * (k + 1) - e, hX1, ?_, rfl, ?_⟩ <;> omega

lemma cover_even (s e : ℕ) (he : 2 ≤ e) (hB : e ≤ (s + 2) / 2 * (s + 2 - (s + 2) / 2)) :
    ∃ X k j, 1 ≤ X ∧ j ≤ k ∧ X + k = s ∧ e + j = X * (k + 2) := by
  classical
  have hex : ∃ X, e ≤ X * (s + 2 - X) := ⟨_, hB⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ (s + 2) / 2 := Nat.find_min' hex hB
  have hmin : ∀ m < Nat.find hex, ¬ e ≤ m * (s + 2 - m) := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = X at hspec hle hmin
  have hX1 : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; simp at hspec; omega
    · exact h
  have hXs : X ≤ s := by
    rcases (show s = 0 ∨ 1 ≤ s by omega) with rfl | hs
    · norm_num at hB; omega
    · omega
  obtain ⟨k, rfl⟩ : ∃ k, s = X + k := ⟨s - X, by omega⟩
  obtain ⟨X', rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
  have h1 : e ≤ (X' + 1) * (k + 2) := by
    rw [show X' + 1 + k + 2 - (X' + 1) = k + 2 by omega] at hspec; exact hspec
  have h2 : X' * (k + 3) < e := by
    have := hmin X' (by omega)
    rw [show X' + 1 + k + 2 - X' = k + 3 by omega] at this; omega
  have hP : (X' + 1) * (k + 2) = X' * (k + 2) + k + 2 := by ring
  have hQ : X' * (k + 3) = X' * (k + 2) + X' := by ring
  have hh : X' * (k + 2) + 2 ≤ e := by
    rcases Nat.eq_zero_or_pos X' with h0 | h0
    · subst h0; simp; omega
    · omega
  refine ⟨X' + 1, k, (X' + 1) * (k + 2) - e, hX1, ?_, rfl, ?_⟩ <;> omega

/-- **The lower band of item 10.** For `n ≥ 1`, `h = ⌊n/2⌋` and every `e ≤ ⌊h/2⌋ ⌈h/2⌉` some
polyiamond with `n` cells has hull area exactly `n + e` cells (Lebesgue measure `(n + e)/2` in
lattice coordinates, where a cell has measure `1/2`). -/
theorem low_band (n e : ℕ) (hn : 1 ≤ n) (he : e ≤ n / 2 / 2 * (n / 2 - n / 2 / 2)) :
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = n ∧
      volume (convexHull ℝ (tregion S)) = ENNReal.ofReal (((n + e : ℕ) : ℝ) / 2) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- even n = 2m
    rcases (show e = 0 ∨ e = 1 ∨ 2 ≤ e by omega) with rfl | rfl | he2
    · refine ⟨famC (m - 1 : ℕ) 0 0 0 0, famC_polyiamond (by positivity) le_rfl (by norm_num)
        le_rfl (by norm_num), ?_, vol_nat (strip_even (by positivity)) _ ?_⟩
      · have h := card_famC (X := ((m - 1 : ℕ) : ℤ)) (u1 := 0) (d1 := 0) (u2 := 0) (d2 := 0)
          (by positivity) (Or.inr ⟨rfl, rfl⟩) le_rfl le_rfl le_rfl le_rfl
        omega
      · push_cast; omega
    · -- 2m = 4a + 2 or 4a with a ≥ 1
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · interval_cases m <;> simp at he
        · exact h
      rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
      · obtain ⟨h1, h2, h3⟩ := famE'_hull (a := (a : ℤ)) (by omega)
        exact ⟨_, h1, by omega, vol_nat h3 _ (by push_cast; ring)⟩
      · obtain ⟨h1, h2, h3⟩ := famE_hull (a := (a : ℤ)) (by omega)
        exact ⟨_, h1, by omega, vol_nat h3 _ (by push_cast; ring)⟩
    · have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · interval_cases m <;> simp at he <;> omega
        · exact h
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
      have hB : e ≤ (s + 2) / 2 * (s + 2 - (s + 2) / 2) := by
        rwa [show 2 * (s + 2) / 2 = s + 2 by omega] at he
      obtain ⟨X, k, j, hX, hj, rfl, hej⟩ := cover_even s e he2 hB
      obtain ⟨S, h1, h2, h3⟩ := bracket' X k j e hX hj hej
      exact ⟨S, h1, by omega, by rw [h3]; congr 3; omega⟩
  · -- odd n = 2m + 1
    rcases (show e = 0 ∨ 1 ≤ e by omega) with rfl | he1
    · rcases (show m = 0 ∨ 1 ≤ m by omega) with rfl | hm
      · obtain ⟨h1, h2, h3⟩ := single_cell
        exact ⟨_, h1, h2, vol_nat h3 _ (by norm_num)⟩
      · refine ⟨stripO (m - 1 : ℕ), stripO_polyiamond (by positivity), ?_,
          vol_nat (strip_odd (by positivity)) _ ?_⟩
        · have h := card_stripO (X := ((m - 1 : ℕ) : ℤ)) (by positivity)
          omega
        · push_cast; omega
    · have hm1 : 1 ≤ m := by
        rcases Nat.lt_or_ge m 1 with h | h
        · interval_cases m; simp at he; omega
        · exact h
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
      have hB : e ≤ (s + 1) / 2 * (s + 1 - (s + 1) / 2) := by
        rwa [show (2 * (s + 1) + 1) / 2 = s + 1 by omega] at he
      obtain ⟨X, k, j, hX, hj, rfl, hej⟩ := cover_odd s e he1 hB
      obtain ⟨S, h1, h2, h3⟩ := bracket X k j e hX hj hej
      exact ⟨S, h1, by omega, by rw [h3]; congr 3; omega⟩

end DiscreteGeometry.Item10
