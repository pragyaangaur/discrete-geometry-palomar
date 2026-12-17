module

public import DiscreteGeometry.Item10Low

@[expose] public section

/-!
# Item 10: hull areas of polyiamonds, the upper band

The family `famH p U V W` is a bar of `2p + 2` cells from the up cell `(0, 0, 0)` to the down
cell `(p, 0, 1)`, with three straight arms: `2U` cells down from the left end, `2V + 1` cells up
from the right end and `2W` cells from the right end in the direction `(1, -1)`. The family
`famH'` adds the down cell `(-1, 0, 1)` at the left end. With `P = U + V`, `Q = W` and `S = P + Q`
and `U ≤ W`, `W ≥ 1`:

* `famH` has `2p + 2S + 3` cells and hull area `n + p(S + 1) + PQ + Q - U`;
* `famH'` has `2p + 2S + 4` cells and hull area `n + p(S + 1) + PQ + S + 1 - U`.

Moving the cells of the left arm to the arm at the top lowers the area by one for each two cells,
which gives intervals of excesses, and the intervals for consecutive `S` overlap.
-/

namespace DiscreteGeometry.Item10

open HullPlane DiscreteGeometry.Item26 MeasureTheory

/-! ### The family -/

/-- The left arm: `(0, y, o)` for `-U ≤ y ≤ -1`. -/
def uArm (U : ℤ) : Finset TCell := ({0} : Finset ℤ) ×ˢ (Finset.Icc (-U) (-1) ×ˢ Finset.univ)

/-- The arm in the direction `(1, -1)` from the right end: up cells `(x, p + 1 - x)` and down
cells `(x, p - x)` for `p + 1 ≤ x ≤ p + W`. -/
def wArm (p W : ℤ) : Finset TCell :=
  (Finset.Icc (p + 1) (p + W)).image (fun x => (x, p + 1 - x, (0 : Fin 2))) ∪
    (Finset.Icc (p + 1) (p + W)).image (fun x => (x, p - x, (1 : Fin 2)))

/-- The bar with three arms. -/
def famH (p U V W : ℤ) : Finset TCell := rowF p ∪ uArm U ∪ armF p (V + 1) V ∪ wArm p W

/-- The same with one more cell at the left end. -/
def famH' (p U V W : ℤ) : Finset TCell := insert (-1, 0, 1) (famH p U V W)

lemma mem_wArm {p W : ℤ} {c : TCell} : c ∈ wArm p W ↔ p + 1 ≤ c.1 ∧ c.1 ≤ p + W ∧
    ((c.2.2 = 0 ∧ c.2.1 = p + 1 - c.1) ∨ (c.2.2 = 1 ∧ c.2.1 = p - c.1)) := by
  obtain ⟨x, y, o⟩ := c
  simp only [wArm, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro (⟨x', ⟨h1, h2⟩, rfl, rfl, rfl⟩ | ⟨x', ⟨h1, h2⟩, rfl, rfl, rfl⟩)
    · exact ⟨h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨h1, h2, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl, rfl, rfl⟩
    · exact Or.inr ⟨x, ⟨h1, h2⟩, rfl, rfl, rfl⟩

lemma mem_rowF {p : ℤ} {c : TCell} : c ∈ rowF p ↔ c.2.1 = 0 ∧ 0 ≤ c.1 ∧ c.1 ≤ p := by
  obtain ⟨x, y, o⟩ := c
  simp only [rowF, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_univ,
    and_true]
  tauto

lemma mem_uArm {U : ℤ} {c : TCell} : c ∈ uArm U ↔ c.1 = 0 ∧ -U ≤ c.2.1 ∧ c.2.1 ≤ -1 := by
  obtain ⟨x, y, o⟩ := c
  simp only [uArm, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_univ,
    and_true]

lemma mem_armF {p V : ℤ} {c : TCell} : c ∈ armF p (V + 1) V ↔
    c.1 = p ∧ 1 ≤ c.2.1 ∧ ((c.2.2 = 0 ∧ c.2.1 ≤ V + 1) ∨ (c.2.2 = 1 ∧ c.2.1 ≤ V)) := by
  obtain ⟨x, y, o⟩ := c
  simp only [armF, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro (⟨h1, ⟨h2, h3⟩, h4⟩ | ⟨h1, ⟨h2, h3⟩, h4⟩)
    · exact ⟨h1, h2, Or.inl ⟨h4, h3⟩⟩
    · exact ⟨h1, h2, Or.inr ⟨h4, h3⟩⟩
  · rintro ⟨h1, h2, ⟨h4, h3⟩ | ⟨h4, h3⟩⟩
    · exact Or.inl ⟨h1, ⟨h2, h3⟩, h4⟩
    · exact Or.inr ⟨h1, ⟨h2, h3⟩, h4⟩

lemma mem_famH {p U V W : ℤ} {c : TCell} : c ∈ famH p U V W ↔
    (c.2.1 = 0 ∧ 0 ≤ c.1 ∧ c.1 ≤ p) ∨
    (c.1 = 0 ∧ -U ≤ c.2.1 ∧ c.2.1 ≤ -1) ∨
    (c.1 = p ∧ 1 ≤ c.2.1 ∧ ((c.2.2 = 0 ∧ c.2.1 ≤ V + 1) ∨ (c.2.2 = 1 ∧ c.2.1 ≤ V))) ∨
    (p + 1 ≤ c.1 ∧ c.1 ≤ p + W ∧
      ((c.2.2 = 0 ∧ c.2.1 = p + 1 - c.1) ∨ (c.2.2 = 1 ∧ c.2.1 = p - c.1))) := by
  rw [famH, Finset.mem_union, Finset.mem_union, Finset.mem_union, mem_wArm, mem_rowF, mem_uArm,
    mem_armF]
  simp only [or_assoc]

section Fam
variable {p U V W : ℤ}

lemma card_famH (hp : 0 ≤ p) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) :
    ((famH p U V W).card : ℤ) = 2 * p + 2 * (U + V + W) + 3 := by
  have dj : ∀ A B : Finset TCell, (∀ c ∈ A, c ∈ B → False) → Disjoint A B :=
    fun A B h => Finset.disjoint_left.mpr fun {a} ha hb => h a ha hb
  have cw : ((wArm p W).card : ℤ) = 2 * W := by
    rw [wArm, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
      (fun a b h => by simpa using congrArg Prod.fst h), Finset.card_image_of_injective _
      (fun a b h => by simpa using congrArg Prod.fst h)]
    · simp only [Int.card_Icc]; push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
    · apply dj
      rintro ⟨x, y, o⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, h⟩ := h2
      exact absurd h (by decide)
  rw [famH, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · push_cast
    rw [cw]
    simp only [rowF, uArm, armF]
    rw [Finset.card_union_of_disjoint]
    · simp only [Finset.card_product, Int.card_Icc, Finset.card_singleton, Finset.card_univ,
        Fintype.card_fin]
      push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      ring
    · apply dj
      rintro ⟨x, y, o⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      simp_all
  all_goals
    apply dj
    rintro ⟨x, y, o⟩ h1 h2
    first
      | (rw [mem_wArm] at h2
         simp only [rowF, uArm, armF, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
           Finset.mem_Icc, Finset.mem_univ, and_true] at h1 h2
         omega)
      | (simp only [rowF, uArm, armF, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
           Finset.mem_Icc, Finset.mem_univ, and_true] at h1 h2
         omega)

/-- The potential used for connectivity. -/
def phiH (c : TCell) : ℕ := (2 * c.1 + c.2.2.val + 2).toNat + 2 * (2 * c.2.1 + c.2.2.val - 1).toNat
  + 2 * (-2 * c.2.1 - c.2.2.val).toNat

lemma famH_step (hp : 0 ≤ p) : ∀ c ∈ famH p U V W, c ≠ (0, 0, 0) →
    ∃ d ∈ famH p U V W, iamondGraph.Adj c d ∧ phiH d < phiH c := by
  unfold phiH
  rintro ⟨x, y, o⟩ hc hne
  rw [mem_famH] at hc
  fin_cases o
  · simp only [Fin.zero_eta, Fin.isValue, Nat.cast_zero, add_zero] at hc hne ⊢
    rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, hy'⟩ | ⟨hxp, hy, ⟨-, hy'⟩ | ⟨h, -⟩⟩ |
      ⟨hx, hx', ⟨-, rfl⟩ | ⟨h, -⟩⟩
    · have : x ≠ 0 := fun h => hne (by rw [h])
      refine ⟨(x - 1, 0, 1), mem_famH.mpr (Or.inl ⟨rfl, show (0 : ℤ) ≤ x - 1 by omega,
        show x - 1 ≤ p by omega⟩), adj_left x 0, ?_⟩
      simp; omega
    · refine ⟨(0, y, 1), mem_famH.mpr (Or.inr (Or.inl ⟨rfl, hy, hy'⟩)), adj_same 0 y, ?_⟩
      simp; omega
    · subst hxp
      refine ⟨(x, y - 1, 1), ?_, adj_below x y, ?_⟩
      · rw [mem_famH]
        rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | hy2
        · exact Or.inl ⟨rfl, hp, le_rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, show (1 : ℤ) ≤ y - 1 by omega,
            Or.inr ⟨rfl, show y - 1 ≤ V by omega⟩⟩))
      · simp; omega
    · exact absurd h (by decide)
    · refine ⟨(x - 1, p + 1 - x, 1), ?_, adj_left x _, ?_⟩
      · rw [mem_famH]
        rcases (show x = p + 1 ∨ p + 2 ≤ x by omega) with rfl | hx2
        · exact Or.inl ⟨by simp, by dsimp only; omega, by dsimp only; omega⟩
        · exact Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
            Or.inr ⟨rfl, by dsimp only; omega⟩⟩))
      · simp; omega
    · exact absurd h (by decide)
  · simp only [Fin.mk_one, Fin.isValue, Nat.cast_one] at hc hne ⊢
    rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, hy'⟩ | ⟨hxp, hy, ⟨h, -⟩ | ⟨-, hy'⟩⟩ |
      ⟨hx, hx', ⟨h, -⟩ | ⟨-, rfl⟩⟩
    · refine ⟨(x, 0, 0), mem_famH.mpr (Or.inl ⟨rfl, h0, hx⟩), (adj_same x 0).symm, ?_⟩
      simp; omega
    · refine ⟨(0, y + 1, 0), ?_, by simpa using (adj_below 0 (y + 1)).symm, ?_⟩
      · rw [mem_famH]
        rcases (show y = -1 ∨ y ≤ -2 by omega) with rfl | hy2
        · exact Or.inl ⟨by simp, le_rfl, hp⟩
        · exact Or.inr (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)
      · simp; omega
    · exact absurd h (by decide)
    · subst hxp
      refine ⟨(x, y, 0), mem_famH.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hy,
        Or.inl ⟨rfl, show y ≤ V + 1 by omega⟩⟩))), (adj_same x y).symm, ?_⟩
      simp; omega
    · exact absurd h (by decide)
    · refine ⟨(x, p + 1 - x, 0), mem_famH.mpr (Or.inr (Or.inr (Or.inr ⟨hx, hx',
        Or.inl ⟨rfl, rfl⟩⟩))), by simpa [show p + 1 - x = p - x + 1 by ring] using
          (adj_below x (p - x + 1)).symm, ?_⟩
      simp; omega

lemma famH_root (hp : 0 ≤ p) : ((0, 0, 0) : TCell) ∈ famH p U V W :=
  mem_famH.mpr (Or.inl ⟨rfl, le_rfl, hp⟩)

lemma famH_polyiamond (hp : 0 ≤ p) : IsPolyiamond (famH p U V W) :=
  polyiamond_of_descent _ (famH_root hp) phiH (famH_step hp)

lemma mem_famH' {c : TCell} :
    c ∈ famH' p U V W ↔ c = (-1, 0, 1) ∨ c ∈ famH p U V W := Finset.mem_insert

lemma famH'_polyiamond (hp : 0 ≤ p) : IsPolyiamond (famH' p U V W) := by
  refine polyiamond_of_descent _ (Finset.mem_insert_self _ _) phiH ?_
  intro c hc hne
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact absurd rfl hne
  · by_cases h0 : c = (0, 0, 0)
    · subst h0
      exact ⟨(-1, 0, 1), Finset.mem_insert_self _ _, by simpa using adj_left 0 0, by decide⟩
    · obtain ⟨d, hd, had, hlt⟩ := famH_step hp c hc h0
      exact ⟨d, Finset.mem_insert_of_mem hd, had, hlt⟩

lemma card_famH' (hp : 0 ≤ p) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) :
    ((famH' p U V W).card : ℤ) = 2 * p + 2 * (U + V + W) + 4 := by
  rw [famH', Finset.card_insert_of_notMem (fun h => by rw [mem_famH] at h; simp at h; omega)]
  push_cast; rw [card_famH hp hU hV hW]; ring

end Fam

/-- Checks a lattice point against a polygon whose edges are bilinear in the parameters, which
are casts of natural numbers. -/
macro "hchk" : tactic => `(tactic| (refine ⟨?_, fun j hj => ?_⟩ <;> (try interval_cases j) <;>
  simp [pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity))))

section Hull
variable {p U V W : ℕ}

/-- The hull polygon of `famH`, from its lowest right vertex counterclockwise. -/
def qH (p U V W : ℕ) : ℕ → ℤ × ℤ :=
  pt [((p : ℤ) + 1 + W, -(W : ℤ)), ((p : ℤ) + 1 + W, -(W : ℤ) + 1), ((p : ℤ) + 1, (V : ℤ) + 1),
    ((p : ℤ), (V : ℤ) + 2), (0, 1), (0, -(U : ℤ))]

/-- Every cell corner of `famH` lies in the polygon `qH`. -/
lemma famH_in (hW : 1 ≤ W) (hUW : U ≤ W) : ∀ v ∈ famH p U V W, ∀ z ∈ corners v,
    PolyCond (fun i => toR (qH p U V W i)) 5 (toR z) := by
  have hR := polyCond_of_piece (q := qH p U V W) (m := 5)
    (pt [(0, 0), ((p : ℤ) + 1, 0), ((p : ℤ) + 1, 1), (0, 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity)))
    (fun i hi => by interval_cases i <;> simp only [qH] <;> hchk)
  have hL := polyCond_of_piece (q := qH p U V W) (m := 5)
    (pt [(0, -(U : ℤ)), (1, -(U : ℤ)), (1, 1), (0, 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity)))
    (fun i hi => by interval_cases i <;> simp only [qH] <;> hchk)
  have hT := polyCond_of_piece (q := qH p U V W) (m := 5)
    (pt [((p : ℤ), 0), ((p : ℤ) + 1, 0), ((p : ℤ) + 1, (V : ℤ) + 1), ((p : ℤ), (V : ℤ) + 2)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity)))
    (fun i hi => by interval_cases i <;> simp only [qH] <;> hchk)
  have hW' := polyCond_of_piece (q := qH p U V W) (m := 5)
    (pt [((p : ℤ) + 1, 0), ((p : ℤ) + 1 + W, -(W : ℤ)), ((p : ℤ) + 1 + W, -(W : ℤ) + 1),
      ((p : ℤ) + 1, 1)]) 3
    (by norm_num) (fun i h1 h2 => by interval_cases i <;> simp [pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity)))
    (fun i hi => by interval_cases i <;> simp only [qH] <;> hchk)
  rintro ⟨x, y, o⟩ hc z hz
  rw [mem_famH] at hc
  have hz' := mem_corners hz
  fin_cases o
  · simp only [Fin.zero_eta, Fin.isValue, true_and, zero_ne_one, false_and, or_false] at hc hz'
    rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy, hy'⟩ | ⟨hx, hx', rfl⟩ <;>
      rcases hz' with rfl | rfl | rfl
    all_goals first
      | (apply hR; ichk)
      | (apply hL; ichk)
      | (apply hT; ichk)
      | (apply hW'; ichk)
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, false_and, false_or, true_and] at hc hz'
    rcases hc with ⟨rfl, h0, hx⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy, hy'⟩ | ⟨hx, hx', rfl⟩ <;>
      rcases hz' with rfl | rfl | rfl
    all_goals first
      | (apply hR; ichk)
      | (apply hL; ichk)
      | (apply hT; ichk)
      | (apply hW'; ichk)

/-- The hull of `famH p U V W` has `UW + Up + U + VW + Vp + 2V + Wp + 3W + 3p + 3` cells. -/
lemma famH_hull (hW : 1 ≤ W) (hUW : U ≤ W) :
    volume (convexHull ℝ (tregion (famH p U V W)))
      = ENNReal.ofReal ((((U * W + U * p + U + V * W + V * p + 2 * V + W * p + 3 * W + 3 * p + 3
        : ℕ) : ℤ) : ℝ) / 2) := by
  refine thull_exact _ (qH p U V W) 5 (by norm_num) ?_ ?_ ?_ ?_ (famH_in hW hUW) _ ?_
  · intro i h1 h2; interval_cases i <;> simp [qH, pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity))
  · intro i j h1 h2 h3
    have : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [qH, pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity))
  · intro i h1 h2; interval_cases i <;> simp [qH, pt, Prod.ext_iff] <;> omega
  · intro i hi
    interval_cases i
    · exact down_corner (x := (p : ℤ) + W) (y := -(W : ℤ))
        (mem_famH.mpr (Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, le_rfl,
          Or.inr ⟨rfl, by dsimp only; ring⟩⟩)))) (by simp [qH, pt]; ring)
    · exact down_corner (x := (p : ℤ) + W) (y := -(W : ℤ))
        (mem_famH.mpr (Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, le_rfl,
          Or.inr ⟨rfl, by dsimp only; ring⟩⟩)))) (by simp [qH, pt]; ring)
    · exact up_corner (x := (p : ℤ)) (y := (V : ℤ) + 1)
        (mem_famH.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega,
          Or.inl ⟨rfl, le_rfl⟩⟩)))) (by simp [qH, pt])
    · exact up_corner (x := (p : ℤ)) (y := (V : ℤ) + 1)
        (mem_famH.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega,
          Or.inl ⟨rfl, le_rfl⟩⟩)))) (by simp [qH, pt]; ring)
    · exact up_corner (x := 0) (y := 0) (famH_root (by positivity)) (by simp [qH, pt])
    · rcases Nat.eq_zero_or_pos U with h0 | h0
      · exact up_corner (x := 0) (y := 0) (famH_root (by positivity)) (by simp [qH, pt, h0])
      · exact up_corner (x := 0) (y := -(U : ℤ))
          (mem_famH.mpr (Or.inr (Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩))) (by simp [qH, pt])
  · simp [qH, pt, idet, Finset.sum_Ico_succ_top]; push_cast; ring

/-- The hull polygon of `famH'`. -/
def qH' (p U V W : ℕ) : ℕ → ℤ × ℤ :=
  pt [((p : ℤ) + 1 + W, -(W : ℤ)), ((p : ℤ) + 1 + W, -(W : ℤ) + 1), ((p : ℤ) + 1, (V : ℤ) + 1),
    ((p : ℤ), (V : ℤ) + 2), (-1, 1), (0, -(U : ℤ))]

lemma qH'_of_qH {z : ℤ × ℤ} (hW : 1 ≤ W) (hUW : U ≤ W)
    (h : PolyCond (fun i => toR (qH p U V W i)) 5 (toR z)) :
    PolyCond (fun i => toR (qH' p U V W i)) 5 (toR z) := by
  have hcov := fan_cover (fun i => toR (qH p U V W i)) 3
    (fun i h1 h2 => by
      interval_cases i <;> simp [qH, pt, det2_toR_sub, idet] <;> push_cast <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity))) (toR z) h
  simp only [Set.mem_iUnion] at hcov
  obtain ⟨i, hi, hx⟩ := hcov
  simp only [Finset.mem_Ico] at hi
  have hK := convex_polyCond (fun i => toR (qH' p U V W i)) 5
  have hv : ∀ i ≤ 5, PolyCond (fun i => toR (qH' p U V W i)) 5 (toR (qH p U V W i)) := by
    intro i hi
    apply polyCond_of_IPoly
    interval_cases i <;> simp only [qH, qH'] <;> hchk
  exact tri_subset hK (hv 0 (by omega)) (hv i (by omega)) (hv (i + 1) (by omega)) hx

/-- The hull of `famH' p U V W` has `UW + Up + 2U + VW + Vp + 3V + Wp + 3W + 3p + 5` cells. -/
lemma famH'_hull (hW : 1 ≤ W) (hUW : U ≤ W) :
    volume (convexHull ℝ (tregion (famH' p U V W)))
      = ENNReal.ofReal ((((U * W + U * p + 2 * U + V * W + V * p + 3 * V + W * p + 3 * W + 3 * p
        + 5 : ℕ) : ℤ) : ℝ) / 2) := by
  refine thull_exact _ (qH' p U V W) 5 (by norm_num) ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro i h1 h2; interval_cases i <;> simp [qH', pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity))
  · intro i j h1 h2 h3
    have : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [qH', pt, idet] <;> (first | omega | (rw [← sub_nonneg]; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity))
  · intro i h1 h2; interval_cases i <;> simp [qH', pt, Prod.ext_iff] <;> omega
  · intro i hi
    have hm : ∀ {c : TCell}, c ∈ famH p U V W → c ∈ famH' p U V W := fun h =>
      Finset.mem_insert_of_mem h
    interval_cases i
    · exact down_corner (x := (p : ℤ) + W) (y := -(W : ℤ))
        (hm (mem_famH.mpr (Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, le_rfl,
          Or.inr ⟨rfl, by dsimp only; ring⟩⟩))))) (by simp [qH', pt]; ring)
    · exact down_corner (x := (p : ℤ) + W) (y := -(W : ℤ))
        (hm (mem_famH.mpr (Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, le_rfl,
          Or.inr ⟨rfl, by dsimp only; ring⟩⟩))))) (by simp [qH', pt]; ring)
    · exact up_corner (x := (p : ℤ)) (y := (V : ℤ) + 1)
        (hm (mem_famH.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega,
          Or.inl ⟨rfl, le_rfl⟩⟩))))) (by simp [qH', pt])
    · exact up_corner (x := (p : ℤ)) (y := (V : ℤ) + 1)
        (hm (mem_famH.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega,
          Or.inl ⟨rfl, le_rfl⟩⟩))))) (by simp [qH', pt]; ring)
    · exact down_corner (x := -1) (y := 0) (Finset.mem_insert_self _ _) (by simp [qH', pt])
    · rcases Nat.eq_zero_or_pos U with h0 | h0
      · exact up_corner (x := 0) (y := 0) (hm (famH_root (by positivity))) (by simp [qH', pt, h0])
      · exact up_corner (x := 0) (y := -(U : ℤ))
          (hm (mem_famH.mpr (Or.inr (Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩))))
          (by simp [qH', pt])
  · rintro v hv z hz
    rcases mem_famH'.mp hv with rfl | hv
    · rcases mem_corners hz with ⟨ho, -⟩ | ⟨-, hz'⟩
      · exact absurd ho (by decide)
      · simp at hz'
        rcases hz' with rfl | rfl | rfl <;> (apply polyCond_of_IPoly; simp only [qH']; hchk)
    · exact qH'_of_qH hW hUW (famH_in hW hUW v hv z hz)
  · simp [qH', pt, idet, Finset.sum_Ico_succ_top]; ring

end Hull

/-! ### Covering the upper band -/

/-- Intervals `[T c - ⌊c/2⌋, T c]` that overlap from `c` to `c + 1` cover everything from the
last one up to the largest value. -/
lemma cover_down (T : ℕ → ℕ) (s e : ℕ) (hstep : ∀ c < s, T c ≤ T (c + 1) + c / 2 + 1)
    (hend : T s ≤ e + s / 2) (hex : ∃ c ≤ s, e ≤ T c) :
    ∃ c ≤ s, e ≤ T c ∧ T c ≤ e + c / 2 := by
  classical
  have hP : ∃ d, d ≤ s ∧ e ≤ T (s - d) := by
    obtain ⟨c, hc, h⟩ := hex
    exact ⟨s - c, by omega, by rwa [show s - (s - c) = c by omega]⟩
  have hspec := Nat.find_spec hP
  have hmin : ∀ d < Nat.find hP, ¬ (d ≤ s ∧ e ≤ T (s - d)) := fun d hd => Nat.find_min hP hd
  generalize Nat.find hP = d at hspec hmin
  refine ⟨s - d, by omega, hspec.2, ?_⟩
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; simpa using hend
  · have h1 : ¬ e ≤ T (s - (d - 1)) := fun h => hmin (d - 1) (by omega) ⟨by omega, h⟩
    have hc := hstep (s - d) (by omega)
    rw [show s - d + 1 = s - (d - 1) by omega] at hc
    omega

/-- Top values of the odd family, `n = 2s + 3`, as a function of `c = U + V + W`. -/
def To (s c : ℕ) : ℕ := (s - c) * (c + 1) + c / 2 * (c - c / 2) + (c - c / 2)

/-- Top values of the even family, `n = 2s + 4`. -/
def Te (s c : ℕ) : ℕ := (s - c) * (c + 1) + c / 2 * (c - c / 2) + c + 1

lemma To_step (s c : ℕ) (hc : c < s) : To s c ≤ To s (c + 1) + c / 2 + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = c + 1 + r := ⟨s - c - 1, by omega⟩
  unfold To
  rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show 2 * k + 1 + r - 2 * k = r + 1 by omega, show 2 * k + 1 + r - (2 * k + 1) = r by omega]
    nlinarith
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega,
      show 2 * k + 1 + 1 + r - (2 * k + 1) = r + 1 by omega,
      show 2 * k + 1 + 1 + r - (2 * k + 1 + 1) = r by omega]
    nlinarith

lemma Te_step (s c : ℕ) (hc : c < s) : Te s c ≤ Te s (c + 1) + c / 2 + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = c + 1 + r := ⟨s - c - 1, by omega⟩
  unfold Te
  rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show 2 * k + 1 + r - 2 * k = r + 1 by omega, show 2 * k + 1 + r - (2 * k + 1) = r by omega]
    nlinarith
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega,
      show 2 * k + 1 + 1 + r - (2 * k + 1) = r + 1 by omega,
      show 2 * k + 1 + 1 + r - (2 * k + 1 + 1) = r by omega]
    nlinarith

lemma To_end (s e : ℕ) (he : (s + 1) / 2 * (s + 1 - (s + 1) / 2) + 1 ≤ e) :
    To s s ≤ e + s / 2 ∧ To s 0 < e := by
  unfold To
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega] at *
    simp only [Nat.sub_self, zero_mul, zero_add, Nat.sub_zero, Nat.zero_div, mul_zero, add_zero,
      mul_one] at *
    constructor <;> nlinarith [Nat.le_mul_self k]
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega] at *
    simp only [Nat.sub_self, zero_mul, zero_add, Nat.sub_zero, Nat.zero_div, mul_zero, add_zero,
      mul_one] at *
    constructor <;> nlinarith [Nat.le_mul_self k]

lemma Te_end (s e : ℕ) (he : (s + 2) / 2 * (s + 2 - (s + 2) / 2) + 1 ≤ e) :
    Te s s ≤ e + s / 2 ∧ Te s 0 < e := by
  unfold Te
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      show (2 * k + 2) / 2 = k + 1 by omega, show 2 * k + 2 - (k + 1) = k + 1 by omega] at *
    simp only [Nat.sub_self, zero_mul, zero_add, Nat.sub_zero, Nat.zero_div, mul_zero, add_zero,
      mul_one] at *
    constructor <;> nlinarith [Nat.le_mul_self k]
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1 + 2) / 2 = k + 1 by omega, show 2 * k + 1 + 2 - (k + 1) = k + 2 by omega] at *
    simp only [Nat.sub_self, zero_mul, zero_add, Nat.sub_zero, Nat.zero_div, mul_zero, add_zero,
      mul_one] at *
    constructor <;> nlinarith [Nat.le_mul_self k]

/-- The odd family reaches the maximum. -/
lemma To_max (s : ℕ) : ∃ c ≤ s, ((2 * s + 3) ^ 2 + 10 * (2 * s + 3) + 4) / 12 ≤ 2 * s + 3 + To s c := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ s = 6 * k + r := ⟨s / 6, s % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  have key : ∀ c P Q t, c ≤ 6 * k + r → c / 2 = P → c - c / 2 = Q → 6 * k + r - c = t →
      (2 * (6 * k + r) + 3) ^ 2 + 10 * (2 * (6 * k + r) + 3) + 4 < 12 * (2 * (6 * k + r) + 3 + (t * (c + 1) + P * Q + Q) + 1) →
      ∃ c ≤ 6 * k + r, ((2 * (6 * k + r) + 3) ^ 2 + 10 * (2 * (6 * k + r) + 3) + 4) / 12 ≤ 2 * (6 * k + r) + 3 + To (6 * k + r) c := by
    intro c P Q t hc hP hQ ht h
    refine ⟨c, hc, ?_⟩
    unfold To
    rw [hQ, hP, ht]
    omega
  interval_cases r
  · exact key (4 * k) (2 * k) (2 * k) (2 * k) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 1) (2 * k) (2 * k + 1) (2 * k) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 1) (2 * k) (2 * k + 1) (2 * k + 1) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 2) (2 * k + 1) (2 * k + 1) (2 * k + 1) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 3) (2 * k + 1) (2 * k + 2) (2 * k + 1) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 3) (2 * k + 1) (2 * k + 2) (2 * k + 2) (by omega) (by omega) (by omega) (by omega) (by nlinarith)

/-- The even family reaches the maximum. -/
lemma Te_max (s : ℕ) : ∃ c ≤ s, ((2 * s + 4) ^ 2 + 10 * (2 * s + 4) + 4) / 12 ≤ 2 * s + 4 + Te s c := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ s = 6 * k + r := ⟨s / 6, s % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  have key : ∀ c P Q t, c ≤ 6 * k + r → c / 2 = P → c - c / 2 = Q → 6 * k + r - c = t →
      (2 * (6 * k + r) + 4) ^ 2 + 10 * (2 * (6 * k + r) + 4) + 4 < 12 * (2 * (6 * k + r) + 4 + (t * (c + 1) + P * Q + c + 1) + 1) →
      ∃ c ≤ 6 * k + r, ((2 * (6 * k + r) + 4) ^ 2 + 10 * (2 * (6 * k + r) + 4) + 4) / 12 ≤ 2 * (6 * k + r) + 4 + Te (6 * k + r) c := by
    intro c P Q t hc hP hQ ht h
    refine ⟨c, hc, ?_⟩
    unfold Te
    rw [hQ, hP, ht]
    omega
  interval_cases r
  · exact key (4 * k) (2 * k) (2 * k) (2 * k) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 1) (2 * k) (2 * k + 1) (2 * k) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 2) (2 * k + 1) (2 * k + 1) (2 * k) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 2) (2 * k + 1) (2 * k + 1) (2 * k + 1) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 3) (2 * k + 1) (2 * k + 2) (2 * k + 1) (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  · exact key (4 * k + 4) (2 * k + 2) (2 * k + 2) (2 * k + 1) (by omega) (by omega) (by omega) (by omega) (by nlinarith)

/-- **The upper band, odd `n = 2s + 3`.** -/
theorem upper_odd (s e : ℕ) (hB : (s + 1) / 2 * (s + 1 - (s + 1) / 2) + 1 ≤ e)
    (hM : 2 * s + 3 + e ≤ ((2 * s + 3) ^ 2 + 10 * (2 * s + 3) + 4) / 12) :
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = 2 * s + 3 ∧
      volume (convexHull ℝ (tregion S)) = ENNReal.ofReal (((2 * s + 3 + e : ℕ) : ℝ) / 2) := by
  obtain ⟨hend, h0⟩ := To_end s e hB
  obtain ⟨cm, hcm, hmax⟩ := To_max s
  obtain ⟨c, hcs, h1, h2⟩ := cover_down (To s) s e (To_step s) hend ⟨cm, hcm, by omega⟩
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  obtain ⟨P, Q, hc, hP, hQ⟩ : ∃ P Q, c = P + Q ∧ c / 2 = P ∧ c - c / 2 = Q :=
    ⟨c / 2, c - c / 2, by omega, rfl, rfl⟩
  have hPQ : P ≤ Q := by omega
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨p, rfl⟩ : ∃ p, s = c + p := ⟨s - c, by omega⟩
  obtain ⟨U, hU⟩ : ∃ U, e + U = To (c + p) c := ⟨To (c + p) c - e, by omega⟩
  have hUP : U ≤ P := by omega
  unfold To at hU
  rw [hQ, hP, show c + p - c = p by omega] at hU
  obtain ⟨V, rfl⟩ : ∃ V, P = U + V := ⟨P - U, by omega⟩
  subst hc
  refine ⟨famH p U V Q, famH_polyiamond (by positivity), ?_, ?_⟩
  · have := card_famH (p := (p : ℤ)) (U := (U : ℤ)) (V := (V : ℤ)) (W := (Q : ℤ))
      (by positivity) (by positivity) (by positivity) (by positivity)
    omega
  · rw [famH_hull hQ1 (by omega)]
    congr 2
    push_cast
    have : ((e : ℝ) + U) = p * (U + V + Q + 1) + (U + V) * Q + Q := by exact_mod_cast hU
    linear_combination -this

/-- **The upper band, even `n = 2s + 4`.** -/
theorem upper_even (s e : ℕ) (hB : (s + 2) / 2 * (s + 2 - (s + 2) / 2) + 1 ≤ e)
    (hM : 2 * s + 4 + e ≤ ((2 * s + 4) ^ 2 + 10 * (2 * s + 4) + 4) / 12) :
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = 2 * s + 4 ∧
      volume (convexHull ℝ (tregion S)) = ENNReal.ofReal (((2 * s + 4 + e : ℕ) : ℝ) / 2) := by
  obtain ⟨hend, h0⟩ := Te_end s e hB
  obtain ⟨cm, hcm, hmax⟩ := Te_max s
  obtain ⟨c, hcs, h1, h2⟩ := cover_down (Te s) s e (Te_step s) hend ⟨cm, hcm, by omega⟩
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  obtain ⟨P, Q, hc, hP, hQ⟩ : ∃ P Q, c = P + Q ∧ c / 2 = P ∧ c - c / 2 = Q :=
    ⟨c / 2, c - c / 2, by omega, rfl, rfl⟩
  have hPQ : P ≤ Q := by omega
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨p, rfl⟩ : ∃ p, s = c + p := ⟨s - c, by omega⟩
  obtain ⟨U, hU⟩ : ∃ U, e + U = Te (c + p) c := ⟨Te (c + p) c - e, by omega⟩
  have hUP : U ≤ P := by omega
  unfold Te at hU
  rw [hQ, hP, show c + p - c = p by omega] at hU
  obtain ⟨V, rfl⟩ : ∃ V, P = U + V := ⟨P - U, by omega⟩
  subst hc
  refine ⟨famH' p U V Q, famH'_polyiamond (by positivity), ?_, ?_⟩
  · have := card_famH' (p := (p : ℤ)) (U := (U : ℤ)) (V := (V : ℤ)) (W := (Q : ℤ))
      (by positivity) (by positivity) (by positivity) (by positivity)
    omega
  · rw [famH'_hull hQ1 (by omega)]
    congr 2
    push_cast
    have : ((e : ℝ) + U) = p * (U + V + Q + 1) + (U + V) * Q + (U + V + Q) + 1 := by
      exact_mod_cast hU
    linear_combination -this

/-- **Item 10a (Conjecture 10a), polyiamonds.** For every `n ≥ 1` and every integer `a` with
`n ≤ a ≤ ⌊(n² + 10n + 4)/12⌋` there is a polyiamond with `n` cells whose hull has area exactly
`a` cells (Lebesgue measure `a/2` in lattice coordinates). Together with `polyiamond_max` and the
minimum `n` this says that the hull areas of polyiamonds with `n` cells are exactly the integers
from `n` to `⌊(n² + 10n + 4)/12⌋`. -/
theorem item10a (n a : ℕ) (hn : 1 ≤ n) (ha : n ≤ a)
    (hA : (a : ℤ) ≤ ((n : ℤ) ^ 2 + 10 * n + 4) / 12) :
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = n ∧
      volume (convexHull ℝ (tregion S)) = ENNReal.ofReal ((a : ℝ) / 2) := by
  have hA' : a ≤ (n ^ 2 + 10 * n + 4) / 12 := by
    have : (((n ^ 2 + 10 * n + 4) / 12 : ℕ) : ℤ) = ((n : ℤ) ^ 2 + 10 * n + 4) / 12 := by
      push_cast; ring_nf
    exact_mod_cast hA.trans this.symm.le
  obtain ⟨e, rfl⟩ : ∃ e, a = n + e := ⟨a - n, by omega⟩
  by_cases hlow : e ≤ n / 2 / 2 * (n / 2 - n / 2 / 2)
  · exact low_band n e hn hlow
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := by
        rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
        · norm_num at hA'; omega
        · exact ⟨m - 2, by omega⟩
      obtain ⟨S, h1, h2, h3⟩ := upper_even s e (by
        rw [show 2 * (s + 2) / 2 = s + 2 by omega] at hlow; omega)
        (by rw [show 2 * s + 4 = 2 * (s + 2) by ring]; omega)
      exact ⟨S, h1, by omega, by rw [h3]; congr 3⟩
    · obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := by
        rcases (show m = 0 ∨ 1 ≤ m by omega) with rfl | hm
        · norm_num at hA'; omega
        · exact ⟨m - 1, by omega⟩
      obtain ⟨S, h1, h2, h3⟩ := upper_odd s e (by
        rw [show (2 * (s + 1) + 1) / 2 = s + 1 by omega] at hlow; omega)
        (by rw [show 2 * s + 3 = 2 * (s + 1) + 1 by ring]; omega)
      exact ⟨S, h1, by omega, by rw [h3]; congr 3⟩

end DiscreteGeometry.Item10
