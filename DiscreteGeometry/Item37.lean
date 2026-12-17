module

public import Mathlib

@[expose] public section

/-!
# Item 37: the minimum hull of a polycube is `n`, attained exactly by boxes

Work in `ℝ^d` as `Fin d → ℝ`, with Lebesgue measure `volume`. The cell of `c : Fin d → ℤ` is the
unit cube `Icc c (c + 1)`, and the region of a finite set `S` of cells is the union of its cubes.

* `card_le_hull`: the convex hull of the region of any finite set of `n` cells has volume at
  least `n`.
* `hull_eq_card_iff`: for a nonempty finite set of cells, the hull has volume exactly `n` if and
  only if the set is a box `{c : a ≤ c ≤ b}`.

Connectivity plays no role, so the statements hold in particular for polycubes (every box is a
polycube). Together they say that the minimum hull volume over `d`-dimensional polycubes with
`n` cells is `n` and that it is attained exactly by the boxes with `n` cells.
-/

open MeasureTheory Set

namespace DiscreteGeometry.Cubes

variable {d : ℕ}

/-- The real point of an integer point. -/
def toRd (c : Fin d → ℤ) : Fin d → ℝ := fun i => (c i : ℝ)

/-- The unit cube of a cell. -/
def ccell (c : Fin d → ℤ) : Set (Fin d → ℝ) := Icc (toRd c) (toRd c + 1)

/-- The union of the cubes of a finite set of cells. -/
def cregion (S : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) := ⋃ c ∈ S, ccell c

/-- The box of cells `a ≤ c ≤ b`. -/
def cbox (a b : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (a i) (b i))

lemma mem_ccell {c : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ ccell c ↔ ∀ i, (c i : ℝ) ≤ x i ∧ x i ≤ c i + 1 := by
  simp only [ccell, mem_Icc, Pi.le_def, toRd, Pi.add_apply, Pi.one_apply]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma volume_ccell (c : Fin d → ℤ) : volume (ccell c) = 1 := by
  rw [ccell, Real.volume_Icc_pi]
  simp

lemma measurableSet_ccell (c : Fin d → ℤ) : MeasurableSet (ccell c) := measurableSet_Icc

lemma volume_ccell_inter {c c' : Fin d → ℤ} (h : c ≠ c') : volume (ccell c ∩ ccell c') = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ c' k := by
    by_contra hne; exact h (funext fun i => by by_contra hi; exact hne ⟨i, hi⟩)
  rw [ccell, ccell, Icc_inter_Icc, Real.volume_Icc_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  apply ENNReal.ofReal_eq_zero.mpr
  simp only [toRd, Pi.inf_apply, Pi.sup_apply, Pi.add_apply, Pi.one_apply]
  rcases lt_or_gt_of_ne hk with h' | h'
  · have : (c k : ℝ) + 1 ≤ c' k := by exact_mod_cast h'
    have h1 : ((c k : ℝ) + 1) ⊓ ((c' k : ℝ) + 1) ≤ (c k : ℝ) + 1 := inf_le_left
    have h2 : (c' k : ℝ) ≤ (c k : ℝ) ⊔ (c' k : ℝ) := le_sup_right
    linarith
  · have : (c' k : ℝ) + 1 ≤ c k := by exact_mod_cast h'
    have h1 : ((c k : ℝ) + 1) ⊓ ((c' k : ℝ) + 1) ≤ (c' k : ℝ) + 1 := inf_le_right
    have h2 : (c k : ℝ) ≤ (c k : ℝ) ⊔ (c' k : ℝ) := le_sup_left
    linarith

lemma volume_cregion (S : Finset (Fin d → ℤ)) : volume (cregion S) = S.card := by
  rw [cregion, measure_biUnion_finset₀]
  · simp [volume_ccell]
  · intro c _ c' _ hcc'
    exact volume_ccell_inter hcc'
  · intro c _
    exact (measurableSet_ccell c).nullMeasurableSet

/-- **Lower bound.** The hull of `n` cells has volume at least `n`. -/
theorem card_le_hull (S : Finset (Fin d → ℤ)) :
    (S.card : ENNReal) ≤ volume (convexHull ℝ (cregion S)) := by
  rw [← volume_cregion]
  exact measure_mono (subset_convexHull ℝ _)

lemma isBounded_cregion (S : Finset (Fin d → ℤ)) : Bornology.IsBounded (cregion S) := by
  rw [cregion]
  exact (Bornology.isBounded_biUnion_finset S).mpr (fun c _ => Metric.isBounded_Icc _ _)

/-- The region of a box is the box of reals `a ≤ x ≤ b + 1`. -/
lemma cregion_cbox {a b : Fin d → ℤ} (hab : a ≤ b) :
    cregion (cbox a b) = Icc (toRd a) (toRd b + 1) := by
  ext x
  simp only [cregion, cbox, mem_iUnion, Fintype.mem_piFinset, Finset.mem_Icc, mem_ccell,
    exists_prop, mem_Icc, Pi.le_def, toRd, Pi.add_apply, Pi.one_apply]
  constructor
  · rintro ⟨c, hc, hx⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have : (a i : ℝ) ≤ c i := by exact_mod_cast (hc i).1
      linarith [(hx i).1]
    · have : (c i : ℝ) ≤ b i := by exact_mod_cast (hc i).2
      linarith [(hx i).2]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => min (⌊x i⌋) (b i), fun i => ⟨?_, min_le_right _ _⟩, fun i => ⟨?_, ?_⟩⟩
    · refine le_min ?_ (hab i)
      exact Int.le_floor.mpr (h1 i)
    · have : ((min (⌊x i⌋) (b i) : ℤ) : ℝ) ≤ ⌊x i⌋ := by exact_mod_cast min_le_left _ _
      linarith [Int.floor_le (x i)]
    · show x i ≤ ((min ⌊x i⌋ (b i) : ℤ) : ℝ) + 1
      rcases min_choice (⌊x i⌋) (b i) with h | h <;> rw [h]
      · linarith [Int.lt_floor_add_one (x i)]
      · exact h2 i

/-- **Boxes attain the bound.** -/
theorem hull_cbox {a b : Fin d → ℤ} (hab : a ≤ b) :
    volume (convexHull ℝ (cregion (cbox a b))) = (cbox a b).card := by
  rw [cregion_cbox hab, (convex_Icc _ _).convexHull_eq, ← cregion_cbox hab, volume_cregion]

/-- The cell one step from `c` in direction `k` with sign `s`. -/
def step (c : Fin d → ℤ) (k : Fin d) (s : ℤ) : Fin d → ℤ := Function.update c k (c k + s)

/-- The centre of a cell. -/
noncomputable def ctr (c : Fin d → ℤ) : Fin d → ℝ := fun i => (c i : ℝ) + 1 / 2

lemma mem_ccell_of_near {c : Fin d → ℤ} {x : Fin d → ℝ} (h : ∀ i, |x i - ctr c i| < 1 / 2) :
    x ∈ ccell c := by
  rw [mem_ccell]
  intro i
  have := abs_lt.mp (h i)
  simp only [ctr] at this
  constructor <;> linarith [this.1, this.2]

/-- If the hull adds no volume, the region contains the cell next to `c` in the direction of
`c'`. -/
lemma fill {S : Finset (Fin d → ℤ)}
    (hnull : volume (convexHull ℝ (cregion S) \ cregion S) = 0)
    {c c' : Fin d → ℤ} (hc : c ∈ S) (hc' : c' ∈ S) {k : Fin d} (hk : c k ≠ c' k) :
    step c k (if c k < c' k then 1 else -1) ∈ S := by
  set s : ℤ := if c k < c' k then 1 else -1 with hs
  set e := step c k s
  by_contra he
  set N : ℝ := ∑ i, |(c' i : ℝ) - c i| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set t : ℝ := 1 / (N + 1) with ht
  have ht0 : 0 < t := by positivity
  have hdiff : ∀ i, t * |(c' i : ℝ) - c i| < 1 := by
    intro i
    have hi : |(c' i : ℝ) - c i| ≤ N :=
      Finset.single_le_sum (f := fun i => |(c' i : ℝ) - c i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    rw [ht, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  set m0 : Fin d → ℝ := fun i => (1 - t) * ctr c i + t * ctr c' i
  -- the open set of points near `m0` and near the centre of `e`
  set W : Set (Fin d → ℝ) := {p | ∀ i, |p i - m0 i| < 1 / 2 ∧ |p i - ctr e i| < 1 / 2}
  have hW : IsOpen W := by
    have : W = ⋂ i, ({p : Fin d → ℝ | |p i - m0 i| < 1 / 2} ∩ {p | |p i - ctr e i| < 1 / 2}) := by
      ext p; simp [W]
    rw [this]
    refine isOpen_iInter_of_finite (fun i => IsOpen.inter ?_ ?_)
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt (by fun_prop) continuous_const
  -- the centres are close
  have hclose : ∀ i, |m0 i - ctr e i| < 1 := by
    intro i
    have hm : m0 i = ctr c i + t * ((c' i : ℝ) - c i) := by simp only [m0, ctr]; ring
    rw [hm]
    by_cases hik : i = k
    · subst hik
      have he' : ctr e i = (c i : ℝ) + s + 1 / 2 := by
        simp [ctr, e, step]
      rw [he']
      have hdi := hdiff i
      by_cases hlt : c i < c' i
      · have hs1 : s = 1 := by simp [hs, hlt]
        have hpos : (0 : ℝ) < (c' i : ℝ) - c i := by
          have : (c i : ℝ) < c' i := by exact_mod_cast hlt
          linarith
        rw [abs_of_pos hpos] at hdi
        have : 0 < t * ((c' i : ℝ) - c i) := mul_pos ht0 hpos
        rw [hs1, abs_lt]; simp only [ctr, Int.cast_one]; constructor <;> linarith
      · have hs1 : s = -1 := by simp [hs, hlt]
        have hneg : (c' i : ℝ) - c i < 0 := by
          have : (c' i : ℝ) < c i := by
            have : c' i < c i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hk)
            exact_mod_cast this
          linarith
        rw [abs_of_neg hneg] at hdi
        have : t * ((c' i : ℝ) - c i) < 0 := mul_neg_of_pos_of_neg ht0 hneg
        rw [hs1, abs_lt]; simp only [ctr, Int.cast_neg, Int.cast_one]; constructor <;> nlinarith
    · have he' : ctr e i = ctr c i := by
        simp [ctr, e, step, Function.update_of_ne hik]
      rw [he']
      have := hdiff i
      rw [show ctr c i + t * ((c' i : ℝ) - c i) - ctr c i = t * ((c' i : ℝ) - c i) by ring,
        abs_mul, abs_of_pos ht0]
      exact this
  -- `W` is nonempty
  have hWne : W.Nonempty := by
    refine ⟨fun i => (m0 i + ctr e i) / 2, fun i => ⟨?_, ?_⟩⟩
    · rw [show (m0 i + ctr e i) / 2 - m0 i = -(m0 i - ctr e i) / 2 by ring, abs_div, abs_neg]
      have := hclose i; norm_num; linarith
    · rw [show (m0 i + ctr e i) / 2 - ctr e i = (m0 i - ctr e i) / 2 by ring, abs_div]
      have := hclose i; norm_num; linarith
  -- `W` lies in the hull
  have hWhull : W ⊆ convexHull ℝ (cregion S) := by
    intro p hp
    set a : Fin d → ℝ := fun i => ctr c i + (p i - m0 i)
    set b : Fin d → ℝ := fun i => ctr c' i + (p i - m0 i)
    have ha : a ∈ cregion S := by
      simp only [cregion, mem_iUnion]
      refine ⟨c, hc, mem_ccell_of_near (fun i => ?_)⟩
      simp only [a, add_sub_cancel_left]; exact (hp i).1
    have hb : b ∈ cregion S := by
      simp only [cregion, mem_iUnion]
      refine ⟨c', hc', mem_ccell_of_near (fun i => ?_)⟩
      simp only [b, add_sub_cancel_left]; exact (hp i).1
    have hpab : p = (1 - t) • a + t • b := by
      ext i; simp only [a, b, m0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]; linarith
    rw [hpab]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (by linarith) ht0.le (by ring)
  -- `W` misses the region
  have hWreg : W ∩ cregion S = ∅ := by
    ext p
    simp only [mem_inter_iff, cregion, mem_iUnion, mem_empty_iff_false, iff_false, not_and]
    intro hp ⟨c'', hc'', hpc⟩
    rw [mem_ccell] at hpc
    have : c'' = e := by
      funext i
      have h1 := abs_lt.mp (hp i).2
      have h2 := hpc i
      simp only [ctr] at h1
      have a1 : c'' i < e i + 1 := by
        have : (c'' i : ℝ) < e i + 1 := by linarith
        exact_mod_cast this
      have a2 : e i < c'' i + 1 := by
        have : (e i : ℝ) < c'' i + 1 := by linarith
        exact_mod_cast this
      omega
    exact he (this ▸ hc'')
  have hpos := hW.measure_pos volume hWne
  have hsub : W ⊆ convexHull ℝ (cregion S) \ cregion S := by
    intro p hp
    refine ⟨hWhull hp, fun hreg => ?_⟩
    have : p ∈ W ∩ cregion S := ⟨hp, hreg⟩
    rw [hWreg] at this; exact this
  have := measure_mono (μ := volume) hsub
  rw [hnull] at this
  exact absurd (le_antisymm this bot_le) hpos.ne'

/-- A set closed under filling contains every cell between two of its cells. -/
lemma between {S : Finset (Fin d → ℤ)}
    (hfill : ∀ c ∈ S, ∀ c' ∈ S, ∀ k, c k ≠ c' k → step c k (if c k < c' k then 1 else -1) ∈ S) :
    ∀ (N : ℕ) (c c' x : Fin d → ℤ), c ∈ S → c' ∈ S → (∑ i, (c' i - c i).natAbs) = N →
      (∀ i, min (c i) (c' i) ≤ x i ∧ x i ≤ max (c i) (c' i)) → x ∈ S := by
  intro N
  induction N with
  | zero =>
    intro c c' x hc hc' hN hx
    have hcc : c = c' := by
      funext i
      have := (Finset.sum_eq_zero_iff.mp hN) i (Finset.mem_univ i)
      omega
    subst hcc
    have : x = c := by
      funext i
      have := hx i
      simp only [min_self, max_self] at this
      omega
    rwa [this]
  | succ N ih =>
    intro c c' x hc hc' hN hx
    by_cases hxc : x = c
    · rwa [hxc]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ c k := by
      by_contra hne; exact hxc (funext fun i => by by_contra hi; exact hne ⟨i, hi⟩)
    have hck : c k ≠ c' k := by
      intro h; have := hx k; rw [h, min_self, max_self] at this; omega
    set c₁ := step c k (if c k < c' k then 1 else -1)
    have hc₁ : c₁ ∈ S := hfill c hc c' hc' k hck
    apply ih c₁ c' x hc₁ hc'
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hN ⊢
      have hrest : ∑ i ∈ Finset.univ.erase k, (c' i - c₁ i).natAbs
          = ∑ i ∈ Finset.univ.erase k, (c' i - c i).natAbs := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [c₁, step, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      have hk1 : (c' k - c₁ k).natAbs + 1 = (c' k - c k).natAbs := by
        simp only [c₁, step, Function.update_self]
        split_ifs with h <;> omega
      omega
    · intro i
      by_cases hik : i = k
      · subst hik
        have := hx i
        simp only [c₁, step, Function.update_self]
        split_ifs with h <;> constructor <;> omega
      · simp only [c₁, step, Function.update_of_ne hik]
        exact hx i

/-- **Equality case.** A nonempty finite set of cells has hull volume equal to its number of cells
exactly when it is a box. -/
theorem hull_eq_card_iff (S : Finset (Fin d → ℤ)) (hS : S.Nonempty) :
    volume (convexHull ℝ (cregion S)) = S.card ↔ ∃ a b, a ≤ b ∧ S = cbox a b := by
  constructor
  · intro heq
    -- the hull adds no volume
    have hfin : volume (convexHull ℝ (cregion S)) ≠ ⊤ :=
      ((isBounded_convexHull.mpr (isBounded_cregion S)).measure_lt_top).ne
    have hnull : volume (convexHull ℝ (cregion S) \ cregion S) = 0 := by
      have hrm : MeasurableSet (cregion S) := by
        unfold cregion; exact Finset.measurableSet_biUnion S (fun c _ => measurableSet_ccell c)
      have hadd := measure_add_sdiff (μ := volume) hrm.nullMeasurableSet
        (convexHull ℝ (cregion S))
      rw [union_eq_right.mpr (subset_convexHull ℝ _), heq, volume_cregion] at hadd
      have hc : (S.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have h2 : (S.card : ENNReal) + volume (convexHull ℝ (cregion S) \ cregion S)
          = S.card + 0 := by rw [add_zero]; exact hadd
      exact (ENNReal.add_right_inj hc).mp h2
    have hfill := fun c (hc : c ∈ S) c' (hc' : c' ∈ S) k (hk : c k ≠ c' k) =>
      fill hnull hc hc' hk
    have hbtw : ∀ c ∈ S, ∀ c' ∈ S, ∀ x : Fin d → ℤ,
        (∀ i, min (c i) (c' i) ≤ x i ∧ x i ≤ max (c i) (c' i)) → x ∈ S :=
      fun c hc c' hc' x hx => between hfill _ c c' x hc hc' rfl hx
    -- closed under coordinatewise min and max
    have hinf : ∀ c ∈ S, ∀ c' ∈ S, c ⊓ c' ∈ S := fun c hc c' hc' =>
      hbtw c hc c' hc' _ (fun i => by simp only [Pi.inf_apply]; exact ⟨le_rfl, inf_le_sup⟩)
    have hsup : ∀ c ∈ S, ∀ c' ∈ S, c ⊔ c' ∈ S := fun c hc c' hc' =>
      hbtw c hc c' hc' _ (fun i => by simp only [Pi.sup_apply]; exact ⟨inf_le_sup, le_rfl⟩)
    set a := S.inf' hS id
    set b := S.sup' hS id
    have ha : a ∈ S := by
      exact Finset.inf'_mem (S : Set (Fin d → ℤ)) (fun x hx y hy => hinf x hx y hy) S hS id
        (fun i hi => hi)
    have hb : b ∈ S := by
      exact Finset.sup'_mem (S : Set (Fin d → ℤ)) (fun x hx y hy => hsup x hx y hy) S hS id
        (fun i hi => hi)
    have hab : a ≤ b := (Finset.inf'_le id hS.choose_spec).trans (Finset.le_sup' id hS.choose_spec)
    refine ⟨a, b, hab, ?_⟩
    ext x
    simp only [cbox, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · intro hx i
      exact ⟨Finset.inf'_le id hx i, Finset.le_sup' id hx i⟩
    · intro hx
      exact hbtw a ha b hb x (fun i => ⟨min_le_left _ _ |>.trans (hx i).1,
        (hx i).2.trans (le_max_right _ _)⟩)
  · rintro ⟨a, b, hab, rfl⟩
    exact hull_cbox hab

/-- For `d ≥ 1` and every `n ≥ 1` the box of `n` cells in a row has hull volume `n`. -/
theorem min_attained (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : Fin d → ℤ, a ≤ b ∧ (cbox a b).card = n ∧
      volume (convexHull ℝ (cregion (cbox a b))) = n := by
  set b : Fin d → ℤ := Function.update 0 ⟨0, hd⟩ ((n : ℤ) - 1)
  have hab : (0 : Fin d → ℤ) ≤ b := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · subst hi; simp [b]; omega
    · simp [b, Function.update_of_ne hi]
  have hcard : (cbox 0 b).card = n := by
    rw [cbox, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hd⟩)]
    rw [Finset.prod_eq_one (fun i hi => by
      simp [b, Function.update_of_ne (Finset.ne_of_mem_erase hi)])]
    simp [b]
  exact ⟨0, b, hab, hcard, by rw [hull_cbox hab, hcard]⟩

end DiscreteGeometry.Cubes
