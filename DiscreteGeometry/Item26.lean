module

public import DiscreteGeometry.Item22
public import DiscreteGeometry.Plane.Fan

@[expose] public section

/-!
# Item 26: which hull areas occur for polyominoes (Theorem 3 of Part I)

**Theorem (Source, Theorem 3 of Part I).** A polyomino with `n` cells has hull area `n + m/2` for an
integer `m` with `0 ≤ m ≤ M(n) = ⌊(n-1)/2⌋ ⌊n/2⌋`, and every such `m` occurs except `m = 1` when
`n + 1` is prime.

This file proves the sufficiency half in Lean: for every `n ≥ 1` and every `m ≤ M(n)` with
`m ≠ 1` or `n + 1` composite, some polyomino with `n` cells has hull area exactly `n + m/2`.
The proof follows Section II.6: a bar for `m = 0`, a rectangle minus a corner for `m = 1`,
Family A (two rows) for `2 ≤ m ≤ 2n - 8` and Family B (brackets) for `n - 3 ≤ m ≤ M(n)`.

Areas are computed exactly. The lower bound comes from the shoelace bound for a convex fan of
points of the polyomino (`fan_le_volume`). The upper bound is Lemma B in the form
`area(conv P) ≤ area(conv C) + w + h + 1` (`volume_hull_region_le`), with `conv C` bounded by a
convex polygon given by its vertices (`volume_le_polygon`).
-/

namespace DiscreteGeometry.Item26

open HullPlane MeasureTheory Set Finset

/-! ### Convex polygons given by their vertices -/

/-- `edge v w x ≥ 0` says that `x` lies to the left of the directed line from `v` to `w`. -/
def edge (v w x : ℝ × ℝ) : ℝ := det2 (w - v) (x - v)

lemma edge_comb (v w x y : ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    edge v w (a • x + b • y) = a * edge v w x + b * edge v w y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [edge, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- The closed convex polygon with vertices `p 0, …, p m` in counterclockwise order. -/
def PolyCond (p : ℕ → ℝ × ℝ) (m : ℕ) (x : ℝ × ℝ) : Prop :=
  0 ≤ edge (p m) (p 0) x ∧ ∀ i < m, 0 ≤ edge (p i) (p (i + 1)) x

lemma convex_polyCond (p : ℕ → ℝ × ℝ) (m : ℕ) : Convex ℝ {x | PolyCond p m x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun i hi => ?_⟩
  · show 0 ≤ edge (p m) (p 0) (a • x + b • y)
    rw [edge_comb _ _ _ _ hab]
    exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · rw [edge_comb _ _ _ _ hab]
    exact add_nonneg (mul_nonneg ha (hx.2 i hi)) (mul_nonneg hb (hy.2 i hi))

/-- A point on the inner side of the three edges of a nondegenerate triangle lies in it. -/
lemma mem_tri_of_det {a b c x : ℝ × ℝ} (hD : 0 < det2 (b - a) (c - a))
    (h1 : 0 ≤ det2 (x - a) (c - a)) (h2 : 0 ≤ det2 (b - a) (x - a))
    (h3 : 0 ≤ det2 (c - b) (x - b)) : x ∈ tri a b c := by
  set D := det2 (b - a) (c - a) with hDdef
  have e3 : det2 (c - b) (x - b) = D - det2 (x - a) (c - a) - det2 (b - a) (x - a) := by
    simp only [hDdef, det2, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨(det2 (x - a) (c - a) / D, det2 (b - a) (x - a) / D), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact div_nonneg h1 hD.le
  · exact div_nonneg h2 hD.le
  · show det2 (x - a) (c - a) / D + det2 (b - a) (x - a) / D ≤ 1
    rw [← add_div, div_le_one hD]; linarith
  · have hD0 : D ≠ 0 := hD.ne'
    have k1 : det2 (x - a) (c - a) * (b - a).1 + det2 (b - a) (x - a) * (c - a).1
        = (x - a).1 * D := by simp only [hDdef, det2]; ring
    have k2 : det2 (x - a) (c - a) * (b - a).2 + det2 (b - a) (x - a) * (c - a).2
        = (x - a).2 * D := by simp only [hDdef, det2]; ring
    have f : ∀ (P Q r s : ℝ), P * r + Q * s = (x - a).1 * D → P / D * r + Q / D * s = (x - a).1 :=
      fun P Q r s h => by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h,
        mul_div_assoc, div_self hD0, mul_one]
    have g : ∀ (P Q r s : ℝ), P * r + Q * s = (x - a).2 * D → P / D * r + Q / D * s = (x - a).2 :=
      fun P Q r s h => by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h,
        mul_div_assoc, div_self hD0, mul_one]
    have f' := f _ _ _ _ k1
    have g' := g _ _ _ _ k2
    simp only [Prod.fst_sub, Prod.snd_sub] at f' g'
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> linarith

lemma fan_cover (p : ℕ → ℝ × ℝ) (k : ℕ)
    (hpos : ∀ i, 1 ≤ i → i < k + 2 → 0 < det2 (p i - p 0) (p (i + 1) - p 0)) (x : ℝ × ℝ)
    (hx : PolyCond p (k + 2) x) :
    x ∈ ⋃ i ∈ Finset.Ico 1 (k + 2), tri (p 0) (p i) (p (i + 1)) := by
  have close : ∀ m, 0 ≤ edge (p m) (p 0) x → 0 ≤ det2 (x - p 0) (p m - p 0) := by
    intro m h
    have : edge (p m) (p 0) x = det2 (x - p 0) (p m - p 0) := by
      simp only [edge, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  induction k with
  | zero =>
    simp only [Finset.mem_Ico, mem_iUnion, exists_prop]
    refine ⟨1, ⟨le_rfl, by norm_num⟩, mem_tri_of_det (hpos 1 le_rfl (by norm_num))
      (close 2 hx.1) (hx.2 0 (by norm_num)) (hx.2 1 (by norm_num))⟩
  | succ k ih =>
    by_cases hc : 0 ≤ det2 (x - p 0) (p (k + 2) - p 0)
    · have hc' : 0 ≤ edge (p (k + 2)) (p 0) x := by
        have : edge (p (k + 2)) (p 0) x = det2 (x - p 0) (p (k + 2) - p 0) := by
          simp only [edge, det2, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      have := ih (fun i h1 h2 => hpos i h1 (by omega)) ⟨hc', fun i hi => hx.2 i (by omega)⟩
      simp only [Finset.mem_Ico, mem_iUnion, exists_prop] at this ⊢
      obtain ⟨i, hi, hx'⟩ := this
      exact ⟨i, ⟨hi.1, by omega⟩, hx'⟩
    · simp only [Finset.mem_Ico, mem_iUnion, exists_prop]
      refine ⟨k + 2, ⟨by omega, by omega⟩, mem_tri_of_det (hpos (k + 2) (by omega) (by omega))
        (close (k + 3) hx.1) ?_ (hx.2 (k + 2) (by omega))⟩
      have : det2 (p (k + 2) - p 0) (x - p 0) = -det2 (x - p 0) (p (k + 2) - p 0) := by
        simp only [det2]; ring
      linarith

/-- **Area of a convex polygon, upper bound.** If every point of `F` lies in the convex polygon
with vertices `p 0, …, p m` (counterclockwise, fan triangles from `p 0` nondegenerate), then the
hull of `F` has area at most the shoelace area of the polygon. -/
theorem volume_le_polygon (p : ℕ → ℝ × ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hpos : ∀ i, 1 ≤ i → i < m → 0 < det2 (p i - p 0) (p (i + 1) - p 0))
    {F : Set (ℝ × ℝ)} (hF : ∀ x ∈ F, PolyCond p m x) :
    volume (convexHull ℝ F)
      ≤ ENNReal.ofReal ((∑ i ∈ Finset.Ico 1 m, det2 (p i - p 0) (p (i + 1) - p 0)) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsub : convexHull ℝ F ⊆ ⋃ i ∈ Finset.Ico 1 (k + 2), tri (p 0) (p i) (p (i + 1)) := by
    refine (convexHull_min (fun x hx => hF x hx) (convex_polyCond p (k + 2))).trans ?_
    intro x hx
    exact fan_cover p k hpos x hx
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun i hi => by
    simp only [Finset.mem_Ico] at hi
    exact div_nonneg (hpos i hi.1 hi.2).le (by norm_num))]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  rw [volume_tri, abs_of_pos (hpos i hi.1 hi.2)]

/-! ### Exact hull areas -/

/-- **Exact area.** Let the lattice points `S` lie in `[xlo, xhi] × [ylo, yhi]`, let `q` be a
convex polygon containing `S`, and let `p` be a convex fan of points of the region of `S`. If the
shoelace area of `p` equals the shoelace area of `q` plus `(yhi - ylo) + (xhi - xlo) + 1`, then
both are the hull area of the region. -/
theorem hull_exact (S : Finset (ℤ × ℤ)) {xlo xhi ylo yhi : ℤ}
    (hx : ∀ c ∈ S, xlo ≤ c.1 ∧ c.1 ≤ xhi) (hy : ∀ c ∈ S, ylo ≤ c.2 ∧ c.2 ≤ yhi)
    (q : ℕ → ℝ × ℝ) (mq : ℕ) (hmq : 2 ≤ mq)
    (hqpos : ∀ i, 1 ≤ i → i < mq → 0 < det2 (q i - q 0) (q (i + 1) - q 0))
    (hqS : ∀ c ∈ S, PolyCond q mq (toR c))
    (p : ℕ → ℝ × ℝ) (mp : ℕ) (hpmem : ∀ i ≤ mp, p i ∈ region S)
    (hpdet : ∀ i j, 1 ≤ i → i < j → j ≤ mp → 0 ≤ det2 (p i - p 0) (p j - p 0))
    (hpne : ∀ i, 1 ≤ i → i ≤ mp → p i ≠ p 0) (V : ℝ)
    (hlo : (∑ i ∈ Finset.Ico 1 mp, det2 (p i - p 0) (p (i + 1) - p 0)) / 2 = V)
    (hup : (∑ i ∈ Finset.Ico 1 mq, det2 (q i - q 0) (q (i + 1) - q 0)) / 2
      + ((yhi - ylo : ℤ) : ℝ) + (((xhi - xlo : ℤ) : ℝ) + 1) = V) :
    volume (convexHull ℝ (region S)) = ENNReal.ofReal V := by
  apply le_antisymm
  · refine (volume_hull_region_le S hx hy).trans ?_
    have hq := volume_le_polygon q mq hmq hqpos (F := toR '' (S : Set (ℤ × ℤ)))
      (by rintro _ ⟨c, hc, rfl⟩; exact hqS c hc)
    refine (add_le_add (add_le_add hq le_rfl) le_rfl).trans ?_
    obtain ⟨c, hc⟩ : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hpmem 0 (Nat.zero_le _)
      simp [region, h] at this
    have h1 : (0 : ℝ) ≤ ((yhi - ylo : ℤ) : ℝ) := by
      have := hy c hc; exact_mod_cast (by omega : (0 : ℤ) ≤ yhi - ylo)
    have h2 : (0 : ℝ) ≤ ((xhi - xlo : ℤ) : ℝ) := by
      have := hx c hc; exact_mod_cast (by omega : (0 : ℤ) ≤ xhi - xlo)
    have h0 : 0 ≤ (∑ i ∈ Finset.Ico 1 mq, det2 (q i - q 0) (q (i + 1) - q 0)) / 2 :=
      div_nonneg (Finset.sum_nonneg fun i hi => by
        simp only [Finset.mem_Ico] at hi; exact (hqpos i hi.1 hi.2).le) (by norm_num)
    rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (by positivity) (by positivity), hup]
  · rw [← hlo]
    exact fan_le_volume (convex_convexHull ℝ _) p mp
      (fun i hi => subset_convexHull ℝ _ (hpmem i hi)) hpdet hpne

/-! ### The same with lattice vertices -/

lemma toR_sub (c d : ℤ × ℤ) : toR (c - d) = toR c - toR d := by
  simp [toR, Prod.ext_iff]

lemma det2_toR_sub (a b c d : ℤ × ℤ) :
    det2 (toR a - toR b) (toR c - toR d) = (idet (a - b) (c - d) : ℝ) := by
  rw [← toR_sub, ← toR_sub, det2_toR]

/-- **Exact area, lattice form.** All vertices are lattice points and all conditions are integer
inequalities. -/
theorem hull_exact_int (S : Finset (ℤ × ℤ)) {xlo xhi ylo yhi : ℤ}
    (hx : ∀ c ∈ S, xlo ≤ c.1 ∧ c.1 ≤ xhi) (hy : ∀ c ∈ S, ylo ≤ c.2 ∧ c.2 ≤ yhi)
    (q : ℕ → ℤ × ℤ) (mq : ℕ) (hmq : 2 ≤ mq)
    (hqpos : ∀ i, 1 ≤ i → i < mq → 0 < idet (q i - q 0) (q (i + 1) - q 0))
    (hqS : ∀ c ∈ S, 0 ≤ idet (q 0 - q mq) (c - q mq) ∧
      ∀ i < mq, 0 ≤ idet (q (i + 1) - q i) (c - q i))
    (p : ℕ → ℤ × ℤ) (mp : ℕ)
    (hpmem : ∀ i ≤ mp, ∃ c ∈ S, c.1 ≤ (p i).1 ∧ (p i).1 ≤ c.1 + 1 ∧ c.2 ≤ (p i).2 ∧
      (p i).2 ≤ c.2 + 1)
    (hpdet : ∀ i j, 1 ≤ i → i < j → j ≤ mp → 0 ≤ idet (p i - p 0) (p j - p 0))
    (hpne : ∀ i, 1 ≤ i → i ≤ mp → p i ≠ p 0) (V : ℤ)
    (hlo : ∑ i ∈ Finset.Ico 1 mp, idet (p i - p 0) (p (i + 1) - p 0) = V)
    (hup : ∑ i ∈ Finset.Ico 1 mq, idet (q i - q 0) (q (i + 1) - q 0)
      + 2 * (yhi - ylo) + 2 * (xhi - xlo + 1) = V) :
    volume (convexHull ℝ (region S)) = ENNReal.ofReal ((V : ℝ) / 2) := by
  refine hull_exact S hx hy (fun i => toR (q i)) mq hmq (fun i h1 h2 => ?_) (fun c hc => ?_)
    (fun i => toR (p i)) mp (fun i hi => ?_) (fun i j h1 h2 h3 => ?_) (fun i h1 h2 => ?_) _ ?_ ?_
  · simp only [det2_toR_sub]; exact_mod_cast hqpos i h1 h2
  · obtain ⟨h1, h2⟩ := hqS c hc
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [edge, det2_toR_sub]; exact_mod_cast h1
    · simp only [edge, det2_toR_sub]; exact_mod_cast h2 i hi
  · obtain ⟨c, hc, h1, h2, h3, h4⟩ := hpmem i hi
    exact mem_region hc ⟨by simp only [toR]; exact_mod_cast h1, by simp only [toR]; exact_mod_cast h2⟩
      ⟨by simp only [toR]; exact_mod_cast h3, by simp only [toR]; exact_mod_cast h4⟩
  · simp only [det2_toR_sub]; exact_mod_cast hpdet i j h1 h2 h3
  · intro h
    apply hpne i h1 h2
    simpa [toR, Prod.ext_iff] using h
  · simp only [det2_toR_sub]; rw [← hlo]; push_cast; ring
  · simp only [det2_toR_sub]; rw [← hup]; push_cast; ring

/-! ### Connectivity by descent -/

/-- A finite set of cells is a polyomino if every cell other than a root has a neighbour in the
set with a smaller value of some potential. -/
lemma polyomino_of_descent (S : Finset (ℤ × ℤ)) {r : ℤ × ℤ} (hr : r ∈ S) (φ : ℤ × ℤ → ℕ)
    (h : ∀ c ∈ S, c ≠ r → ∃ d ∈ S, |c.1 - d.1| + |c.2 - d.2| = 1 ∧ φ d < φ c) :
    IsPolyomino S := by
  refine ⟨⟨r, hr⟩, ?_⟩
  have reach : ∀ N, ∀ c (hc : c ∈ S), φ c ≤ N →
      (squareGraph.induce (S : Set (ℤ × ℤ))).Reachable ⟨r, hr⟩ ⟨c, hc⟩ := by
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
        exact (ih d hd (by omega)).trans (SimpleGraph.Adj.reachable (by
          show |d.1 - c.1| + |d.2 - c.2| = 1
          rw [abs_sub_comm d.1, abs_sub_comm d.2]; exact hadj))
  have : Nonempty (S : Set (ℤ × ℤ)) := ⟨⟨r, hr⟩⟩
  exact ⟨fun x y => by
    obtain ⟨x, hx⟩ := x; obtain ⟨y, hy⟩ := y
    exact (reach _ x hx le_rfl).symm.trans (reach _ y hy le_rfl)⟩

/-- Points of a list, indexed by `ℕ`. -/
def pt (l : List (ℤ × ℤ)) (i : ℕ) : ℤ × ℤ := l.getD i 0

@[simp] lemma pt_zero (a : ℤ × ℤ) (l : List (ℤ × ℤ)) : pt (a :: l) 0 = a := rfl
@[simp] lemma pt_succ (a : ℤ × ℤ) (l : List (ℤ × ℤ)) (i : ℕ) : pt (a :: l) (i + 1) = pt l i := rfl

/-! ### The bar -/

/-- The bar of `n` cells. -/
def bar (n : ℤ) : Finset (ℤ × ℤ) := Finset.Icc 0 (n - 1) ×ˢ {0}

lemma mem_bar {n : ℤ} {c : ℤ × ℤ} : c ∈ bar n ↔ 0 ≤ c.1 ∧ c.1 ≤ n - 1 ∧ c.2 = 0 := by
  simp only [bar, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, and_assoc]

lemma card_bar (n : ℕ) : (bar n).card = n := by
  simp [bar]

lemma bar_polyomino {n : ℤ} (hn : 1 ≤ n) : IsPolyomino (bar n) :=
  polyomino_of_descent _ (r := (0, 0)) (mem_bar.mpr ⟨le_rfl, by omega, rfl⟩) (fun c => c.1.toNat)
    (fun c hc hcr => by
      rw [mem_bar] at hc
      refine ⟨(c.1 - 1, 0), mem_bar.mpr ⟨?_, by omega, rfl⟩, ?_, ?_⟩
      · rcases c with ⟨x, y⟩; simp only at hc ⊢
        by_contra hx; exact hcr (by simp [Prod.ext_iff]; omega)
      · rw [hc.2.2]; simp
      · rcases c with ⟨x, y⟩; simp only at hc ⊢
        by_contra hx; exact hcr (by simp [Prod.ext_iff]; omega))

lemma bar_hull (n : ℕ) (hn : 1 ≤ n) :
    volume (convexHull ℝ (region (bar n))) = ENNReal.ofReal (n : ℝ) := by
  set q : ℕ → ℝ × ℝ := fun i => toR (pt [(0, 0), (n, 0), (n, 1), (0, 1)] i)
  apply le_antisymm
  · have := volume_le_polygon q 3 (by norm_num) (fun i h1 h2 => by
      interval_cases i <;> simp [q, toR, det2] <;> positivity) (F := region (bar n)) (by
      intro x hx
      simp only [region, mem_iUnion] at hx
      obtain ⟨c, hc, hx1, hx2⟩ := hx
      rw [mem_bar] at hc
      have h1 : (0 : ℝ) ≤ c.1 := by exact_mod_cast hc.1
      have h2 : (c.1 : ℝ) ≤ n - 1 := by exact_mod_cast hc.2.1
      have h3 : (c.2 : ℝ) = 0 := by exact_mod_cast hc.2.2
      refine ⟨?_, fun i hi => ?_⟩
      · simp [q, toR, edge, det2]; linarith [hx1.1]
      · interval_cases i <;> simp [q, toR, edge, det2] <;> nlinarith [hx1.1, hx1.2, hx2.1, hx2.2])
    refine this.trans (le_of_eq ?_)
    congr 1
    simp [q, toR, det2, Finset.sum_Ico_succ_top]
  · have := fan_le_volume (convex_convexHull ℝ (region (bar n))) q 3
      (fun i hi => subset_convexHull ℝ _ (by
        interval_cases i
        · exact mem_region (c := (0, 0)) (mem_bar.mpr ⟨le_rfl, by omega, rfl⟩)
            (by simp [q, toR]) (by simp [q, toR])
        · exact mem_region (c := ((n : ℤ) - 1, 0)) (mem_bar.mpr ⟨by omega, le_rfl, rfl⟩)
            (by simp [q, toR]) (by simp [q, toR])
        · exact mem_region (c := ((n : ℤ) - 1, 0)) (mem_bar.mpr ⟨by omega, le_rfl, rfl⟩)
            (by simp [q, toR]) (by simp [q, toR])
        · exact mem_region (c := (0, 0)) (mem_bar.mpr ⟨le_rfl, by omega, rfl⟩)
            (by simp [q, toR]) (by simp [q, toR])))
      (fun i j h1 h2 h3 => by
        have : i ≤ 3 := by omega
        interval_cases i <;> interval_cases j <;> simp [q, toR, det2] <;> positivity)
      (fun i h1 h2 => by
        have hn' : (n : ℝ) ≠ 0 := by positivity
        interval_cases i <;> simp [q, toR, Prod.ext_iff, hn'])
    refine le_trans (le_of_eq ?_) this
    congr 1
    simp [q, toR, det2, Finset.sum_Ico_succ_top]

/-! ### Family A: two rows -/

/-- Family A: the row `(x, 0)`, `0 ≤ x ≤ a - 1`, the row `(x, 1)`, `0 ≤ x ≤ k - 2`, and the cell
`(J, 1)`. -/
def famA (a k J : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 0 (a - 1) ×ˢ {0}) ∪ (Finset.Icc 0 (k - 2) ×ˢ {1}) ∪ {(J, 1)}

lemma mem_famA {a k J : ℤ} {c : ℤ × ℤ} : c ∈ famA a k J ↔
    (0 ≤ c.1 ∧ c.1 ≤ a - 1 ∧ c.2 = 0) ∨ (0 ≤ c.1 ∧ c.1 ≤ k - 2 ∧ c.2 = 1) ∨
      (c.1 = J ∧ c.2 = 1) := by
  rcases c with ⟨x, y⟩
  simp only [famA, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
    Prod.mk.injEq]
  tauto

section FamA
variable {a k J : ℤ} (hk : 2 ≤ k) (hka : k ≤ a) (hJ1 : k - 1 ≤ J) (hJ2 : J ≤ a - 1)
include hk hka hJ1 hJ2

lemma card_famA : ((famA a k J).card : ℤ) = a + k := by
  rw [famA, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Int.card_Icc, Finset.card_singleton, mul_one]
    push_cast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    ring
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc,
      Prod.mk.injEq] at h1 h2
    omega

lemma famA_polyomino : IsPolyomino (famA a k J) :=
  polyomino_of_descent _ (r := (0, 0)) (mem_famA.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩))
    (fun c => c.1.toNat + 2 * c.2.toNat) (fun c hc hcr => by
      rcases c with ⟨x, y⟩
      rw [mem_famA] at hc
      simp only [ne_eq, Prod.mk.injEq] at hc hcr
      by_cases hy : y = 1
      · refine ⟨(x, 0), mem_famA.mpr (Or.inl ⟨by omega, by omega, rfl⟩), ?_, ?_⟩ <;>
          simp only [abs_eq_max_neg] <;> omega
      · refine ⟨(x - 1, 0), mem_famA.mpr (Or.inl ⟨by omega, by omega, rfl⟩), ?_, ?_⟩ <;>
          simp only [abs_eq_max_neg] <;> omega)

lemma famA_hull : volume (convexHull ℝ (region (famA a k J)))
    = ENNReal.ofReal (((3 * a + J + 1 : ℤ) : ℝ) / 2) := by
  refine hull_exact_int (famA a k J) (xlo := 0) (xhi := a - 1) (ylo := 0) (yhi := 1)
    (fun c hc => by rw [mem_famA] at hc; omega) (fun c hc => by rw [mem_famA] at hc; omega)
    (pt [(0, 0), (a - 1, 0), (J, 1), (0, 1)]) 3 (by norm_num) ?_ ?_
    (pt [(0, 0), (a, 0), (a, 1), (J + 1, 2), (0, 2)]) 4 ?_ ?_ ?_ _ ?_ ?_
  · intro i h1 h2; interval_cases i <;> simp [pt, idet] <;> omega
  · rintro ⟨x, y⟩ hc
    rw [mem_famA] at hc
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨?_, fun i hi => ?_⟩ <;> (try interval_cases i) <;> simp [pt, idet] <;> omega
  · intro i hi
    interval_cases i
    · exact ⟨(0, 0), mem_famA.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩), by simp [pt]⟩
    · exact ⟨(a - 1, 0), mem_famA.mpr (Or.inl ⟨by omega, le_rfl, rfl⟩), by simp [pt]⟩
    · exact ⟨(a - 1, 0), mem_famA.mpr (Or.inl ⟨by omega, le_rfl, rfl⟩), by simp [pt]⟩
    · exact ⟨(J, 1), mem_famA.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by simp [pt]⟩
    · exact ⟨(0, 1), mem_famA.mpr (Or.inr (Or.inl ⟨le_rfl, by omega, rfl⟩)), by simp [pt]⟩
  · intro i j h1 h2 h3
    have : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [pt, idet] <;> omega
  · intro i h1 h2; interval_cases i <;> simp [pt, Prod.ext_iff] <;> omega
  · simp [Finset.sum_Ico_succ_top, pt, idet]; ring
  · simp [Finset.sum_Ico_succ_top, pt, idet]; ring

end FamA

/-! ### Family B: brackets -/

/-- Family B with `ε = 0`: the bar `(0, y)`, `0 ≤ y ≤ h`, the lower arm `(x, 0)`, `1 ≤ x ≤ w`, and
the upper arm `(x, h)`, `1 ≤ x ≤ j`. -/
def famB (h w j : ℤ) : Finset (ℤ × ℤ) :=
  ({0} ×ˢ Finset.Icc 0 h) ∪ (Finset.Icc 1 w ×ˢ {0}) ∪ (Finset.Icc 1 j ×ˢ {h})

/-- Family B with `ε = 1`: the cell `(0, 0)` is replaced by `(1, 1)`. -/
def famB1 (h w j : ℤ) : Finset (ℤ × ℤ) := insert (1, 1) ((famB h w j).erase (0, 0))

lemma mem_famB {h w j : ℤ} {c : ℤ × ℤ} : c ∈ famB h w j ↔
    (c.1 = 0 ∧ 0 ≤ c.2 ∧ c.2 ≤ h) ∨ (1 ≤ c.1 ∧ c.1 ≤ w ∧ c.2 = 0) ∨
      (1 ≤ c.1 ∧ c.1 ≤ j ∧ c.2 = h) := by
  rcases c with ⟨x, y⟩
  simp only [famB, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
  tauto

lemma mem_famB1 {h w j : ℤ} {c : ℤ × ℤ} : c ∈ famB1 h w j ↔
    (c.1 = 1 ∧ c.2 = 1) ∨ (¬ (c.1 = 0 ∧ c.2 = 0) ∧ ((c.1 = 0 ∧ 0 ≤ c.2 ∧ c.2 ≤ h) ∨
      (1 ≤ c.1 ∧ c.1 ≤ w ∧ c.2 = 0) ∨ (1 ≤ c.1 ∧ c.1 ≤ j ∧ c.2 = h))) := by
  rcases c with ⟨x, y⟩
  simp only [famB1, Finset.mem_insert, Finset.mem_erase, mem_famB, Prod.mk.injEq, ne_eq]

section FamB
variable {h w j : ℤ} (hh : 2 ≤ h) (hw : 1 ≤ w) (hj0 : 0 ≤ j) (hjw : j ≤ w)
include hh hw hj0 hjw

lemma card_famB : ((famB h w j).card : ℤ) = h + 1 + w + j := by
  rw [famB, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Int.card_Icc, Finset.card_singleton, mul_one, one_mul]
    push_cast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
    ring
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at h1 h2
    omega

lemma card_famB1 : ((famB1 h w j).card : ℤ) = h + 1 + w + j := by
  rw [famB1, Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
  · have := card_famB hh hw hj0 hjw
    have h1 : 1 ≤ (famB h w j).card := Finset.card_pos.mpr ⟨(0, 0), mem_famB.mpr
      (Or.inl ⟨rfl, le_rfl, by omega⟩)⟩
    push_cast [h1]; omega
  · exact mem_famB.mpr (Or.inl ⟨rfl, le_rfl, by omega⟩)
  · rw [Finset.mem_erase, mem_famB]; simp only; omega

lemma famB_polyomino : IsPolyomino (famB h w j) :=
  polyomino_of_descent _ (r := (0, 0)) (mem_famB.mpr (Or.inl ⟨rfl, le_rfl, by omega⟩))
    (fun c => c.1.toNat + c.2.toNat) (fun c hc hcr => by
      rcases c with ⟨x, y⟩
      rw [mem_famB] at hc
      simp only [ne_eq, Prod.mk.injEq] at hc hcr
      by_cases hx : x = 0
      · refine ⟨(0, y - 1), mem_famB.mpr (Or.inl ⟨rfl, by omega, by omega⟩), ?_, ?_⟩ <;>
          simp only [abs_eq_max_neg] <;> omega
      · refine ⟨(x - 1, y), mem_famB.mpr ?_, ?_, ?_⟩ <;> (try simp only [abs_eq_max_neg]) <;>
          (try dsimp only) <;> omega)

lemma famB1_polyomino (hw2 : 2 ≤ w) : IsPolyomino (famB1 h w j) :=
  polyomino_of_descent _ (r := (0, 1))
    (mem_famB1.mpr (Or.inr ⟨by simp, Or.inl ⟨rfl, by norm_num, by omega⟩⟩))
    (fun c => c.1.toNat + (c.2 - 1).natAbs) (fun c hc hcr => by
      rcases c with ⟨x, y⟩
      rw [mem_famB1] at hc
      simp only [ne_eq, Prod.mk.injEq] at hc hcr
      by_cases hx : x = 0
      · refine ⟨(0, y - 1), mem_famB1.mpr (Or.inr ⟨by simp only; omega,
          Or.inl ⟨rfl, by omega, by omega⟩⟩), ?_, ?_⟩ <;> simp only [abs_eq_max_neg] <;> omega
      · by_cases h11 : x = 1 ∧ y ≤ 1
        · refine ⟨(x - y, 1), mem_famB1.mpr ?_, ?_, ?_⟩ <;>
            simp only [abs_eq_max_neg, and_true] <;> omega
        · refine ⟨(x - 1, y), mem_famB1.mpr ?_, ?_, ?_⟩ <;> (try simp only [abs_eq_max_neg]) <;>
            (try dsimp only) <;> omega)

lemma famB_hull : volume (convexHull ℝ (region (famB h w j)))
    = ENNReal.ofReal (((w * h + j * h + 2 * w + 2 * h + 2 : ℤ) : ℝ) / 2) := by
  have bx : ∀ c ∈ famB h w j, 0 ≤ c.1 ∧ c.1 ≤ w := fun c hc => by rw [mem_famB] at hc; omega
  have by' : ∀ c ∈ famB h w j, 0 ≤ c.2 ∧ c.2 ≤ h := fun c hc => by rw [mem_famB] at hc; omega
  have pm : ∀ i ≤ 4, ∃ c ∈ famB h w j,
      c.1 ≤ (pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] i).1 ∧
      (pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] i).1 ≤ c.1 + 1 ∧
      c.2 ≤ (pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] i).2 ∧
      (pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] i).2 ≤ c.2 + 1 := by
    intro i hi
    interval_cases i
    · exact ⟨(0, 0), mem_famB.mpr (Or.inl ⟨rfl, le_rfl, by omega⟩), by simp [pt]⟩
    · exact ⟨(w, 0), mem_famB.mpr (Or.inr (Or.inl ⟨hw, le_rfl, rfl⟩)), by simp [pt]⟩
    · exact ⟨(w, 0), mem_famB.mpr (Or.inr (Or.inl ⟨hw, le_rfl, rfl⟩)), by simp [pt]⟩
    · rcases (show j = 0 ∨ 1 ≤ j by omega) with hj | hj
      · exact ⟨(0, h), mem_famB.mpr (Or.inl ⟨rfl, by omega, le_rfl⟩), by simp [pt, hj]⟩
      · exact ⟨(j, h), mem_famB.mpr (Or.inr (Or.inr ⟨hj, le_rfl, rfl⟩)), by simp [pt]⟩
    · exact ⟨(0, h), mem_famB.mpr (Or.inl ⟨rfl, by omega, le_rfl⟩), by simp [pt]⟩
  have pd : ∀ i k, 1 ≤ i → i < k → k ≤ 4 →
      0 ≤ idet (pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] i -
        pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] 0)
        (pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] k -
        pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] 0) := by
    intro i k h1 h2 h3
    have : i ≤ 4 := by omega
    interval_cases i <;> interval_cases k <;> simp [pt, idet] <;> nlinarith
  have pn : ∀ i, 1 ≤ i → i ≤ 4 →
      pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] i ≠
        pt [(0, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1)] 0 := by
    intro i h1 h2; interval_cases i <;> simp [pt, Prod.ext_iff] <;> omega
  rcases (show j = 0 ∨ 1 ≤ j by omega) with hj | hj
  · refine hull_exact_int (famB h w j) bx by' (pt [(0, 0), (w, 0), (0, h)]) 2 le_rfl ?_ ?_
      _ 4 pm pd pn _ ?_ ?_
    · intro i h1 h2; interval_cases i; simp [pt, idet]; nlinarith
    · rintro ⟨x, y⟩ hc
      rw [mem_famB] at hc
      refine ⟨?_, fun i hi => ?_⟩
      · simp [pt, idet]; rcases hc with hc | hc | hc <;> nlinarith
      · interval_cases i <;> simp [pt, idet] <;> rcases hc with hc | hc | hc <;> nlinarith
    · subst hj; simp [Finset.sum_Ico_succ_top, pt, idet]; ring
    · subst hj; simp [Finset.sum_Ico_succ_top, pt, idet]; ring
  · refine hull_exact_int (famB h w j) bx by' (pt [(0, 0), (w, 0), (j, h), (0, h)]) 3
      (by norm_num) ?_ ?_ _ 4 pm pd pn _ ?_ ?_
    · intro i h1 h2; interval_cases i <;> simp [pt, idet] <;> nlinarith
    · rintro ⟨x, y⟩ hc
      rw [mem_famB] at hc
      refine ⟨?_, fun i hi => ?_⟩
      · simp [pt, idet]; rcases hc with hc | hc | hc <;> nlinarith
      · interval_cases i <;> simp [pt, idet] <;> rcases hc with hc | hc | hc <;> nlinarith
    · simp [Finset.sum_Ico_succ_top, pt, idet]; ring
    · simp [Finset.sum_Ico_succ_top, pt, idet]; ring

lemma famB1_hull (hw2 : 2 ≤ w) : volume (convexHull ℝ (region (famB1 h w j)))
    = ENNReal.ofReal (((w * h + j * h + 2 * w + 2 * h + 1 : ℤ) : ℝ) / 2) := by
  have bx : ∀ c ∈ famB1 h w j, 0 ≤ c.1 ∧ c.1 ≤ w := fun c hc => by rw [mem_famB1] at hc; omega
  have by' : ∀ c ∈ famB1 h w j, 0 ≤ c.2 ∧ c.2 ≤ h := fun c hc => by rw [mem_famB1] at hc; omega
  set P := pt [(1, 0), (w + 1, 0), (w + 1, 1), (j + 1, h + 1), (0, h + 1), (0, 1)] with hP
  have pm : ∀ i ≤ 5, ∃ c ∈ famB1 h w j, c.1 ≤ (P i).1 ∧ (P i).1 ≤ c.1 + 1 ∧ c.2 ≤ (P i).2 ∧
      (P i).2 ≤ c.2 + 1 := by
    intro i hi
    interval_cases i
    · exact ⟨(1, 0), mem_famB1.mpr (Or.inr ⟨by simp, Or.inr (Or.inl ⟨le_rfl, by omega, rfl⟩)⟩),
        by simp [P, pt]⟩
    · exact ⟨(w, 0), mem_famB1.mpr (Or.inr ⟨by simp only; omega,
        Or.inr (Or.inl ⟨by omega, le_rfl, rfl⟩)⟩), by simp [P, pt]⟩
    · exact ⟨(w, 0), mem_famB1.mpr (Or.inr ⟨by simp only; omega,
        Or.inr (Or.inl ⟨by omega, le_rfl, rfl⟩)⟩), by simp [P, pt]⟩
    · rcases (show j = 0 ∨ 1 ≤ j by omega) with hj | hj
      · exact ⟨(0, h), mem_famB1.mpr (Or.inr ⟨by simp only; omega,
          Or.inl ⟨rfl, by omega, le_rfl⟩⟩), by simp [P, pt, hj]⟩
      · exact ⟨(j, h), mem_famB1.mpr (Or.inr ⟨by simp only; omega,
          Or.inr (Or.inr ⟨hj, le_rfl, rfl⟩)⟩), by simp [P, pt]⟩
    · exact ⟨(0, h), mem_famB1.mpr (Or.inr ⟨by simp only; omega,
        Or.inl ⟨rfl, by omega, le_rfl⟩⟩), by simp [P, pt]⟩
    · exact ⟨(0, 1), mem_famB1.mpr (Or.inr ⟨by simp, Or.inl ⟨rfl, by norm_num, by omega⟩⟩),
        by simp [P, pt]⟩
  have pd : ∀ i k, 1 ≤ i → i < k → k ≤ 5 → 0 ≤ idet (P i - P 0) (P k - P 0) := by
    intro i k h1 h2 h3
    have : i ≤ 5 := by omega
    interval_cases i <;> interval_cases k <;> simp [P, pt, idet] <;> nlinarith
  have pn : ∀ i, 1 ≤ i → i ≤ 5 → P i ≠ P 0 := by
    intro i h1 h2; interval_cases i <;> simp [P, pt, Prod.ext_iff] <;> omega
  rcases (show j = 0 ∨ 1 ≤ j by omega) with hj | hj
  · refine hull_exact_int (famB1 h w j) bx by' (pt [(1, 0), (w, 0), (0, h), (0, 1)]) 3
      (by norm_num) ?_ ?_ P 5 pm pd pn _ ?_ ?_
    · intro i h1 h2; interval_cases i <;> simp [pt, idet] <;> nlinarith
    · rintro ⟨x, y⟩ hc
      rw [mem_famB1] at hc
      simp only at hc
      refine ⟨?_, fun i hi => ?_⟩
      · simp [pt, idet]; rcases hc with hc | ⟨hc0, hc | hc | hc⟩ <;> omega
      · interval_cases i <;> simp [pt, idet] <;> rcases hc with hc | ⟨hc0, hc | hc | hc⟩ <;>
          nlinarith
    · subst hj; simp [Finset.sum_Ico_succ_top, P, pt, idet]; ring
    · subst hj; simp [Finset.sum_Ico_succ_top, pt, idet]; ring
  · refine hull_exact_int (famB1 h w j) bx by' (pt [(1, 0), (w, 0), (j, h), (0, h), (0, 1)]) 4
      (by norm_num) ?_ ?_ P 5 pm pd pn _ ?_ ?_
    · intro i h1 h2; interval_cases i <;> simp [pt, idet] <;> nlinarith
    · rintro ⟨x, y⟩ hc
      rw [mem_famB1] at hc
      simp only at hc
      refine ⟨?_, fun i hi => ?_⟩
      · simp [pt, idet]; rcases hc with hc | ⟨hc0, hc | hc | hc⟩ <;> omega
      · interval_cases i <;> simp [pt, idet] <;> rcases hc with hc | ⟨hc0, hc | hc | hc⟩ <;>
          nlinarith
    · simp [Finset.sum_Ico_succ_top, P, pt, idet]; ring
    · simp [Finset.sum_Ico_succ_top, pt, idet]; ring

end FamB

/-! ### A rectangle minus a corner -/

/-- The `s × t` rectangle without its upper right cell. -/
def rectMinus (s t : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 0 (s - 1) ×ˢ Finset.Icc 0 (t - 1)).erase (s - 1, t - 1)

lemma mem_rectMinus {s t : ℤ} {c : ℤ × ℤ} : c ∈ rectMinus s t ↔
    0 ≤ c.1 ∧ c.1 ≤ s - 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ t - 1 ∧ ¬ (c.1 = s - 1 ∧ c.2 = t - 1) := by
  rcases c with ⟨x, y⟩
  simp only [rectMinus, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, ne_eq,
    Prod.mk.injEq]
  tauto

section Rect
variable {s t : ℤ} (hs : 3 ≤ s) (ht : 3 ≤ t)
include hs ht

lemma card_rectMinus : ((rectMinus s t).card : ℤ) = s * t - 1 := by
  rw [rectMinus, Finset.card_erase_of_mem (by simp; omega)]
  have h1 : 1 ≤ (Finset.Icc 0 (s - 1) ×ˢ Finset.Icc 0 (t - 1)).card :=
    Finset.card_pos.mpr ⟨(0, 0), by simp; omega⟩
  push_cast [h1]
  simp only [Finset.card_product, Int.card_Icc]
  push_cast
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  ring

lemma rectMinus_polyomino : IsPolyomino (rectMinus s t) :=
  polyomino_of_descent _ (r := (0, 0)) (mem_rectMinus.mpr ⟨le_rfl, by omega, le_rfl, by omega,
    by omega⟩) (fun c => c.1.toNat + c.2.toNat) (fun c hc hcr => by
      rcases c with ⟨x, y⟩
      rw [mem_rectMinus] at hc
      simp only [ne_eq, Prod.mk.injEq] at hc hcr
      by_cases hx : x = 0
      · refine ⟨(0, y - 1), mem_rectMinus.mpr ?_, ?_, ?_⟩ <;> simp only [abs_eq_max_neg] <;>
          omega
      · refine ⟨(x - 1, y), mem_rectMinus.mpr ?_, ?_, ?_⟩ <;> simp only [abs_eq_max_neg] <;>
          omega)

lemma rectMinus_hull : volume (convexHull ℝ (region (rectMinus s t)))
    = ENNReal.ofReal (((2 * s * t - 1 : ℤ) : ℝ) / 2) := by
  refine hull_exact_int (rectMinus s t) (xlo := 0) (xhi := s - 1) (ylo := 0) (yhi := t - 1)
    (fun c hc => by rw [mem_rectMinus] at hc; omega)
    (fun c hc => by rw [mem_rectMinus] at hc; omega)
    (pt [(0, 0), (s - 1, 0), (s - 1, t - 2), (s - 2, t - 1), (0, t - 1)]) 4 (by norm_num) ?_ ?_
    (pt [(0, 0), (s, 0), (s, t - 1), (s - 1, t), (0, t)]) 4 ?_ ?_ ?_ _ ?_ ?_
  · intro i h1 h2; interval_cases i <;> simp [pt, idet] <;> nlinarith
  · rintro ⟨x, y⟩ hc
    rw [mem_rectMinus] at hc
    simp only at hc
    refine ⟨?_, fun i hi => ?_⟩
    · simp [pt, idet]; nlinarith
    · interval_cases i <;> simp [pt, idet] <;> first | omega | nlinarith
  · intro i hi
    interval_cases i
    · exact ⟨(0, 0), mem_rectMinus.mpr (by simp only; omega), by simp [pt] <;> omega⟩
    · exact ⟨(s - 1, 0), mem_rectMinus.mpr (by simp only; omega), by simp [pt] <;> omega⟩
    · exact ⟨(s - 1, t - 2), mem_rectMinus.mpr (by simp only; omega), by simp [pt] <;> omega⟩
    · exact ⟨(s - 2, t - 1), mem_rectMinus.mpr (by simp only; omega), by simp [pt] <;> omega⟩
    · exact ⟨(0, t - 1), mem_rectMinus.mpr (by simp only; omega), by simp [pt] <;> omega⟩
  · intro i j h1 h2 h3
    have : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [pt, idet] <;> nlinarith
  · intro i h1 h2; interval_cases i <;> simp [pt, Prod.ext_iff] <;> omega
  · simp [Finset.sum_Ico_succ_top, pt, idet]; ring
  · simp [Finset.sum_Ico_succ_top, pt, idet]; ring

end Rect

/-! ### Sufficiency in Theorem 3 -/

lemma ofReal_half_eq {V : ℤ} {n m : ℕ} (h : V = 2 * n + m) :
    ENNReal.ofReal ((V : ℝ) / 2) = ENNReal.ofReal ((n : ℝ) + (m : ℝ) / 2) := by
  congr 1
  have : (V : ℝ) = 2 * n + m := by exact_mod_cast h
  rw [this]; ring

/-- **Source, Theorem 3 of Part I, sufficiency.** For `n ≥ 1` and every integer `m` with
`0 ≤ m ≤ ⌊(n-1)/2⌋ ⌊n/2⌋`, except `m = 1` when `n + 1` is prime, some polyomino with `n` cells
has convex hull of area exactly `n + m/2`. -/
theorem areas_attained (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ (n - 1) / 2 * (n / 2))
    (h1 : m = 1 → ¬ (n + 1).Prime) :
    ∃ S : Finset (ℤ × ℤ), IsPolyomino S ∧ S.card = n ∧
      volume (convexHull ℝ (region S)) = ENNReal.ofReal ((n : ℝ) + (m : ℝ) / 2) := by
  -- the maximum
  by_cases hM : m = (n - 1) / 2 * (n / 2)
  · subst hM; exact polyomino_hull_max_attained n hn
  -- the bar
  by_cases h0 : m = 0
  · subst h0
    refine ⟨bar n, bar_polyomino (by exact_mod_cast hn), card_bar n, ?_⟩
    rw [bar_hull n hn]; simp
  have hlt : m < (n - 1) / 2 * (n / 2) := lt_of_le_of_ne hm hM
  -- small `n`
  have hn5 : 5 ≤ n := by
    by_contra hn5
    interval_cases n <;> simp at hlt
    · omega
    · exact h1 (by omega) (by norm_num)
  by_cases hm1 : m = 1
  · subst hm1
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- `n + 1` is odd and composite: a rectangle minus a corner
      obtain ⟨u, hu, hu2, hun⟩ := Nat.exists_dvd_of_not_prime2 (by omega) (h1 rfl)
      obtain ⟨v, hv⟩ := hu
      have hu3 : 3 ≤ u := by
        rcases (show u = 2 ∨ 3 ≤ u by omega) with rfl | h
        · omega
        · exact h
      have hv3 : 3 ≤ v := by
        rcases (show v ≤ 2 ∨ 3 ≤ v by omega) with h | h
        · interval_cases v <;> omega
        · exact h
      refine ⟨rectMinus u v, rectMinus_polyomino (by exact_mod_cast hu3) (by exact_mod_cast hv3),
        ?_, ?_⟩
      · have := card_rectMinus (s := u) (t := v) (by exact_mod_cast hu3) (by exact_mod_cast hv3)
        have e : (u : ℤ) * v = n + 1 := by exact_mod_cast hv.symm
        omega
      · rw [rectMinus_hull (by exact_mod_cast hu3) (by exact_mod_cast hv3)]
        apply ofReal_half_eq
        have e : (u : ℤ) * v = n + 1 := by exact_mod_cast hv.symm
        push_cast; linarith
    · -- `n` odd: Family A
      refine ⟨famA (r + 1) r (r - 1), famA_polyomino (by omega) (by omega) le_rfl (by omega), ?_, ?_⟩
      · have := card_famA (a := r + 1) (k := r) (J := r - 1) (by omega) (by omega) le_rfl
          (by omega)
        omega
      · rw [famA_hull (by omega) (by omega) le_rfl (by omega)]
        apply ofReal_half_eq; push_cast; omega
  by_cases hA : m ≤ 2 * n - 8
  · -- Family A
    obtain ⟨a, ha1, ha2⟩ : ∃ a : ℤ, 2 * (n : ℤ) ≤ 4 * a - m ∧ 4 * a ≤ m + 2 * n + 3 :=
      ⟨((m + 2 * n + 3) / 4 : ℕ), by omega, by omega⟩
    refine ⟨famA a (n - a) (m + 2 * n - 3 * a - 1),
      famA_polyomino (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
    · have := card_famA (a := a) (k := n - a) (J := m + 2 * n - 3 * a - 1) (by omega) (by omega)
        (by omega) (by omega)
      omega
    · rw [famA_hull (by omega) (by omega) (by omega) (by omega)]
      apply ofReal_half_eq; ring
  · -- Family B
    have hex : ∃ h, 2 ≤ h ∧ m ≤ h * (n - 1 - h) :=
      ⟨(n - 1) / 2, by omega, by
        have : n - 1 - (n - 1) / 2 = n / 2 := by omega
        rw [this]; exact hm⟩
    classical
    set h := Nat.find hex with hdef
    obtain ⟨hh2, hP⟩ := Nat.find_spec hex
    have hle : h ≤ (n - 1) / 2 := Nat.find_min' hex ⟨by omega, by
        have : n - 1 - (n - 1) / 2 = n / 2 := by omega
        rw [this]; exact hm⟩
    set s := n - 1 - h with hsdef
    have hs : s + h + 1 = n := by omega
    have hhs : h ≤ s := by omega
    generalize hPdef : h * s = P at hP
    have ht : P - m ≤ s := by
      rcases (show h = 2 ∨ 3 ≤ h by omega) with h2 | h3
      · rw [h2] at hPdef; omega
      · have hmin := Nat.find_min hex (show h - 1 < h by omega)
        simp only [not_and, not_le] at hmin
        have e1 : n - 1 - (h - 1) = s + 1 := by omega
        rw [e1] at hmin
        have hX := hmin (by omega)
        have e2 : (h - 1) * (s + 1) + s + 1 = P + h := by
          rw [← hPdef]
          zify [show 1 ≤ h by omega]; ring
        generalize (h - 1) * (s + 1) = X at hX e2
        omega
    set t := P - m with htdef
    set j := t / 2
    set w := s - j
    have hPw : (w : ℤ) * h + j * h = P := by
      rw [← add_mul, ← hPdef]; push_cast
      have : (w : ℤ) + j = s := by simp only [w]; omega
      rw [this, mul_comm]
    rcases Nat.mod_two_eq_zero_or_one t with he | he
    · refine ⟨famB h w j, famB_polyomino (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
      · have := card_famB (h := (h : ℤ)) (w := w) (j := j) (by omega) (by omega) (by omega)
          (by omega)
        omega
      · rw [famB_hull (by omega) (by omega) (by omega) (by omega)]
        apply ofReal_half_eq
        have : (2 * j : ℤ) = t := by omega
        push_cast at hPw ⊢; omega
    · refine ⟨famB1 h w j, famB1_polyomino (by omega) (by omega) (by omega) (by omega)
        (by omega), ?_, ?_⟩
      · have := card_famB1 (h := (h : ℤ)) (w := w) (j := j) (by omega) (by omega) (by omega)
          (by omega)
        omega
      · rw [famB1_hull (by omega) (by omega) (by omega) (by omega) (by omega)]
        apply ofReal_half_eq
        have : (2 * j + 1 : ℤ) = t := by omega
        push_cast at hPw ⊢; omega

end DiscreteGeometry.Item26
