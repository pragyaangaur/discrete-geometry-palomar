module

public import DiscreteGeometry.Plane.Triangle

@[expose] public section

/-!
# The sharp corner lemma (Source, Part II, Lemma 8.4)

Let `g, g'` be vectors with `det(g, g') = 1`, let `F` be a finite set of points and `B` its convex
hull, and let `q` be a point with `q - g, q - g' ∈ B`. With the functionals `φ' = det(·, g')` and
`φ = det(g, ·)` (so `φ(g) = 0`, `φ(g') = 1`, `φ'(g) = 1`, `φ'(g') = 0`),

  `area conv(B ∪ {q}) - area B ≤ (M_φ'(B) + M_φ(B) - M_{φ+φ'}(B)) / 2`

where `M_ψ(B) = max_B ψ`. The factor `1/2` appears because Source measures areas in cells, and a cell
has measure `1/2` in lattice coordinates.

The proof here differs from Source's, which runs along the boundary of a polygon. If `q ∈ B` there
is nothing to prove. Otherwise a separating functional gives the two extreme rays from `q`
through `B`, at points `u, v` of `F`. For any chain `u = r₀, r₁, …, r₄ = v` of points of `B` that
turns counterclockwise, the new part of the hull lies in the triangles `q rᵢ rᵢ₊₁`
(`hull_insert_subset`). A case analysis on the position of a point `P` of `F` where `φ + φ'` is
maximal chooses a chain whose triangles have total area at most the bound.
-/

namespace HullPlane

open MeasureTheory Set

lemma det2_coords (g g' w1 w2 : ℝ × ℝ) (h : det2 g g' = 1) :
    det2 w1 w2 = det2 w1 g' * det2 g w2 - det2 g w1 * det2 w2 g' := by
  have : det2 w1 w2 * det2 g g' = det2 w1 g' * det2 g w2 - det2 g w1 * det2 w2 g' := by
    simp only [det2]; ring
  rw [h, mul_one] at this; exact this

lemma decomp (g g' w : ℝ × ℝ) (h : det2 g g' = 1) :
    w = det2 w g' • g + det2 g w • g' := by
  have h1 : w.1 * det2 g g' = det2 w g' * g.1 + det2 g w * g'.1 := by simp only [det2]; ring
  have h2 : w.2 * det2 g g' = det2 w g' * g.2 + det2 g w * g'.2 := by simp only [det2]; ring
  rw [h, mul_one] at h1 h2
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; exact h1
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact h2

/-- Two points of a convex set seen from an outside point `q` in the same direction lie on one
ray from `q`. -/
lemma parallel_pos {B : Set (ℝ × ℝ)} (hB : Convex ℝ B) {q r z : ℝ × ℝ} (hq : q ∉ B)
    (hr : r ∈ B) (hz : z ∈ B) (hd : det2 (r - q) (z - q) = 0) :
    ∃ μ : ℝ, 0 < μ ∧ z - q = μ • (r - q) := by
  have hR : r - q ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hq (h ▸ hr)
  simp only [det2] at hd
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, z - q = μ • (r - q) := by
    by_cases h1 : (r - q).1 = 0
    · have h2 : (r - q).2 ≠ 0 := by
        intro h2; exact hR (Prod.ext h1 h2)
      refine ⟨(z - q).2 / (r - q).2, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left h2
      · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
    · refine ⟨(z - q).1 / (r - q).1, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
      · simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linarith
  refine ⟨μ, ?_, hμ⟩
  by_contra hμ0
  push Not at hμ0
  apply hq
  have h1μ : 0 < 1 - μ := by linarith
  have hq' : q = (1 / (1 - μ)) • z + (-μ / (1 - μ)) • r := by
    have hz' : z = q + μ • (r - q) := by rw [← hμ]; abel
    rw [hz']
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> field_simp <;> ring
  rw [hq']
  exact hB hz hr (by positivity) (div_nonneg (by linarith) h1μ.le) (by field_simp; ring)

/-- A point in the cone at `q` spanned by `r, r'` is a nonnegative combination of them. -/
lemma cone_decomp {B : Set (ℝ × ℝ)} (hB : Convex ℝ B) {q r r' z : ℝ × ℝ} (hq : q ∉ B)
    (hr : r ∈ B) (hr' : r' ∈ B) (hz : z ∈ B) (h0 : 0 ≤ det2 (r - q) (r' - q))
    (h1 : 0 ≤ det2 (r - q) (z - q)) (h2 : 0 ≤ det2 (z - q) (r' - q)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ z - q = α • (r - q) + β • (r' - q) := by
  rcases h0.lt_or_eq with hD | hD
  · refine ⟨det2 (z - q) (r' - q) / det2 (r - q) (r' - q),
      det2 (r - q) (z - q) / det2 (r - q) (r' - q), div_nonneg h2 hD.le, div_nonneg h1 hD.le, ?_⟩
    have hD' := hD.ne'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  · obtain ⟨κ, hκ, hκe⟩ := parallel_pos hB hq hr hr' hD.symm
    have h2' : det2 (z - q) (r' - q) = κ * det2 (z - q) (r - q) := by
      rw [hκe]; simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hanti : det2 (z - q) (r - q) = -det2 (r - q) (z - q) := by simp only [det2]; ring
    have hzero : det2 (r - q) (z - q) = 0 := by
      rw [h2', hanti] at h2
      have : det2 (r - q) (z - q) ≤ 0 := by nlinarith
      linarith
    obtain ⟨μ, hμ, hμe⟩ := parallel_pos hB hq hr hz hzero
    exact ⟨μ, 0, hμ.le, le_rfl, by rw [hμe, zero_smul, add_zero]⟩

/-- The chord argument: a point between `q` and a point `z` of the cone over `r, r'` lies in `B`
or in the triangle `q r r'`. -/
lemma seg_cover {B : Set (ℝ × ℝ)} (hB : Convex ℝ B) {q r r' z : ℝ × ℝ} (hq : q ∉ B)
    (hr : r ∈ B) (hr' : r' ∈ B) (hz : z ∈ B) (h0 : 0 ≤ det2 (r - q) (r' - q))
    (h1 : 0 ≤ det2 (r - q) (z - q)) (h2 : 0 ≤ det2 (z - q) (r' - q)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : q + t • (z - q) ∈ B ∪ tri q r r' := by
  obtain ⟨α, β, hα, hβ, he⟩ := cone_decomp hB hq hr hr' hz h0 h1 h2
  by_cases hs : t * (α + β) ≤ 1
  · right
    refine ⟨(t * α, t * β), ⟨by positivity, by positivity, by nlinarith⟩, ?_⟩
    simp only
    rw [he, smul_add, smul_smul, smul_smul]
    abel
  · left
    push Not at hs
    have hab : 1 < α + β := by nlinarith
    have hab0 : 0 < α + β := by linarith
    set c : ℝ × ℝ := (α / (α + β)) • r + (β / (α + β)) • r' with hc
    have hcB : c ∈ B := hB hr hr' (div_nonneg hα hab0.le) (div_nonneg hβ hab0.le)
      (by field_simp)
    -- `z - q = (α + β) (c - q)`
    have hzc : z - q = (α + β) • (c - q) := by
      rw [he, hc]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
    set μ := (t * (α + β) - 1) / (α + β - 1) with hμ
    have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (by linarith)
    have hμ1 : μ ≤ 1 := by
      rw [hμ, div_le_one (by linarith)]; nlinarith
    have hw : q + t • (z - q) = (1 - μ) • c + μ • z := by
      have hz' : z = q + (α + β) • (c - q) := by rw [← hzc]; abel
      rw [hz', show q + (α + β) • (c - q) - q = (α + β) • (c - q) by abel]
      have hne : α + β - 1 ≠ 0 := by linarith
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, hμ] <;> field_simp <;> ring
    rw [hw]
    exact hB hcB hz (by linarith) hμ0 (by ring)

/-- **Covering by triangles.** If `u = r₀, …, r₄ = v` is a counterclockwise chain in `B` from the
first to the last ray through `B` seen from `q ∉ B`, the hull of `B ∪ {q}` is covered by `B` and
the four triangles `q rᵢ rᵢ₊₁`. -/
lemma hull_insert_subset {B : Set (ℝ × ℝ)} (hB : Convex ℝ B) (hne : B.Nonempty) {q : ℝ × ℝ}
    (hq : q ∉ B) (r : ℕ → ℝ × ℝ) (hr : ∀ i ≤ 4, r i ∈ B)
    (hch : ∀ i < 4, 0 ≤ det2 (r i - q) (r (i + 1) - q))
    (hu : ∀ z ∈ B, 0 ≤ det2 (r 0 - q) (z - q)) (hv : ∀ z ∈ B, 0 ≤ det2 (z - q) (r 4 - q)) :
    convexHull ℝ (insert q B) ⊆
      B ∪ (tri q (r 0) (r 1) ∪ tri q (r 1) (r 2) ∪ tri q (r 2) (r 3) ∪ tri q (r 3) (r 4)) := by
  rw [convexHull_insert hne, hB.convexHull_eq]
  intro w hw
  rw [mem_convexJoin] at hw
  obtain ⟨a, ha, z, hz, hwz⟩ := hw
  rw [mem_singleton_iff] at ha
  rw [ha, segment_eq_image'] at hwz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hwz
  have anti : ∀ x y : ℝ × ℝ, det2 x y = -det2 y x := fun x y => by simp only [det2]; ring
  have cov : ∀ i < 4, 0 ≤ det2 (r i - q) (z - q) → 0 ≤ det2 (z - q) (r (i + 1) - q) →
      q + t • (z - q) ∈ B ∪ tri q (r i) (r (i + 1)) := fun i hi h1 h2 =>
    seg_cover hB hq (hr i (by omega)) (hr (i + 1) (by omega)) hz (hch i hi) h1 h2 ht0 ht1
  have sub : ∀ i < 4, B ∪ tri q (r i) (r (i + 1)) ⊆
      B ∪ (tri q (r 0) (r 1) ∪ tri q (r 1) (r 2) ∪ tri q (r 2) (r 3) ∪ tri q (r 3) (r 4)) := by
    intro i hi
    apply union_subset_union_right
    interval_cases i
    · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
    · exact subset_union_right.trans (subset_union_left.trans subset_union_left)
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  by_cases c1 : 0 ≤ det2 (z - q) (r 1 - q)
  · exact sub 0 (by norm_num) (cov 0 (by norm_num) (hu z hz) c1)
  by_cases c2 : 0 ≤ det2 (z - q) (r 2 - q)
  · exact sub 1 (by norm_num) (cov 1 (by norm_num) (by rw [anti]; linarith) c2)
  by_cases c3 : 0 ≤ det2 (z - q) (r 3 - q)
  · exact sub 2 (by norm_num) (cov 2 (by norm_num) (by rw [anti]; linarith) c3)
  · exact sub 3 (by norm_num) (cov 3 (by norm_num) (by rw [anti]; linarith) (hv z hz))

lemma volume_hull_insert_le {B : Set (ℝ × ℝ)} (hB : Convex ℝ B) (hne : B.Nonempty) {q : ℝ × ℝ}
    (hq : q ∉ B) (r : ℕ → ℝ × ℝ) (hr : ∀ i ≤ 4, r i ∈ B)
    (hch : ∀ i < 4, 0 ≤ det2 (r i - q) (r (i + 1) - q))
    (hu : ∀ z ∈ B, 0 ≤ det2 (r 0 - q) (z - q)) (hv : ∀ z ∈ B, 0 ≤ det2 (z - q) (r 4 - q)) :
    volume (convexHull ℝ (insert q B)) ≤ volume B + ENNReal.ofReal
      ((det2 (r 0 - q) (r 1 - q) + det2 (r 1 - q) (r 2 - q) + det2 (r 2 - q) (r 3 - q)
        + det2 (r 3 - q) (r 4 - q)) / 2) := by
  have hsub := hull_insert_subset hB hne hq r hr hch hu hv
  have h0 := hch 0 (by norm_num)
  have h1 := hch 1 (by norm_num)
  have h2 := hch 2 (by norm_num)
  have h3 := hch 3 (by norm_num)
  calc volume (convexHull ℝ (insert q B))
      ≤ volume (B ∪ (tri q (r 0) (r 1) ∪ tri q (r 1) (r 2) ∪ tri q (r 2) (r 3) ∪
          tri q (r 3) (r 4))) := measure_mono hsub
    _ ≤ volume B + (volume (tri q (r 0) (r 1)) + volume (tri q (r 1) (r 2))
          + volume (tri q (r 2) (r 3)) + volume (tri q (r 3) (r 4))) := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ = _ := by
        rw [volume_tri, volume_tri, volume_tri, volume_tri, abs_of_nonneg h0, abs_of_nonneg h1,
          abs_of_nonneg h2, abs_of_nonneg h3,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

/-- The convex hull of a finite set is convex, compact and nonempty. -/
lemma convex_hull_facts (F : Finset (ℝ × ℝ)) :
    Convex ℝ (convexHull ℝ (F : Set (ℝ × ℝ))) ∧ IsClosed (convexHull ℝ (F : Set (ℝ × ℝ))) :=
  ⟨convex_convexHull ℝ _, (F.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed⟩

/-- **Extreme rays.** If `q` is outside the hull of a nonempty finite set `F`, some `u ∈ F` has
all of the hull on the counterclockwise side of the ray `q u`, and some `v ∈ F` has it on the
clockwise side of `q v`. -/
lemma exists_extreme (F : Finset (ℝ × ℝ)) (hF : F.Nonempty) {q : ℝ × ℝ}
    (hq : q ∉ convexHull ℝ (F : Set (ℝ × ℝ))) :
    ∃ u ∈ F, ∃ v ∈ F, (∀ z ∈ convexHull ℝ (F : Set (ℝ × ℝ)), 0 ≤ det2 (u - q) (z - q)) ∧
      (∀ z ∈ convexHull ℝ (F : Set (ℝ × ℝ)), 0 ≤ det2 (z - q) (v - q)) := by
  obtain ⟨hcv, hcl⟩ := convex_hull_facts F
  obtain ⟨f, c, hfq, hfB⟩ := geometric_hahn_banach_point_closed hcv hcl hq
  have hf : ∀ w : ℝ × ℝ, f w = f (1, 0) * w.1 + f (0, 1) * w.2 := by
    intro w
    have : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  set l1 := f (1, 0)
  set l2 := f (0, 1)
  set L : ℝ × ℝ → ℝ := fun w => l1 * (w - q).1 + l2 * (w - q).2
  set G : ℝ × ℝ → ℝ := fun w => -l2 * (w - q).1 + l1 * (w - q).2
  have hL : ∀ z ∈ convexHull ℝ (F : Set (ℝ × ℝ)), 0 < L z := by
    intro z hz
    have h1 := hfB z hz
    rw [hf] at h1 hfq
    simp only [L, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  have hF' : ∀ z ∈ F, z ∈ convexHull ℝ (F : Set (ℝ × ℝ)) := fun z hz =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr hz)
  have hl : 0 < l1 ^ 2 + l2 ^ 2 := by
    obtain ⟨z0, hz0⟩ := hF
    have := hL z0 (hF' z0 hz0)
    by_contra hcon
    have e1 : l1 = 0 := by nlinarith [sq_nonneg l1, sq_nonneg l2]
    have e2 : l2 = 0 := by nlinarith [sq_nonneg l1, sq_nonneg l2]
    simp only [L, e1, e2, zero_mul, add_zero] at this
    exact lt_irrefl 0 this
  -- the key identity
  have key : ∀ x z : ℝ × ℝ, L x * G z - G x * L z = (l1 ^ 2 + l2 ^ 2) * det2 (x - q) (z - q) := by
    intro x z; simp only [L, G, det2]; ring
  have halfplane : ∀ x : ℝ × ℝ, Convex ℝ {z : ℝ × ℝ | 0 ≤ det2 (x - q) (z - q)} := by
    intro x z1 hz1 z2 hz2 a b ha hb hab
    simp only [mem_setOf_eq] at hz1 hz2 ⊢
    have e : det2 (x - q) (a • z1 + b • z2 - q) = a * det2 (x - q) (z1 - q) + b * det2 (x - q) (z2 - q) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  have halfplane' : ∀ x : ℝ × ℝ, Convex ℝ {z : ℝ × ℝ | 0 ≤ det2 (z - q) (x - q)} := by
    intro x z1 hz1 z2 hz2 a b ha hb hab
    simp only [mem_setOf_eq] at hz1 hz2 ⊢
    have e : det2 (a • z1 + b • z2 - q) (x - q) = a * det2 (z1 - q) (x - q) + b * det2 (z2 - q) (x - q) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  obtain ⟨u, hu, humin⟩ := F.exists_min_image (fun w => G w / L w) hF
  obtain ⟨v, hv, hvmax⟩ := F.exists_max_image (fun w => G w / L w) hF
  refine ⟨u, hu, v, hv, ?_, ?_⟩
  · have hsub : (F : Set (ℝ × ℝ)) ⊆ {z | 0 ≤ det2 (u - q) (z - q)} := by
      intro z hz
      have h1 := humin z hz
      have hLu := hL u (hF' u hu)
      have hLz := hL z (hF' z hz)
      rw [div_le_div_iff₀ hLu hLz] at h1
      have := key u z
      simp only [mem_setOf_eq]
      by_contra hneg; push Not at hneg
      nlinarith
    exact fun z hz => convexHull_min hsub (halfplane u) hz
  · have hsub : (F : Set (ℝ × ℝ)) ⊆ {z | 0 ≤ det2 (z - q) (v - q)} := by
      intro z hz
      have h1 := hvmax z hz
      have hLv := hL v (hF' v hv)
      have hLz := hL z (hF' z hz)
      rw [div_le_div_iff₀ hLz hLv] at h1
      have := key z v
      simp only [mem_setOf_eq]
      by_contra hneg; push Not at hneg
      nlinarith
    exact fun z hz => convexHull_min hsub (halfplane' v) hz

/-- **The sharp corner lemma.** -/
theorem sharp_corner (F : Finset (ℝ × ℝ)) (hF : F.Nonempty) (q g g' : ℝ × ℝ)
    (hgg : det2 g g' = 1) (ha : q - g ∈ convexHull ℝ (F : Set (ℝ × ℝ)))
    (hb : q - g' ∈ convexHull ℝ (F : Set (ℝ × ℝ))) :
    volume (convexHull ℝ (insert q (convexHull ℝ (F : Set (ℝ × ℝ)))))
      ≤ volume (convexHull ℝ (F : Set (ℝ × ℝ))) + ENNReal.ofReal
        ((F.sup' hF (fun w => det2 w g') + F.sup' hF (fun w => det2 g w)
          - F.sup' hF (fun w => det2 w g' + det2 g w)) / 2) := by
  set B := convexHull ℝ (F : Set (ℝ × ℝ))
  obtain ⟨hcv, -⟩ := convex_hull_facts F
  by_cases hqB : q ∈ B
  · rw [insert_eq_of_mem hqB, hcv.convexHull_eq]
    exact le_self_add
  -- coordinates relative to `q`
  set x : ℝ × ℝ → ℝ := fun w => det2 (w - q) g'
  set y : ℝ × ℝ → ℝ := fun w => det2 g (w - q)
  have hdet : ∀ w1 w2, det2 (w1 - q) (w2 - q) = x w1 * y w2 - y w1 * x w2 :=
    fun w1 w2 => det2_coords g g' _ _ hgg
  set MX := F.sup' hF (fun w => det2 w g')
  set MY := F.sup' hF (fun w => det2 g w)
  set MS := F.sup' hF (fun w => det2 w g' + det2 g w)
  have ex : ∀ w, x w = det2 w g' - det2 q g' := fun w => by simp only [x, det2]; simp; ring
  have ey : ∀ w, y w = det2 g w - det2 g q := fun w => by simp only [y, det2]; simp; ring
  have hX : ∀ w ∈ F, x w ≤ MX - det2 q g' := fun w hw => by
    rw [ex]; linarith [Finset.le_sup' (fun w => det2 w g') hw]
  have hY : ∀ w ∈ F, y w ≤ MY - det2 g q := fun w hw => by
    rw [ey]; linarith [Finset.le_sup' (fun w => det2 g w) hw]
  obtain ⟨P, hP, hPS⟩ := F.exists_mem_eq_sup' hF (fun w => det2 w g' + det2 g w)
  have hPS' : x P + y P = MS - det2 q g' - det2 g q := by
    rw [ex, ey]; simp only [MS, hPS]; ring
  have hPX : x P ≤ MX - det2 q g' := hX P hP
  have hPY : y P ≤ MY - det2 g q := hY P hP
  have hS : ∀ w ∈ F, x w + y w ≤ x P + y P := fun w hw => by
    rw [hPS', ex, ey]; linarith [Finset.le_sup' (fun w => det2 w g' + det2 g w) hw]
  -- the two corner points
  set a := q - g
  set b := q - g'
  have xa : x a = -1 := by simp only [x, a, det2]; simp; simp only [det2] at hgg; linarith
  have ya : y a = 0 := by simp only [y, a, det2]; simp; ring
  have xb : x b = 0 := by simp only [x, b, det2]; simp; ring
  have yb : y b = -1 := by simp only [y, b, det2]; simp; simp only [det2] at hgg; linarith
  have hFB : ∀ w ∈ F, w ∈ B := fun w hw => subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)
  have hSig : -1 ≤ x P + y P := by
    have hconvS : Convex ℝ {w : ℝ × ℝ | x w + y w ≤ x P + y P} := by
      intro z1 hz1 z2 hz2 c d hc hd hcd
      simp only [mem_setOf_eq] at hz1 hz2 ⊢
      have e : x (c • z1 + d • z2) + y (c • z1 + d • z2) = c * (x z1 + y z1) + d * (x z2 + y z2) := by
        have hd' : d = 1 - c := by linarith
        subst hd'
        simp only [x, y, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have h3 : (c + d) * (x P + y P) = x P + y P := by rw [hcd, one_mul]
      rw [e]; nlinarith [mul_le_mul_of_nonneg_left hz1 hc, mul_le_mul_of_nonneg_left hz2 hd]
    have := convexHull_min (fun w (hw : w ∈ (F : Set (ℝ × ℝ))) => hS w hw) hconvS ha
    simp only [mem_setOf_eq, xa, ya] at this; linarith
  obtain ⟨u, hu, v, hv, huext, hvext⟩ := exists_extreme F hF hqB
  have hBne : B.Nonempty := ⟨u, hFB u hu⟩
  set p1 := x P
  set p2 := y P
  -- the general estimate for a chain
  have chain := fun (r : ℕ → ℝ × ℝ) (hr : ∀ i ≤ 4, r i ∈ B)
      (hch : ∀ i < 4, 0 ≤ det2 (r i - q) (r (i + 1) - q)) (h0 : r 0 = u) (h4 : r 4 = v) =>
    volume_hull_insert_le hcv hBne hqB r hr hch (h0 ▸ huext) (h4 ▸ hvext)
  have yu : 0 ≤ y u := by
    have := huext a ha; rw [hdet, xa, ya] at this; linarith
  have xv : 0 ≤ x v := by
    have := hvext b hb; rw [hdet, xb, yb] at this; linarith
  have hfin : ∀ (r : ℕ → ℝ × ℝ) (T : ℝ), T ≤ MX + MY - MS →
      volume (convexHull ℝ (insert q B)) ≤ volume B + ENNReal.ofReal (T / 2) →
      volume (convexHull ℝ (insert q B)) ≤ volume B + ENNReal.ofReal ((MX + MY - MS) / 2) :=
    fun _ T hT h => h.trans (by gcongr)
  rcases le_or_gt p1 0 with h1 | h1 <;> rcases le_or_gt p2 0 with h2 | h2
  · -- `P` between `a` and `b`: the chain `u, a, P, b, v`
    let r : ℕ → ℝ × ℝ := fun i => if i = 0 then u else if i = 1 then a else if i = 2 then P
      else if i = 3 then b else v
    have hr : ∀ i ≤ 4, r i ∈ B := by
      intro i hi; interval_cases i <;> simp [r, hFB u hu, ha, hFB P hP, hb, hFB v hv]
    have hch : ∀ i < 4, 0 ≤ det2 (r i - q) (r (i + 1) - q) := by
      intro i hi
      interval_cases i <;> simp only [r] <;> norm_num
      · exact huext a ha
      · rw [hdet, xa, ya]; linarith
      · rw [hdet, xb, yb]; linarith
      · exact hvext b hb
    refine hfin r _ ?_ (chain r hr hch rfl rfl)
    simp only [r]; norm_num
    rw [hdet, hdet, hdet, hdet, xa, ya, xb, yb]
    have := hX v hv; have := hY u hu
    linarith
  · -- `P` before `a`
    by_cases hux : p1 ≤ x u
    · let r : ℕ → ℝ × ℝ := fun i => if i = 0 then u else if i = 4 then v else b
      have hr : ∀ i ≤ 4, r i ∈ B := by
        intro i hi; interval_cases i <;> simp [r, hFB u hu, hb, hFB v hv]
      have hch : ∀ i < 4, 0 ≤ det2 (r i - q) (r (i + 1) - q) := by
        intro i hi
        interval_cases i <;> simp only [r] <;> norm_num
        · exact huext b hb
        · simp [det2, mul_comm]
        · simp [det2, mul_comm]
        · exact hvext b hb
      refine hfin r _ ?_ (chain r hr hch rfl rfl)
      simp only [r]; norm_num
      simp only [hdet, xb, yb]
      have := hX v hv
      nlinarith
    · push Not at hux
      let r : ℕ → ℝ × ℝ := fun i => if i = 0 then u else if i = 1 then P else if i = 4 then v
        else b
      have hr : ∀ i ≤ 4, r i ∈ B := by
        intro i hi; interval_cases i <;> simp [r, hFB u hu, hb, hFB v hv, hFB P hP]
      have hch : ∀ i < 4, 0 ≤ det2 (r i - q) (r (i + 1) - q) := by
        intro i hi
        interval_cases i <;> simp only [r] <;> norm_num
        · exact huext P (hFB P hP)
        · rw [hdet, xb, yb]; linarith
        · simp [det2, mul_comm]
        · exact hvext b hb
      have huP := huext P (hFB P hP)
      rw [hdet] at huP
      refine hfin r _ ?_ (chain r hr hch rfl rfl)
      simp only [r]; norm_num
      simp only [hdet, xb, yb]
      have hxv := hX v hv
      have hyu := hY u hu
      -- `det(u, P) ≤ y(u) - p2`
      have key : x u * p2 - y u * p1 ≤ y u - p2 := by
        rcases le_or_gt 0 (p1 + 1) with h3 | h3
        · rcases le_or_gt (x u) (-1) with h4 | h4
          · nlinarith
          · -- `y u ≥ (x u / p1) p2` and `x u ≤ p1`
            nlinarith [mul_le_mul_of_nonneg_left hux.le h2.le]
        · have hsu := hS u hu
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ p1 + p2 - x u - y u) (by linarith : (0:ℝ) ≤ -(p1 + 1)),
            mul_nonneg (by linarith : (0:ℝ) ≤ p1 - x u) (by linarith : (0:ℝ) ≤ p1 + p2 + 1)]
      linarith
  · -- `P` after `b`
    by_cases hvy : p2 ≤ y v
    · let r : ℕ → ℝ × ℝ := fun i => if i = 0 then u else if i = 4 then v else a
      have hr : ∀ i ≤ 4, r i ∈ B := by
        intro i hi; interval_cases i <;> simp [r, hFB u hu, ha, hFB v hv]
      have hch : ∀ i < 4, 0 ≤ det2 (r i - q) (r (i + 1) - q) := by
        intro i hi
        interval_cases i <;> simp only [r] <;> norm_num
        · exact huext a ha
        · simp [det2, mul_comm]
        · simp [det2, mul_comm]
        · exact hvext a ha
      refine hfin r _ ?_ (chain r hr hch rfl rfl)
      simp only [r]; norm_num
      simp only [hdet, xa, ya]
      have := hY u hu
      nlinarith
    · push Not at hvy
      let r : ℕ → ℝ × ℝ := fun i => if i = 0 then u else if i = 3 then P else if i = 4 then v
        else a
      have hr : ∀ i ≤ 4, r i ∈ B := by
        intro i hi; interval_cases i <;> simp [r, hFB u hu, ha, hFB v hv, hFB P hP]
      have hch : ∀ i < 4, 0 ≤ det2 (r i - q) (r (i + 1) - q) := by
        intro i hi
        interval_cases i <;> simp only [r] <;> norm_num
        · exact huext a ha
        · simp [det2, mul_comm]
        · rw [hdet, xa, ya]; linarith
        · exact hvext P (hFB P hP)
      have hPv := hvext P (hFB P hP)
      rw [hdet] at hPv
      refine hfin r _ ?_ (chain r hr hch rfl rfl)
      simp only [r]; norm_num
      simp only [hdet, xa, ya]
      have hxv := hX v hv
      have hyu := hY u hu
      have key : p1 * y v - p2 * x v ≤ x v - p1 := by
        rcases le_or_gt 0 (p2 + 1) with h3 | h3
        · rcases le_or_gt (y v) (-1) with h4 | h4
          · nlinarith
          · nlinarith [mul_le_mul_of_nonneg_left hvy.le h1.le]
        · have hsv := hS v hv
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ p1 + p2 - x v - y v) (by linarith : (0:ℝ) ≤ -(p2 + 1)),
            mul_nonneg (by linarith : (0:ℝ) ≤ p2 - y v) (by linarith : (0:ℝ) ≤ p1 + p2 + 1)]
      linarith
  · -- `P` in the open first quadrant: `q` would lie in `B`
    exfalso
    apply hqB
    have hdP := decomp g g' (P - q) hgg
    have hq' : q = (p1 / (1 + p1 + p2)) • a + (p2 / (1 + p1 + p2)) • b
        + (1 / (1 + p1 + p2)) • P := by
      have hPq : P = q + (p1 • g + p2 • g') := by rw [← hdP]; abel
      rw [hPq]
      have hne : 1 + p1 + p2 ≠ 0 := by linarith
      ext <;> simp only [a, b, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
    rw [hq']
    have hconv : Convex ℝ B := hcv
    have hpos : 0 < 1 + p1 + p2 := by linarith
    -- a three-point convex combination
    have s1 : 0 ≤ p1 / (1 + p1 + p2) := div_nonneg h1.le hpos.le
    have s2 : 0 ≤ p2 / (1 + p1 + p2) := div_nonneg h2.le hpos.le
    have s3 : 0 ≤ 1 / (1 + p1 + p2) := div_nonneg zero_le_one hpos.le
    have hsum : p1 / (1 + p1 + p2) + p2 / (1 + p1 + p2) + 1 / (1 + p1 + p2) = 1 := by
      field_simp; ring
    have hmem := hconv.sum_mem (t := Finset.univ) (w := ![p1 / (1 + p1 + p2), p2 / (1 + p1 + p2),
      1 / (1 + p1 + p2)]) (z := ![a, b, P])
      (fun i _ => by fin_cases i <;> simp [s1, s2, hpos.le])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]; field_simp; ring)
      (fun i _ => by fin_cases i <;> simp [ha, hb, hFB P hP])
    simpa [Fin.sum_univ_succ, add_assoc] using hmem

end HullPlane
