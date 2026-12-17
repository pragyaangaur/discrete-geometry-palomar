module

public import DiscreteGeometry.DimLemmaA
public import DiscreteGeometry.DimLemma1

@[expose] public section

/-!
# Gori's upper bound for connected systems of segments

Let `s₁, …, s_m` be vectors in `ℝ^k` and `[qᵢ, qᵢ + sᵢ]` segments whose union is connected.
Gori's Theorem 1.4 bounds the volume of the convex hull of the union by
`(1/k!) ∑ |det(s_{i₁}, …, s_{i_k})|` over all `k`-sets of indices. We write the sum over all maps
`σ : Fin k → ι` (`gsum`): maps that repeat an index give a zero determinant and each `k`-set is
counted `k!` times, so the bound reads `vol ≤ gsum / (k!)²` (`gori`).

Proof. Grow the system one segment at a time, each new segment meeting the hull of the earlier
ones (`Reach`). A segment in direction `s` through a point `p` of a compact convex set `Y` adds at
most `|s_r| / k · vol_{k−1}(π_r B Y)` by Lemma A, applied once on each side of `p` after the shear
`B` (`shear`, determinant one) that turns `s` into `s_r e_r`. The projection `π_r B` maps the
earlier segments to a connected system in `ℝ^{k−1}`, so induction on the dimension bounds the new
term, and the bound adds up because `det(s_σ) = ± s_r det_{k−1}(π_r B s_τ)` when `σ` uses the new
index exactly once (`gsum_insert`).
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

/-! ### The shear -/

/-- The vector `w` with `x − x_r w` sending `s` to `s_r e_r`. -/
noncomputable def shearVec {d : ℕ} (s : Fin d → ℝ) (r : Fin d) : Fin d → ℝ :=
  (s r)⁻¹ • (s - Pi.single r (s r))

/-- The shear `x ↦ x − x_r w`. -/
noncomputable def shear {d : ℕ} (s : Fin d → ℝ) (r : Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.id - (LinearMap.proj r).smulRight (shearVec s r)

lemma shear_apply {d : ℕ} (s : Fin d → ℝ) (r : Fin d) (x : Fin d → ℝ) :
    shear s r x = x - x r • shearVec s r := rfl

lemma shearVec_r {d : ℕ} (s : Fin d → ℝ) (r : Fin d) : shearVec s r r = 0 := by
  simp [shearVec]

lemma shear_s {d : ℕ} (s : Fin d → ℝ) {r : Fin d} (hr : s r ≠ 0) :
    shear s r s = s r • Pi.single r (1 : ℝ) := by
  rw [shear_apply, shearVec, smul_smul, mul_inv_cancel₀ hr, one_smul]
  funext j
  by_cases hj : j = r
  · subst hj; simp
  · simp [hj]

lemma det_shear {d : ℕ} (s : Fin d → ℝ) (r : Fin d) : LinearMap.det (shear s r) = 1 := by
  have h : shear s r = Matrix.toLin' (1 + Matrix.replicateCol Unit (-shearVec s r)
      * Matrix.replicateRow Unit (Pi.single r (1 : ℝ))) := by
    apply LinearMap.ext; intro x
    rw [shear_apply, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
    funext j
    simp [Matrix.mulVec, dotProduct, Matrix.replicateCol, Matrix.replicateRow, Pi.single_apply,
      sub_eq_add_neg, mul_comm, Matrix.mul_apply]
  rw [h, LinearMap.det_toLin', Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply, shearVec_r]

lemma volume_shear {d : ℕ} (s : Fin d → ℝ) (r : Fin d) (X : Set (Fin d → ℝ)) :
    volume (shear s r '' X) = volume X := by
  rw [Measure.addHaar_image_linearMap, det_shear]; simp

/-! ### Lemma A in any direction -/

/-- Forgetting coordinate `r`, as a linear map. -/
noncomputable def projL {n : ℕ} (r : Fin (n + 1)) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.funLeft ℝ ℝ r.succAbove

lemma projL_apply {n : ℕ} (r : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (m : Fin n) :
    projL r x m = x (r.succAbove m) := rfl

lemma projL_single {n : ℕ} (r : Fin (n + 1)) (a : ℝ) : projL r (a • Pi.single r (1 : ℝ)) = 0 := by
  funext m; simp [projL_apply, Fin.succAbove_ne]

lemma lemmaA_dir {n : ℕ} {Y : Set (Fin (n + 1) → ℝ)} (hY : Convex ℝ Y) (hYc : IsCompact Y)
    {q : Fin (n + 1) → ℝ} (hq : q ∈ Y) (s : Fin (n + 1) → ℝ) {r : Fin (n + 1)} (hr : s r ≠ 0)
    (t : ℝ) :
    volume (convexHull ℝ (insert (q + t • s) Y))
      ≤ volume Y + ENNReal.ofReal (|t * s r| / (n + 1)) * volume (projL r '' (shear s r '' Y)) := by
  rw [← volume_shear s r (convexHull ℝ _), (shear s r).image_convexHull, image_insert_eq,
    map_add, map_smul, shear_s s hr, smul_smul]
  have h := lemmaA (hY.linear_image (shear s r))
    (hYc.image (shear s r).continuous_of_finiteDimensional) (mem_image_of_mem _ hq) r (t * s r)
  rw [volume_shear] at h
  exact h

lemma projL_shear_hull {n : ℕ} {Y : Set (Fin (n + 1) → ℝ)} (hY : Convex ℝ Y)
    {p : Fin (n + 1) → ℝ} (hp : p ∈ Y) (s : Fin (n + 1) → ℝ) {r : Fin (n + 1)} (hr : s r ≠ 0)
    (t : ℝ) :
    projL r '' (shear s r '' convexHull ℝ (insert (p + t • s) Y)) = projL r '' (shear s r '' Y) := by
  rw [(shear s r).image_convexHull, (projL r).image_convexHull, image_insert_eq, image_insert_eq,
    map_add, map_smul, shear_s s hr, map_add, map_smul, projL_single, smul_zero, add_zero,
    insert_eq_of_mem (mem_image_of_mem _ (mem_image_of_mem _ hp))]
  exact ((hY.linear_image _).linear_image _).convexHull_eq

/-- **Adding one segment.** A segment `[q, q + s]` that meets the compact convex set `Y` adds at
most `|s_r| / (n + 1) · vol(π_r B Y)`. -/
lemma seg_step {n : ℕ} {Y : Set (Fin (n + 1) → ℝ)} (hY : Convex ℝ Y) (hYc : IsCompact Y)
    {q s : Fin (n + 1) → ℝ} (hmeet : (segment ℝ q (q + s) ∩ Y).Nonempty) {r : Fin (n + 1)}
    (hr : s r ≠ 0) :
    volume (convexHull ℝ (Y ∪ segment ℝ q (q + s)))
      ≤ volume Y + ENNReal.ofReal (|s r| / (n + 1)) * volume (projL r '' (shear s r '' Y)) := by
  obtain ⟨p, hps, hpY⟩ := hmeet
  rw [segment_eq_image] at hps
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := hps
  set p := (1 - c) • q + c • (q + s) with hpdef
  have hp1 : p + (1 - c) • s = q + s := by rw [hpdef]; module
  have hp2 : p + (-c) • s = q := by rw [hpdef]; module
  set Y' := convexHull ℝ (insert (p + (1 - c) • s) Y)
  have hY'c : Convex ℝ Y' := convex_convexHull ℝ _
  have hY'k : IsCompact Y' := by
    simp only [Y']
    rw [convexHull_insert ⟨p, hpY⟩, hY.convexHull_eq]
    exact isCompact_convexJoin_singleton _ hYc
  have hpY' : p ∈ Y' := subset_convexHull ℝ _ (mem_insert_of_mem _ hpY)
  have hsub : convexHull ℝ (Y ∪ segment ℝ q (q + s)) ⊆ convexHull ℝ (insert (p + (-c) • s) Y') := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    have hq : q ∈ convexHull ℝ (insert (p + (-c) • s) Y') :=
      subset_convexHull ℝ _ (by rw [hp2]; exact mem_insert _ _)
    have hqs : q + s ∈ convexHull ℝ (insert (p + (-c) • s) Y') :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ (subset_convexHull ℝ _ (by rw [hp1]; exact mem_insert _ _)))
    refine union_subset ?_ ((convex_convexHull ℝ _).segment_subset hq hqs)
    intro y hy
    exact subset_convexHull ℝ _ (mem_insert_of_mem _ (subset_convexHull ℝ _ (mem_insert_of_mem _ hy)))
  have h1 := lemmaA_dir hY'c hY'k hpY' s hr (-c)
  have h2 := lemmaA_dir hY hYc hpY s hr (1 - c)
  rw [projL_shear_hull hY hpY s hr] at h1
  refine (measure_mono hsub).trans (h1.trans ?_)
  calc volume Y' + ENNReal.ofReal (|-c * s r| / (n + 1)) * volume (projL r '' (shear s r '' Y))
      ≤ volume Y + ENNReal.ofReal (|(1 - c) * s r| / (n + 1)) * volume (projL r '' (shear s r '' Y))
        + ENNReal.ofReal (|-c * s r| / (n + 1)) * volume (projL r '' (shear s r '' Y)) := by gcongr
    _ = _ := by
      rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 3
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hc0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - c)]
      ring

/-! ### The determinant sum -/

/-- The determinant of the vectors `s (σ c)` as columns. -/
noncomputable def detF {k : ℕ} {ι : Type*} (s : ι → Fin k → ℝ) (σ : Fin k → ι) : ℝ :=
  (Matrix.of fun j c => s (σ c) j).det

/-- Gori's sum: `∑ |det(s_{σ 0}, …, s_{σ (k−1)})|` over all maps `σ` into `R`. -/
noncomputable def gsum {k : ℕ} {ι : Type*} (s : ι → Fin k → ℝ) (R : Finset ι) : ℝ :=
  ∑ σ ∈ Fintype.piFinset (fun _ : Fin k => R), |detF s σ|

lemma gsum_nonneg {k : ℕ} {ι : Type*} (s : ι → Fin k → ℝ) (R : Finset ι) : 0 ≤ gsum s R :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma detF_shear {n : ℕ} {ι : Type*} (s : ι → Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ)
    (r : Fin (n + 1)) (σ : Fin (n + 1) → ι) :
    detF (fun m => shear v r (s m)) σ = detF s σ := by
  have h : (Matrix.of fun j c => shear v r (s (σ c)) j)
      = LinearMap.toMatrix' (shear v r) * Matrix.of fun j c => s (σ c) j := by
    ext j c
    have := congrFun (LinearMap.toMatrix'_mulVec (shear v r) (s (σ c))) j
    rw [Matrix.of_apply, ← this]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  unfold detF
  rw [h, Matrix.det_mul, LinearMap.det_toMatrix', det_shear, one_mul]

lemma detF_insert {n : ℕ} {ι : Type*} (s : ι → Fin (n + 1) → ℝ) (i : ι) {r : Fin (n + 1)}
    (hr : s i r ≠ 0) (c : Fin (n + 1)) (τ : Fin n → ι) :
    |detF s (Fin.insertNth (α := fun _ => ι) c i τ)|
      = |s i r| * |detF (fun m => projL r (shear (s i) r (s m))) τ| := by
  rw [← detF_shear s (s i) r]
  unfold detF
  have hsub : (Matrix.of fun j c' => shear (s i) r (s (Fin.insertNth (α := fun _ => ι) c i τ c')) j).submatrix
      r.succAbove c.succAbove = Matrix.of fun j m => projL r (shear (s i) r (s (τ m))) j := by
    ext j m
    simp [projL_apply, Fin.insertNth_apply_succAbove]
  rw [Matrix.det_succ_column _ c, Finset.sum_eq_single r]
  · rw [hsub]
    simp only [Matrix.of_apply, Fin.insertNth_apply_same, shear_s _ hr, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · intro b _ hb
    simp [Fin.insertNth_apply_same, shear_s _ hr, hb]
  · simp

lemma gsum_insert {n : ℕ} {ι : Type*} [DecidableEq ι] (s : ι → Fin (n + 1) → ℝ) {R : Finset ι}
    {i : ι} (hi : i ∉ R) {r : Fin (n + 1)} (hr : s i r ≠ 0) :
    gsum s R + (n + 1) * |s i r| * gsum (fun m => projL r (shear (s i) r (s m))) R
      ≤ gsum s (insert i R) := by
  set P := Fintype.piFinset (fun _ : Fin (n + 1) => R)
  set Q := Fintype.piFinset (fun _ : Fin n => R)
  set ins : Fin (n + 1) → (Fin n → ι) → (Fin (n + 1) → ι) :=
    fun c τ => Fin.insertNth (α := fun _ => ι) c i τ
  set T := Finset.univ.biUnion fun c => Q.image (ins c)
  have hins_c : ∀ c τ, ins c τ c = i := fun c τ => Fin.insertNth_apply_same _ _ _
  have hins_o : ∀ c τ m, ins c τ (c.succAbove m) = τ m :=
    fun c τ m => Fin.insertNth_apply_succAbove _ _ _ _
  have hinj : ∀ c, Set.InjOn (ins c) Q := by
    intro c τ _ τ' _ h
    funext m; rw [← hins_o c τ m, ← hins_o c τ' m, h]
  have hdisj : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro σ hσ hT
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hc
    exact hi (by have := Fintype.mem_piFinset.mp hσ c; rwa [hins_c] at this)
  have hpw : ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
      fun c => Q.image (ins c) := by
    intro c _ c' _ hcc'
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨τ', hτ', h⟩ := Finset.mem_image.mp h2
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hcc'
    have h1 := hins_o c' τ' m
    rw [h, hm, hins_c] at h1
    exact hi (h1 ▸ Fintype.mem_piFinset.mp hτ' m)
  have hsub : P ∪ T ⊆ Fintype.piFinset (fun _ : Fin (n + 1) => insert i R) := by
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h | h
    · exact Fintype.mem_piFinset.mpr fun c =>
        Finset.mem_insert_of_mem (Fintype.mem_piFinset.mp h c)
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hc
      refine Fintype.mem_piFinset.mpr fun c' => ?_
      rcases eq_or_ne c' c with rfl | hne
      · rw [hins_c]; exact Finset.mem_insert_self _ _
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hne
        rw [hins_o]; exact Finset.mem_insert_of_mem (Fintype.mem_piFinset.mp hτ m)
  have hT : ∑ σ ∈ T, |detF s σ|
      = (n + 1) * |s i r| * gsum (fun m => projL r (shear (s i) r (s m))) R := by
    rw [Finset.sum_biUnion hpw]
    simp_rw [Finset.sum_image (hinj _), ins, detF_insert s i hr]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring_nf
    rfl
  rw [← hT]
  unfold gsum
  rw [← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-! ### Growing a system one segment at a time -/

/-- The segment `[qᵢ, qᵢ + sᵢ]`. -/
def segS {k : ℕ} {ι : Type*} (q s : ι → Fin k → ℝ) (i : ι) : Set (Fin k → ℝ) :=
  segment ℝ (q i) (q i + s i)

/-- The hull of a base point and the segments with index in `R`. -/
def hullR {k : ℕ} {ι : Type*} (p0 : Fin k → ℝ) (q s : ι → Fin k → ℝ) (R : Finset ι) :
    Set (Fin k → ℝ) :=
  convexHull ℝ (insert p0 (⋃ j ∈ R, segS q s j))

/-- The index sets reached by adding segments that meet the hull of the earlier ones. -/
inductive Reach {k : ℕ} {ι : Type*} [DecidableEq ι] (p0 : Fin k → ℝ) (q s : ι → Fin k → ℝ) :
    Finset ι → Prop
  | empty : Reach p0 q s ∅
  | step {R : Finset ι} {i : ι} : Reach p0 q s R → i ∉ R →
      (segS q s i ∩ hullR p0 q s R).Nonempty → Reach p0 q s (insert i R)

lemma hullR_insert {k : ℕ} {ι : Type*} [DecidableEq ι] (p0 : Fin k → ℝ) (q s : ι → Fin k → ℝ)
    (R : Finset ι) (i : ι) :
    hullR p0 q s (insert i R) = convexHull ℝ (hullR p0 q s R ∪ segS q s i) := by
  rw [hullR, hullR, convexHull_convexHull_union_left, Finset.set_biUnion_insert]
  congr 1
  ext x; simp only [mem_insert_iff, mem_union]; tauto

lemma image_segS {k l : ℕ} {ι : Type*} (L : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ)) (q s : ι → Fin k → ℝ)
    (i : ι) : L '' segS q s i = segS (fun j => L (q j)) (fun j => L (s j)) i := by
  rw [segS, segS, ← map_add]
  exact image_segment ℝ L.toAffineMap _ _

lemma image_hullR {k l : ℕ} {ι : Type*} (L : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ)) (p0 : Fin k → ℝ)
    (q s : ι → Fin k → ℝ) (R : Finset ι) :
    L '' hullR p0 q s R = hullR (L p0) (fun j => L (q j)) (fun j => L (s j)) R := by
  rw [hullR, hullR, L.image_convexHull, image_insert_eq, image_iUnion₂]
  simp_rw [image_segS]

lemma Reach.map {k l : ℕ} {ι : Type*} [DecidableEq ι] (L : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ))
    {p0 : Fin k → ℝ} {q s : ι → Fin k → ℝ} {R : Finset ι} (h : Reach p0 q s R) :
    Reach (L p0) (fun j => L (q j)) (fun j => L (s j)) R := by
  induction h with
  | empty => exact Reach.empty
  | step _ hi hm ih =>
    refine Reach.step ih hi ?_
    obtain ⟨x, hx1, hx2⟩ := hm
    refine ⟨L x, ?_, ?_⟩
    · rw [← image_segS]; exact mem_image_of_mem _ hx1
    · rw [← image_hullR]; exact mem_image_of_mem _ hx2

lemma isCompact_segS {k : ℕ} {ι : Type*} (q s : ι → Fin k → ℝ) (i : ι) : IsCompact (segS q s i) := by
  rw [segS, ← convexHull_pair]
  exact (Set.toFinite _).isCompact_convexHull ℝ

lemma isCompact_hullR {k : ℕ} {ι : Type*} (p0 : Fin k → ℝ) (q s : ι → Fin k → ℝ) (R : Finset ι) :
    IsCompact (hullR p0 q s R) := by
  have h : hullR p0 q s R = convexHull ℝ (insert p0 (⋃ j ∈ R, ({q j, q j + s j} : Set _))) := by
    refine subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · refine insert_subset (subset_convexHull ℝ _ (mem_insert _ _)) ?_
      refine iUnion₂_subset fun j hj => (convex_convexHull ℝ _).segment_subset ?_ ?_
      · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_biUnion hj (mem_insert _ _)))
      · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_biUnion hj (mem_insert_of_mem _ rfl)))
    · refine insert_subset_insert (iUnion₂_mono fun j _ => ?_)
      exact insert_subset (left_mem_segment ℝ _ _) (singleton_subset_iff.mpr (right_mem_segment ℝ _ _))
  rw [h]
  exact ((R.finite_toSet.biUnion fun j _ => toFinite _).insert p0).isCompact_convexHull ℝ

lemma gsum_mono {k : ℕ} {ι : Type*} (s : ι → Fin k → ℝ) {R R' : Finset ι} (h : R ⊆ R') :
    gsum s R ≤ gsum s R' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Fintype.piFinset_subset _ _ fun _ => h)
    fun _ _ _ => abs_nonneg _

lemma gsum_zero_dim {ι : Type*} (s : ι → Fin 0 → ℝ) (R : Finset ι) : gsum s R = 1 := by
  rw [gsum, Fintype.piFinset_of_isEmpty]
  simp [detF]

/-- **Gori's bound for grown systems.** -/
theorem gori_reach : ∀ (n : ℕ) {ι : Type*} [DecidableEq ι] (p0 : Fin n → ℝ)
    (q s : ι → Fin n → ℝ) (R : Finset ι), Reach p0 q s R →
    volume (hullR p0 q s R) ≤ ENNReal.ofReal (gsum s R / (n.factorial : ℝ) ^ 2) := by
  intro n
  induction n with
  | zero =>
    intro ι _ p0 q s R _
    rw [gsum_zero_dim]
    simp only [Nat.factorial_zero, Nat.cast_one, one_pow, div_one, ENNReal.ofReal_one]
    exact (measure_mono (subset_univ _)).trans volume_univ_fin_zero.le
  | succ n ihn =>
    intro ι _ p0 q s R h
    induction h with
    | empty =>
      rw [hullR]
      simp
    | @step R i hR hi hm ih =>
      rw [hullR_insert]
      by_cases hs : s i = 0
      · have hseg : segS q s i = {q i} := by rw [segS, hs, add_zero, segment_same]
        rw [hseg] at hm ⊢
        obtain ⟨x, hx1, hx2⟩ := hm
        rw [mem_singleton_iff] at hx1; subst hx1
        have hcv : convexHull ℝ (hullR p0 q s R) = hullR p0 q s R :=
          Convex.convexHull_eq (convex_convexHull ℝ _)
        rw [union_singleton, insert_eq_of_mem hx2, hcv]
        refine ih.trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        exact gsum_mono s (Finset.subset_insert _ _)
      obtain ⟨r, hr⟩ : ∃ r, s i r ≠ 0 := by
        by_contra hc; push Not at hc; exact hs (funext hc)
      set L := projL r ∘ₗ shear (s i) r
      have hstep : volume (convexHull ℝ (hullR p0 q s R ∪ segS q s i)) ≤ volume (hullR p0 q s R)
          + ENNReal.ofReal (|s i r| / (n + 1)) * volume (projL r '' (shear (s i) r '' hullR p0 q s R)) :=
        seg_step (convex_convexHull ℝ _) (isCompact_hullR p0 q s R) hm hr
      have hproj : projL r '' (shear (s i) r '' hullR p0 q s R)
          = hullR (L p0) (fun j => L (q j)) (fun j => L (s j)) R := by
        rw [← image_hullR, LinearMap.coe_comp, image_comp]
      rw [hproj] at hstep
      have h2 := ihn (L p0) (fun j => L (q j)) (fun j => L (s j)) R (hR.map L)
      have hgi := gsum_insert s hi hr
      refine hstep.trans ((add_le_add ih (mul_le_mul' le_rfl h2)).trans ?_)
      set a := gsum s R
      set b := gsum (fun j => L (s j)) R
      have hb : b = gsum (fun m => projL r (shear (s i) r (s m))) R := rfl
      rw [← hb] at hgi
      have ha0 : 0 ≤ a := gsum_nonneg _ _
      have hb0 : 0 ≤ b := gsum_nonneg _ _
      have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      calc a / (((n : ℝ) + 1) * n.factorial) ^ 2 + |s i r| / ((n : ℝ) + 1) * (b / (n.factorial : ℝ) ^ 2)
          = (a + (n + 1) * |s i r| * b) / (((n : ℝ) + 1) * n.factorial) ^ 2 := by
            field_simp
        _ ≤ gsum s (insert i R) / (((n : ℝ) + 1) * n.factorial) ^ 2 := by gcongr

/-! ### Connected systems -/

lemma reach_single {k : ℕ} {ι : Type*} [DecidableEq ι] (q s : ι → Fin k → ℝ) (i0 : ι) :
    Reach (q i0) q s {i0} := by
  have := Reach.step (R := ∅) (i := i0) (Reach.empty (p0 := q i0) (q := q) (s := s))
    (Finset.notMem_empty _) ⟨q i0, left_mem_segment ℝ _ _, by
      rw [hullR]; exact subset_convexHull ℝ _ (mem_insert _ _)⟩
  simpa using this

lemma reach_grow {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {q s : ι → Fin k → ℝ}
    (hc : IsPreconnected (⋃ i, segS q s i)) {i0 : ι} {R : Finset ι} (h0 : i0 ∈ R)
    (hR : R ≠ Finset.univ) : ∃ i ∉ R, (segS q s i ∩ hullR (q i0) q s R).Nonempty := by
  by_contra hne
  push Not at hne
  set u := ⋃ j ∈ R, segS q s j
  set v := ⋃ j ∈ (Finset.univ \ R), segS q s j
  have hu : IsClosed u := (R.isCompact_biUnion fun j _ => isCompact_segS q s j).isClosed
  have hv : IsClosed v := ((Finset.univ \ R).isCompact_biUnion fun j _ => isCompact_segS q s j).isClosed
  have huH : u ⊆ hullR (q i0) q s R :=
    (subset_insert _ _).trans (subset_convexHull ℝ _)
  have hcover : (⋃ i, segS q s i) ⊆ u ∪ v := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hjR : j ∈ R
    · exact Or.inl (mem_biUnion hjR hj)
    · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjR⟩) hj)
  have hdisj : (⋃ i, segS q s i) ∩ (u ∩ v) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hxu hxv
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxv
    have hjR : j ∉ R := (Finset.mem_sdiff.mp hj).2
    exact (Set.not_nonempty_iff_eq_empty.mpr (hne j hjR)) ⟨x, hxj, huH hxu⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hc) u v hu hv hcover hdisj with h | h
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ R := by
      by_contra hc'; push Not at hc'; exact hR (Finset.eq_univ_of_forall hc')
    have hq : q j ∈ segS q s j := left_mem_segment ℝ _ _
    exact (Set.not_nonempty_iff_eq_empty.mpr (hne j hj))
      ⟨q j, hq, huH (h (mem_iUnion_of_mem j hq))⟩
  · have hq : q i0 ∈ segS q s i0 := left_mem_segment ℝ _ _
    have hxv := h (mem_iUnion_of_mem i0 hq)
    have hxu : q i0 ∈ u := mem_biUnion h0 hq
    have : q i0 ∈ (⋃ i, segS q s i) ∩ (u ∩ v) := ⟨mem_iUnion_of_mem i0 hq, hxu, hxv⟩
    rw [hdisj] at this; exact this

lemma reach_univ {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {q s : ι → Fin k → ℝ}
    (hc : IsPreconnected (⋃ i, segS q s i)) (i0 : ι) : Reach (q i0) q s Finset.univ := by
  set C := (Finset.univ : Finset (Finset ι)).filter fun R => Reach (q i0) q s R ∧ i0 ∈ R
  have hC : C.Nonempty := ⟨{i0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    reach_single q s i0, Finset.mem_singleton_self _⟩⟩
  obtain ⟨R, hRC, hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨-, hR, h0⟩ := Finset.mem_filter.mp hRC
  by_contra hne
  have hRu : R ≠ Finset.univ := fun h => hne (h ▸ hR)
  obtain ⟨i, hi, hm⟩ := reach_grow hc h0 hRu
  have := hmax (insert i R) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.step hi hm,
    Finset.mem_insert_of_mem h0⟩)
  rw [Finset.card_insert_of_notMem hi] at this
  omega

/-- **Gori's upper bound** for a connected system of segments `[qᵢ, qᵢ + sᵢ]` in `ℝ^k`. -/
theorem gori {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (q s : ι → Fin k → ℝ)
    (hc : IsPreconnected (⋃ i, segment ℝ (q i) (q i + s i))) :
    volume (convexHull ℝ (⋃ i, segment ℝ (q i) (q i + s i)))
      ≤ ENNReal.ofReal (gsum s Finset.univ / (k.factorial : ℝ) ^ 2) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h := gori_reach k (q i0) q s _ (reach_univ (s := s) hc i0)
  have heq : hullR (q i0) q s Finset.univ = convexHull ℝ (⋃ i, segment ℝ (q i) (q i + s i)) := by
    rw [hullR]
    congr 1
    simp only [Finset.mem_univ, iUnion_true]
    exact insert_eq_of_mem (mem_iUnion_of_mem i0 (left_mem_segment ℝ _ _))
  rwa [heq] at h

end DiscreteGeometry.Dim
