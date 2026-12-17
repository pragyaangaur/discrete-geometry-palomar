module

public import DiscreteGeometry.Polyhex.Transport
public import DiscreteGeometry.DimCavalieri

@[expose] public section

/-! Exact planar segment addition, including degenerate compact convex sets. -/
noncomputable section
namespace Polyhex
open MeasureTheory Set
open scoped Pointwise
attribute [local instance] Classical.propDecidable

private def hslice (K : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ :=
  (fun x => (x,y)) ⁻¹' K

private lemma compact_hslice {K : Set (ℝ × ℝ)} (hc : IsCompact K) (y : ℝ) :
    IsCompact (hslice K y) := by
  refine Metric.isCompact_of_isClosed_isBounded (hc.isClosed.preimage (by fun_prop)) ?_
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun x hx => ?_
  have h := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
  exact le_trans (norm_fst_le (x,y)) h

private lemma slice_add (K : Set (ℝ × ℝ)) (y : ℝ) :
    hslice (K + segment ℝ 0 ((1 : ℝ), (0 : ℝ))) y =
    {x | ∃ s ∈ Icc (0 : ℝ) 1, x-s ∈ hslice K y} := by
  ext x
  constructor
  · rintro ⟨p,hp,v,hv,heq⟩
    obtain ⟨h0,h1,h2⟩ := mem_segment_zero_e1 hv
    refine ⟨v.1,⟨h0,h1⟩,?_⟩
    have he1 := congrArg Prod.fst heq
    have he2 := congrArg Prod.snd heq
    simp only [Prod.fst_add, Prod.snd_add] at he1 he2
    have hp' : (x-v.1,y)=p := by ext <;> linarith
    change (x-v.1,y) ∈ K
    rw [hp']; exact hp
  · rintro ⟨s,hs,hx⟩
    refine ⟨(x-s,y),hx,(s,0),?_,?_⟩
    · rw [segment_eq_image']
      refine ⟨s,hs,?_⟩
      simp
    · ext <;> simp

private lemma slice_volume_add {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hv : Convex ℝ K) (y : ℝ) :
    volume (hslice (K + segment ℝ 0 ((1 : ℝ), (0 : ℝ))) y) =
    volume (hslice K y) + (if (hslice K y).Nonempty then 1 else 0) := by
  classical
  rw [slice_add]
  split_ifs with hne
  · have hconv : Convex ℝ (hslice K y) := (section_ordConnected hv y).convex
    have hI := DiscreteGeometry.Dim.eq_Icc_of_convex (compact_hslice hc y) hconv hne
    set a := sInf (hslice K y)
    set b := sSup (hslice K y)
    have hab : a ≤ b := by
      obtain ⟨x,hx⟩ := hne
      rw [hI] at hx
      exact hx.1.trans hx.2
    have hset : {x | ∃ s ∈ Icc (0 : ℝ) 1, x-s ∈ hslice K y} = Icc a (b+1) := by
      rw [hI]
      ext x
      simp only [mem_ofPred_eq,mem_Icc]
      constructor
      · rintro ⟨s,⟨hs0,hs1⟩,h1,h2⟩; constructor <;> linarith
      · rintro ⟨h1,h2⟩
        by_cases hxb : x ≤ b
        · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩
        · exact ⟨x-b,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    rw [hset,hI,Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by linarith) zero_le_one]
    congr 1; ring
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

/-- Adding a horizontal unit segment increases area by the vertical projection length. -/
theorem volume_add_segment_e1_eq {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hv : Convex ℝ K) :
    volume (K + segment ℝ 0 ((1 : ℝ), (0 : ℝ))) =
    volume K + volume (Prod.snd '' K) := by
  classical
  have hseg : IsCompact (segment ℝ (0 : ℝ × ℝ) (1,0)) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have key : ∀ L : Set (ℝ × ℝ), MeasurableSet L → volume L = ∫⁻ y, volume (hslice L y) := by
    intro L hL
    rw [Measure.volume_eq_prod,Measure.prod_apply_symm hL]
    rfl
  rw [key _ (hc.add hseg).isClosed.measurableSet,key _ hc.isClosed.measurableSet]
  simp_rw [slice_volume_add hc hv]
  have hind : ∀ y, (if (hslice K y).Nonempty then (1 : ENNReal) else 0) =
      (Prod.snd '' K).indicator 1 y := by
    intro y
    have hy : (hslice K y).Nonempty ↔ y ∈ Prod.snd '' K := by
      constructor
      · rintro ⟨x,hx⟩; exact ⟨(x,y),hx,rfl⟩
      · rintro ⟨p,hp,rfl⟩; exact ⟨p.1,hp⟩
    by_cases h : (hslice K y).Nonempty
    · rw [ite_eq_left h,indicator_of_mem (hy.mp h)]; rfl
    · rw [ite_eq_right h,indicator_of_notMem (fun h' => h (hy.mpr h'))]
  simp_rw [hind]
  have hm : Measurable fun y => volume (hslice K y) :=
    measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hc.isClosed.measurableSet
  rw [lintegral_add_left hm,lintegral_indicator_one (hc.image continuous_snd).isClosed.measurableSet]

/-- Exact area increment in an arbitrary nonzero direction, expressed as a projection measure. -/
theorem volume_add_segment_eq {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hK : Convex ℝ K) {v : ℝ × ℝ} (hv : v ≠ 0) :
    volume (K + segment ℝ 0 v) = volume K + volume (det2 v '' K) := by
  have himg : align v '' (K + segment ℝ 0 v) =
      align v '' K + segment ℝ 0 ((1 : ℝ), (0 : ℝ)) := by
    rw [image_add, ← align_self hv]
    congr 1
    simpa using image_segment ℝ (align v).toAffineMap 0 v
  have hcont : Continuous (align v) := LinearMap.continuous_of_finiteDimensional _
  rw [← volume_image_align hv, himg, volume_add_segment_e1_eq
    (hc.image hcont) (hK.linear_image (align v)), volume_image_align hv]
  congr 1
  rw [image_image]
  congr 1

/-- The exact width formula when the determinant projection is the specified closed interval. -/
theorem volume_add_segment_eq_width {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hK : Convex ℝ K) {v : ℝ × ℝ} (hv : v ≠ 0) {lo hi : ℝ}
    (hproj : det2 v '' K = Icc lo hi) :
    volume (K + segment ℝ 0 v) = volume K + ENNReal.ofReal (hi-lo) := by
  rw [volume_add_segment_eq hc hK hv, hproj, Real.volume_Icc]

/-- Attained functional bounds determine the exact area increment for a finite centre hull. -/
theorem volume_add_segment_eq_extrema {F : Set (ℝ × ℝ)} (hF : F.Finite)
    {v : ℝ × ℝ} (hv : v ≠ 0) {lo hi : ℝ}
    (hb : ∀ p ∈ F, lo ≤ det2 v p ∧ det2 v p ≤ hi)
    (hlo : ∃ p ∈ F, det2 v p = lo) (hhi : ∃ p ∈ F, det2 v p = hi) :
    volume (convexHull ℝ F + segment ℝ 0 v) =
      volume (convexHull ℝ F) + ENNReal.ofReal (hi-lo) := by
  apply volume_add_segment_eq_width (hF.isCompact_convexHull ℝ) (convex_convexHull ℝ F) hv
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact det_bounds_convexHull hb p hp
  · have hconv : Convex ℝ (det2 v '' convexHull ℝ F) := by
      exact (convex_convexHull ℝ F).linear_image
        ((LinearMap.snd ℝ ℝ ℝ).comp (align v))
    obtain ⟨p,hp,hpe⟩ := hlo
    obtain ⟨q,hq,hqe⟩ := hhi
    exact hconv.ordConnected.out ⟨p,subset_convexHull ℝ F hp,hpe⟩
      ⟨q,subset_convexHull ℝ F hq,hqe⟩

end Polyhex
