module

public import DiscreteGeometry.Plane.Squares

@[expose] public section

/-! A rectangular thickening estimate for the odd-polygon error term. -/
noncomputable section
namespace DiscreteGeometry.PolygonThickening
open MeasureTheory Set
open scoped Pointwise

/-- Adding an axis-parallel rectangle costs at most the two width terms and its own area. -/
theorem rectangle_bound {F : Set (ℝ × ℝ)} (hF : F.Finite)
    {a b xlo xhi ylo yhi : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ p ∈ F, xlo ≤ p.1 ∧ p.1 ≤ xhi)
    (hy : ∀ p ∈ F, ylo ≤ p.2 ∧ p.2 ≤ yhi) :
    volume (convexHull ℝ F + segment ℝ 0 (a,0) + segment ℝ 0 (0,b)) ≤
      volume (convexHull ℝ F) + ENNReal.ofReal (a*(yhi-ylo)) +
        ENNReal.ofReal (b*(xhi-xlo+a)) := by
  have h1 := HullPlane.volume_add_segment_le hF (v := (a,0))
    (by intro h; have := congrArg Prod.fst h; simp at this; linarith)
    (lo := a*ylo) (hi := a*yhi) (by
      intro p hp
      have hh := hy p hp
      simp only [HullPlane.det2,zero_mul,sub_zero]
      exact ⟨mul_le_mul_of_nonneg_left hh.1 ha.le,mul_le_mul_of_nonneg_left hh.2 ha.le⟩)
  have h2 := HullPlane.volume_add_segment_le (hF.add (toFinite {0,(a,0)})) (v := (0,b))
    (by intro h; have := congrArg Prod.snd h; simp at this; linarith)
    (lo := -b*(xhi+a)) (hi := -b*xlo) (by
      rintro _ ⟨p,hp,w,hw,rfl⟩
      have hh := hx p hp
      simp only [mem_insert_iff,mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;>
        simp only [HullPlane.det2,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
          zero_mul,zero_add,add_zero,zero_sub]
      all_goals constructor <;> nlinarith)
  rw [← HullPlane.convexHull_add_pair'] at h2
  have e1 : a*yhi-a*ylo = a*(yhi-ylo) := by ring
  have e2 : -b*xlo- -b*(xhi+a) = b*(xhi-xlo+a) := by ring
  rw [e1] at h1
  rw [e2] at h2
  exact h2.trans (add_le_add h1 le_rfl)

/-- A square of side `2d` produces a linear error when both coordinate widths are at most `L`. -/
theorem square_bound {F : Set (ℝ × ℝ)} (hF : F.Finite)
    {d L xlo xhi ylo yhi : ℝ} (hd : 0 < d) (hL : 0 ≤ L)
    (hx : ∀ p ∈ F, xlo ≤ p.1 ∧ p.1 ≤ xhi)
    (hy : ∀ p ∈ F, ylo ≤ p.2 ∧ p.2 ≤ yhi)
    (hwx : xhi-xlo ≤ L) (hwy : yhi-ylo ≤ L) :
    volume (convexHull ℝ F + segment ℝ 0 (2*d,0) + segment ℝ 0 (0,2*d)) ≤
      volume (convexHull ℝ F) + ENNReal.ofReal (4*d*L+4*d^2) := by
  have h := rectangle_bound hF (a := 2*d) (b := 2*d) (by positivity) (by positivity) hx hy
  have h1 : ENNReal.ofReal (2*d*(yhi-ylo)) ≤ ENNReal.ofReal (2*d*L) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have h2 : ENNReal.ofReal (2*d*(xhi-xlo+2*d)) ≤ ENNReal.ofReal (2*d*(L+2*d)) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  refine h.trans ?_
  calc
    _ ≤ volume (convexHull ℝ F) + ENNReal.ofReal (2*d*L) + ENNReal.ofReal (2*d*(L+2*d)) :=
      add_le_add (add_le_add le_rfl h1) h2
    _ = _ := by
      rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring

end DiscreteGeometry.PolygonThickening
