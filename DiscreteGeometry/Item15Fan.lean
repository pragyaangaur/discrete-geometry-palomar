module

public import DiscreteGeometry.Plane.Triangle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
namespace DiscreteGeometry.Fan
open MeasureTheory Set Real HullPlane
def ray (r t : ℝ) (j : ℕ) : ℝ × ℝ := (r*cos (j*t), r*sin (j*t))
def wedge (r t : ℝ) (j : ℕ) := tri 0 (ray r t j) (ray r t (j+1))
def fan (r t : ℝ) (n : ℕ) := ⋃ j < n, wedge r t j

lemma side {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) {i j : ℕ} (h : i ≤ j)
    (hj : j*t ≤ π) : 0 ≤ -sin (i*t)*(ray r t j).1 + cos (i*t)*(ray r t j).2 := by
  have h' : (i:ℝ)*t ≤ j*t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht.le
  have hh := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h')
    (show (j:ℝ)*t-i*t ≤ π by linarith [show 0 ≤ (i:ℝ)*t by positivity])
  rw [sin_sub] at hh
  simp only [ray]
  linarith [mul_nonneg hr hh]

lemma area {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (ht' : t ≤ π) (n : ℕ) (hn : n*t ≤ π) :
    volume (fan r t n) = ENNReal.ofReal (n*(r^2*sin t/2)) := by
  induction n with
  | zero => simp [fan]
  | succ n ih =>
    push_cast at hn
    have hn' : (n:ℝ)*t ≤ π := by linarith
    have hu : fan r t (n+1) = fan r t n ∪ wedge r t n := by
      ext p
      simp only [fan,mem_iUnion,mem_union]
      constructor
      · rintro ⟨j,hj,hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
        · exact Or.inl ⟨j,h,hp⟩
        · exact Or.inr hp
      · rintro (⟨j,hj,hp⟩|hp)
        · exact ⟨j,by omega,hp⟩
        · exact ⟨n,by omega,hp⟩
    have nz : -sin (n*t) ≠ 0 ∨ cos (n*t) ≠ 0 := by
      by_contra! hx
      have := sin_sq_add_cos_sq (n*t)
      simp [neg_eq_zero.mp hx.1,hx.2] at this
    have prev (j : ℕ) (hj : j ≤ n) :
        -sin (n*t)*(ray r t j).1 + cos (n*t)*(ray r t j).2 ≤ 0 := by
      have hh := side hr ht hj hn'
      simp only [ray] at hh ⊢
      linarith
    have dis : volume (fan r t n ∩ wedge r t n) = 0 := by
      apply volume_inter_halfplanes (c := 0) nz
      · intro p hp
        obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
        exact tri_halfplane_le (a := 0) (by simp) (prev j (by omega)) (prev (j+1) hj) p hp
      · exact tri_halfplane_ge (a := 0) (by simp) (side hr ht le_rfl hn')
          (side hr ht (Nat.le_succ n) (by push_cast; exact hn))
    have hw : volume (wedge r t n) = ENNReal.ofReal (r^2*sin t/2) := by
      rw [wedge,volume_tri,sub_zero,sub_zero]
      have he : det2 (ray r t n) (ray r t (n+1)) = r^2*sin t := by
        have he' := sin_sub (((n+1:ℕ):ℝ)*t) (n*t)
        rw [show ((n+1:ℕ):ℝ)*t-n*t = t by push_cast; ring] at he'
        simp only [det2,ray]
        rw [he']; ring
      rw [he,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi ht.le ht'))]
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.le ht'
    rw [hu,measure_union₀ (show MeasurableSet (wedge r t n) from measurableSet_tri _ _ _).nullMeasurableSet dis,ih hn',hw,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    ring

set_option maxHeartbeats 800000 in
theorem lower {k : ℕ} (hk : 5 ≤ k) {b : ℝ} (hb : 0 ≤ b) (P : Set (ℝ × ℝ))
    (ends : ∀ j ≤ k, ray (b/(2*sin (π/(2*k)))) (π/k) j ∈ P) :
    ENNReal.ofReal (k*b^2/4*cot (π/(2*k))) ≤ volume (convexHull ℝ P) := by
  let t := π/(k:ℝ)
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ht : 0 < t := by unfold t; positivity
  have hkt : (k:ℝ)*t = π := by unfold t; field_simp
  have ht' : t ≤ π := by nlinarith [show (5:ℝ) ≤ k by exact_mod_cast hk]
  have he : π/(2*(k:ℝ)) = t/2 := by unfold t; ring
  rw [he] at ends ⊢
  have hp := sin_pos_of_pos_of_lt_pi (by linarith : 0 < t/2) (by linarith)
  let r := b/(2*sin (t/2))
  have hr : 0 ≤ r := by unfold r; positivity
  have hh (j : ℕ) (hj : j ≤ k) : ray r t j ∈ convexHull ℝ P := subset_convexHull ℝ P (ends j hj)
  have hz : (0 : ℝ × ℝ) ∈ convexHull ℝ P := by
    have h := (convex_convexHull ℝ P) (hh 0 (by omega)) (hh k le_rfl)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    convert h using 1
    ext <;> simp [ray,hkt] <;> ring
  have sub : fan r t k ⊆ convexHull ℝ P := by
    intro p h
    obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp h
    exact tri_subset (convex_convexHull ℝ P) hz (hh j hj.le) (hh (j+1) hj) hp
  refine le_trans (le_of_eq ?_) (measure_mono sub)
  rw [area hr ht ht' k hkt.le,cot_eq_cos_div_sin]
  congr 1
  have hsin : sin t = 2*sin (t/2)*cos (t/2) := by
    have h := sin_two_mul (t/2)
    rwa [show 2*(t/2) = t by ring] at h
  rw [hsin]
  unfold r
  field_simp
  <;> ring
end DiscreteGeometry.Fan
