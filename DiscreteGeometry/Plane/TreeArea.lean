module

public import DiscreteGeometry.Plane.Growth

@[expose] public section

/-!
# Area of the hull of the tree vertices

Inserting the points of a growth order one at a time, the insertion of `pt j = pt (par j) + e j`
adds at most half the width of the current hull in the direction `det(e j, ·)`, and that width is
at most `∑_{i < j} |det(e j, e i)|`. Summing gives the tree bound

  `area(conv {pt 0, …, pt s}) ≤ ½ ∑_{1 ≤ i < j ≤ s} |det(e i, e j)|`.

Origin: this is the argument of `PolyhexHull/TreeArea.lean` of the Polyhex-Hull project (same
author, MIT licence), restated for an arbitrary graph on `ℤ × ℤ` and arbitrary steps.
-/

namespace HullPlane

open MeasureTheory Set Finset
open scoped Pointwise

/-- Real embedding of a lattice point. -/
def toR (c : ℤ × ℤ) : ℝ × ℝ := ((c.1 : ℝ), (c.2 : ℝ))

lemma toR_add (c d : ℤ × ℤ) : toR (c + d) = toR c + toR d := by
  ext <;> simp [toR]

/-- Integer determinant of two lattice vectors. -/
def idet (e c : ℤ × ℤ) : ℤ := e.1 * c.2 - e.2 * c.1

lemma idet_add (e c d : ℤ × ℤ) : idet e (c + d) = idet e c + idet e d := by
  simp [idet]; ring

lemma det2_toR (e c : ℤ × ℤ) : det2 (toR e) (toR c) = idet e c := by
  simp [det2, idet, toR]

namespace Growth

variable {G : SimpleGraph (ℤ × ℤ)} {S : Finset (ℤ × ℤ)} (g : Growth G S)

/-- `∑_{1 ≤ i < k ≤ j} |det(e k, e i)|`. -/
def pairSum (j : ℕ) : ℤ := ∑ k ∈ Icc 1 j, ∑ i ∈ Icc 1 (k - 1), |idet (g.e k) (g.e i)|

lemma pairSum_succ (j : ℕ) :
    g.pairSum (j + 1) = g.pairSum j + ∑ i ∈ Icc 1 j, |idet (g.e (j + 1)) (g.e i)| := by
  unfold pairSum
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp), add_comm]
  simp

lemma pairSum_nonneg (j : ℕ) : 0 ≤ g.pairSum j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- The planar point set of the first `j + 1` points. -/
def pts (j : ℕ) : Set (ℝ × ℝ) := (fun i => toR (g.pt i)) '' {i | i ≤ j}

lemma pts_finite (j : ℕ) : (g.pts j).Finite :=
  (Set.finite_le_nat j).image _

lemma pts_succ (j : ℕ) : g.pts (j + 1) = insert (toR (g.pt (j + 1))) (g.pts j) := by
  ext p
  simp only [pts, mem_image, mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · right; exact ⟨i, by omega, rfl⟩
    · left; rw [show i = j + 1 by omega]
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨j + 1, le_rfl, rfl⟩
    · exact ⟨i, by omega, rfl⟩

lemma pts_all : g.pts g.s = toR '' (S : Set (ℤ × ℤ)) := by
  ext p
  simp only [pts, mem_image, mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨g.pt i, g.pt_mem hi, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hc
    exact ⟨i, hi, rfl⟩

lemma e_ne_zero {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ g.s) : g.e j ≠ 0 := by
  intro h
  have hadj := g.adj j h1 h2
  have : g.pt j = g.pt (g.par j) := by
    have := g.pt_eq j; rw [h, add_zero] at this; exact this
  exact hadj.ne this.symm

lemma toR_ne_zero {c : ℤ × ℤ} (hc : c ≠ 0) : toR c ≠ 0 := by
  intro h
  apply hc
  simp only [toR, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h
  exact Prod.ext h.1 h.2

/-- **Tree bound.** The hull of the first `j + 1` points has area at most `pairSum j / 2`. -/
theorem volume_hull_pts_le (j : ℕ) (hj : j ≤ g.s) :
    volume (convexHull ℝ (g.pts j)) ≤ ENNReal.ofReal ((g.pairSum j : ℝ) / 2) := by
  induction j with
  | zero =>
    have : g.pts 0 = {toR (g.pt 0)} := by
      ext p; simp [pts]
    rw [this, convexHull_singleton, measure_singleton]
    exact bot_le
  | succ j ih =>
    have hne := g.e_ne_zero (j := j + 1) (by omega) hj
    obtain ⟨lo, hi, hw, hb⟩ := g.range_le (idet (g.e (j + 1))) (idet_add _) j (by omega)
    have hp := g.par_lt (j + 1) (by omega) hj
    have hx : toR (g.pt (g.par (j + 1))) ∈ convexHull ℝ (g.pts j) :=
      subset_convexHull ℝ _ ⟨_, by show g.par (j + 1) ≤ j; omega, rfl⟩
    have hstep := volume_convexHull_insert_le (g.pts_finite j) (toR_ne_zero hne) hx
      (lo := lo) (hi := hi) (by
        rintro _ ⟨i, hi', rfl⟩
        rw [det2_toR]
        exact_mod_cast hb i hi')
    have hpt : toR (g.pt (g.par (j + 1))) + toR (g.e (j + 1)) = toR (g.pt (j + 1)) := by
      rw [← toR_add, ← g.pt_eq]
    rw [hpt, ← g.pts_succ] at hstep
    refine hstep.trans ?_
    refine (add_le_add (ih (by omega)) le_rfl).trans ?_
    have hlohi : (lo : ℝ) ≤ hi := by
      exact_mod_cast (hb 0 (by omega)).1.trans (hb 0 (by omega)).2
    have hps : (0 : ℝ) ≤ g.pairSum j := by exact_mod_cast g.pairSum_nonneg j
    rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [g.pairSum_succ]
    have hw' : ((hi - lo : ℤ) : ℝ) ≤ ((∑ i ∈ Icc 1 j, |idet (g.e (j + 1)) (g.e i)| : ℤ) : ℝ) := by
      exact_mod_cast hw
    push_cast at hw' ⊢
    linarith

theorem volume_hull_le :
    volume (convexHull ℝ (toR '' (S : Set (ℤ × ℤ)))) ≤ ENNReal.ofReal ((g.pairSum g.s : ℝ) / 2) := by
  rw [← g.pts_all]; exact g.volume_hull_pts_le g.s le_rfl

end Growth

end HullPlane
