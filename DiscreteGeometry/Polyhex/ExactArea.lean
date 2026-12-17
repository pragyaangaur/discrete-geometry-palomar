module

public import DiscreteGeometry.Polyhex.Main
public import DiscreteGeometry.Polyhex.ExactSlicing

@[expose] public section

/-! Exact area decomposition, using the zonotope and extrema construction of Polyhex.Main. -/
noncomputable section
namespace Polyhex
open MeasureTheory Set
open scoped Pointwise

/-- The hull area is centre-hull area plus one plus a third of the integer width sum. -/
theorem volume_hull_eq_widths {S : Finset Cell} (g : Growth S) :
    volume (convexHull ℝ (region S)) =
      volume (convexHull ℝ (toPlane '' (S : Set Cell))) +
        ENNReal.ofReal (1 + (Wsum S : ℝ)/3) := by
  classical
  -- extremal cells for the three forms
  have hne : (Finset.range (g.s + 1)).Nonempty := ⟨0, by simp⟩
  have hmax := fun k : Fin 3 => Finset.exists_max_image _ (fun i => form k (g.pt i)) hne
  have hmin := fun k : Fin 3 => Finset.exists_min_image _ (fun i => form k (g.pt i)) hne
  choose M hMr hM using hmax
  choose N hNr hN using hmin
  have hMs : ∀ k, M k ≤ g.s := fun k => by have := hMr k; simp at this; omega
  have hNs : ∀ k, N k ≤ g.s := fun k => by have := hNr k; simp at this; omega
  set A : Fin 3 → ℝ := fun k => form k (g.pt (M k))
  set B : Fin 3 → ℝ := fun k => form k (g.pt (N k))
  set C : Set (ℝ × ℝ) := (fun c => toPlane c) '' (S : Set Cell)
  have hC : C = g.pts g.s := by
    ext p
    simp only [C, Growth.pts, mem_image, Finset.mem_coe, mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hc
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨g.pt i, g.pt_mem hi, rfl⟩
  have hCfin : C.Finite := (S.finite_toSet).image _
  -- bounds of the three forms on the centres
  have hform : ∀ k, ∀ c ∈ S, (B k : ℝ) ≤ form k c ∧ (form k c : ℝ) ≤ A k := by
    intro k c hc
    obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hc
    have hi' : i ∈ Finset.range (g.s + 1) := by simp; omega
    simp only [A, B]
    exact ⟨by exact_mod_cast hN k i hi', by exact_mod_cast hM k i hi'⟩
  -- the three stages
  set F0 : Set (ℝ × ℝ) := C + {z0}
  set F1 : Set (ℝ × ℝ) := F0 + {0, g1}
  set F2 : Set (ℝ × ℝ) := F1 + {0, g2}
  have hF0 : F0.Finite := hCfin.add (finite_singleton _)
  have hF1 : F1.Finite := hF0.add (toFinite _)
  have hF2 : F2.Finite := hF1.add (toFinite _)
  have hb0 : ∀ p ∈ F0, B 0 / 3 - 1/3 ≤ det2 g1 p ∧ det2 g1 p ≤ A 0 / 3 - 1/3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, w, hw, rfl⟩
    rw [mem_singleton_iff] at hw; subst hw
    have := hform 0 c hc
    simp only [det2, g1, z0, toPlane, form, Prod.fst_add, Prod.snd_add] at this ⊢
    push_cast at this
    constructor <;> linarith
  have hb1' : ∀ p ∈ F0, -A 1 / 3 ≤ det2 g2 p ∧ det2 g2 p ≤ -B 1 / 3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, w, hw, rfl⟩
    rw [mem_singleton_iff] at hw; subst hw
    have := hform 1 c hc
    simp only [det2, g2, z0, toPlane, form, Prod.fst_add, Prod.snd_add] at this ⊢
    push_cast at this
    constructor <;> linarith
  have hb1 := det_bounds_add_pair (u := g1) hb1' (by simp [det2, g1, g2]; norm_num)
  have hb2' : ∀ p ∈ F0, -A 2 / 3 + 1/3 ≤ det2 g3 p ∧ det2 g3 p ≤ -B 2 / 3 + 1/3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, w, hw, rfl⟩
    rw [mem_singleton_iff] at hw; subst hw
    have := hform 2 c hc
    simp only [det2, g3, z0, toPlane, form, Prod.fst_add, Prod.snd_add] at this ⊢
    push_cast at this
    constructor <;> linarith
  have hb2 := det_bounds_add_pair (u := g2)
    (det_bounds_add_pair (u := g1) hb2' (by simp [det2, g1, g3]; norm_num))
    (by simp [det2, g2, g3]; norm_num)
  have hg1 : g1 ≠ 0 := by simp [g1, Prod.ext_iff]
  have hg2 : g2 ≠ 0 := by simp [g2, Prod.ext_iff]
  have hg3 : g3 ≠ 0 := by simp [g3, Prod.ext_iff]
  -- rewrite the hull as a sum of segments
  have hhull : convexHull ℝ (region S)
      = convexHull ℝ F2 + segment ℝ 0 g3 := by
    rw [convexHull_region, hexagon_eq_zonotope, ← convexHull_add_pair, ← convexHull_add_pair]
    simp only [F0]
    rw [convexHull_add, convexHull_singleton]
    simp only [add_assoc]
    rfl
  have add_attain {F : Set (ℝ × ℝ)} {v u : ℝ × ℝ} {x : ℝ}
      (h : ∃ p ∈ F, det2 v p = x) :
      ∃ p ∈ F + {0,u}, det2 v p = x + det2 v u := by
    obtain ⟨p,hp,he⟩ := h
    refine ⟨p+u,⟨p,hp,u,by simp,rfl⟩,?_⟩
    dsimp [det2] at he ⊢
    linear_combination he
  have zero_attain {F : Set (ℝ × ℝ)} {v u : ℝ × ℝ} {x : ℝ}
      (h : ∃ p ∈ F, det2 v p = x) :
      ∃ p ∈ F + {0,u}, det2 v p = x := by
    obtain ⟨p,hp,he⟩ := h
    exact ⟨p,⟨p,hp,0,by simp,by simp⟩,he⟩
  have inF0 (i : ℕ) (hi : i ≤ g.s) : toPlane (g.pt i) + z0 ∈ F0 :=
    ⟨_,⟨g.pt i,g.pt_mem hi,rfl⟩,z0,by simp,rfl⟩
  have l0 : ∃ p ∈ F0, det2 g1 p = B 0/3-1/3 := by
    refine ⟨_,inF0 (N 0) (hNs 0),?_⟩
    simp [det2,g1,z0,toPlane,B,form]
    ring
  have u0 : ∃ p ∈ F0, det2 g1 p = A 0/3-1/3 := by
    refine ⟨_,inF0 (M 0) (hMs 0),?_⟩
    simp [det2,g1,z0,toPlane,A,form]
    ring
  have l1 : ∃ p ∈ F0, det2 g2 p = -A 1/3 := by
    refine ⟨_,inF0 (M 1) (hMs 1),?_⟩
    simp [det2,g2,z0,toPlane,A,form]
    ring
  have u1 : ∃ p ∈ F0, det2 g2 p = -B 1/3 := by
    refine ⟨_,inF0 (N 1) (hNs 1),?_⟩
    simp [det2,g2,z0,toPlane,B,form]
    ring
  have l2 : ∃ p ∈ F0, det2 g3 p = -A 2/3+1/3 := by
    refine ⟨_,inF0 (M 2) (hMs 2),?_⟩
    simp [det2,g3,z0,toPlane,A,form]
    ring
  have u2 : ∃ p ∈ F0, det2 g3 p = -B 2/3+1/3 := by
    refine ⟨_,inF0 (N 2) (hNs 2),?_⟩
    simp [det2,g3,z0,toPlane,B,form]
    ring
  have s1 := volume_add_segment_eq_extrema hF0 hg1 hb0 l0 u0
  have s2 := volume_add_segment_eq_extrema hF1 hg2 hb1
    (add_attain l1) (zero_attain u1)
  have s3 := volume_add_segment_eq_extrema hF2 hg3 hb2
    (add_attain (add_attain l2)) (zero_attain (zero_attain u2))
  have htrans : volume (convexHull ℝ F0) = volume (convexHull ℝ C) := by
    simp only [F0]
    rw [convexHull_add, convexHull_singleton, volume_add_singleton]
  -- widths
  have hext : g.IsExt M N := fun k => by
    refine ⟨hMs k, hNs k, (hiF_eq (g.pt_mem (hMs k)) fun d hd => ?_).symm,
      (loF_eq (g.pt_mem (hNs k)) fun d hd => ?_).symm⟩
    · obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hd
      exact hM k i (by simp; omega)
    · obtain ⟨i, hi, rfl⟩ := g.mem_iff.mp hd
      exact hN k i (by simp; omega)
  have hWeq : A 0 - B 0 + (A 1 - B 1) + (A 2 - B 2) = (Wsum S : ℝ) := by
    rw [g.Wsum_eq hext]
    simp only [A, B, Fin.sum_univ_three]
    push_cast
    ring
  have hAB : ∀ k, B k ≤ A k := fun k => by
    have := hform k _ (g.pt_mem (Nat.zero_le g.s))
    exact this.1.trans this.2
  have d21 : det2 g2 g1 = -1/3 := by simp [det2, g1, g2]; norm_num
  have d31 : det2 g3 g1 = -1/3 := by simp [det2, g1, g3]; norm_num
  have d32 : det2 g3 g2 = -1/3 := by simp [det2, g2, g3]; norm_num
  have e1 : convexHull ℝ F1 = convexHull ℝ F0 + segment ℝ 0 g1 := (convexHull_add_pair F0 g1).symm
  have e2 : convexHull ℝ F2 = convexHull ℝ F1 + segment ℝ 0 g2 := (convexHull_add_pair F1 g2).symm
  rw [d21] at s2
  rw [d31, d32] at s3
  have hA0 := hAB 0
  have hA1 := hAB 1
  have hA2 := hAB 2
  rw [hhull,s3,e2,s2,e1,s1,htrans]
  rw [add_assoc,add_assoc]
  congr 1
  rw [← ENNReal.ofReal_add (by linarith : (0:ℝ) ≤ (-B 1/3)-(-A 1/3+-1/3))
    (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  linarith [hWeq]

end Polyhex
