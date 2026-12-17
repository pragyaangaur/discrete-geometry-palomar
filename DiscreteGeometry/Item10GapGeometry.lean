module

public import DiscreteGeometry.Item10Gap
public import DiscreteGeometry.Polyhex.ExactArea
public import DiscreteGeometry.Item26Hull

@[expose] public section

/-! The polyhex spectrum exclusion, with its geometric hypotheses discharged. -/
namespace DiscreteGeometry.PolyhexGap
open MeasureTheory Set

/-- For every polyhex with `3*t+2` cells, the lattice value one sixth below the maximum
is absent. The statement is about the actual geometric hull and assumes no area formula. -/
theorem missing_one_polyhex {S : Finset Polyhex.Cell} (hS : Polyhex.IsPolyhex S)
    (t : ℕ) (hn : S.card = 3*t+2) :
    volume (convexHull ℝ (Polyhex.region S)) ≠
      ENNReal.ofReal (((top (t : ℤ) : ℝ)-1)/6) := by
  obtain ⟨g⟩ := Polyhex.exists_growth hS
  let C : Set (ℝ × ℝ) := Polyhex.toPlane '' (S : Set Polyhex.Cell)
  obtain ⟨z,hz⟩ := Item26.volume_hull_lattice C (S.finite_toSet.image _) (by
    rintro x ⟨c,hc,rfl⟩
    exact ⟨c,rfl⟩)
  obtain ⟨z,hz0,hz⟩ : ∃ z : ℤ, 0 ≤ z ∧
      volume (convexHull ℝ C) = ENNReal.ofReal ((z : ℝ)/2) := by
    by_cases h : 0 ≤ z
    · exact ⟨z,h,hz⟩
    · refine ⟨0,le_rfl,?_⟩
      rw [hz]
      have hr : (z : ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
      rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
      simp
  have hC : C = g.pts g.s := by
    ext p
    simp only [C,Polyhex.Growth.pts,mem_image,Finset.mem_coe,mem_ofPred_eq]
    constructor
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨i,hi,rfl⟩ := g.mem_iff.mp hc
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨g.pt i,g.pt_mem hi,rfl⟩
  have hb := g.volume_hull_pts_le g.s le_rfl
  rw [← hC,hz] at hb
  have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have hp : g.pairs g.s = g.count 0*g.count 1+g.count 1*g.count 2+g.count 2*g.count 0 := rfl
  have hzQ : z ≤ (g.count 0 : ℤ)*g.count 1+g.count 1*g.count 2+g.count 2*g.count 0 := by
    rw [hp] at hr
    have hreal : (z : ℝ) ≤ (g.count 0 : ℝ)*g.count 1+g.count 1*g.count 2+g.count 2*g.count 0 := by
      push_cast at hr
      linarith
    exact_mod_cast hreal
  have hs := g.count_sum
  have hcard := g.card_eq
  have hsum : (g.count 0 : ℤ)+g.count 1+g.count 2 = 3*(t : ℤ)+1 := by
    have hsN : g.count 0+g.count 1+g.count 2=3*t+1 := by omega
    exact_mod_cast hsN
  have hw : Polyhex.Wsum S ≤ 3*((g.count 0 : ℤ)+g.count 1+g.count 2)+
      max (g.count 0 : ℤ) (max (g.count 1 : ℤ) (g.count 2 : ℤ)) := by
    have hw := g.Wsum_le
    rw [← hs] at hw
    exact_mod_cast hw
  have hW0 : (0 : ℝ) ≤ Polyhex.Wsum S := by exact_mod_cast Polyhex.Wsum_nonneg S
  have hzR : (0 : ℝ) ≤ z := by exact_mod_cast hz0
  have hv := Polyhex.volume_hull_eq_widths g
  change volume (convexHull ℝ (Polyhex.region S)) =
    volume (convexHull ℝ C) + _ at hv
  rw [hz,← ENNReal.ofReal_add (by positivity) (by positivity)] at hv
  intro he
  rw [hv] at he
  have heR : (z : ℝ)/2 + (1+(Polyhex.Wsum S : ℝ)/3) = ((top (t : ℤ) : ℝ)-1)/6 := by
    have hnR : 0 ≤ ((top (t : ℤ) : ℝ)-1)/6 := by
      dsimp [top]
      push_cast
      nlinarith [sq_nonneg (t : ℝ), Nat.cast_nonneg (α := ℝ) t]
    have ht := congrArg ENNReal.toReal he
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (z : ℝ)/2 + (1+(Polyhex.Wsum S : ℝ)/3)), ENNReal.toReal_ofReal hnR] using ht
  have heI : 3*z+6+2*Polyhex.Wsum S=top (t : ℤ)-1 := by
    have hreal : ((3*z+6+2*Polyhex.Wsum S : ℤ) : ℝ) = ((top (t : ℤ)-1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  exact missing_one_any _ _ _ _ _ _ hsum hzQ hw heI

end DiscreteGeometry.PolyhexGap
