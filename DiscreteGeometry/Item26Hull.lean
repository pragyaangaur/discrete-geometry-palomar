module

public import DiscreteGeometry.Item26
public import DiscreteGeometry.Item11Hull

@[expose] public section

/-!
# The convex hull of a finite planar set is a polygon

For a finite set `F` in the plane, the extreme points of `conv F` lie in `F`. Sorted by angle
around the lowest point `p₀` of `F` (lowest, then leftmost), they form a list `q₁, …, q_m` such
that

* every two of them make a positive angle at `p₀`, so the fan from `p₀` is convex
  (`fan_le_volume` gives a lower bound), and
* every point of `F` lies on the inner side of every edge `p₀ q₁, q₁ q₂, …, q_m p₀`
  (`volume_le_polygon` gives the matching upper bound).

Hence the area of `conv F` is the shoelace sum `½ ∑ det(qᵢ - p₀, qᵢ₊₁ - p₀)` (`volume_hull_eq`).
For lattice points this is a half-integer (`volume_hull_lattice`). As a consequence the hull area
of a polyomino with `n` cells is `n + m/2` for a natural number `m ≤ ⌊(n-1)/2⌋ ⌊n/2⌋`
(`polyomino_area_form`), which is the first half of the necessity in Theorem 3 of Part I.
-/

namespace DiscreteGeometry.Item26

open HullPlane MeasureTheory Set Finset
open scoped Pointwise

/-! ### Angles in the upper half-plane -/

/-- `v` points into the half-plane above `0` (angle in `[0, π)`). -/
def InH (v : ℝ × ℝ) : Prop := 0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)

lemma InH.ne_zero {v : ℝ × ℝ} (h : InH v) : v ≠ 0 := by
  rintro rfl; rcases h with h | ⟨_, h⟩ <;> simp at h

lemma det_trans {a b c : ℝ × ℝ} (ha : InH a) (hb : InH b) (hc : InH c) (h1 : 0 < det2 a b)
    (h2 : 0 < det2 b c) : 0 < det2 a c := by
  by_contra hac
  push Not at hac
  have id : det2 a b * c.2 + det2 b c * a.2 + det2 c a * b.2 = 0 := by simp only [det2]; ring
  have hca : 0 ≤ det2 c a := by simp only [det2] at hac ⊢; linarith
  have ha2 : 0 ≤ a.2 := by rcases ha with h | ⟨h, _⟩ <;> linarith
  have hb2 : 0 ≤ b.2 := by rcases hb with h | ⟨h, _⟩ <;> linarith
  have hc2 : 0 ≤ c.2 := by rcases hc with h | ⟨h, _⟩ <;> linarith
  have e1 : det2 a b * c.2 = 0 := by nlinarith [mul_nonneg hca hb2, mul_nonneg h2.le ha2]
  have e2 : det2 b c * a.2 = 0 := by nlinarith [mul_nonneg hca hb2, mul_nonneg h1.le hc2]
  have hc0 : c.2 = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · linarith
    · exact h
  have ha0 : a.2 = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · linarith
    · exact h
  have ha1 : 0 < a.1 := by rcases ha with h | ⟨_, h⟩ <;> [linarith; exact h]
  have hc1 : 0 < c.1 := by rcases hc with h | ⟨_, h⟩ <;> [linarith; exact h]
  simp only [det2, ha0, hc0] at h1 h2
  nlinarith [mul_pos ha1 hc1]

/-- Two parallel vectors in the half-plane: one is a multiple in `[0, 1]` of the other. -/
lemma parallel_InH {a b : ℝ × ℝ} (ha : InH a) (hb : InH b) (h : det2 a b = 0) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a = t • b) ∨ (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ b = t • a) := by
  simp only [det2] at h
  have key : ∀ r : ℝ, 0 < r → a = r • b →
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a = t • b) ∨ (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ b = t • a) := by
    intro r hr hab
    rcases le_total r 1 with hr1 | hr1
    · exact Or.inl ⟨r, hr.le, hr1, hab⟩
    · refine Or.inr ⟨r⁻¹, inv_nonneg.mpr hr.le, inv_le_one_of_one_le₀ hr1, ?_⟩
      rw [hab, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rcases hb with hb2 | ⟨hb2, hb1⟩
  · have ha2 : 0 < a.2 := by
      rcases ha with h' | ⟨h', ha1⟩
      · exact h'
      · rw [h'] at h; nlinarith [mul_pos ha1 hb2]
    refine key (a.2 / b.2) (div_pos ha2 hb2) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp; linarith
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
  · have ha2 : a.2 = 0 := by
      rw [hb2] at h
      rcases mul_eq_zero.mp (show a.2 * b.1 = 0 by linarith) with h' | h'
      · exact h'
      · linarith
    have ha1 : 0 < a.1 := by rcases ha with h' | ⟨_, h'⟩ <;> [linarith; exact h']
    refine key (a.1 / b.1) (div_pos ha1 hb1) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul, hb2, ha2, mul_zero]

/-! ### Extreme points -/

/-- An extreme point of a convex set that lies in a triangle with vertices in the set is one of
the vertices. -/
lemma ext_mem_tri {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {v a b c : ℝ × ℝ}
    (hv : v ∈ K.extremePoints ℝ) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hvt : v ∈ tri a b c) :
    v = a ∨ v = b ∨ v = c := by
  have hT : tri a b c ⊆ convexHull ℝ {a, b, c} :=
    tri_subset (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
  have hTK : convexHull ℝ {a, b, c} ⊆ K := convexHull_min (by
    intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) hK
  have := extremePoints_convexHull_subset (𝕜 := ℝ)
    (inter_extremePoints_subset_extremePoints_of_subset hTK ⟨hT hvt, hv⟩)
  simpa using this

/-- The maximum of a linear functional over the hull of a finite set is attained at an extreme
point. -/
lemma exists_ext_max (F : Finset (ℝ × ℝ)) (hF : F.Nonempty) (α β : ℝ) :
    ∃ v ∈ (convexHull ℝ (F : Set (ℝ × ℝ))).extremePoints ℝ,
      ∀ y ∈ convexHull ℝ (F : Set (ℝ × ℝ)), α * y.1 + β * y.2 ≤ α * v.1 + β * v.2 := by
  set K := convexHull ℝ (F : Set (ℝ × ℝ))
  have hKc : IsCompact K := F.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  set l : StrongDual ℝ (ℝ × ℝ) := α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hl : ∀ y : ℝ × ℝ, l y = α * y.1 + β * y.2 := fun y => by simp [l]
  have hB : IsExposed ℝ K (l.toExposed K) := ContinuousLinearMap.toExposed.isExposed
  have hKne : K.Nonempty := hF.to_set.mono (subset_convexHull ℝ _) |>.mono le_rfl
  obtain ⟨x, hxK, hxmax⟩ := hKc.exists_isMaxOn hKne l.continuous.continuousOn
  have hBne : (l.toExposed K).Nonempty := ⟨x, hxK, fun y hy => hxmax hy⟩
  obtain ⟨v, hv⟩ := (hB.isCompact hKc).extremePoints_nonempty hBne
  refine ⟨v, hB.isExtreme.extremePoints_subset_extremePoints hv, fun y hy => ?_⟩
  rw [← hl, ← hl]
  exact hv.1.2 y hy

/-! ### The lowest point -/

lemma exists_lowest (F : Finset (ℝ × ℝ)) (hF : F.Nonempty) :
    ∃ p₀ ∈ F, ∀ x ∈ F, x ≠ p₀ → InH (x - p₀) := by
  classical
  obtain ⟨a, haF, hamin⟩ := F.exists_min_image (fun x => x.2) hF
  have hG : (F.filter fun x => x.2 = a.2).Nonempty := ⟨a, by simp [haF]⟩
  obtain ⟨p, hpG, hpmin⟩ := (F.filter fun x => x.2 = a.2).exists_min_image (fun x => x.1) hG
  simp only [Finset.mem_filter] at hpG
  refine ⟨p, hpG.1, fun x hx hxp => ?_⟩
  rcases (hamin x hx).lt_or_eq with h | h
  · left; simp only [Prod.snd_sub]; linarith [hpG.2]
  · have h1 := hpmin x (by simp [hx, h.symm])
    right
    refine ⟨by simp only [Prod.snd_sub]; linarith [hpG.2], ?_⟩
    simp only [Prod.fst_sub]
    rcases h1.lt_or_eq with h1 | h1
    · linarith
    · exact absurd (Prod.ext h1.symm (by linarith [hpG.2])) hxp

/-! ### The sorted extreme points -/

section Sorted

variable (F : Finset (ℝ × ℝ)) (p₀ : ℝ × ℝ)

/-- The extreme points of `conv F` other than `p₀`. -/
noncomputable def Vp : Finset (ℝ × ℝ) := by
  classical
  exact F.filter (fun v => v ∈ (convexHull ℝ (F : Set (ℝ × ℝ))).extremePoints ℝ ∧ v ≠ p₀)

variable {F p₀}

lemma mem_Vp {v : ℝ × ℝ} : v ∈ Vp F p₀ ↔
    v ∈ (convexHull ℝ (F : Set (ℝ × ℝ))).extremePoints ℝ ∧ v ≠ p₀ := by
  classical
  unfold Vp
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by exact_mod_cast extremePoints_convexHull_subset (𝕜 := ℝ) h.1, h⟩

variable (hp₀ : p₀ ∈ F) (hlow : ∀ x ∈ F, x ≠ p₀ → InH (x - p₀))
include hp₀ hlow

lemma Vp_InH {v : ℝ × ℝ} (hv : v ∈ Vp F p₀) : InH (v - p₀) := by
  classical
  unfold Vp at hv
  rw [Finset.mem_filter] at hv
  exact hlow v hv.1 hv.2.2

lemma Vp_det_ne {u v : ℝ × ℝ} (hu : u ∈ Vp F p₀) (hv : v ∈ Vp F p₀) (huv : u ≠ v) :
    det2 (u - p₀) (v - p₀) ≠ 0 := by
  intro h0
  have hK : Convex ℝ (convexHull ℝ (F : Set (ℝ × ℝ))) := convex_convexHull ℝ _
  have hp : p₀ ∈ convexHull ℝ (F : Set (ℝ × ℝ)) := subset_convexHull ℝ _ hp₀
  have mem : ∀ w ∈ Vp F p₀, w ∈ convexHull ℝ (F : Set (ℝ × ℝ)) := fun w hw =>
    (mem_Vp.mp hw).1.1
  have onseg : ∀ a b : ℝ × ℝ, a ∈ Vp F p₀ → b ∈ Vp F p₀ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      a - p₀ = t • (b - p₀) → a = b := by
    intro a b ha hb t ht0 ht1 hab
    have hat : a ∈ tri p₀ b b := ⟨(t, 0), ⟨ht0, le_rfl, by simpa using ht1⟩, by
      simp only [zero_smul, add_zero]; rw [← hab]; abel⟩
    rcases ext_mem_tri hK (mem_Vp.mp ha).1 hp (mem b hb) (mem b hb) hat with h | h | h
    · exact absurd h (mem_Vp.mp ha).2
    · exact h
    · exact h
  rcases parallel_InH (Vp_InH hp₀ hlow hu) (Vp_InH hp₀ hlow hv) h0 with
    ⟨t, ht0, ht1, h⟩ | ⟨t, ht0, ht1, h⟩
  · exact huv (onseg u v hu hv t ht0 ht1 h)
  · exact huv (onseg v u hv hu t ht0 ht1 h).symm

omit hp₀ hlow in
/-- The comparison by angle around `p₀`. -/
noncomputable def angLe (p₀ : ℝ × ℝ) (a b : {x // x ∈ Vp F p₀}) : Bool := by
  classical
  exact decide (0 ≤ det2 (a.1 - p₀) (b.1 - p₀))

omit hp₀ hlow in
lemma angLe_iff (a b : {x // x ∈ Vp F p₀}) : angLe p₀ a b = true ↔ 0 ≤ det2 (a.1 - p₀) (b.1 - p₀) := by
  classical
  unfold angLe; simp

/-- The extreme points sorted by angle. -/
noncomputable def sortedV (F : Finset (ℝ × ℝ)) (p₀ : ℝ × ℝ) : List (ℝ × ℝ) :=
  ((Vp F p₀).attach.toList.mergeSort (angLe p₀)).map Subtype.val

omit hp₀ hlow in
lemma mem_sortedV {v : ℝ × ℝ} : v ∈ sortedV F p₀ ↔ v ∈ Vp F p₀ := by
  unfold sortedV
  rw [List.mem_map]
  constructor
  · rintro ⟨a, _, rfl⟩; exact a.2
  · intro hv
    exact ⟨⟨v, hv⟩, (List.mergeSort_perm _ _).mem_iff.mpr (by simp), rfl⟩

lemma sortedV_pairwise : (sortedV F p₀).Pairwise (fun u v => 0 < det2 (u - p₀) (v - p₀)) := by
  have hnd : (sortedV F p₀).Nodup := by
    unfold sortedV
    refine List.Nodup.map Subtype.val_injective ?_
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hle : (sortedV F p₀).Pairwise (fun u v => 0 ≤ det2 (u - p₀) (v - p₀)) := by
    unfold sortedV
    rw [List.pairwise_map]
    refine (List.pairwise_mergeSort (le := angLe p₀) ?_ ?_ _).imp (fun h => (angLe_iff _ _).mp h)
    · intro a b c hab hbc
      rw [angLe_iff] at hab hbc ⊢
      by_cases h1 : a = b
      · rw [h1]; exact hbc
      by_cases h2 : b = c
      · rw [← h2]; exact hab
      by_cases h3 : a = c
      · rw [h3]; simp [det2]; nlinarith
      have h1' : a.1 ≠ b.1 := fun h => h1 (Subtype.ext h)
      have h2' : b.1 ≠ c.1 := fun h => h2 (Subtype.ext h)
      have p1 := lt_of_le_of_ne hab (Vp_det_ne hp₀ hlow a.2 b.2 h1').symm
      have p2 := lt_of_le_of_ne hbc (Vp_det_ne hp₀ hlow b.2 c.2 h2').symm
      exact (det_trans (Vp_InH hp₀ hlow a.2) (Vp_InH hp₀ hlow b.2) (Vp_InH hp₀ hlow c.2) p1 p2).le
    · intro a b
      rcases le_total 0 (det2 (a.1 - p₀) (b.1 - p₀)) with h | h
      · simp [(angLe_iff a b).mpr h]
      · have : 0 ≤ det2 (b.1 - p₀) (a.1 - p₀) := by simp only [det2] at h ⊢; linarith
        simp [(angLe_iff b a).mpr this]
  refine (hle.and hnd).imp_of_mem ?_
  rintro u v hu hv ⟨h, hne⟩
  exact lt_of_le_of_ne h (Vp_det_ne hp₀ hlow (mem_sortedV.mp hu) (mem_sortedV.mp hv) hne).symm

end Sorted

/-! ### The polygon -/

section Poly

variable {F : Finset (ℝ × ℝ)} {p₀ : ℝ × ℝ}

/-- The vertices: `p₀` followed by the sorted extreme points. -/
noncomputable def qv (F : Finset (ℝ × ℝ)) (p₀ : ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  if i = 0 then p₀ else (sortedV F p₀).getD (i - 1) 0

lemma qv_zero : qv F p₀ 0 = p₀ := by simp [qv]

lemma qv_get {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ (sortedV F p₀).length) :
    qv F p₀ i = (sortedV F p₀)[i - 1]'(by omega) := by
  simp only [qv, show i ≠ 0 by omega, if_false]
  rw [List.getD_eq_getElem]

lemma qv_mem {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ (sortedV F p₀).length) : qv F p₀ i ∈ Vp F p₀ := by
  rw [qv_get h1 h2, ← mem_sortedV]; exact List.getElem_mem _

lemma qv_index {v : ℝ × ℝ} (hv : v ∈ Vp F p₀) :
    ∃ i, 1 ≤ i ∧ i ≤ (sortedV F p₀).length ∧ qv F p₀ i = v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (mem_sortedV.mpr hv)
  exact ⟨k + 1, by omega, by omega, by rw [qv_get (by omega) (by omega)]; rfl⟩

variable (hp₀ : p₀ ∈ F) (hlow : ∀ x ∈ F, x ≠ p₀ → InH (x - p₀))
include hp₀ hlow

lemma qv_pos {i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ (sortedV F p₀).length) :
    0 < det2 (qv F p₀ i - qv F p₀ 0) (qv F p₀ j - qv F p₀ 0) := by
  rw [qv_zero, qv_get h1 (by omega), qv_get (by omega) h3]
  exact List.pairwise_iff_getElem.mp (sortedV_pairwise hp₀ hlow) _ _ _ _ (by omega)

lemma qv_polyCond {x : ℝ × ℝ} (hx : x ∈ F) : PolyCond (qv F p₀) (sortedV F p₀).length x := by
  set m := (sortedV F p₀).length
  set K := convexHull ℝ (F : Set (ℝ × ℝ))
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hFne : F.Nonempty := ⟨p₀, hp₀⟩
  have hxK : x ∈ K := subset_convexHull ℝ _ hx
  have hp : p₀ ∈ K := subset_convexHull ℝ _ hp₀
  -- a point of `F` beyond the edge `a → b` gives an extreme point beyond it
  have beyond : ∀ a b : ℝ × ℝ, edge a b x < 0 →
      ∃ v ∈ K.extremePoints ℝ, edge a b v < 0 ∧ ∀ y ∈ K, edge a b v ≤ edge a b y := by
    intro a b hab
    obtain ⟨v, hv, hmax⟩ := exists_ext_max F hFne (b - a).2 (-(b - a).1)
    have e : ∀ y, edge a b y = -((b - a).2 * y.1 + (-(b - a).1) * y.2)
        + ((b - a).2 * a.1 - (b - a).1 * a.2) := fun y => by
      simp only [edge, det2, Prod.fst_sub, Prod.snd_sub]; ring
    refine ⟨v, hv, ?_, fun y hy => ?_⟩
    · have := hmax x hxK; rw [e] at hab ⊢; linarith
    · have := hmax y hy; rw [e, e]; linarith
  have extV : ∀ v ∈ K.extremePoints ℝ, v ≠ p₀ →
      ∃ l, 1 ≤ l ∧ l ≤ m ∧ qv F p₀ l = v := fun v hv hvp => qv_index (mem_Vp.mpr ⟨hv, hvp⟩)
  have qK : ∀ l, 1 ≤ l → l ≤ m → qv F p₀ l ∈ K := fun l h1 h2 => (mem_Vp.mp (qv_mem h1 h2)).1.1
  have qext : ∀ l, 1 ≤ l → l ≤ m → qv F p₀ l ∈ K.extremePoints ℝ := fun l h1 h2 =>
    (mem_Vp.mp (qv_mem h1 h2)).1
  have qne : ∀ l, 1 ≤ l → l ≤ m → qv F p₀ l ≠ p₀ := fun l h1 h2 => (mem_Vp.mp (qv_mem h1 h2)).2
  have dne : ∀ u v : ℝ × ℝ, 0 < det2 (u - p₀) (v - p₀) → u ≠ v := by
    rintro u v h rfl; simp [det2] at h; linarith
  refine ⟨?_, fun i hi => ?_⟩
  · -- the closing edge `q_m → p₀`
    by_contra hneg
    push Not at hneg
    obtain ⟨v, hv, hvneg, -⟩ := beyond _ _ hneg
    have hvp : v ≠ p₀ := by
      rintro rfl; simp [edge, det2, qv_zero] at hvneg; linarith
    obtain ⟨l, hl1, hlm, rfl⟩ := extV v hv hvp
    have : edge (qv F p₀ m) (qv F p₀ 0) (qv F p₀ l) = det2 (qv F p₀ l - qv F p₀ 0) (qv F p₀ m - qv F p₀ 0) := by
      simp only [edge, det2, Prod.fst_sub, Prod.snd_sub]; ring
    rcases hlm.lt_or_eq with h | h
    · have := qv_pos hp₀ hlow hl1 h le_rfl; linarith
    · rw [h] at hvneg this; simp [det2] at this; linarith
  · rcases (show i = 0 ∨ 1 ≤ i by omega) with rfl | hi1
    · -- the first edge `p₀ → q₁`
      by_contra hneg
      push Not at hneg
      obtain ⟨v, hv, hvneg, -⟩ := beyond _ _ hneg
      have hvp : v ≠ p₀ := by
        rintro rfl; simp [edge, det2, qv_zero] at hvneg
      obtain ⟨l, hl1, hlm, rfl⟩ := extV v hv hvp
      rcases hl1.lt_or_eq with h | h
      · have := qv_pos hp₀ hlow le_rfl h hlm
        simp only [edge, zero_add] at hvneg; linarith
      · rw [← h] at hvneg; simp [edge, det2] at hvneg; linarith
    · -- an edge `q_i → q_{i+1}`
      by_contra hneg
      push Not at hneg
      obtain ⟨v, hv, hvneg, -⟩ := beyond _ _ hneg
      have hp0e : 0 < edge (qv F p₀ i) (qv F p₀ (i + 1)) p₀ := by
        have := qv_pos hp₀ hlow hi1 (Nat.lt_succ_self i) (by omega)
        rw [qv_zero] at this
        have e : edge (qv F p₀ i) (qv F p₀ (i + 1)) p₀
            = det2 (qv F p₀ i - p₀) (qv F p₀ (i + 1) - p₀) := by
          simp only [edge, det2, Prod.fst_sub, Prod.snd_sub]; ring
        rw [e]; exact this
      have hvp : v ≠ p₀ := by rintro rfl; linarith
      obtain ⟨l, hl1, hlm, rfl⟩ := extV v hv hvp
      have hli : l ≠ i := by rintro rfl; simp [edge, det2] at hvneg
      have hli1 : l ≠ i + 1 := by rintro rfl; simp [edge, det2] at hvneg; linarith
      rw [← qv_zero (F := F) (p₀ := p₀)] at hp
      rcases (show l < i ∨ i + 1 < l by omega) with h | h
      · -- `q_i` lies in the triangle `p₀, q_l, q_{i+1}`
        have hD := qv_pos hp₀ hlow hl1 (show l < i + 1 by omega) (by omega)
        have h1 := qv_pos hp₀ hlow hi1 (Nat.lt_succ_self i) (by omega)
        have h2 := qv_pos hp₀ hlow hl1 h (by omega)
        have hmem : qv F p₀ i ∈ tri (qv F p₀ 0) (qv F p₀ l) (qv F p₀ (i + 1)) := by
          refine mem_tri_of_det hD h1.le h2.le ?_
          have e : det2 (qv F p₀ (i + 1) - qv F p₀ l) (qv F p₀ i - qv F p₀ l)
              = -edge (qv F p₀ i) (qv F p₀ (i + 1)) (qv F p₀ l) := by
            simp only [edge, det2, Prod.fst_sub, Prod.snd_sub]; ring
          rw [e]; linarith
        rcases ext_mem_tri hK (qext i hi1 (by omega)) hp (qK l hl1 hlm) (qK (i + 1) (by omega)
          (by omega)) hmem with e | e | e
        · exact qne i hi1 (by omega) (by rw [e, qv_zero])
        · exact dne _ _ (by rw [← qv_zero (F := F) (p₀ := p₀)]; exact h2) e.symm
        · exact dne _ _ (by rw [← qv_zero (F := F) (p₀ := p₀)]; exact h1) e
      · -- `q_{i+1}` lies in the triangle `p₀, q_i, q_l`
        have hD := qv_pos hp₀ hlow hi1 (show i < l by omega) hlm
        have h1 := qv_pos hp₀ hlow (show 1 ≤ i + 1 by omega) h hlm
        have h2 := qv_pos hp₀ hlow hi1 (Nat.lt_succ_self i) (by omega)
        have hmem : qv F p₀ (i + 1) ∈ tri (qv F p₀ 0) (qv F p₀ i) (qv F p₀ l) := by
          refine mem_tri_of_det hD h1.le h2.le ?_
          have e : det2 (qv F p₀ l - qv F p₀ i) (qv F p₀ (i + 1) - qv F p₀ i)
              = -edge (qv F p₀ i) (qv F p₀ (i + 1)) (qv F p₀ l) := by
            simp only [edge, det2, Prod.fst_sub, Prod.snd_sub]; ring
          rw [e]; linarith
        rcases ext_mem_tri hK (qext (i + 1) (by omega) (by omega)) hp (qK i hi1 (by omega))
          (qK l hl1 hlm) hmem with e | e | e
        · exact qne (i + 1) (by omega) (by omega) (by rw [e, qv_zero])
        · exact dne _ _ (by rw [← qv_zero (F := F) (p₀ := p₀)]; exact h2) e.symm
        · exact dne _ _ (by rw [← qv_zero (F := F) (p₀ := p₀)]; exact h1) e

end Poly

/-! ### The area of the hull -/

/-- **The hull of a finite planar set is a polygon.** There are points `q 0, …, q m` of `F` such
that the area of `conv F` is the shoelace sum `½ ∑_{1 ≤ i < m} det(q i - q 0, q (i+1) - q 0)`. -/
theorem volume_hull_eq (F : Finset (ℝ × ℝ)) (hF : F.Nonempty) :
    ∃ (q : ℕ → ℝ × ℝ) (m : ℕ), (∀ i ≤ m, q i ∈ F) ∧
      volume (convexHull ℝ (F : Set (ℝ × ℝ)))
        = ENNReal.ofReal ((∑ i ∈ Finset.Ico 1 m, det2 (q i - q 0) (q (i + 1) - q 0)) / 2) := by
  obtain ⟨p₀, hp₀, hlow⟩ := exists_lowest F hF
  set m := (sortedV F p₀).length
  set K := convexHull ℝ (F : Set (ℝ × ℝ))
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have qF : ∀ i ≤ m, qv F p₀ i ∈ F := by
    intro i hi
    rcases (show i = 0 ∨ 1 ≤ i by omega) with rfl | h1
    · rw [qv_zero]; exact hp₀
    · exact_mod_cast extremePoints_convexHull_subset (𝕜 := ℝ) (mem_Vp.mp (qv_mem h1 hi)).1
  refine ⟨qv F p₀, m, qF, ?_⟩
  by_cases hm : 2 ≤ m
  · apply le_antisymm
    · exact volume_le_polygon (qv F p₀) m hm
        (fun i h1 h2 => qv_pos hp₀ hlow h1 (Nat.lt_succ_self i) (by omega))
        (fun x hx => qv_polyCond hp₀ hlow hx)
    · exact fan_le_volume hK (qv F p₀) m (fun i hi => subset_convexHull ℝ _ (qF i hi))
        (fun i j h1 h2 h3 => (qv_pos hp₀ hlow h1 h2 h3).le)
        (fun i h1 h2 => by rw [qv_zero]; exact (mem_Vp.mp (qv_mem h1 h2)).2)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, zero_div, ENNReal.ofReal_zero]
    -- all extreme points lie on one line through `p₀`
    set d : ℝ × ℝ := if m = 0 then (0, 1) else qv F p₀ 1 - p₀
    have hd : d ≠ 0 := by
      simp only [d]
      split_ifs with h0
      · simp [Prod.ext_iff]
      · exact sub_ne_zero.mpr (mem_Vp.mp (qv_mem (le_refl 1) (by omega))).2
    set Lset : Set (ℝ × ℝ) := {y | (-d.2) * y.1 + d.1 * y.2 = (-d.2) * p₀.1 + d.1 * p₀.2}
    have hLc : Convex ℝ Lset := by
      intro x hx y hy a b ha hb hab
      simp only [Lset, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at hx hy ⊢
      linear_combination a * hx + b * hy + ((-d.2) * p₀.1 + d.1 * p₀.2) * hab
    have hLcl : IsClosed Lset := isClosed_eq (by fun_prop) (by fun_prop)
    have hext : K.extremePoints ℝ ⊆ Lset := by
      intro v hv
      simp only [Lset, mem_ofPred_eq]
      by_cases hvp : v = p₀
      · rw [hvp]
      obtain ⟨l, hl1, hlm, rfl⟩ := qv_index (mem_Vp.mpr ⟨hv, hvp⟩)
      have hl : l = 1 := by omega
      have hm1 : m ≠ 0 := by omega
      subst hl
      simp only [d, hm1, if_false, Prod.fst_sub, Prod.snd_sub]; ring
    have hKc : IsCompact K := F.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hKL : K ⊆ Lset := by
      rw [← closure_convexHull_extremePoints hKc hK]
      exact closure_minimal (convexHull_min hext hLc) hLcl
    refine le_antisymm ((measure_mono hKL).trans (le_of_eq (volume_line ?_))) bot_le
    by_contra h
    push Not at h
    exact hd (Prod.ext (by simpa using h.2) (by simpa using neg_eq_zero.mp h.1))

/-- **Lattice polygons have half-integer area.** If every point of the finite set `F` has integer
coordinates, the area of `conv F` is `z/2` for an integer `z`. -/
theorem volume_hull_lattice (F : Set (ℝ × ℝ)) (hF : F.Finite)
    (hint : ∀ x ∈ F, ∃ c : ℤ × ℤ, x = toR c) :
    ∃ z : ℤ, volume (convexHull ℝ F) = ENNReal.ofReal ((z : ℝ) / 2) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨q, m, hqF, hvol⟩ := volume_hull_eq hF.toFinset (by simpa using hne)
  rw [hF.coe_toFinset] at hvol
  have hc : ∀ i, ∃ c : ℤ × ℤ, i ≤ m → q i = toR c := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨c, hc⟩ := hint _ (hF.mem_toFinset.mp (hqF i hi))
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using hc
  refine ⟨∑ i ∈ Finset.Ico 1 m, idet (c i - c 0) (c (i + 1) - c 0), ?_⟩
  rw [hvol]
  congr 2
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  rw [hc i (by omega), hc 0 (by omega), hc (i + 1) (by omega), det2_toR_sub]

/-! ### Consequence for polyominoes -/

lemma volume_region (S : Finset (ℤ × ℤ)) : volume (region S) = S.card := by
  rw [region, measure_biUnion_finset₀]
  · simp [volume_cell]
  · intro c _ d _ hcd
    exact volume_cell_inter hcd
  · intro c _; exact (measurableSet_cell c).nullMeasurableSet

/-- **Half-integrality.** The hull of a polyomino with `n` cells has area `n + m/2` for a natural
number `m ≤ ⌊(n-1)/2⌋ ⌊n/2⌋`. With `areas_attained` this proves Theorem 3 of Part I except for the
exclusion of `m = 1` when `n + 1` is prime. -/
theorem polyomino_area_form (S : Finset (ℤ × ℤ)) (hS : IsPolyomino S) :
    ∃ m : ℕ, m ≤ (S.card - 1) / 2 * (S.card / 2) ∧
      volume (convexHull ℝ (region S)) = ENNReal.ofReal ((S.card : ℝ) + (m : ℝ) / 2) := by
  -- the hull is the hull of the lattice corners
  set G : Set (ℝ × ℝ) := toR '' (S : Set (ℤ × ℤ)) + {0, ((1 : ℝ), (0 : ℝ))} + {0, ((0 : ℝ), (1 : ℝ))}
  have hG : convexHull ℝ (region S) = convexHull ℝ G := by
    rw [convexHull_region, convexHull_add_pair', convexHull_add_pair']
  have hGf : G.Finite := (((S.finite_toSet).image _).add (toFinite _)).add (toFinite _)
  have hGint : ∀ x ∈ G, ∃ c : ℤ × ℤ, x = toR c := by
    rintro _ ⟨_, ⟨_, ⟨c, hc, rfl⟩, u, hu, rfl⟩, w, hw, rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact ⟨c, by simp⟩
    · exact ⟨c + (0, 1), by simp [toR, Prod.ext_iff]⟩
    · exact ⟨c + (1, 0), by simp [toR, Prod.ext_iff]⟩
    · exact ⟨c + (1, 1), by simp [toR, Prod.ext_iff]⟩
  obtain ⟨z, hz⟩ := volume_hull_lattice G hGf hGint
  rw [← hG] at hz
  -- bounds
  have hlo : (S.card : ENNReal) ≤ volume (convexHull ℝ (region S)) := by
    rw [← volume_region]; exact measure_mono (subset_convexHull ℝ _)
  have hup := polyomino_hull_le S hS
  rw [hz] at hlo hup
  have hc1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS.1
  have hz0 : (S.card : ℝ) ≤ (z : ℝ) / 2 := by
    have : ENNReal.ofReal (S.card : ℝ) ≤ ENNReal.ofReal ((z : ℝ) / 2) := by simpa using hlo
    rcases (ENNReal.ofReal_le_ofReal_iff').mp this with h | h
    · exact h
    · linarith
  have hzM : (z : ℝ) / 2 ≤ (S.card : ℝ) + (((S.card - 1) / 2 * (S.card / 2) : ℕ) : ℝ) / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hup
  have hz1 : 2 * (S.card : ℤ) ≤ z := by
    have : (2 * (S.card : ℝ)) ≤ z := by linarith
    exact_mod_cast this
  have hz2 : z ≤ 2 * (S.card : ℤ) + (((S.card - 1) / 2 * (S.card / 2) : ℕ) : ℤ) := by
    generalize ((S.card - 1) / 2 * (S.card / 2) : ℕ) = M at hzM ⊢
    have : ((z : ℤ) : ℝ) ≤ ((2 * (S.card : ℤ) + (M : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact Int.cast_le.mp this
  refine ⟨(z - 2 * S.card).toNat, by omega, ?_⟩
  rw [hz]
  congr 1
  have : (((z - 2 * S.card).toNat : ℕ) : ℝ) = (z : ℝ) - 2 * S.card := by
    have h := Int.toNat_of_nonneg (show 0 ≤ z - 2 * (S.card : ℤ) by omega)
    have : ((((z - 2 * S.card).toNat : ℕ) : ℤ) : ℝ) = ((z - 2 * (S.card : ℤ) : ℤ) : ℝ) := by
      rw [h]
    push_cast at this ⊢; linarith
  rw [this]; ring

end DiscreteGeometry.Item26
