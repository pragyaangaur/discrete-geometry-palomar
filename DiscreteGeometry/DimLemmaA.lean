module

public import DiscreteGeometry.DimCavalieri

@[expose] public section

/-!
# Lemma A of Source (Gori's Theorem 3.2) for axis-parallel segments

**Theorem (`lemmaA`).** Let `Y ⊆ ℝ^(n+1)` be compact and convex, `q ∈ Y`, `t ∈ ℝ` and `eᵢ` a
coordinate unit vector. Then

  `vol(conv(Y ∪ {q + t eᵢ})) ≤ vol Y + |t| / (n + 1) · vol_n(πᵢ Y)`,

where `πᵢ` forgets coordinate `i`. Since `q ∈ Y` this is the hull of `Y` and the segment
`[q, q + t eᵢ]`, which is the form used by Bezdek, Braß and Harborth.

Proof. Let `Cone` be the cone with apex at height `t` above `q` over the copy of `πᵢ Y` at height
`0`. Every point of the new hull is `λ (q + t eᵢ) + (1 − λ) c` with `c ∈ Y`; subtracting `λ t eᵢ`
gives a point of `Y` over the same base point, and `λ t eᵢ` lies in the fibre of `Cone`. So each
fibre of the hull along `eᵢ` lies in the Minkowski sum of the fibres of `Y` and of `Cone`, whose
length is at most the sum of their lengths. Integrating gives `vol(hull) ≤ vol Y + vol Cone`, and
the slices of `Cone` at height `u` are copies of `πᵢ Y` scaled by `1 − u / t`, so
`vol Cone = |t| / (n + 1) · vol(πᵢ Y)`.
-/

open MeasureTheory Set
open scoped Pointwise

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- Volumes in `ℝ^(n+1)` as integrals of fibre lengths along coordinate `i`. -/
lemma volume_eq_lintegral_fib (i : Fin (n + 1)) {L : Set (Fin (n + 1) → ℝ)}
    (hL : MeasurableSet L) : volume L = ∫⁻ y, volume (fib i L y) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hL' : MeasurableSet (e.symm ⁻¹' L) := e.symm.measurable hL
  have : L = e ⁻¹' (e.symm ⁻¹' L) := by ext x; simp
  conv_lhs => rw [this]
  rw [← MeasurableEquiv.map_apply, he.map_eq, Measure.volume_eq_prod,
    Measure.prod_apply_symm hL']
  congr 1

lemma measurable_volume_fib (i : Fin (n + 1)) {L : Set (Fin (n + 1) → ℝ)}
    (hL : MeasurableSet L) : Measurable fun y => volume (fib i L y) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hfib : ∀ y, fib i L y = (fun t => (t, y)) ⁻¹' (e.symm ⁻¹' L) := fun y => by
    ext t; rfl
  simp_rw [hfib]
  exact measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (e.symm.measurable hL)

/-- Volumes in `ℝ^(n+1)` as integrals of slice volumes at height `u` in coordinate `i`. -/
lemma volume_eq_lintegral_slice (i : Fin (n + 1)) {L : Set (Fin (n + 1) → ℝ)}
    (hL : MeasurableSet L) :
    volume L = ∫⁻ u, volume {y : Fin n → ℝ | Fin.insertNth (α := fun _ => ℝ) i u y ∈ L} := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hL' : MeasurableSet (e.symm ⁻¹' L) := e.symm.measurable hL
  have : L = e ⁻¹' (e.symm ⁻¹' L) := by ext x; simp
  conv_lhs => rw [this]
  rw [← MeasurableEquiv.map_apply, he.map_eq, Measure.volume_eq_prod, Measure.prod_apply hL']
  congr 1

/-- In `ℝ`, the Minkowski sum of two compact convex sets has length at most the sum. -/
lemma volume_add_le {A B : Set ℝ} (hA : IsCompact A) (hAc : Convex ℝ A) (hB : IsCompact B)
    (hBc : Convex ℝ B) : volume (A + B) ≤ volume A + volume B := by
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · simp
  rw [eq_Icc_of_convex hA hAc hAn, eq_Icc_of_convex hB hBc hBn]
  set a := sInf A
  set b := sSup A
  set c := sInf B
  set e := sSup B
  have hab : a ≤ b := by
    obtain ⟨x, hx⟩ := hAn; exact (csInf_le hA.bddBelow hx).trans (le_csSup hA.bddAbove hx)
  have hce : c ≤ e := by
    obtain ⟨x, hx⟩ := hBn; exact (csInf_le hB.bddBelow hx).trans (le_csSup hB.bddAbove hx)
  calc volume (Icc a b + Icc c e) ≤ volume (Icc (a + c) (b + e)) :=
        measure_mono (Set.Icc_add_Icc_subset _ _ _ _)
    _ = volume (Icc a b) + volume (Icc c e) := by
        rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

lemma isCompact_convexJoin_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {B : Set E} (hB : IsCompact B) : IsCompact (convexJoin ℝ {a} B) := by
  have : convexJoin ℝ {a} B = (fun p : ℝ × E => (1 - p.1) • a + p.1 • p.2) '' (Icc 0 1 ×ˢ B) := by
    ext x
    simp only [mem_convexJoin, mem_singleton_iff, exists_eq_left, segment_eq_image, mem_image,
      mem_prod, Prod.exists]
    constructor
    · rintro ⟨b, hb, θ, hθ, rfl⟩; exact ⟨θ, b, ⟨hθ, hb⟩, rfl⟩
    · rintro ⟨θ, b, ⟨hθ, hb⟩, rfl⟩; exact ⟨b, hb, θ, hθ, rfl⟩
  rw [this]
  exact (isCompact_Icc.prod hB).image (by fun_prop)

/-- The base of the cone: `Y` moved to height `0` in coordinate `i`. -/
def base (i : Fin (n + 1)) (Y : Set (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  (fun c => Function.update c i 0) '' Y

lemma update_combo (i : Fin (n + 1)) (c c' : Fin (n + 1) → ℝ) (a b s s' : ℝ) :
    a • Function.update c i s + b • Function.update c' i s'
      = Function.update (a • c + b • c') i (a * s + b * s') := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

lemma convex_base (i : Fin (n + 1)) {Y : Set (Fin (n + 1) → ℝ)} (hY : Convex ℝ Y) :
    Convex ℝ (base i Y) := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ a b ha hb hab
  refine ⟨a • c + b • c', hY hc hc' ha hb hab, ?_⟩
  rw [update_combo]; simp

lemma isCompact_base (i : Fin (n + 1)) {Y : Set (Fin (n + 1) → ℝ)} (hY : IsCompact Y) :
    IsCompact (base i Y) :=
  hY.image (by
    apply continuous_pi; intro j
    by_cases hj : j = i
    · subst hj; simpa using continuous_const
    · simpa [Function.update_of_ne hj] using continuous_apply j)

/-- The cone with apex at height `t` above `q` over the base of `Y`. -/
def cone (i : Fin (n + 1)) (Y : Set (Fin (n + 1) → ℝ)) (q : Fin (n + 1) → ℝ) (t : ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  convexJoin ℝ {Function.update q i t} (base i Y)

/-- Each fibre of the new hull lies in the sum of the fibres of `Y` and of the cone. -/
lemma fib_hull_subset {Y : Set (Fin (n + 1) → ℝ)} (hY : Convex ℝ Y) {q : Fin (n + 1) → ℝ}
    (hq : q ∈ Y) (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    fib i (convexJoin ℝ {q + t • Pi.single i (1 : ℝ)} Y) y
      ⊆ fib i Y y + fib i (cone i Y q t) y := by
  intro h hh
  simp only [fib, mem_ofPred_eq, mem_convexJoin, mem_singleton_iff, exists_eq_left] at hh
  obtain ⟨c, hc, a, b, ha, hb, hab, hx⟩ := hh
  refine ⟨h - a * t, ?_, a * t, ?_, by ring⟩
  · show Fin.insertNth i (h - a * t) y ∈ Y
    rw [← insertNth_sub_single, ← hx]
    have : a • (q + t • Pi.single i (1 : ℝ)) + b • c - (a * t) • Pi.single i (1 : ℝ)
        = a • q + b • c := by
      rw [smul_add, smul_smul, mul_comm]; abel
    rw [this]
    exact hY hq hc ha hb hab
  · show Fin.insertNth i (a * t) y ∈ cone i Y q t
    simp only [cone, mem_convexJoin, mem_singleton_iff, exists_eq_left]
    refine ⟨_, ⟨c, hc, rfl⟩, a, b, ha, hb, hab, ?_⟩
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp
    | p m =>
      have := congrFun hx (i.succAbove m)
      simp only [Fin.insertNth_apply_succAbove] at this ⊢
      rw [← this]
      simp [Function.update_of_ne (Fin.succAbove_ne i m), Pi.single_apply,
        Fin.succAbove_ne i m]

/-- The slices of the cone. -/
lemma slice_cone {Y : Set (Fin (n + 1) → ℝ)} (q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) {t : ℝ}
    (ht : t ≠ 0) (u : ℝ) :
    {y : Fin n → ℝ | Fin.insertNth (α := fun _ => ℝ) i u y ∈ cone i Y q t}
      = if u / t ∈ Icc (0 : ℝ) 1 then
          (fun w => (u / t) • (fun m => q (i.succAbove m)) + w) ''
            ((1 - u / t) • ((fun x : Fin (n + 1) → ℝ => fun m => x (i.succAbove m)) '' Y))
        else ∅ := by
  ext y
  simp only [mem_ofPred_eq, cone, base, mem_convexJoin, mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, a, b, ha, hb, hab, hx⟩
    have hi := congrFun hx i
    simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, mul_zero,
      add_zero, Fin.insertNth_apply_same] at hi
    have hut : u / t = a := by rw [← hi]; field_simp
    have hb' : b = 1 - u / t := by rw [hut]; linarith
    rw [if_pos (by rw [hut]; exact ⟨ha, by linarith⟩)]
    refine ⟨b • (fun m => c (i.succAbove m)), ⟨_, ⟨c, hc, rfl⟩, by rw [hb']⟩, ?_⟩
    funext m
    have := congrFun hx (i.succAbove m)
    simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.update_of_ne (Fin.succAbove_ne i m)] at this ⊢
    rw [hut]; simpa [Function.update_of_ne (Fin.succAbove_ne i m)] using this
  · split_ifs with hu
    · rintro ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨c, hc, rfl⟩, u / t, 1 - u / t, hu.1, by linarith [hu.2], by ring, ?_⟩
      funext j
      induction j using Fin.succAboveCases i with
      | x => simp; field_simp
      | p m =>
        simp [Function.update_of_ne (Fin.succAbove_ne i m)]
    · intro h; exact h.elim

/-- `∫⁻` of `(1 - v)^n` over `[0, 1]`. -/
lemma lintegral_one_sub_pow :
    ∫⁻ v, (Icc (0 : ℝ) 1).indicator (fun v => ENNReal.ofReal ((1 - v) ^ n)) v
      = ENNReal.ofReal (1 / (n + 1)) := by
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ n) 1, integral_pow]
    simp
  · exact (continuous_const.sub continuous_id |>.pow n).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact pow_nonneg (by linarith [hv.2]) n

/-- **The volume of the cone.** -/
lemma volume_cone {Y : Set (Fin (n + 1) → ℝ)} (hYc : IsCompact Y) (q : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) {t : ℝ} (ht : t ≠ 0) :
    volume (cone i Y q t)
      = ENNReal.ofReal (|t| / (n + 1))
          * volume ((fun x : Fin (n + 1) → ℝ => fun m => x (i.succAbove m)) '' Y) := by
  set π := fun x : Fin (n + 1) → ℝ => fun m => x (i.succAbove m)
  set V := volume (π '' Y)
  set g : ℝ → ENNReal := (Icc (0 : ℝ) 1).indicator (fun v => ENNReal.ofReal ((1 - v) ^ n))
  have hg : Measurable g :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Icc
  have hcone : MeasurableSet (cone i Y q t) :=
    (isCompact_convexJoin_singleton _ (isCompact_base i hYc)).isClosed.measurableSet
  have hslice : ∀ u, volume {y : Fin n → ℝ | Fin.insertNth (α := fun _ => ℝ) i u y ∈ cone i Y q t}
      = g (t⁻¹ * u) * V := by
    intro u
    rw [slice_cone q i ht u]
    have hut : t⁻¹ * u = u / t := by field_simp
    rw [hut]
    split_ifs with hu
    · rw [show g (u / t) = ENNReal.ofReal ((1 - u / t) ^ n) from indicator_of_mem hu _]
      rw [show (fun w => (u / t) • (fun m => q (i.succAbove m)) + w) '' ((1 - u / t) • (π '' Y))
          = (fun w => -((u / t) • (fun m => q (i.succAbove m))) + w) ⁻¹' ((1 - u / t) • (π '' Y))
          from by ext w; simp [neg_add_eq_sub, eq_sub_iff_add_eq', eq_comm (a := w)]]
      rw [measure_preimage_add, Measure.addHaar_smul, Module.finrank_fin_fun]
      congr 2
      exact abs_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 - u / t by linarith [hu.2]) n)
    · rw [show g (u / t) = 0 from indicator_of_notMem hu _]; simp
  rw [volume_eq_lintegral_slice i hcone]
  simp_rw [hslice]
  have hm : Measurable fun u => g (t⁻¹ * u) := hg.comp (measurable_const_mul t⁻¹)
  rw [lintegral_mul_const V hm]
  have hmap : ∫⁻ u, g (t⁻¹ * u) = ENNReal.ofReal |t| * ∫⁻ v, g v := by
    have h1 : ∫⁻ u, g (t⁻¹ * u) = ∫⁻ v, g v ∂(Measure.map (fun u => t⁻¹ * u) volume) :=
      (lintegral_map hg (measurable_const_mul _)).symm
    rw [h1, Real.map_volume_mul_left (inv_ne_zero ht), inv_inv, lintegral_smul_measure]
    rfl
  rw [hmap, lintegral_one_sub_pow, ← ENNReal.ofReal_mul (abs_nonneg t)]
  congr 2
  ring

/-- **Lemma A.** -/
theorem lemmaA {Y : Set (Fin (n + 1) → ℝ)} (hY : Convex ℝ Y) (hYc : IsCompact Y)
    {q : Fin (n + 1) → ℝ} (hq : q ∈ Y) (i : Fin (n + 1)) (t : ℝ) :
    volume (convexHull ℝ (insert (q + t • Pi.single i (1 : ℝ)) Y))
      ≤ volume Y + ENNReal.ofReal (|t| / (n + 1))
          * volume ((fun x : Fin (n + 1) → ℝ => fun m => x (i.succAbove m)) '' Y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul, add_zero, insert_eq_of_mem hq, hY.convexHull_eq]; exact le_self_add
  rw [convexHull_insert ⟨q, hq⟩, hY.convexHull_eq, ← volume_cone hYc q i ht]
  set p := q + t • Pi.single i (1 : ℝ)
  have hZ : IsCompact (convexJoin ℝ {p} Y) := isCompact_convexJoin_singleton p hYc
  have hC : IsCompact (cone i Y q t) := isCompact_convexJoin_singleton _ (isCompact_base i hYc)
  have hCc : Convex ℝ (cone i Y q t) := (convex_singleton _).convexJoin (convex_base i hY)
  rw [volume_eq_lintegral_fib i hZ.isClosed.measurableSet,
    volume_eq_lintegral_fib i hYc.isClosed.measurableSet,
    volume_eq_lintegral_fib i hC.isClosed.measurableSet,
    ← lintegral_add_left (measurable_volume_fib i hYc.isClosed.measurableSet)]
  refine lintegral_mono fun y => ?_
  exact (measure_mono (fib_hull_subset hY hq i t y)).trans
    (volume_add_le (isCompact_fib hYc i y) (convex_fib hY i y) (isCompact_fib hC i y)
      (convex_fib hCc i y))

end DiscreteGeometry.Dim
