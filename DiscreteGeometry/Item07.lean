module

public import DiscreteGeometry.DimDistinct
public import DiscreteGeometry.DimHullLower

@[expose] public section

/-!
# Item 7: maximal `d`-polycubes with `d + 2` cells

**Theorem (`dplus2_iff`).** Let `d ≥ 1` and let `P` be a polycube with `d + 2` cells. Then `P`
has the largest hull volume among all polycubes with `d + 2` cells if and only if it has a
growth order (a spanning tree) with two steps along one axis `i₀` and one step along every other
axis, and its extent along `i₀` is three, that is, two of its cells differ by `2` in coordinate
`i₀`. Moreover every growth order of a maximiser has this form (`dplus2_of_max`).

Proof. The bound `vol ≤ F(a) ≤ F(balanced)` is Proposition C. If the maximum is attained, a
vector `a` with an entry `0` would leave an entry at least `2`, and `F` would be strictly below
the balanced value (`F_lt_bal`); so `a` is `(2, 1, …, 1)` up to order. If no two cells differ by
`2` along `i₀`, the one-dimensional term of Lemma B for `{i₀}` is at most `1` while `F` counts
`2` for it, so the volume is at least one below the maximum.

Conversely Lemma B writes the volume as `∑_J vol(conv π_J C)`. For `i₀ ∉ J` the projection is
grown along distinct axes and its hull has volume at least `1 / |J|!` (`one_div_factorial_le`).
For `i₀ ∈ J` we show volume at least `2 / |J|!` (`two_le`) by induction on the growth order: a
step along a fresh axis is the apex of a cone of height one over the earlier set
(`cone_le`), and the second step along `i₀` adds a point `p = u + r − t`, where `t, r` is the
first step along `i₀` and `u` the cell it starts from. The simplex `conv C'` before this step
and the simplex obtained by replacing `t` with `p` have determinants of equal absolute value and
are separated by the hyperplane through the other vertices (`circuit_le`), which doubles the
volume. Summing gives `vol ≥ F(a)`, and `F(a)` equals the balanced value because `F` is
invariant under permuting coordinates (`F_perm`).
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

/-! ### Simplices -/

section Simplex

variable {k : ℕ}

/-- **Doubling through a circuit.** Replacing column `m` of `V` by `−Vₘ` or by `V_{m'} − Vₘ`
gives a second simplex with the same volume, separated from the first. -/
theorem circuit_le (X : Set (Fin k → ℝ)) (r : Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (m : Fin k) (v : Fin k → ℝ)
    (hv : v = -(fun j => V j m) ∨ ∃ m', m' ≠ m ∧ v = (fun j => V j m') - fun j => V j m)
    (hdet : V.det ≠ 0) (h1 : simplexV r V ⊆ convexHull ℝ X)
    (h2 : simplexV r (V.updateCol m v) ⊆ convexHull ℝ X) :
    ENNReal.ofReal (2 * (|V.det| / k.factorial)) ≤ volume (convexHull ℝ X) := by
  have hdet2 : (V.updateCol m v).det = -V.det := by
    rcases hv with rfl | ⟨m', hm', rfl⟩
    · rw [show -(fun j => V j m) = (-1 : ℝ) • (fun j => V j m) by funext j; simp,
        Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
      ring
    · rw [show (fun j => V j m') - (fun j => V j m)
          = (fun j => V j m') + (-1 : ℝ) • (fun j => V j m) by funext j; simp; ring,
        Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self,
        Matrix.det_zero_of_column_eq (i := m) (j := m') hm'.symm (fun j => by
          simp [hm'])]
      ring
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet)
  set w : Fin k → ℝ := fun j => V⁻¹ m j
  have hw : ∀ m'', ∑ j, w j * V j m'' = if m = m'' then 1 else 0 := by
    intro m''
    have := congrFun (congrFun hWV m) m''
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  have hw0 : w ≠ 0 := by
    intro h0
    have := hw m
    simp [h0] at this
  have hdot : ∀ x y : Fin k → ℝ, ∑ j, w j * (x + y) j = ∑ j, w j * x j + ∑ j, w j * y j := by
    intro x y; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply]; ring
  have hwv : ∑ j, w j * v j = -1 := by
    rcases hv with rfl | ⟨m', hm', rfl⟩
    · have := hw m
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ite_true] at this ⊢
      rw [this]
    · have h1 := hw m'
      have h2 := hw m
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ite_true] at h1 h2 ⊢
      rw [h1, h2, if_neg (Ne.symm hm')]; ring
  have key := simplices_le (r := 2) X (fun _ => r) ![V.updateCol m v, V] (by
      intro t; fin_cases t
      · exact h2
      · exact h1) (by
      intro t s hts
      fin_cases t <;> fin_cases s <;> simp at hts
      refine ⟨w, hw0, ∑ j, w j * r j, ?_, ?_⟩
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        refine forall_mem_simplexV.mpr ⟨le_rfl, fun m'' => ?_⟩
        rw [hdot]
        by_cases hm : m'' = m
        · subst hm
          have : ∀ j, V.updateCol m'' v j m'' = v j := fun j => by simp
          simp_rw [this]; rw [hwv]; linarith
        · have : ∀ j, V.updateCol m v j m'' = V j m'' := fun j => by
            simp [hm]
          simp_rw [this]; rw [hw m'', if_neg (Ne.symm hm)]; linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        refine forall_mem_simplexV.mpr ⟨le_rfl, fun m'' => ?_⟩
        rw [hdot, hw m'']
        split_ifs <;> linarith)
  refine le_trans (le_of_eq ?_) key
  congr 1
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hdet2, abs_neg]; ring

/-- **Doubling a simplex.** If `T` has `k + 1` points and hull volume at least `1 / k!`, and
`t, r, u ∈ T` with `t ≠ r` and `t ≠ u`, then adding `u + r − t` gives volume at least `2 / k!`. -/
theorem circuit_set {T : Finset (Fin k → ℝ)} (hc : T.card = k + 1)
    (hT : ENNReal.ofReal (1 / k.factorial) ≤ volume (convexHull ℝ (T : Set (Fin k → ℝ))))
    {t r u : Fin k → ℝ} (ht : t ∈ T) (hr : r ∈ T) (hu : u ∈ T) (htr : t ≠ r) (htu : t ≠ u) :
    ENNReal.ofReal (2 / k.factorial)
      ≤ volume (convexHull ℝ ((insert (u + r - t) T : Finset _) : Set (Fin k → ℝ))) := by
  have hce : (T.erase r).card = k := by rw [Finset.card_erase_of_mem hr, hc]; rfl
  set e : Fin k ≃ T.erase r := ((T.erase r).equivFinOfCardEq hce).symm
  set g : Fin k → Fin k → ℝ := fun m => (e m).1
  set V : Matrix (Fin k) (Fin k) ℝ := fun j m => g m j - r j
  have hcol : ∀ m, (r + fun j => V j m) = g m := by
    intro m; funext j; simp [V]
  have hrange : range g = ((T.erase r : Finset _) : Set (Fin k → ℝ)) := by
    ext x
    constructor
    · rintro ⟨m, rfl⟩; exact (e m).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [g]⟩
  have hsimp : simplexV r V = (T : Set (Fin k → ℝ)) := by
    rw [simplexV]
    simp_rw [hcol]
    rw [hrange, ← Finset.coe_insert, Finset.insert_erase hr]
  have hvol := volume_simplex r V
  rw [hsimp] at hvol
  have hdet : V.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero, zero_div, ENNReal.ofReal_zero] at hvol
    rw [hvol] at hT
    have : (0 : ℝ) < 1 / k.factorial := by positivity
    exact absurd (ENNReal.ofReal_eq_zero.mp (le_antisymm hT zero_le)) (not_le.mpr this)
  have hdetv : ENNReal.ofReal (1 / k.factorial) ≤ ENNReal.ofReal (|V.det| / k.factorial) :=
    hvol ▸ hT
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdetv
  have htE : t ∈ T.erase r := Finset.mem_erase.mpr ⟨htr, ht⟩
  set m := e.symm ⟨t, htE⟩
  have hgm : g m = t := by simp [g, m]
  set p := u + r - t
  have hsub1 : simplexV r V ⊆ convexHull ℝ ((insert p T : Finset _) : Set (Fin k → ℝ)) := by
    rw [hsimp]; exact (Finset.coe_subset.mpr (Finset.subset_insert _ _)).trans
      (subset_convexHull ℝ _)
  by_cases hur : u = r
  · have hv : (-(fun j => V j m)) = -(fun j => V j m) := rfl
    have key := circuit_le _ r V m _ (Or.inl hv) hdet hsub1 (by
      refine (Set.subset_def.mpr ?_).trans (subset_convexHull ℝ _)
      intro x hx
      simp only [simplexV, mem_insert_iff, mem_range] at hx
      rcases hx with rfl | ⟨m'', rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hr)
      · by_cases hm : m'' = m
        · subst hm
          have : (r + fun j => V.updateCol m (-(fun j => V j m)) j m) = p := by
            funext j; rw [Pi.add_apply, Matrix.updateCol_self]; simp [V, p, hur, hgm]; ring
          rw [this]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · have : (r + fun j => V.updateCol m (-(fun j => V j m)) j m'') = g m'' := by
            rw [← hcol]; funext j; simp [hm]
          rw [this]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (e m'').2)))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    rw [div_eq_mul_one_div 2]
    exact mul_le_mul_of_nonneg_left (by rw [one_div] at hdetv ⊢; simpa [div_eq_mul_inv] using hdetv) (by norm_num)
  · have huE : u ∈ T.erase r := Finset.mem_erase.mpr ⟨hur, hu⟩
    set m' := e.symm ⟨u, huE⟩
    have hgm' : g m' = u := by simp [g, m']
    have hm'm : m' ≠ m := by
      intro h; apply htu; rw [← hgm, ← hgm', h]
    set v : Fin k → ℝ := (fun j => V j m') - fun j => V j m
    have key := circuit_le _ r V m v (Or.inr ⟨m', hm'm, rfl⟩) hdet hsub1 (by
      refine (Set.subset_def.mpr ?_).trans (subset_convexHull ℝ _)
      intro x hx
      simp only [simplexV, mem_insert_iff, mem_range] at hx
      rcases hx with rfl | ⟨m'', rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hr)
      · by_cases hm : m'' = m
        · subst hm
          have : (r + fun j => V.updateCol m v j m) = p := by
            funext j; rw [Pi.add_apply, Matrix.updateCol_self]; simp [v, V, p, hgm, hgm']; ring
          rw [this]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · have : (r + fun j => V.updateCol m v j m'') = g m'' := by
            rw [← hcol]; funext j; simp [hm]
          rw [this]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (e m'').2)))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    rw [div_eq_mul_one_div 2]
    exact mul_le_mul_of_nonneg_left (by rw [one_div] at hdetv ⊢; simpa [div_eq_mul_inv] using hdetv) (by norm_num)

end Simplex

/-! ### Sets grown along distinct axes -/

section Grown

variable {k : ℕ}

lemma GrownD.card {S : Finset (Fin k → ℝ)} {I : Finset (Fin k)} (h : GrownD S I) :
    S.card = I.card + 1 := by
  induction h with
  | single p => simp
  | @step S I h q hq i hi s hs ih =>
    have hnew : q + s • Pi.single i (1 : ℝ) ∉ S := by
      intro hm
      have := h.flat _ hm q hq i hi
      simp at this
      rw [this, abs_zero] at hs; exact zero_ne_one hs
    rw [Finset.card_insert_of_notMem hnew, Finset.card_insert_of_notMem hi, ih]

/-- The step along an axis `j` of a set grown along distinct axes: all points have coordinate
`j` equal to `y j` or `y j + t`. -/
lemma GrownD.axis {S : Finset (Fin k → ℝ)} {I : Finset (Fin k)} (h : GrownD S I) {j : Fin k}
    (hj : j ∈ I) : ∃ y ∈ S, ∃ t : ℝ, |t| = 1 ∧ y + t • Pi.single j (1 : ℝ) ∈ S ∧
      ∀ z ∈ S, z j = y j ∨ z j = y j + t := by
  induction h with
  | single p => simp at hj
  | @step S I h q hq i hi s hs ih =>
    by_cases hji : j = i
    · subst hji
      refine ⟨q, Finset.mem_insert_of_mem hq, s, hs, Finset.mem_insert_self _ _, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · right; simp
      · left; exact h.flat z hz q hq _ hi
    · have hjI : j ∈ I := by
        rcases Finset.mem_insert.mp hj with h' | h'
        · exact absurd h' hji
        · exact h'
      obtain ⟨y, hy, t, ht, hyt, hz⟩ := ih hjI
      refine ⟨y, Finset.mem_insert_of_mem hy, t, ht, Finset.mem_insert_of_mem hyt, fun z hz' => ?_⟩
      rcases Finset.mem_insert.mp hz' with rfl | hz'
      · have : ((q + s • Pi.single i (1 : ℝ) : Fin k → ℝ) j) = q j := by simp [hji]
        rw [this]; exact hz q hq
      · exact hz z hz'

/-- **Cone step.** A point at height `±1` over a set flat in coordinate `i` adds a cone. -/
lemma cone_le {n : ℕ} {S : Finset (Fin (n + 1) → ℝ)} {q : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    (hflat : ∀ x ∈ S, x i = q i) (s : ℝ) (hs : |s| = 1) :
    ENNReal.ofReal (1 / ((n : ℝ) + 1))
        * volume (convexHull ℝ ((S.image (sel i.succAbove) : Finset _) : Set (Fin n → ℝ)))
      ≤ volume (convexHull ℝ ((insert (q + s • Pi.single i (1 : ℝ)) S : Finset _) :
          Set (Fin (n + 1) → ℝ))) := by
  have hYc : IsCompact (convexHull ℝ (S : Set (Fin (n + 1) → ℝ))) :=
    S.finite_toSet.isCompact_convexHull ℝ
  have hπ : (fun x : Fin (n + 1) → ℝ => fun m => x (i.succAbove m)) ''
      convexHull ℝ (S : Set (Fin (n + 1) → ℝ))
      = convexHull ℝ ((S.image (sel i.succAbove) : Finset _) : Set (Fin n → ℝ)) := by
    rw [Finset.coe_image, ← selL_eq, ← LinearMap.image_convexHull]; rfl
  have hs0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs; exact zero_ne_one hs
  have hcone := volume_cone hYc q i hs0
  rw [hπ] at hcone
  have hsub := measure_mono (μ := volume) (cone_subset i hflat s)
  rw [image_add_left, measure_preimage_add, hcone] at hsub
  rw [Finset.coe_insert]
  rw [hs] at hsub
  exact hsub

/-- **A grown simplex plus a second step along one axis doubles.** -/
theorem double_le {T : Finset (Fin k → ℝ)} (hT : GrownD T Finset.univ) {Q : Fin k → ℝ}
    (hQ : Q ∈ T) (m0 : Fin k) (s : ℝ) (hs : |s| = 1)
    (hext : ∃ x ∈ insert (Q + s • Pi.single m0 (1 : ℝ)) T,
      ∃ y ∈ insert (Q + s • Pi.single m0 (1 : ℝ)) T, y m0 = x m0 + 2) :
    ENNReal.ofReal (2 / k.factorial)
      ≤ volume (convexHull ℝ ((insert (Q + s • Pi.single m0 (1 : ℝ)) T : Finset _) :
          Set (Fin k → ℝ))) := by
  have hc : T.card = k + 1 := by rw [hT.card]; simp
  have h1 := one_div_factorial_le k hT
  obtain ⟨y, hy, t, ht, hyt, hz⟩ := hT.axis (Finset.mem_univ m0)
  set P := Q + s • Pi.single m0 (1 : ℝ)
  have hPm : P m0 = Q m0 + s := by simp [P]
  have hs' : s = 1 ∨ s = -1 := by
    rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; linarith
  have ht' : t = 1 ∨ t = -1 := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; linarith
  -- the extent condition pins down the sign of `s`
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := hext
  have hval : ∀ z ∈ insert P T, z m0 = y m0 ∨ z m0 = y m0 + t ∨ z = P := by
    intro z hz'
    rcases Finset.mem_insert.mp hz' with rfl | hz'
    · exact Or.inr (Or.inr rfl)
    · rcases hz z hz' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hyt_m : ((y + t • Pi.single m0 (1 : ℝ) : Fin k → ℝ) m0) = y m0 + t := by simp
  have hne : ∀ a b : Fin k → ℝ, a m0 ≠ b m0 → a ≠ b := fun a b h e => h (by rw [e])
  have hv1 : ∀ z ∈ insert P T, z m0 = y m0 ∨ z m0 = y m0 + t ∨ z m0 = Q m0 + s := by
    intro z hz'
    rcases hval z hz' with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h ▸ hPm))
  have hx1' := hv1 x1 hx1
  have hx2' := hv1 x2 hx2
  rcases hz Q hQ with hQy | hQy
  · -- `Q` is on the level of `y`, so `s = −t`
    have hst : s = -t := by
      rcases hs' with h1 | h1 <;> rcases ht' with h2 | h2 <;> rcases hx1' with h3 | h3 | h3 <;>
        rcases hx2' with h4 | h4 | h4 <;> linarith
    have key := circuit_set hc h1 hyt hy hQ
      (hne _ _ (by rw [hyt_m]; intro h; rcases ht' with h2 | h2 <;> linarith))
      (hne _ _ (by rw [hyt_m, hQy]; intro h; rcases ht' with h2 | h2 <;> linarith))
    have hp : Q + y - (y + t • Pi.single m0 (1 : ℝ)) = P := by
      funext j
      simp only [P, hst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
      ring
    rwa [hp] at key
  · -- `Q` is on the other level, so `s = t`
    have hst : s = t := by
      rcases hs' with h1 | h1 <;> rcases ht' with h2 | h2 <;> rcases hx1' with h3 | h3 | h3 <;>
        rcases hx2' with h4 | h4 | h4 <;> linarith
    have key := circuit_set hc h1 hy hyt hQ
      (hne _ _ (by rw [hyt_m]; intro h; rcases ht' with h2 | h2 <;> linarith))
      (hne _ _ (by rw [hQy]; intro h; rcases ht' with h2 | h2 <;> linarith))
    have hp : Q + (y + t • Pi.single m0 (1 : ℝ)) - y = P := by
      funext j
      simp only [P, hst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hp] at key

end Grown

/-! ### Cells -/

section Cells

variable {d : ℕ}

lemma sel_toRd_step {k : ℕ} {σ : Fin k → Fin d} (hσ : Function.Injective σ) (q : Fin d → ℤ)
    (m : Fin k) (s : ℤ) :
    sel σ (Cubes.toRd (q + s • Pi.single (σ m) 1))
      = sel σ (Cubes.toRd q) + (s : ℝ) • Pi.single m (1 : ℝ) := by
  funext m'
  by_cases hm : m' = m
  · subst hm; simp [sel, Cubes.toRd]
  · simp [sel, Cubes.toRd, hσ.ne hm, hm]

lemma sel_toRd_off {k : ℕ} {σ : Fin k → Fin d} {i : Fin d} (h : ∀ m, σ m ≠ i) (q : Fin d → ℤ)
    (s : ℤ) : sel σ (Cubes.toRd (q + s • Pi.single i 1)) = sel σ (Cubes.toRd q) := by
  funext m; simp [sel, Cubes.toRd, h m]

/-- A polycube grown with no step along `i` is flat in coordinate `i`. -/
lemma GrownZ.flat0 {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) {i : Fin d}
    (hi : a i = 0) : ∀ x ∈ S, ∀ y ∈ S, x i = y i := by
  induction h with
  | single c =>
    intro x hx y hy; rw [Finset.mem_singleton] at hx hy; rw [hx, hy]
  | @step S a h q hq i' s hs hnew ih =>
    have hii : i' ≠ i := by
      rintro rfl; simp at hi
    have hai : a i = 0 := by simpa [Ne.symm hii] using hi
    have key : ∀ z ∈ insert (q + s • Pi.single i' 1) S, z i = q i := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [Ne.symm hii]
      · exact ih hai z hz q hq
    intro x hx y hy; rw [key x hx, key y hy]

/-- The coordinates of a grown polycube along `i` span at most `aᵢ`. -/
lemma GrownZ.coord_le {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) (i : Fin d) :
    ∀ x ∈ S, ∀ y ∈ S, y i - x i ≤ a i := by
  induction h with
  | single c =>
    intro x hx y hy; rw [Finset.mem_singleton] at hx hy; rw [hx, hy]; simp
  | @step S a h q hq i' s hs hnew ih =>
    have hN : ((q + s • Pi.single i' 1 : Fin d → ℤ) i) = q i + if i = i' then s else 0 := by
      by_cases hii : i = i'
      · subst hii; simp
      · simp [hii]
    have ha : ((a + Pi.single i' 1 : Fin d → ℕ) i : ℤ) = a i + if i = i' then 1 else 0 := by
      by_cases hii : i = i'
      · subst hii; simp
      · simp [hii]
    have hq' := ih q hq
    intro x hx y hy
    rw [ha]
    have hsb : -1 ≤ s ∧ s ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [sub_self]; split_ifs <;> omega
    · rw [hN]; have := ih q hq y hy; split_ifs <;> omega
    · rw [hN]; have := ih x hx q hq; split_ifs <;> omega
    · have := ih x hx y hy; split_ifs <;> omega

/-- Selecting coordinates on which every `aᵢ ≤ 1` gives a set grown along distinct axes. -/
lemma GrownZ.grownD_sel {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) {k : ℕ}
    {σ : Fin k → Fin d} (hσ : Function.Injective σ) (ha : ∀ m, a (σ m) ≤ 1) :
    GrownD ((S.image Cubes.toRd).image (sel σ)) (Finset.univ.filter fun m => a (σ m) = 1) := by
  induction h with
  | single c =>
    have : (Finset.univ.filter fun m => (0 : Fin d → ℕ) (σ m) = 1) = ∅ := by ext m; simp
    rw [this, Finset.image_singleton, Finset.image_singleton]; exact GrownD.single _
  | @step S a h q hq i s hs hnew ih =>
    have ha' : ∀ m, a (σ m) ≤ 1 := fun m => le_trans (by simp) (ha m)
    rw [Finset.image_insert, Finset.image_insert]
    have hqm : sel σ (Cubes.toRd q) ∈ (S.image Cubes.toRd).image (sel σ) :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)
    by_cases hex : ∃ m, σ m = i
    · obtain ⟨m, rfl⟩ := hex
      have ham : a (σ m) = 0 := by have := ha m; simp at this; omega
      have h2 : (Finset.univ.filter fun m' => (a + Pi.single (σ m) 1 : Fin d → ℕ) (σ m') = 1)
          = insert m (Finset.univ.filter fun m' => a (σ m') = 1) := by
        ext m'
        by_cases hm : m' = m
        · subst hm; simp [ham]
        · simp [hm, hσ.ne hm]
      rw [sel_toRd_step hσ, h2]
      refine (ih ha').step hqm m (by simp [ham]) (s : ℝ) ?_
      rcases hs with rfl | rfl <;> simp
    · push Not at hex
      have h2 : (Finset.univ.filter fun m' => (a + Pi.single i 1 : Fin d → ℕ) (σ m') = 1)
          = (Finset.univ.filter fun m' => a (σ m') = 1) := by
        ext m'; simp [hex m']
      rw [sel_toRd_off hex, h2, Finset.insert_eq_of_mem hqm]
      exact ih ha'

/-- **Projections containing the doubled axis.** If a polycube is grown with two steps along
`σ m₀`, one step along every other selected axis, and extent three along `σ m₀`, then the
selected projection has hull volume at least `2 / k!`. -/
theorem two_le {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) :
    ∀ (k : ℕ) (σ : Fin k → Fin d), Function.Injective σ → ∀ m0 : Fin k, a (σ m0) = 2 →
      (∀ m, m ≠ m0 → a (σ m) = 1) → (∃ x ∈ S, ∃ y ∈ S, y (σ m0) = x (σ m0) + 2) →
      ENNReal.ofReal (2 / k.factorial) ≤
        volume (convexHull ℝ (((S.image Cubes.toRd).image (sel σ) : Finset _) :
          Set (Fin k → ℝ))) := by
  induction h with
  | single c => intro k σ hσ m0 h2; simp at h2
  | @step S a h q hq i s hs hnew ih =>
    intro k σ hσ m0 h2 h1 hext
    have hsR : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
    have hqm : sel σ (Cubes.toRd q) ∈ (S.image Cubes.toRd).image (sel σ) :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)
    have hadd : ∀ j, j ≠ i → (a + Pi.single i 1 : Fin d → ℕ) j = a j := fun j hj => by simp [hj]
    -- the extent survives when the last step is along another axis
    have hext' : σ m0 ≠ i → ∃ x ∈ S, ∃ y ∈ S, y (σ m0) = x (σ m0) + 2 := by
      intro hm0
      obtain ⟨x, hx, y, hy, hxy⟩ := hext
      have hN : ((q + s • Pi.single i 1 : Fin d → ℤ) (σ m0)) = q (σ m0) := by simp [hm0]
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      · exact ⟨q, hq, y, hy, by rw [← hN]; exact hxy⟩
      · exact ⟨x, hx, q, hq, by rw [← hN]; exact hxy⟩
      · exact ⟨x, hx, y, hy, hxy⟩
    rw [Finset.image_insert, Finset.image_insert]
    by_cases hex : ∃ m, σ m = i
    · obtain ⟨m, rfl⟩ := hex
      rw [sel_toRd_step hσ]
      by_cases hm : m = m0
      · -- the second step along the doubled axis
        subst hm
        have hprev : ∀ m', a (σ m') = 1 := by
          intro m'
          by_cases hm' : m' = m
          · subst hm'; simpa using h2
          · rw [← hadd _ (hσ.ne hm')]; exact h1 m' hm'
        have hD := h.grownD_sel hσ (fun m' => (hprev m').le)
        rw [show (Finset.univ.filter fun m' => a (σ m') = 1) = Finset.univ by
          ext m'; simp [hprev m']] at hD
        refine double_le hD hqm m (s : ℝ) hsR ?_
        obtain ⟨x, hx, y, hy, hxy⟩ := hext
        have hmem : ∀ z ∈ insert (q + s • Pi.single (σ m) 1) S,
            sel σ (Cubes.toRd z) ∈ insert (sel σ (Cubes.toRd q) + (s : ℝ) • Pi.single m (1 : ℝ))
              ((S.image Cubes.toRd).image (sel σ)) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · rw [sel_toRd_step hσ]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hz))
        refine ⟨_, hmem x hx, _, hmem y hy, ?_⟩
        simp only [sel, Cubes.toRd]
        rw [hxy]; push_cast; ring
      · -- a step along a fresh axis: a cone over the earlier set
        have ham : a (σ m) = 0 := by have := h1 m hm; simpa using this
        cases k with
        | zero => exact m.elim0
        | succ k' =>
          obtain ⟨m0', hm0'⟩ := Fin.exists_succAbove_eq (x := m0) (y := m) (Ne.symm hm)
          have hflat : ∀ x ∈ (S.image Cubes.toRd).image (sel σ), x m = sel σ (Cubes.toRd q) m := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            simp only [sel, Cubes.toRd]
            rw [h.flat0 ham z hz q hq]
          have hcone := cone_le m hflat (s : ℝ) hsR
          have hinj : Function.Injective (σ ∘ m.succAbove) :=
            hσ.comp (Fin.succAbove_right_injective)
          have hm0i : σ m0 ≠ σ m := hσ.ne (Ne.symm (Ne.symm hm) |>.symm)
          have hIH := ih k' (σ ∘ m.succAbove) hinj m0'
            (by
              show a (σ (m.succAbove m0')) = 2
              rw [hm0', ← hadd _ hm0i]; exact h2)
            (by
              intro m'' hm''
              show a (σ (m.succAbove m'')) = 1
              have hne1 : m.succAbove m'' ≠ m0 := by
                rw [← hm0']; exact fun e => hm'' (Fin.succAbove_right_injective e)
              have hne2 : σ (m.succAbove m'') ≠ σ m := hσ.ne (Fin.succAbove_ne m m'')
              rw [← hadd _ hne2]; exact h1 _ hne1)
            (by
              show ∃ x ∈ S, ∃ y ∈ S, y (σ (m.succAbove m0')) = x (σ (m.succAbove m0')) + 2
              rw [hm0']; exact hext' hm0i)
          have himg : ((S.image Cubes.toRd).image (sel σ)).image (sel m.succAbove)
              = (S.image Cubes.toRd).image (sel (σ ∘ m.succAbove)) := by
            rw [Finset.image_image]; rfl
          rw [himg] at hcone
          refine le_trans ?_ hcone
          calc ENNReal.ofReal (2 / ((k' + 1).factorial : ℝ))
              = ENNReal.ofReal (1 / ((k' : ℝ) + 1)) * ENNReal.ofReal (2 / (k'.factorial : ℝ)) := by
                rw [← ENNReal.ofReal_mul (by positivity), Nat.factorial_succ]
                push_cast
                congr 1; field_simp
            _ ≤ _ := mul_le_mul_right hIH _
    · push Not at hex
      rw [sel_toRd_off hex, Finset.insert_eq_of_mem hqm]
      have hm0i : σ m0 ≠ i := hex m0
      exact ih k σ hσ m0 (by rw [← hadd _ hm0i]; exact h2)
        (fun m hm => by rw [← hadd _ (hex m)]; exact h1 m hm) (hext' hm0i)

end Cells

/-! ### The theorem -/

section Main

variable {d : ℕ}

/-- `F` is invariant under permuting the coordinates. -/
lemma F_perm (e : Fin d ≃ Fin d) (a : Fin d → ℝ) : F (a ∘ e) = F a := by
  unfold F
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun J => ?_
  simp [Equiv.finsetCongr_apply, Finset.card_map, Finset.prod_map]

lemma F_nonneg' (a : Fin d → ℕ) : 0 ≤ F fun i => (a i : ℝ) := by
  unfold F; exact Finset.sum_nonneg fun J _ => by positivity

/-- The balanced vector for `d + 2` cells is `(1, …, 1, 2)`. -/
lemma bal_dplus2 (hd : 0 < d) (i : Fin d) :
    bal d (d + 1) i = if (i : ℕ) + 1 = d then 2 else 1 := by
  unfold bal
  have hi := i.2
  split_ifs with h
  · rw [show d + 1 + (i : ℕ) = 2 * d by omega, Nat.mul_div_cancel _ hd]
  · refine le_antisymm ?_ ?_
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le hd).mpr (by omega)

/-- A vector with one entry `2` and all others `1` has the balanced value of `F`. -/
lemma F_two_eq (hd : 0 < d) {a : Fin d → ℕ} {i0 : Fin d} (h2 : a i0 = 2)
    (h1 : ∀ j, j ≠ i0 → a j = 1) :
    F (fun i => (a i : ℝ)) = F (fun i => (bal d (d + 1) i : ℝ)) := by
  set j0 : Fin d := ⟨d - 1, by omega⟩
  have hb : ∀ i, bal d (d + 1) i = if i = j0 then 2 else 1 := by
    intro i; rw [bal_dplus2 hd]
    congr 1; apply propext; constructor
    · intro h; exact Fin.ext (by simp [j0]; omega)
    · intro h; rw [h]; simp [j0]; omega
  have : (fun i => (a i : ℝ)) = (fun i => (bal d (d + 1) i : ℝ)) ∘ Equiv.swap i0 j0 := by
    funext i
    simp only [Function.comp_apply, hb]
    by_cases hi : i = i0
    · subst hi; simp [h2]
    · by_cases hj : i = j0
      · subst hj
        rw [Equiv.swap_apply_right, if_neg (Ne.symm hi), h1 _ hi]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj, if_neg hj, h1 _ hi]
  rw [this, F_perm]

/-- Lemma 1 bound for one term of Lemma B. -/
lemma term_le {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) (J : Finset (Fin d)) :
    volume (convexHull ℝ (proj J '' (Cubes.toRd '' (S : Set (Fin d → ℤ)))))
      ≤ ENNReal.ofReal ((∏ j ∈ J, (a j : ℝ)) / J.card.factorial) := by
  rw [volume_hull_proj_eq]
  have hg := (h.grown).select (σ := Subtype.val ∘ J.equivFin.symm)
    (Subtype.val_injective.comp J.equivFin.symm.injective)
  have := lemma1 J.card hg
  rw [Finset.coe_image, Finset.coe_image, prod_sel] at this
  exact this

/-- **Item 7, sufficiency.** A polycube grown with two steps along `i₀`, one along every other
axis, and two cells differing by `2` in coordinate `i₀` has hull volume `F(a)`, which is the
maximum `F(1, …, 1, 2)` for `d + 2` cells. -/
theorem dplus2_eq (hd : 0 < d) {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a)
    {i0 : Fin d} (h2 : a i0 = 2) (h1 : ∀ j, j ≠ i0 → a j = 1)
    (hext : ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2) :
    volume (convexHull ℝ (Cubes.cregion S)) = ENNReal.ofReal (F fun i => (bal d (d + 1) i : ℝ)) := by
  rw [← F_two_eq hd h2 h1]
  refine le_antisymm (propC_F h) ?_
  rw [polycube_hull_eq, F, ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [volume_hull_proj_eq]
  set σ : Fin J.card → Fin d := Subtype.val ∘ J.equivFin.symm
  have hσ : Function.Injective σ := Subtype.val_injective.comp J.equivFin.symm.injective
  by_cases hJ : i0 ∈ J
  · set m0 := J.equivFin ⟨i0, hJ⟩
    have hσm0 : σ m0 = i0 := by simp [σ, m0]
    have hprod : ∏ j ∈ J, (a j : ℝ) = 2 := by
      rw [← Finset.mul_prod_erase J _ hJ, h2, Finset.prod_eq_one fun j hj => by
        rw [h1 j (Finset.ne_of_mem_erase hj)]; simp]
      norm_num
    rw [hprod]
    have := two_le h J.card σ hσ m0 (by rw [hσm0]; exact h2)
      (fun m hm => h1 _ (by rw [← hσm0]; exact hσ.ne hm)) (by rw [hσm0]; exact hext)
    rw [Finset.coe_image, Finset.coe_image, image_image] at this
    rw [image_image]
    exact this
  · have hJ1 : ∀ m, a (σ m) = 1 := fun m => h1 _ (fun e => hJ (e ▸ (J.equivFin.symm m).2))
    have hprod : ∏ j ∈ J, (a j : ℝ) = 1 := Finset.prod_eq_one fun j hj => by
      rw [h1 j (fun e => hJ (e ▸ hj))]; simp
    rw [hprod]
    have hD := h.grownD_sel hσ (fun m => (hJ1 m).le)
    rw [show (Finset.univ.filter fun m => a (σ m) = 1) = Finset.univ by
      ext m; simp [hJ1 m]] at hD
    have := one_div_factorial_le J.card hD
    rw [Finset.coe_image, Finset.coe_image, image_image] at this
    rw [image_image]
    exact this

/-- The term of Lemma B for one axis is at most `1` when no two cells differ by `2` along it. -/
lemma single_term_le {S : Finset (Fin d → ℤ)} (hS : S.Nonempty) (i0 : Fin d)
    (h : ∀ x ∈ S, ∀ y ∈ S, y i0 - x i0 ≤ 1) :
    volume (convexHull ℝ (proj {i0} '' (Cubes.toRd '' (S : Set (Fin d → ℤ))))) ≤ 1 := by
  rw [volume_hull_proj_eq]
  set σ := Subtype.val ∘ ({i0} : Finset (Fin d)).equivFin.symm
  have hσ : ∀ m, σ m = i0 := fun m =>
    Finset.mem_singleton.mp (({i0} : Finset (Fin d)).equivFin.symm m).2
  obtain ⟨x0, hx0, hmin⟩ := S.exists_min_image (fun c => c i0) hS
  have hsub : convexHull ℝ (sel σ '' (Cubes.toRd '' (S : Set (Fin d → ℤ))))
      ⊆ Icc (fun _ => (x0 i0 : ℝ)) (fun _ => (x0 i0 : ℝ) + 1) := by
    refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    constructor <;> intro m <;> simp only [sel, Cubes.toRd, hσ m]
    · exact_mod_cast hmin c hc
    · have := h x0 hx0 c hc
      exact_mod_cast (by omega : c i0 ≤ x0 i0 + 1)
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc_pi]; simp

lemma card_le_sum (s : Finset (Fin d)) (a : Fin d → ℕ) (h : ∀ j ∈ s, 1 ≤ a j) :
    s.card ≤ ∑ j ∈ s, a j := by
  simpa using Finset.card_nsmul_le_sum s a 1 h

lemma sum_le_card (s : Finset (Fin d)) (a : Fin d → ℕ) (h : ∀ j ∈ s, a j ≤ 1) :
    ∑ j ∈ s, a j ≤ s.card := by
  simpa using Finset.sum_le_card_nsmul s a 1 h

/-- **Item 7, necessity.** In a polycube with `d + 2` cells and the maximum hull volume, every
growth order has two steps along one axis `i₀` and one along every other axis, and two cells
differ by `2` in coordinate `i₀`. -/
theorem dplus2_of_max (hd : 0 < d) {S : Finset (Fin d → ℤ)} (hn : S.card = d + 2)
    (hv : volume (convexHull ℝ (Cubes.cregion S))
      = ENNReal.ofReal (F fun i => (bal d (d + 1) i : ℝ)))
    {a : Fin d → ℕ} (h : GrownZ S a) :
    ∃ i0, a i0 = 2 ∧ (∀ j, j ≠ i0 → a j = 1) ∧ ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2 := by
  have hsum : ∑ k, a k = d + 1 := by have := h.card; omega
  have hle := propC_F h
  rw [hv, ENNReal.ofReal_le_ofReal_iff (F_nonneg' a)] at hle
  have hcardu : (Finset.univ : Finset (Fin d)).card = d := by simp
  -- no entry is zero
  have hpos : ∀ j, 1 ≤ a j := by
    intro j
    by_contra hj
    have hj0 : a j = 0 := by omega
    obtain ⟨i, hi⟩ : ∃ i, 2 ≤ a i := by
      by_contra hno
      push Not at hno
      have hs := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
      have := sum_le_card (Finset.univ.erase j) a (fun i _ => by have := hno i; omega)
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), hcardu] at this
      omega
    have := F_lt_bal hd (d + 1) a hsum (i := i) (j := j) (by omega)
    linarith
  obtain ⟨i0, hi0⟩ : ∃ i, 2 ≤ a i := by
    by_contra hno
    push Not at hno
    have := sum_le_card Finset.univ a (fun i _ => by have := hno i; omega)
    omega
  have hs := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i0)
  have hrest := card_le_sum (Finset.univ.erase i0) a (fun j _ => hpos j)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i0), hcardu] at hrest
  have h2 : a i0 = 2 := by omega
  have h1 : ∀ j, j ≠ i0 → a j = 1 := by
    intro j hj
    by_contra hne
    have hj2 : 2 ≤ a j := by have := hpos j; omega
    have hmem : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hs2 := Finset.add_sum_erase (Finset.univ.erase i0) a hmem
    have hrest2 := card_le_sum ((Finset.univ.erase i0).erase j) a (fun j _ => hpos j)
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i0),
      hcardu] at hrest2
    omega
  refine ⟨i0, h2, h1, ?_⟩
  by_contra hno
  push Not at hno
  have hdiff : ∀ x ∈ S, ∀ y ∈ S, y i0 - x i0 ≤ 1 := by
    intro x hx y hy
    have := h.coord_le i0 x hx y hy
    have := hno x hx y hy
    rw [h2] at *
    push_cast at *
    omega
  have hterm := single_term_le h.nonempty i0 hdiff
  -- split off the term of `{i0}`
  have hmemJ : ({i0} : Finset (Fin d)) ∈ (Finset.univ : Finset (Finset (Fin d))) :=
    Finset.mem_univ _
  set f : Finset (Fin d) → ℝ := fun J => (∏ j ∈ J, (a j : ℝ)) / J.card.factorial
  have hF : F (fun i => (a i : ℝ)) = 2 + ∑ J ∈ Finset.univ.erase {i0}, f J := by
    rw [F, ← Finset.add_sum_erase _ _ hmemJ]
    simp [h2, f]
  have hrestnn : 0 ≤ ∑ J ∈ Finset.univ.erase {i0}, f J :=
    Finset.sum_nonneg fun J _ => by positivity
  have hFeq : F (fun i => (a i : ℝ)) = F (fun i => (bal d (d + 1) i : ℝ)) :=
    le_antisymm (by
      have := F_le_bal hd (d + 1) a hsum
      exact this) hle
  rw [polycube_hull_eq, ← Finset.add_sum_erase _ _ hmemJ] at hv
  have hbound : ENNReal.ofReal (F fun i => (bal d (d + 1) i : ℝ))
      ≤ ENNReal.ofReal (1 + ∑ J ∈ Finset.univ.erase {i0}, f J) := by
    rw [← hv, ENNReal.ofReal_add (by norm_num) hrestnn, ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
    exact add_le_add hterm (Finset.sum_le_sum fun J _ => term_le h J)
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at hbound
  linarith

/-- **Item 7.** For `d ≥ 1` a polycube with `d + 2` cells has the maximum hull volume
`F(1, …, 1, 2)` exactly when it has a growth order with two steps along one axis `i₀` and one
along every other axis, and two of its cells differ by `2` in coordinate `i₀`. -/
theorem dplus2_iff (hd : 0 < d) {S : Finset (Fin d → ℤ)} (hS : IsPolycube S)
    (hn : S.card = d + 2) :
    volume (convexHull ℝ (Cubes.cregion S))
        = ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)) ↔
      ∃ a i0, GrownZ S a ∧ a i0 = 2 ∧ (∀ j, j ≠ i0 → a j = 1) ∧
        ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2 := by
  rw [show S.card - 1 = d + 1 by omega]
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := polycube_grown hS
    obtain ⟨i0, h2, h1, hext⟩ := dplus2_of_max hd hn hv ha
    exact ⟨a, i0, ha, h2, h1, hext⟩
  · rintro ⟨a, i0, ha, h2, h1, hext⟩
    exact dplus2_eq hd ha h2 h1 hext

end Main

end DiscreteGeometry.Dim
