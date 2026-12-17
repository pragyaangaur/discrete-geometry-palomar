module

public import DiscreteGeometry.DimPolycube

@[expose] public section

/-!
# Trees with edges on distinct axes attain Source's bound

**Theorem (`distinct_axes_eq`).** If a polycube is grown with `aᵢ ≤ 1` for every axis `i`, that
is, its spanning tree has its edges on pairwise distinct axes, then

  `vol conv P = F(a)`.

The upper bound is Proposition C (`propC_F`). For the lower bound, Lemma B writes the volume as
`∑_J vol(conv π_J C)`, and each term with `aⱼ = 1` for all `j ∈ J` is at least `1 / |J|!`: the
projected point set is grown with one unit step along each of its `|J|` axes (`GrownD`), and such
a set contains a cone of height one over a set of the same kind one dimension lower
(`one_div_factorial_le`).

**Corollary (`maximal_iff_distinct`).** For `n ≤ d + 1` cells a polycube has the largest hull
volume among all `n`-cell polycubes exactly when it is grown with every `aᵢ ≤ 1`, which is the
characterisation of the maximisers in Source's statement for `n ≤ d + 1`.
-/

open MeasureTheory Set
open scoped Pointwise

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

/-- `GrownD S I`: the finite set `S` is grown from one point by unit steps along pairwise
distinct axes, and `I` is the set of axes used. -/
inductive GrownD {d : ℕ} : Finset (Fin d → ℝ) → Finset (Fin d) → Prop
  | single (p : Fin d → ℝ) : GrownD {p} ∅
  | step {S : Finset (Fin d → ℝ)} {I : Finset (Fin d)} (h : GrownD S I) {q : Fin d → ℝ}
      (hq : q ∈ S) (i : Fin d) (hi : i ∉ I) (s : ℝ) (hs : |s| = 1) :
      GrownD (insert (q + s • Pi.single i (1 : ℝ)) S) (insert i I)

lemma GrownD.nonempty {d : ℕ} {S : Finset (Fin d → ℝ)} {I : Finset (Fin d)} (h : GrownD S I) :
    S.Nonempty := by
  cases h with
  | single p => exact Finset.singleton_nonempty p
  | step h hq i hi s hs => exact Finset.insert_nonempty _ _

/-- A set grown along the axes `I` is flat in the other coordinates. -/
lemma GrownD.flat {d : ℕ} {S : Finset (Fin d → ℝ)} {I : Finset (Fin d)} (h : GrownD S I) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ j ∉ I, x j = y j := by
  induction h with
  | single p =>
    intro x hx y hy j _
    rw [Finset.mem_singleton] at hx hy; rw [hx, hy]
  | @step S I h q hq i hi s hs ih =>
    intro x hx y hy j hj
    rw [Finset.mem_insert] at hj
    push Not at hj
    have hji : j ≠ i := hj.1
    have key : ∀ z ∈ insert (q + s • Pi.single i (1 : ℝ)) S, z j = q j := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [Pi.single_eq_of_ne hji]
      · exact ih z hz q hq j hj.2
    rw [key x hx, key y hy]

/-- Selecting coordinates by an injective `σ` keeps a set grown along distinct axes. -/
lemma GrownD.select {d k : ℕ} {σ : Fin k → Fin d} (hσ : Function.Injective σ)
    {S : Finset (Fin d → ℝ)} {I : Finset (Fin d)} (h : GrownD S I) :
    GrownD (S.image (sel σ)) (Finset.univ.filter fun m => σ m ∈ I) := by
  induction h with
  | single p => simpa using GrownD.single (sel σ p)
  | @step S I h q hq i hi s hs ih =>
    rw [Finset.image_insert]
    by_cases hex : ∃ m, σ m = i
    · obtain ⟨m, rfl⟩ := hex
      have h1 : sel σ (q + s • Pi.single (σ m) (1 : ℝ)) = sel σ q + s • Pi.single m (1 : ℝ) := by
        funext m'
        by_cases hm : m' = m
        · subst hm; simp [sel]
        · simp [sel, hσ.ne hm, hm]
      have h2 : (Finset.univ.filter fun m' => σ m' ∈ insert (σ m) I)
          = insert m (Finset.univ.filter fun m' => σ m' ∈ I) := by
        ext m'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro (h' | h')
          · exact Or.inl (hσ h')
          · exact Or.inr h'
        · rintro (rfl | h')
          · exact Or.inl rfl
          · exact Or.inr h'
      rw [h1, h2]
      refine ih.step (Finset.mem_image_of_mem _ hq) m ?_ s hs
      simpa using hi
    · push Not at hex
      have h1 : sel σ (q + s • Pi.single i (1 : ℝ)) = sel σ q := by
        funext m'; simp [sel, hex m']
      have h2 : (Finset.univ.filter fun m' => σ m' ∈ insert i I)
          = (Finset.univ.filter fun m' => σ m' ∈ I) := by
        ext m'
        simp [hex m']
      rw [h1, h2, Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hq)]
      exact ih

/-- The cone over a flat set with apex at height `s` lies in a translate of the new hull. -/
lemma cone_subset {n : ℕ} {S : Finset (Fin (n + 1) → ℝ)} {q : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    (hflat : ∀ x ∈ S, x i = q i) (s : ℝ) :
    cone i (convexHull ℝ (S : Set (Fin (n + 1) → ℝ))) q s ⊆
      (fun y => (-(q i)) • Pi.single i (1 : ℝ) + y) ''
        convexHull ℝ (insert (q + s • Pi.single i (1 : ℝ)) (S : Set (Fin (n + 1) → ℝ))) := by
  set v : Fin (n + 1) → ℝ := (-(q i)) • Pi.single i (1 : ℝ)
  set p := q + s • Pi.single i (1 : ℝ)
  have hY : convexHull ℝ (S : Set (Fin (n + 1) → ℝ)) ⊆ {x | x i = q i} :=
    convexHull_min (fun x hx => hflat x hx) (by
      intro x hx y hy a b _ _ hab
      simp only [mem_ofPred_eq] at hx hy ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
      rw [← add_mul, hab, one_mul])
  intro x hx
  obtain ⟨a, ha, b, hb, hxab⟩ := mem_convexJoin.mp hx
  rw [mem_singleton_iff] at ha
  obtain ⟨c, hc, rfl⟩ := hb
  have hci : c i = q i := hY hc
  have hav : a = v + p := by
    rw [ha]; funext j
    by_cases hj : j = i
    · subst hj; simp [v, p]
    · simp [v, p, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hbv : Function.update c i 0 = v + c := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [v, hci]
    · simp [v, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  change x ∈ segment ℝ a (Function.update c i 0) at hxab
  rw [hav, hbv, ← segment_translate_image] at hxab
  obtain ⟨z, hz, rfl⟩ := hxab
  refine ⟨z, ?_, rfl⟩
  have hconv := convex_convexHull ℝ (insert p (S : Set (Fin (n + 1) → ℝ)))
  refine hconv.segment_subset (subset_convexHull ℝ _ (mem_insert _ _)) ?_ hz
  exact convexHull_mono (subset_insert _ _) hc

lemma volume_fin_zero_nonempty {A : Set (Fin 0 → ℝ)} (hA : A.Nonempty) : volume A = 1 := by
  rw [hA.eq_univ]; exact volume_univ_fin_zero

/-- **A set grown by unit steps along all `k` axes has hull volume at least `1 / k!`.** -/
theorem one_div_factorial_le' : ∀ (k : ℕ) {S : Finset (Fin k → ℝ)} {I : Finset (Fin k)},
    GrownD S I → I = Finset.univ →
      ENNReal.ofReal (1 / k.factorial) ≤ volume (convexHull ℝ (S : Set (Fin k → ℝ)))
  | 0, S, I, h, _ => by
    rw [volume_fin_zero_nonempty (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr h.nonempty))]
    simp
  | k + 1, S, I, h, hI => by
    cases h with
    | single p =>
      exact absurd hI.symm (Finset.univ_nonempty (α := Fin (k + 1))).ne_empty
    | @step S' I' h' q hq i hi s hs =>
      have hI' : I' = Finset.univ.erase i := by rw [← hI, Finset.erase_insert hi]
      have hflat : ∀ x ∈ S', x i = q i := fun x hx => h'.flat x hx q hq i hi
      have hsel := h'.select (Fin.succAbove_right_injective (p := i))
      have hfilt : (Finset.univ.filter fun m => i.succAbove m ∈ I') = Finset.univ := by
        ext m; simp [hI', Fin.succAbove_ne]
      rw [hfilt] at hsel
      have ih := one_div_factorial_le' k hsel rfl
      have hYc : IsCompact (convexHull ℝ (S' : Set (Fin (k + 1) → ℝ))) :=
        S'.finite_toSet.isCompact_convexHull ℝ
      have hπ : (fun x : Fin (k + 1) → ℝ => fun m => x (i.succAbove m)) ''
          convexHull ℝ (S' : Set (Fin (k + 1) → ℝ))
          = convexHull ℝ ((S'.image (sel i.succAbove) : Finset _) : Set (Fin k → ℝ)) := by
        rw [Finset.coe_image, ← selL_eq, ← LinearMap.image_convexHull]; rfl
      have hs0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs; exact zero_ne_one hs
      have hcone := volume_cone hYc q i hs0
      rw [hπ] at hcone
      have hsub := measure_mono (μ := volume) (cone_subset i hflat s)
      rw [image_add_left, measure_preimage_add, hcone] at hsub
      rw [Finset.coe_insert]
      refine le_trans ?_ hsub
      rw [hs]
      calc ENNReal.ofReal (1 / ((k + 1).factorial : ℝ))
          = ENNReal.ofReal (1 / ((k : ℝ) + 1)) * ENNReal.ofReal (1 / (k.factorial : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity), Nat.factorial_succ]
            push_cast
            rw [one_div_mul_one_div]
        _ ≤ _ := by
            push_cast
            rw [Finset.coe_image] at ih
            exact mul_le_mul_right ih _

/-- **A set grown by unit steps along all `k` axes has hull volume at least `1 / k!`.** -/
theorem one_div_factorial_le (k : ℕ) {S : Finset (Fin k → ℝ)} (h : GrownD S Finset.univ) :
    ENNReal.ofReal (1 / k.factorial) ≤ volume (convexHull ℝ (S : Set (Fin k → ℝ))) :=
  one_div_factorial_le' k h rfl

variable {d : ℕ}

/-- A polycube grown with every `aᵢ ≤ 1` gives a set of lower corners grown along the distinct
axes `{i | aᵢ = 1}`. -/
lemma GrownZ.grownD {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) (ha : ∀ i, a i ≤ 1) :
    GrownD (S.image Cubes.toRd) (Finset.univ.filter fun i => a i = 1) := by
  induction h with
  | single c =>
    have : (Finset.univ.filter fun i => (0 : Fin d → ℕ) i = 1) = ∅ := by ext i; simp
    rw [this, Finset.image_singleton]; exact GrownD.single _
  | @step S a h q hq i s hs hnew ih =>
    have hai : a i = 0 := by have := ha i; simp at this; omega
    have ha' : ∀ j, a j ≤ 1 := fun j => by
      have := ha j
      by_cases hj : j = i
      · subst hj; omega
      · simpa [hj] using this
    rw [Finset.image_insert]
    have h1 : Cubes.toRd (q + s • Pi.single i 1) = Cubes.toRd q + (s : ℝ) • Pi.single i (1 : ℝ) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [Cubes.toRd]
      · simp [Cubes.toRd, hj]
    have h2 : (Finset.univ.filter fun j => (a + Pi.single i 1 : Fin d → ℕ) j = 1)
        = insert i (Finset.univ.filter fun j => a j = 1) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hai]
      · simp [hj]
    rw [h1, h2]
    refine (ih ha').step (Finset.mem_image_of_mem _ hq) i (by simp [hai]) (s : ℝ) ?_
    rcases hs with rfl | rfl <;> simp

/-- **Distinct axes attain `F`.** A polycube grown with every `aᵢ ≤ 1` has `vol conv P = F(a)`. -/
theorem distinct_axes_eq {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a)
    (ha : ∀ i, a i ≤ 1) :
    volume (convexHull ℝ (Cubes.cregion S)) = ENNReal.ofReal (F fun i => (a i : ℝ)) := by
  refine le_antisymm (propC_F h) ?_
  set I := Finset.univ.filter fun i => a i = 1
  have hD := h.grownD ha
  rw [polycube_hull_eq, F, ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
  refine Finset.sum_le_sum fun J _ => ?_
  by_cases hJ : J ⊆ I
  · have hprod : ∏ j ∈ J, (a j : ℝ) = 1 := Finset.prod_eq_one fun j hj => by
      have := Finset.mem_filter.mp (hJ hj); rw [this.2]; simp
    rw [hprod, volume_hull_proj_eq]
    have hs := hD.select (σ := Subtype.val ∘ J.equivFin.symm)
      (Subtype.val_injective.comp J.equivFin.symm.injective)
    have hfilt : (Finset.univ.filter fun m => (Subtype.val ∘ J.equivFin.symm) m ∈ I)
        = Finset.univ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hJ (J.equivFin.symm m).2
    rw [hfilt] at hs
    have := one_div_factorial_le J.card hs
    rw [Finset.coe_image, Finset.coe_image] at this
    exact this
  · obtain ⟨j, hjJ, hjI⟩ := Finset.not_subset.mp hJ
    have hj0 : (a j : ℝ) = 0 := by
      have := ha j
      have : a j ≠ 1 := fun e => hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
      have : a j = 0 := by omega
      simp [this]
    rw [Finset.prod_eq_zero hjJ hj0, zero_div, ENNReal.ofReal_zero]
    exact zero_le

/-- Moving one unit from an entry at least two larger strictly increases `F`. -/
lemma F_move_lt {a : Fin d → ℝ} (ha : 0 ≤ a) {i j : Fin d} (hij : i ≠ j) (h : a j + 2 ≤ a i) :
    F a < F (a - Pi.single i 1 + Pi.single j 1) := by
  rw [F_expand a hij, F_expand _ hij]
  have hi' : (a - Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) i = a i - 1 := by simp [hij]
  have hj' : (a - Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) j = a j + 1 := by simp [Ne.symm hij]
  rw [hi', hj']
  have hP : ∀ J ∈ ((Finset.univ.erase i).erase j).powerset,
      ∏ k ∈ J, (a - Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) k = ∏ k ∈ J, a k := by
    intro J hJ
    have hJ' := Finset.mem_powerset.mp hJ
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := hJ' hk
    simp only [Finset.mem_erase] at hk'
    simp [hk'.1, hk'.2.1]
  have key : ∀ J : Finset (Fin d), (∏ k ∈ J, a k) * (1 / (J.card.factorial : ℝ)
        + (a i + a j) / ((J.card + 1).factorial : ℝ) + a i * a j / ((J.card + 1 + 1).factorial : ℝ))
      + (∏ k ∈ J, a k) * ((a i - a j - 1) / ((J.card + 1 + 1).factorial : ℝ))
      = (∏ k ∈ J, a k) * (1 / (J.card.factorial : ℝ)
        + (a i - 1 + (a j + 1)) / ((J.card + 1).factorial : ℝ)
        + (a i - 1) * (a j + 1) / ((J.card + 1 + 1).factorial : ℝ)) := by
    intro J; ring
  apply Finset.sum_lt_sum
  · intro J hJ
    rw [hP J hJ, ← key J]
    have : 0 ≤ (∏ k ∈ J, a k) * ((a i - a j - 1) / ((J.card + 1 + 1).factorial : ℝ)) :=
      mul_nonneg (Finset.prod_nonneg fun k _ => ha k) (div_nonneg (by linarith) (by positivity))
    linarith
  · refine ⟨∅, Finset.empty_mem_powerset _, ?_⟩
    rw [hP ∅ (Finset.empty_mem_powerset _), ← key ∅]
    have : 0 < (∏ k ∈ (∅ : Finset (Fin d)), a k)
        * ((a i - a j - 1) / (((∅ : Finset (Fin d)).card + 1 + 1).factorial : ℝ)) := by
      rw [Finset.prod_empty, one_mul]; exact div_pos (by linarith) (by positivity)
    linarith

/-- **`F` is strictly below the balanced value** when two entries differ by at least two. -/
theorem F_lt_bal (hd : 0 < d) (N : ℕ) (a : Fin d → ℕ) (ha : ∑ k, a k = N) {i j : Fin d}
    (h : a j + 2 ≤ a i) : F (fun k => (a k : ℝ)) < F (fun k => (bal d N k : ℝ)) := by
  have hij : i ≠ j := by rintro rfl; omega
  let a' : Fin d → ℕ := fun k => if k = i then a i - 1 else if k = j then a j + 1 else a k
  have hcast : (fun k => (a' k : ℝ)) = (fun k => (a k : ℝ)) - Pi.single i 1 + Pi.single j 1 := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [a', hij, Nat.cast_sub (show 1 ≤ a k by omega)]
    · by_cases hkj : k = j
      · subst hkj; simp [a', hki]
      · simp [a', hki, hkj]
  have hsum' : ∑ k, a' k = N := by
    have : (∑ k, (a' k : ℤ)) = ∑ k, ((a k : ℤ) - (if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [a', hij]; omega
      · by_cases hkj : k = j
        · subst hkj; simp [a', hki]
        · simp [a', hki, hkj]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    have h' : ((∑ k, a' k : ℕ) : ℤ) = ((∑ k, a k : ℕ) : ℤ) := by push_cast; linarith
    omega
  calc F (fun k => (a k : ℝ)) < F ((fun k => (a k : ℝ)) - Pi.single i 1 + Pi.single j 1) :=
        F_move_lt (fun k => Nat.cast_nonneg _) hij (by
          show (a j : ℝ) + 2 ≤ a i
          exact_mod_cast h)
    _ = F (fun k => (a' k : ℝ)) := by rw [hcast]
    _ ≤ F (fun k => (bal d N k : ℝ)) := F_le_bal hd N a' hsum'

/-- `F` of a vector of zeros and ones depends only on the number of ones. -/
lemma F_zero_one (a : Fin d → ℕ) (ha : ∀ i, a i ≤ 1) :
    F (fun i => (a i : ℝ)) = ∑ m ∈ Finset.range ((∑ i, a i) + 1),
      ((∑ i, a i).choose m : ℝ) * (1 / (m.factorial : ℝ)) := by
  set T := Finset.univ.filter fun i => a i = 1
  have hT : ∑ i, a i = T.card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ha i
    by_cases h : a i = 1
    · simp [h]
    · simp [h]; omega
  have hterm : ∀ J : Finset (Fin d), (∏ j ∈ J, (a j : ℝ)) / (J.card.factorial : ℝ)
      = if J ⊆ T then 1 / (J.card.factorial : ℝ) else 0 := by
    intro J
    split_ifs with hJ
    · rw [Finset.prod_eq_one fun j hj => by
        have := Finset.mem_filter.mp (hJ hj); rw [this.2]; simp]
    · obtain ⟨j, hjJ, hjT⟩ := Finset.not_subset.mp hJ
      have : a j = 0 := by
        have := ha j
        have : a j ≠ 1 := fun e => hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
        omega
      rw [Finset.prod_eq_zero hjJ (by simp [this]), zero_div]
  unfold F
  simp_rw [hterm]
  rw [← Finset.sum_filter, show (Finset.univ.filter fun J : Finset (Fin d) => J ⊆ T) = T.powerset by
    ext J; simp, Finset.sum_powerset_apply_card (f := fun m => 1 / (m.factorial : ℝ)), hT]
  simp [nsmul_eq_mul]

/-- **Maximisers for `n ≤ d + 1`.** A polycube with `n ≤ d + 1` cells has the largest hull volume
`F(⌊(n − 1 + i)/d⌋)` exactly when it is grown with every `aᵢ ≤ 1`, that is, when it has a
spanning tree with edges on pairwise distinct axes. -/
theorem maximal_iff_distinct (hd : 0 < d) {S : Finset (Fin d → ℤ)} (hS : IsPolycube S)
    (hn : S.card ≤ d + 1) :
    volume (convexHull ℝ (Cubes.cregion S))
        = ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)) ↔
      ∃ a, GrownZ S a ∧ ∀ i, a i ≤ 1 := by
  have hbal1 : ∀ i, bal d (S.card - 1) i ≤ 1 := by
    intro i
    unfold bal
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by have := i.2; omega))
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := polycube_grown hS
    refine ⟨a, ha, ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hsum : ∑ k, a k = S.card - 1 := by rw [ha.card]; simp
    obtain ⟨j, hj⟩ : ∃ j, a j = 0 := by
      by_contra hall
      push Not at hall
      have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
      have hle : ∑ k ∈ Finset.univ.erase i, (1 : ℕ) ≤ ∑ k ∈ Finset.univ.erase i, a k :=
        Finset.sum_le_sum fun k _ => Nat.one_le_iff_ne_zero.mpr (hall k)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hle
      omega
    have hlt := F_lt_bal hd (S.card - 1) a hsum (i := i) (j := j) (by omega)
    have hle := propC_F ha
    rw [hv, ENNReal.ofReal_le_ofReal_iff (by
      unfold F; exact Finset.sum_nonneg fun J _ => by positivity)] at hle
    linarith
  · rintro ⟨a, ha, ha1⟩
    rw [distinct_axes_eq ha ha1, F_zero_one a ha1, F_zero_one _ hbal1, sum_bal hd, ha.card]
    simp

end DiscreteGeometry.Dim
