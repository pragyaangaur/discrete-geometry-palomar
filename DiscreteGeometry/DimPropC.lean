module

public import DiscreteGeometry.DimLemma1
public import DiscreteGeometry.DimLemmaB

@[expose] public section

/-!
# Proposition C of Source: the spanning-tree bound for polycubes in every dimension

Cells are `c : Fin d → ℤ` with unit cubes `Icc c (c + 1)` (the model of `Item37.lean`).

**`GrownZ S a`** says that the set of cells `S` is grown from one cell by adding, one at a time,
a new cell `q ± eᵢ` next to a cell `q` already present, with `aᵢ` steps along `eᵢ`. This is the
same as a spanning tree of the cell adjacency graph of `S` with `aᵢ` edges parallel to `eᵢ`,
listed leaf by leaf.

**Theorem (`propC`).** If `GrownZ S a` then

  `vol conv P ≤ F(a) = ∑_{I ⊆ {1, …, d}} (1 / |I|!) ∏_{i ∈ I} aᵢ`.

Proof. Lemma B writes the hull volume as `∑_J vol(conv π_J C)` (`polycube_hull_eq`), and the
projection `π_J C`, read in `ℝ^|J|`, is grown with lengths `a_j` for `j ∈ J`, so Lemma 1 bounds
each term by `∏_{j ∈ J} a_j / |J|!`.
-/

open MeasureTheory Set
open scoped Pointwise

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- `GrownZ S a`: the cells `S` are grown one neighbour at a time, with `aᵢ` steps along `eᵢ`. -/
inductive GrownZ : Finset (Fin d → ℤ) → (Fin d → ℕ) → Prop
  | single (c : Fin d → ℤ) : GrownZ {c} 0
  | step {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) {q : Fin d → ℤ} (hq : q ∈ S)
      (i : Fin d) (s : ℤ) (hs : s = 1 ∨ s = -1) (hnew : q + s • Pi.single i 1 ∉ S) :
      GrownZ (insert (q + s • Pi.single i 1) S) (a + Pi.single i 1)

lemma GrownZ.card {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) :
    S.card = ∑ i, a i + 1 := by
  induction h with
  | single c => simp
  | step h hq i s hs hnew ih =>
    rw [Finset.card_insert_of_notMem hnew, ih]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true]

lemma GrownZ.grown {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) :
    Grown (S.image Cubes.toRd) (fun i => (a i : ℝ)) := by
  induction h with
  | single c =>
    have : (fun i : Fin d => ((0 : Fin d → ℕ) i : ℝ)) = 0 := by funext i; simp
    rw [this, Finset.image_singleton]; exact Grown.single _
  | @step S a h q hq i s hs hnew ih =>
    rw [Finset.image_insert]
    have h1 : Cubes.toRd (q + s • Pi.single i 1) = Cubes.toRd q + (s : ℝ) • Pi.single i (1 : ℝ) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [Cubes.toRd]
      · simp [Cubes.toRd, hj]
    have h2 : (fun j => (((a + Pi.single i 1 : Fin d → ℕ) j : ℕ) : ℝ)) = (fun j => (a j : ℝ)) + Pi.single i |(s : ℝ)| := by
      funext j
      have habs : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
      by_cases hj : j = i
      · subst hj; simp [habs]
      · simp [hj]
    rw [h1, h2]
    exact ih.step (Finset.mem_image_of_mem _ hq) i s

/-- Source's function `F(a) = ∑_I (1 / |I|!) ∏_{i ∈ I} aᵢ`. -/
noncomputable def F (a : Fin d → ℝ) : ℝ :=
  ∑ J : Finset (Fin d), (∏ j ∈ J, a j) / (J.card.factorial : ℝ)

/-- A projection `π_J` has the same hull volume as the selection of the coordinates of `J` read
in `ℝ^|J|`. -/
lemma volume_hull_proj_eq (J : Finset (Fin d)) (A : Set (Fin d → ℝ)) :
    volume (convexHull ℝ (proj J '' A))
      = volume (convexHull ℝ (sel (Subtype.val ∘ J.equivFin.symm) '' A)) := by
  set e := J.equivFin.symm
  set ψ := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  have hψ : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm
  have hψe : ∀ g : {j // j ∈ J} → ℝ, ψ g = fun m => g (e m) := by
    intro g
    funext m
    have := Equiv.piCongrLeft_apply_apply (P := fun _ => ℝ) e.symm g (e m)
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using this
  have hlin : ⇑ψ = LinearMap.funLeft ℝ ℝ e := by
    funext g; rw [hψe]; rfl
  have himg : sel (Subtype.val ∘ e) '' A = ψ '' (proj J '' A) := by
    rw [image_image]
    refine image_congr fun x _ => ?_
    rw [hψe]; rfl
  rw [himg, hlin, ← LinearMap.image_convexHull, ← hlin, MeasurableEquiv.image_eq_preimage_symm,
    hψ.symm.measure_preimage_equiv]

lemma prod_sel (J : Finset (Fin d)) (a : Fin d → ℝ) :
    ∏ m, (a ∘ (Subtype.val ∘ J.equivFin.symm)) m = ∏ j ∈ J, a j := by
  rw [← Finset.prod_coe_sort J]
  exact Fintype.prod_equiv J.equivFin.symm _ _ fun m => rfl

/-- **Proposition C** (first inequality): `vol conv P ≤ F(a)`. -/
theorem propC_F {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) :
    volume (convexHull ℝ (Cubes.cregion S)) ≤ ENNReal.ofReal (F fun i => (a i : ℝ)) := by
  rw [polycube_hull_eq, F, ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [volume_hull_proj_eq]
  have hg := (h.grown).select (σ := Subtype.val ∘ J.equivFin.symm)
    (Subtype.val_injective.comp J.equivFin.symm.injective)
  have := lemma1 J.card hg
  rw [Finset.coe_image, Finset.coe_image] at this
  rw [prod_sel] at this
  exact this

/-- `F` split along two coordinates `i ≠ j`. -/
lemma F_expand (a : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) :
    F a = ∑ J ∈ ((Finset.univ.erase i).erase j).powerset, (∏ k ∈ J, a k) *
      (1 / (J.card.factorial : ℝ) + (a i + a j) / ((J.card + 1).factorial : ℝ)
        + a i * a j / ((J.card + 1 + 1).factorial : ℝ)) := by
  set R := (Finset.univ.erase i).erase j
  have hjR : j ∉ R := Finset.notMem_erase j _
  have hiR : i ∉ insert j R := by simp [R, hij]
  have huniv : (Finset.univ : Finset (Fin d)) = insert i (insert j R) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, R, true_iff]; tauto
  unfold F
  rw [← Finset.powerset_univ, huniv, Finset.sum_powerset_insert hiR,
    Finset.sum_powerset_insert hjR, Finset.sum_powerset_insert hjR, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hiJ : i ∉ J := fun h => hiR (Finset.mem_insert_of_mem (Finset.mem_powerset.mp hJ h))
  have hjJ : j ∉ J := fun h => hjR (Finset.mem_powerset.mp hJ h)
  have hijJ : i ∉ insert j J := by simp [hij, hiJ]
  simp only [Finset.prod_insert hijJ, Finset.prod_insert hjJ, Finset.prod_insert hiJ,
    Finset.card_insert_of_notMem hijJ, Finset.card_insert_of_notMem hjJ,
    Finset.card_insert_of_notMem hiJ]
  ring

/-- Moving one unit from a larger entry to a smaller one does not decrease `F`. -/
lemma F_move {a : Fin d → ℝ} (ha : 0 ≤ a) {i j : Fin d} (hij : i ≠ j) (h : a j + 1 ≤ a i) :
    F a ≤ F (a - Pi.single i 1 + Pi.single j 1) := by
  rw [F_expand a hij, F_expand _ hij]
  refine Finset.sum_le_sum fun J hJ => ?_
  have hJ' := Finset.mem_powerset.mp hJ
  have hP : ∏ k ∈ J, (a - Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) k = ∏ k ∈ J, a k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := hJ' hk
    simp only [Finset.mem_erase] at hk'
    simp [Pi.single_apply, hk'.1, hk'.2.1]
  have hi' : (a - Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) i = a i - 1 := by simp [hij]
  have hj' : (a - Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) j = a j + 1 := by simp [Ne.symm hij]
  rw [hP, hi', hj']
  have hP0 : 0 ≤ ∏ k ∈ J, a k := Finset.prod_nonneg fun k _ => ha k
  apply mul_le_mul_of_nonneg_left _ hP0
  have hc2 : 0 < ((J.card + 1 + 1).factorial : ℝ) := by positivity
  have h2 : a i * a j / ((J.card + 1 + 1).factorial : ℝ)
      ≤ (a i - 1) * (a j + 1) / ((J.card + 1 + 1).factorial : ℝ) := by
    apply div_le_div_of_nonneg_right _ hc2.le
    nlinarith
  have h1 : a i - 1 + (a j + 1) = a i + a j := by ring
  rw [h1]; linarith

/-- The balanced vector `⌊(N + i) / d⌋`, `i = 0, …, d − 1` (Source's `⌊(n − 2 + i) / d⌋` with
`N = n − 1` and `i` counted from `1`). -/
def bal (d N : ℕ) : Fin d → ℕ := fun i => (N + i) / d

/-- Hermite's identity: the balanced vector sums to `N`. -/
lemma sum_bal (hd : 0 < d) (N : ℕ) : ∑ i, bal d N i = N := by
  rw [show (∑ i, bal d N i) = ∑ i ∈ Finset.range d, (N + i) / d from
    Fin.sum_univ_eq_sum_range (fun i => (N + i) / d) d]
  induction N with
  | zero =>
    refine Finset.sum_eq_zero fun i hi => ?_
    exact Nat.div_eq_of_lt (by simpa using hi)
  | succ N ih =>
    have h1 := Finset.sum_range_succ' (fun i => (N + i) / d) d
    have h2 := Finset.sum_range_succ (fun i => (N + i) / d) d
    have h3 : (N + d) / d = N / d + 1 := Nat.add_div_right N hd
    have h4 : ∑ i ∈ Finset.range d, (N + 1 + i) / d = ∑ i ∈ Finset.range d, (N + (i + 1)) / d :=
      Finset.sum_congr rfl fun i _ => by ring_nf
    simp only [add_zero] at h1
    omega

lemma bal_le (hd : 0 < d) (N : ℕ) (i j : Fin d) : bal d N i ≤ bal d N j + 1 := by
  unfold bal
  rw [← Nat.add_div_right _ hd]
  exact Nat.div_le_div_right (by omega)

/-- `F` is largest at the balanced vector. -/
theorem F_le_bal (hd : 0 < d) (N : ℕ) :
    ∀ a : Fin d → ℕ, ∑ i, a i = N → F (fun i => (a i : ℝ)) ≤ F (fun i => (bal d N i : ℝ)) := by
  set b := bal d N
  let D : (Fin d → ℕ) → ℕ := fun a => ∑ k, ((a k - b k) + (b k - a k))
  suffices ∀ m, ∀ a : Fin d → ℕ, D a = m → ∑ i, a i = N →
      F (fun i => (a i : ℝ)) ≤ F (fun i => (b i : ℝ)) from fun a ha => this _ a rfl ha
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a hD ha
  by_cases heq : a = b
  · rw [heq]
  have hsum : ∑ i, a i = ∑ i, b i := by rw [ha, sum_bal hd]
  obtain ⟨i, hi⟩ : ∃ i, b i < a i := by
    by_contra hne
    push Not at hne
    exact heq (funext fun k => (Finset.sum_eq_sum_iff_of_le fun k _ => hne k).mp hsum k
      (Finset.mem_univ k))
  obtain ⟨j, hj⟩ : ∃ j, a j < b j := by
    by_contra hne
    push Not at hne
    exact heq (funext fun k => ((Finset.sum_eq_sum_iff_of_le fun k _ => hne k).mp hsum.symm k
      (Finset.mem_univ k)).symm)
  have hij : i ≠ j := by rintro rfl; omega
  have hbal : b j ≤ b i + 1 := bal_le hd N j i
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
  have hD' : D a' < m := by
    rw [← hD]
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hki : k = i
      · subst hki; simp only [a', ite_true]; omega
      · by_cases hkj : k = j
        · subst hkj; simp only [a', hki, ite_false, ite_true]; omega
        · simp only [a', hki, hkj, ite_false]; exact le_rfl
    · exact ⟨i, Finset.mem_univ _, by simp only [a', ite_true]; omega⟩
  calc F (fun k => (a k : ℝ)) ≤ F ((fun k => (a k : ℝ)) - Pi.single i 1 + Pi.single j 1) :=
        F_move (fun k => Nat.cast_nonneg _) hij (by
          show (a j : ℝ) + 1 ≤ a i
          exact_mod_cast (show a j + 1 ≤ a i by omega))
    _ = F (fun k => (a' k : ℝ)) := by rw [hcast]
    _ ≤ F (fun k => (b k : ℝ)) := ih _ hD' a' rfl hsum'

/-- **Proposition C.** A polycube grown along a spanning tree with `n` cells has hull volume at
most `F(a)`, and at most `F` of the balanced vector,
`∑_I (1 / |I|!) ∏_{i ∈ I} ⌊(n − 2 + i) / d⌋` in Source's indexing. -/
theorem propC (hd : 0 < d) {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) :
    volume (convexHull ℝ (Cubes.cregion S)) ≤ ENNReal.ofReal (F fun i => (a i : ℝ)) ∧
    volume (convexHull ℝ (Cubes.cregion S))
      ≤ ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)) := by
  refine ⟨propC_F h, (propC_F h).trans (ENNReal.ofReal_le_ofReal (F_le_bal hd _ a ?_))⟩
  rw [h.card]; simp

end DiscreteGeometry.Dim
