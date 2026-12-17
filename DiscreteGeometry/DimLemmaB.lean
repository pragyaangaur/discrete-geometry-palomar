module

public import DiscreteGeometry.DimCavalieri
public import DiscreteGeometry.Item37

@[expose] public section

/-!
# Lemma B of Source in every dimension

**Theorem (`lemmaB`).** For a compact convex set `K ⊆ ℝ^d`,

  `vol_d(K + [0, 1]^d) = ∑_{J ⊆ {1, …, d}} vol_{|J|}(π_J K)`,

where `π_J` is the projection to the coordinates in `J` (a map into `J → ℝ`) and the volume on
`ℝ^∅` is the Dirac measure, so the empty set contributes `1` when `K` is nonempty.

`polycube_hull_eq` is the case of a polycube: the hull of the cells with lower corners `C` has
volume `∑_J vol(conv π_J C)`.

Proof. Stay in `ℝ^d` throughout. For a set `J` of coordinates let `squash J K` be the set of
points that agree with a point of `K` outside `J` and have coordinates in `[0, 1]` inside `J`.
Cavalieri's step (`volume_add_unit_segment`) reads `vol(L + [0, eᵢ]) = vol L + vol(squash {i} L)`.
Squashing coordinate `i` commutes with adding segments along other axes, so adding the segments
one at a time gives `vol(K + ∑_{i ∈ I} [0, eᵢ]) = ∑_{J ⊆ I} vol(squash J K)`. Finally
`squash J K` is a product of the unit cube in the coordinates of `J` with `π_{Jᶜ} K`.
-/

open MeasureTheory Set
open scoped Pointwise

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- The unit segment `[0, eᵢ]`. -/
def seg (i : Fin d) : Set (Fin d → ℝ) := segment ℝ 0 (Pi.single i (1 : ℝ))

/-- The linear map that takes the coordinates in `J` from the second argument and the others
from the first. -/
noncomputable def mix (J : Finset (Fin d)) : (Fin d → ℝ) × (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun p := fun j => if j ∈ J then p.2 j else p.1 j
  map_add' p q := by funext j; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c p := by
    funext j; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> rfl

/-- `squash J K`: points agreeing with a point of `K` outside `J`, with coordinates in `[0, 1]`
inside `J`. -/
noncomputable def squash (J : Finset (Fin d)) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  mix J '' (K ×ˢ Icc 0 1)

lemma mem_squash {J : Finset (Fin d)} {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ squash J K ↔ (∀ j ∈ J, x j ∈ Icc (0 : ℝ) 1) ∧ ∃ k ∈ K, ∀ j ∉ J, x j = k j := by
  constructor
  · rintro ⟨⟨k, c⟩, ⟨hk, hc⟩, rfl⟩
    refine ⟨fun j hj => ?_, k, hk, fun j hj => ?_⟩
    · simp only [mix, LinearMap.coe_mk, AddHom.coe_mk, hj, ite_true]
      exact ⟨hc.1 j, hc.2 j⟩
    · simp [mix, hj]
  · rintro ⟨h1, k, hk, h2⟩
    refine ⟨⟨k, fun j => if j ∈ J then x j else 0⟩, ⟨hk, ?_, ?_⟩, ?_⟩
    · intro j; simp only [Pi.zero_apply]; split_ifs with hj
      · exact (h1 j hj).1
      · exact le_rfl
    · intro j; simp only [Pi.one_apply]; split_ifs with hj
      · exact (h1 j hj).2
      · exact zero_le_one
    · funext j
      simp only [mix, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hj
      · rfl
      · exact (h2 j hj).symm

lemma convex_squash {K : Set (Fin d → ℝ)} (hK : Convex ℝ K) (J : Finset (Fin d)) :
    Convex ℝ (squash J K) :=
  (hK.prod (convex_Icc 0 1)).linear_image (mix J)

lemma isCompact_squash {K : Set (Fin d → ℝ)} (hKc : IsCompact K) (J : Finset (Fin d)) :
    IsCompact (squash J K) :=
  (hKc.prod isCompact_Icc).image (mix J).continuous_of_finiteDimensional

lemma squash_empty (K : Set (Fin d → ℝ)) : squash ∅ K = K := by
  ext x
  rw [mem_squash]
  constructor
  · rintro ⟨-, k, hk, h⟩
    have : x = k := funext fun j => h j (Finset.notMem_empty j)
    rwa [this]
  · intro hx
    exact ⟨fun j hj => absurd hj (Finset.notMem_empty j), x, hx, fun _ _ => rfl⟩

lemma squash_squash (J : Finset (Fin d)) (i : Fin d) (K : Set (Fin d → ℝ)) :
    squash J (squash {i} K) = squash (insert i J) K := by
  ext x
  simp only [mem_squash, Finset.mem_singleton, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h1, y, ⟨hy1, k, hk, hy2⟩, h2⟩
    refine ⟨fun j hj => ?_, k, hk, fun j hj => ?_⟩
    · rcases hj with rfl | hj
      · by_cases hjJ : j ∈ J
        · exact h1 j hjJ
        · rw [h2 j hjJ]; exact hy1 j rfl
      · exact h1 j hj
    · rw [h2 j hj.2, hy2 j hj.1]
  · rintro ⟨h1, k, hk, h2⟩
    refine ⟨fun j hj => h1 j (Or.inr hj), Function.update k i (x i),
      ⟨fun j hj => ?_, k, hk, fun j hj => ?_⟩, fun j hj => ?_⟩
    · subst hj; rw [Function.update_self]; exact h1 _ (Or.inl rfl)
    · rw [Function.update_of_ne hj]
    · by_cases hji : j = i
      · subst hji; rw [Function.update_self]
      · rw [Function.update_of_ne hji, h2 j ⟨hji, hj⟩]

lemma mem_add_seg {K : Set (Fin d → ℝ)} {i : Fin d} {x : Fin d → ℝ} :
    x ∈ K + seg i ↔ ∃ s ∈ Icc (0 : ℝ) 1, x - s • Pi.single i (1 : ℝ) ∈ K := by
  rw [seg, segment_eq_image']
  simp only [sub_zero, zero_add, mem_add, mem_image]
  constructor
  · rintro ⟨a, ha, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by simpa using ha⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨_, hx, _, ⟨s, hs, rfl⟩, by abel⟩

/-- Squashing coordinate `i` commutes with adding a segment along another axis. -/
lemma squash_add_seg {i j : Fin d} (hij : j ≠ i) (L : Set (Fin d → ℝ)) :
    squash {i} (L + seg j) = squash {i} L + seg j := by
  ext x
  simp only [mem_squash, mem_add_seg, Finset.mem_singleton]
  have hji : ∀ s : ℝ, (s • Pi.single j (1 : ℝ) : Fin d → ℝ) i = 0 := fun s => by
    simp [Ne.symm hij]
  constructor
  · rintro ⟨h1, y, ⟨s, hs, hy⟩, h2⟩
    refine ⟨s, hs, fun k hk => ?_, y - s • Pi.single j (1 : ℝ), hy, fun k hk => ?_⟩
    · subst hk; simp only [Pi.sub_apply, hji, sub_zero]; exact h1 _ rfl
    · simp only [Pi.sub_apply]; rw [h2 k hk]
  · rintro ⟨s, hs, h1, z, hz, h2⟩
    refine ⟨fun k hk => ?_, z + s • Pi.single j (1 : ℝ), ⟨s, hs, by simpa using hz⟩,
      fun k hk => ?_⟩
    · have := h1 k hk; subst hk; simpa [hji] using this
    · have := h2 k hk; simp only [Pi.sub_apply] at this
      simp only [Pi.add_apply]; linarith

lemma squash_add_sum {i : Fin d} {I : Finset (Fin d)} (hi : i ∉ I) (L : Set (Fin d → ℝ)) :
    squash {i} (L + ∑ j ∈ I, seg j) = squash {i} L + ∑ j ∈ I, seg j := by
  induction I using Finset.induction_on generalizing L with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.mem_insert, not_or] at hi
    rw [Finset.sum_insert hj, add_comm (seg j), ← add_assoc, squash_add_seg (Ne.symm hi.1),
      ih hi.2, add_assoc]

lemma isCompact_seg (i : Fin d) : IsCompact (seg i) := by
  rw [seg, segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma convex_seg (i : Fin d) : Convex ℝ (seg i) := convex_segment _ _

lemma isCompact_add_sum {K : Set (Fin d → ℝ)} (hKc : IsCompact K) (I : Finset (Fin d)) :
    IsCompact (K + ∑ j ∈ I, seg j) := by
  induction I using Finset.induction_on with
  | empty => simpa using hKc
  | insert j I hj ih =>
    rw [Finset.sum_insert hj, add_left_comm]
    exact (isCompact_seg j).add ih

lemma convex_add_sum {K : Set (Fin d → ℝ)} (hK : Convex ℝ K) (I : Finset (Fin d)) :
    Convex ℝ (K + ∑ j ∈ I, seg j) := by
  induction I using Finset.induction_on with
  | empty => simpa using hK
  | insert j I hj ih =>
    rw [Finset.sum_insert hj, add_left_comm]
    exact (convex_seg j).add ih

/-- The squash of one coordinate has the volume of the projection that forgets it. -/
lemma volume_squash_single {n : ℕ} (K : Set (Fin (n + 1) → ℝ)) (hKc : IsCompact K)
    (i : Fin (n + 1)) :
    volume (squash {i} K)
      = volume ((fun x : Fin (n + 1) → ℝ => fun j => x (i.succAbove j)) '' K) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  set π := fun x : Fin (n + 1) → ℝ => fun j => x (i.succAbove j)
  have hset : squash {i} K = e ⁻¹' (Icc 0 1 ×ˢ (π '' K)) := by
    ext x
    simp only [mem_squash, Finset.mem_singleton, mem_preimage, mem_prod, mem_image]
    have he1 : (e x).1 = x i := rfl
    have he2 : (e x).2 = π x := rfl
    rw [he1, he2]
    constructor
    · rintro ⟨h1, k, hk, h2⟩
      refine ⟨h1 i rfl, k, hk, funext fun m => ?_⟩
      exact (h2 _ (Fin.succAbove_ne i m)).symm
    · rintro ⟨h1, k, hk, h2⟩
      refine ⟨fun j hj => hj ▸ h1, k, hk, fun j hj => ?_⟩
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
      exact (congrFun h2 m).symm
  have hπK : IsCompact (π '' K) := hKc.image (by fun_prop)
  rw [hset, he.measure_preimage
    (measurableSet_Icc.prod hπK.isClosed.measurableSet).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

/-- Cavalieri's step in the form used for the induction. -/
lemma volume_add_seg {L : Set (Fin d → ℝ)} (hL : Convex ℝ L) (hLc : IsCompact L) (i : Fin d) :
    volume (L + seg i) = volume L + volume (squash {i} L) := by
  rcases d with _ | n
  · exact i.elim0
  · rw [volume_squash_single L hLc i]
    exact volume_add_unit_segment hL hLc i

/-- Lemma B in `ℝ^d`, before the squashed sets are identified with projections. -/
theorem volume_add_sum_seg {K : Set (Fin d → ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K)
    (I : Finset (Fin d)) :
    volume (K + ∑ j ∈ I, seg j) = ∑ J ∈ I.powerset, volume (squash J K) := by
  induction I using Finset.induction_on generalizing K with
  | empty => simp [squash_empty]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, add_comm (seg i), ← add_assoc,
      volume_add_seg (convex_add_sum hK I) (isCompact_add_sum hKc I) i, squash_add_sum hi,
      ih hK hKc, ih (convex_squash hK _) (isCompact_squash hKc _), Finset.sum_powerset_insert hi]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [squash_squash]

/-- The sum of the unit segments is the unit cube. -/
lemma sum_seg_univ : (∑ j : Fin d, seg j) = Icc (0 : Fin d → ℝ) 1 := by
  have key : ∀ I : Finset (Fin d), ∀ x : Fin d → ℝ,
      x ∈ ∑ j ∈ I, seg j ↔ (∀ j ∈ I, x j ∈ Icc (0 : ℝ) 1) ∧ ∀ j ∉ I, x j = 0 := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro x
      simp only [Finset.sum_empty, Set.mem_zero, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, not_false_eq_true, forall_const, true_and]
      exact ⟨fun h j => by rw [h]; rfl, fun h => funext h⟩
    | insert i I hi ih =>
      intro x
      rw [Finset.sum_insert hi, add_comm]
      change x ∈ (∑ j ∈ I, seg j) + seg i ↔ _
      rw [mem_add_seg]
      constructor
      · rintro ⟨s, hs, hx⟩
        rw [ih] at hx
        obtain ⟨h1, h2⟩ := hx
        have hxi : x i = s := by
          have := h2 i hi
          simp at this; linarith
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · rw [hxi]; exact hs
          · have := h1 j hj
            have hne : j ≠ i := fun h => hi (h ▸ hj)
            simpa [Pi.single_apply, hne] using this
        · rw [Finset.mem_insert, not_or] at hj
          have := h2 j hj.2
          simpa [Pi.single_apply, hj.1] using this
      · rintro ⟨h1, h2⟩
        refine ⟨x i, h1 i (Finset.mem_insert_self i I), ?_⟩
        rw [ih]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have hne : j ≠ i := fun h => hi (h ▸ hj)
          simpa [Pi.single_apply, hne] using h1 j (Finset.mem_insert_of_mem hj)
        · by_cases hji : j = i
          · subst hji; simp
          · simpa [Pi.single_apply, hji] using h2 j (by simp [hji, hj])
  ext x
  rw [key, mem_Icc, Pi.le_def, Pi.le_def]
  simp only [Finset.mem_univ, forall_const, not_true_eq_false, IsEmpty.forall_iff, implies_true,
    and_true, mem_Icc, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩

lemma volume_unit_cube {ι : Type*} {_ : Fintype ι} : volume (Icc (0 : ι → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]; simp

/-- The projection to the coordinates in `J`. -/
def proj (J : Finset (Fin d)) (x : Fin d → ℝ) : {j // j ∈ J} → ℝ := fun j => x j

/-- A squashed set is the unit cube in the coordinates of `J` times the projection of `K` to the
other coordinates. -/
lemma volume_squash {K : Set (Fin d → ℝ)} (hKc : IsCompact K) (J : Finset (Fin d)) :
    volume (squash J K) = volume (proj Jᶜ '' K) := by
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j : Fin d => j ∈ J)
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j : Fin d => j ∈ J)
  set π : (Fin d → ℝ) → ({j // ¬ j ∈ J} → ℝ) := fun x j => x j
  have hset : squash J K = e ⁻¹' (Icc 0 1 ×ˢ (π '' K)) := by
    ext x
    simp only [mem_squash, mem_preimage, mem_prod, mem_image]
    have he1 : (e x).1 = fun (j : {j // j ∈ J}) => x j := rfl
    have he2 : (e x).2 = π x := rfl
    rw [he1, he2]
    constructor
    · rintro ⟨h1, k, hk, h2⟩
      refine ⟨⟨fun j => (h1 j j.2).1, fun j => (h1 j j.2).2⟩, k, hk, funext fun j => ?_⟩
      exact (h2 j j.2).symm
    · rintro ⟨h1, k, hk, h2⟩
      refine ⟨fun j hj => ⟨h1.1 ⟨j, hj⟩, h1.2 ⟨j, hj⟩⟩, k, hk, fun j hj => ?_⟩
      exact (congrFun h2 ⟨j, hj⟩).symm
  have hπK : IsCompact (π '' K) := hKc.image (by fun_prop)
  rw [hset, he.measure_preimage
    (measurableSet_Icc.prod hπK.isClosed.measurableSet).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, volume_unit_cube, one_mul]
  -- the two index types `{j // ¬ j ∈ J}` and `{j // j ∈ Jᶜ}` differ only by `Finset.mem_compl`
  let f : {j // j ∈ Jᶜ} ≃ {j // ¬ j ∈ J} := Equiv.subtypeEquivRight fun j => Finset.mem_compl
  have hf : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) f) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) f
  have hims : proj Jᶜ '' K = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) f) ⁻¹' (π '' K) := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, hk, funext fun j => ?_⟩
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      simp [π, proj, f]
    · rintro ⟨k, hk, h⟩
      refine ⟨k, hk, funext fun j => ?_⟩
      have := congrFun h (f j)
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] at this
      exact this
  rw [hims, hf.measure_preimage hπK.isClosed.measurableSet.nullMeasurableSet]

/-- **Lemma B.** For a compact convex `K ⊆ ℝ^d`, `vol(K + [0, 1]^d) = ∑_J vol_{|J|}(π_J K)`. -/
theorem lemmaB {K : Set (Fin d → ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K) :
    volume (K + Icc (0 : Fin d → ℝ) 1) = ∑ J : Finset (Fin d), volume (proj J '' K) := by
  rw [← sum_seg_univ, volume_add_sum_seg hK hKc, Finset.powerset_univ]
  simp_rw [volume_squash hKc]
  exact Fintype.sum_equiv (Equiv.mk compl compl compl_compl compl_compl) _ _ fun _ => rfl

lemma proj_eq_funLeft (J : Finset (Fin d)) :
    (proj J : (Fin d → ℝ) → _) = LinearMap.funLeft ℝ ℝ (Subtype.val : {j // j ∈ J} → Fin d) :=
  rfl

/-- The region of a set of cells is the set of lower corners plus the unit cube. -/
lemma cregion_eq_add (S : Finset (Fin d → ℤ)) :
    Cubes.cregion S = Cubes.toRd '' (S : Set (Fin d → ℤ)) + Icc (0 : Fin d → ℝ) 1 := by
  ext x
  simp only [Cubes.cregion, mem_iUnion, Cubes.mem_ccell, mem_add, mem_image, Finset.mem_coe,
    exists_prop]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨_, ⟨c, hc, rfl⟩, x - Cubes.toRd c, ⟨fun j => ?_, fun j => ?_⟩, by abel⟩
    · simp only [Pi.zero_apply, Pi.sub_apply, Cubes.toRd]; linarith [(h j).1]
    · simp only [Pi.one_apply, Pi.sub_apply, Cubes.toRd]; linarith [(h j).2]
  · rintro ⟨_, ⟨c, hc, rfl⟩, b, ⟨hb0, hb1⟩, rfl⟩
    refine ⟨c, hc, fun j => ⟨?_, ?_⟩⟩
    · have := hb0 j; simp only [Pi.zero_apply] at this
      simp only [Pi.add_apply, Cubes.toRd]; linarith
    · have := hb1 j; simp only [Pi.one_apply] at this
      simp only [Pi.add_apply, Cubes.toRd]; linarith

/-- **Lemma B for polycubes.** The hull of the cells with lower corners `C` has volume
`∑_J vol_{|J|}(conv π_J C)`. -/
theorem polycube_hull_eq (S : Finset (Fin d → ℤ)) :
    volume (convexHull ℝ (Cubes.cregion S))
      = ∑ J : Finset (Fin d),
          volume (convexHull ℝ (proj J '' (Cubes.toRd '' (S : Set (Fin d → ℤ))))) := by
  set A := Cubes.toRd '' (S : Set (Fin d → ℤ))
  have hA : A.Finite := (S.finite_toSet).image _
  rw [cregion_eq_add, convexHull_add, (convex_Icc (𝕜 := ℝ) (0 : Fin d → ℝ) 1).convexHull_eq,
    lemmaB (convex_convexHull ℝ A) (hA.isCompact_convexHull ℝ)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [proj_eq_funLeft, LinearMap.image_convexHull]

end DiscreteGeometry.Dim
