module

public import DiscreteGeometry.Item26
public import DiscreteGeometry.Item37

@[expose] public section

/-!
# Item 3: one-layer polycubes and the values m = 6 and m = 9

**Claim (item 3).** For polycubes in `d = 3` with `n` cells write `m = 6 vol(conv P) - 6n`. Then
`m = 6` occurs if and only if `n ≥ 4`, and `m = 9` occurs if and only if `n ≥ 5`.

This file proves the sufficiency half. A polyomino `S` placed in one layer of `ℤ³` is a polycube
whose hull is the planar hull times `[0, 1]`, so its hull volume equals the planar hull area
(`hull_lift`). By Theorem 3 of Part I (`areas_attained`, item 26) every `m = 3m'` with `m'` an
admissible planar value occurs (`one_layer_values`). In particular `m = 6` occurs for every
`n ≥ 4` and `m = 9` for every `n ≥ 5` (`m6_occurs`, `m9_occurs`).

Model. Cells are `c : Fin 3 → ℤ` with cube `[c, c + 1]` (as in item 37), two cells are adjacent
when they differ by a unit vector, and a polycube is a finite nonempty connected set of cells.
-/

namespace DiscreteGeometry.Item03

open HullPlane DiscreteGeometry.Cubes MeasureTheory Set

/-- Face adjacency of cubes in `ℤ³`. -/
def cubeGraph : SimpleGraph (Fin 3 → ℤ) where
  Adj x y := ∑ i, |x i - y i| = 1
  symm := ⟨fun x y (h : ∑ i, |x i - y i| = 1) => by
    show ∑ i, |y i - x i| = 1
    simp_rw [abs_sub_comm (y _)]; exact h⟩
  loopless := ⟨fun x (h : ∑ i, |x i - x i| = 1) => by simp at h⟩

/-- A polycube: a finite nonempty face-connected set of cells. -/
def IsPolycube (S : Finset (Fin 3 → ℤ)) : Prop :=
  S.Nonempty ∧ (cubeGraph.induce (S : Set (Fin 3 → ℤ))).Connected

/-- A planar cell placed in the layer `x₃ = 0`. -/
def lift (c : ℤ × ℤ) : Fin 3 → ℤ := ![c.1, c.2, 0]

lemma lift_injective : Function.Injective lift := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [lift] at h0 h1
  exact Prod.ext h0 h1

/-- The layer polycube of a planar set. -/
def layer (S : Finset (ℤ × ℤ)) : Finset (Fin 3 → ℤ) := S.map ⟨lift, lift_injective⟩

lemma mem_layer {S : Finset (ℤ × ℤ)} {y : Fin 3 → ℤ} : y ∈ layer S ↔ ∃ a ∈ S, lift a = y := by
  simp [layer]

lemma card_layer (S : Finset (ℤ × ℤ)) : (layer S).card = S.card := Finset.card_map _

lemma lift_adj (a b : ℤ × ℤ) : cubeGraph.Adj (lift a) (lift b) ↔ squareGraph.Adj a b := by
  show ∑ i, |lift a i - lift b i| = 1 ↔ |a.1 - b.1| + |a.2 - b.2| = 1
  simp [lift, Fin.sum_univ_three]

lemma layer_polycube {S : Finset (ℤ × ℤ)} (hS : IsPolyomino S) : IsPolycube (layer S) := by
  refine ⟨hS.1.map, ?_⟩
  let e : (S : Set (ℤ × ℤ)) ≃ (layer S : Set (Fin 3 → ℤ)) :=
    { toFun := fun x => ⟨lift x.1, mem_layer.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨Classical.choose (mem_layer.mp y.2),
        (Classical.choose_spec (mem_layer.mp y.2)).1⟩
      left_inv := fun x => Subtype.ext (lift_injective
        (Classical.choose_spec (mem_layer.mp (mem_layer.mpr ⟨x.1, x.2, rfl⟩))).2)
      right_inv := fun y => Subtype.ext (Classical.choose_spec (mem_layer.mp y.2)).2 }
  let iso : squareGraph.induce (S : Set (ℤ × ℤ)) ≃g cubeGraph.induce (layer S : Set (Fin 3 → ℤ)) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        show cubeGraph.Adj (lift a.1) (lift b.1) ↔ squareGraph.Adj a.1 b.1
        exact lift_adj _ _ }
  exact iso.connected_iff.mp hS.2

/-! ### The hull of a layer -/

/-- The linear equivalence `x ↦ ((x₀, x₁), x₂)`. -/
noncomputable def split : (Fin 3 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  map_add' x y := by simp
  map_smul' r x := by simp
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by simp

@[simp] lemma split_apply (x : Fin 3 → ℝ) : split x = ((x 0, x 1), x 2) := rfl

lemma cregion_layer (S : Finset (ℤ × ℤ)) :
    cregion (layer S) = split ⁻¹' (region S ×ˢ Icc 0 1) := by
  ext x
  simp only [cregion, layer, Finset.mem_map, Function.Embedding.coeFn_mk, mem_iUnion,
    exists_prop, Set.mem_preimage, mem_prod, Set.mem_Icc, split_apply]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
    rw [mem_ccell] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Int.cast_zero, zero_add] at h0 h1 h2
    refine ⟨?_, h2⟩
    simp only [region, mem_iUnion]
    exact ⟨c, hc, ⟨h0, h1⟩⟩
  · rintro ⟨hx, h2⟩
    simp only [region, mem_iUnion] at hx
    obtain ⟨c, hc, h0, h1⟩ := hx
    refine ⟨lift c, ⟨c, hc, rfl⟩, ?_⟩
    rw [mem_ccell]
    intro i
    fin_cases i
    · simpa [lift] using h0
    · simpa [lift] using h1
    · simpa [lift] using h2

lemma hull_layer (S : Finset (ℤ × ℤ)) :
    convexHull ℝ (cregion (layer S)) = split ⁻¹' (convexHull ℝ (region S) ×ˢ Icc 0 1) := by
  have h := LinearMap.image_convexHull (split.symm.toLinearMap) (region S ×ˢ Icc (0 : ℝ) 1)
  rw [convexHull_prod, (convex_Icc (0 : ℝ) 1).convexHull_eq] at h
  rw [cregion_layer, ← LinearEquiv.image_symm_eq_preimage, ← LinearEquiv.image_symm_eq_preimage]
  exact h.symm

lemma volume_split_preimage (A : Set (ℝ × ℝ)) :
    volume (split ⁻¹' (A ×ˢ Icc (0 : ℝ) 1)) = volume A := by
  set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hf : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hset : split ⁻¹' (A ×ˢ Icc (0 : ℝ) 1)
      = e2 ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (MeasurableEquiv.finTwoArrow ⁻¹' A)) := by
    ext x
    simp only [Set.mem_preimage, mem_prod, split_apply]
    simp [e2, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow, Fin.insertNthEquiv,
      and_comm]
    intros; rfl
  rw [hset, ← MeasurableEquiv.map_apply, h2.map_eq, Measure.volume_eq_prod, Measure.prod_prod,
    ← MeasurableEquiv.map_apply, hf.map_eq, Real.volume_Icc]
  simp

/-- **One-layer polycubes.** The hull of the layer polycube of `S` has volume equal to the hull
area of `S`. -/
theorem hull_lift (S : Finset (ℤ × ℤ)) :
    volume (convexHull ℝ (cregion (layer S))) = volume (convexHull ℝ (region S)) := by
  rw [hull_layer, volume_split_preimage]

/-- **Every planar value occurs in `d = 3`, tripled.** For `n ≥ 1` and every planar value `m'`
of Theorem 3, some polycube with `n` cells has `6 vol(conv P) - 6n = 3m'`. -/
theorem one_layer_values (n m' : ℕ) (hn : 1 ≤ n) (hm : m' ≤ (n - 1) / 2 * (n / 2))
    (h1 : m' = 1 → ¬ (n + 1).Prime) :
    ∃ P : Finset (Fin 3 → ℤ), IsPolycube P ∧ P.card = n ∧
      volume (convexHull ℝ (cregion P)) = ENNReal.ofReal ((n : ℝ) + ((3 * m' : ℕ) : ℝ) / 6) := by
  obtain ⟨S, hS, hc, hv⟩ := DiscreteGeometry.Item26.areas_attained n m' hn hm h1
  refine ⟨layer S, layer_polycube hS, by rw [card_layer, hc], ?_⟩
  rw [hull_lift, hv]
  congr 1; push_cast; ring

/-- **`m = 6` occurs for every `n ≥ 4`.** -/
theorem m6_occurs (n : ℕ) (hn : 4 ≤ n) :
    ∃ P : Finset (Fin 3 → ℤ), IsPolycube P ∧ P.card = n ∧
      volume (convexHull ℝ (cregion P)) = ENNReal.ofReal ((n : ℝ) + 6 / 6) := by
  obtain ⟨P, hP, hc, hv⟩ := one_layer_values n 2 (by omega) (by
    have h1 : 1 ≤ (n - 1) / 2 := by omega
    have h2 : 2 ≤ n / 2 := by omega
    nlinarith) (by omega)
  exact ⟨P, hP, hc, by rw [hv]; norm_num⟩

/-- **`m = 9` occurs for every `n ≥ 5`.** -/
theorem m9_occurs (n : ℕ) (hn : 5 ≤ n) :
    ∃ P : Finset (Fin 3 → ℤ), IsPolycube P ∧ P.card = n ∧
      volume (convexHull ℝ (cregion P)) = ENNReal.ofReal ((n : ℝ) + 9 / 6) := by
  obtain ⟨P, hP, hc, hv⟩ := one_layer_values n 3 (by omega) (by
    have h1 : 2 ≤ (n - 1) / 2 := by omega
    have h2 : 2 ≤ n / 2 := by omega
    nlinarith) (by omega)
  exact ⟨P, hP, hc, by rw [hv]; norm_num⟩

end DiscreteGeometry.Item03
