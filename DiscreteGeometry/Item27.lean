module

public import DiscreteGeometry.DimHullLower
public import DiscreteGeometry.Item03Nec

@[expose] public section

/-!
# Item 27: the 8-cube counterexample to Conjecture 1

Source's article states Conjecture 1: every `d`-dimensional polycube with maximum hull volume
contains a sub-polycube `P′` of height one in some direction `i` (a layer), whose projection
along `i` is extremal, such that `P` is `P′` plus at most two orthogonal linear arms. Part II
(Section II.5) refutes it with the path of 8 cubes with lower corners

  `(0,0,0), (0,0,1), (0,1,1), (0,2,1), (0,2,2), (1,2,2), (2,2,2), (2,2,3)`.

* `path8_hull`: its hull volume is `18`, the maximum for `n = 8` in `d = 3`. The upper bound is
  the polycube bound. For the lower bound each Lemma B term `vol(conv π_J C)` is bounded below
  by at most three simplices with vertices in `π_J C`, pairwise separated by planes
  (`DiscreteGeometry.Dim.proj_cells_le`): the terms are `1`, `2 + 2 + 3`, `2 + 3 + 3` and `2`.
* `LayerPlusArms P`: `P` is a layer `P ∩ {xᵢ = t}` together with cells on at most two lines
  parallel to `eᵢ` through cells of the layer. This is weaker than the structural clause of
  Conjecture 1 (it drops the extremality of the projection and the condition that arms are
  segments), so refuting it refutes the conjecture.
* `FullLayer P`: some layer reaches the full extent of `P` in every other direction. The
  structural clause implies it, because the projection of `P′` is extremal for the extents of
  `P`, and `LayerPlusArms` implies it too (`LayerPlusArms.fullLayer`).
* `conjecture1_false`: the path is a maximiser, and no layer of it reaches the full extents in
  the other two directions, so it is not a layer plus at most two arms.
-/

open MeasureTheory Set DiscreteGeometry.Cubes DiscreteGeometry.Dim

namespace DiscreteGeometry.Item27

attribute [local instance] Classical.propDecidable

/-- The path of 8 cubes. -/
def P8 : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 2, 1], ![0, 2, 2], ![1, 2, 2], ![2, 2, 2], ![2, 2, 3]}

/-- `F(2, 2, 3) = 18`. -/
lemma F_223 : F (fun i => ((![2, 2, 3] : Fin 3 → ℕ) i : ℝ)) = 18 := by
  rw [DiscreteGeometry.Item03.F_three]; simp; norm_num

/-- The Lemma B terms of the path from below. -/
lemma term_le (J : Finset (Fin 3)) :
    ENNReal.ofReal ((∏ j ∈ J, ((![2, 2, 3] : Fin 3 → ℕ) j : ℝ)) / (J.card.factorial : ℝ))
      ≤ volume (convexHull ℝ (proj J '' (toRd '' (P8 : Set (Fin 3 → ℤ))))) := by
  have hJ : J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {2} ∨ J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} ∨
      J = {0, 1, 2} := by revert J; decide
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine le_trans (le_of_eq ?_) (proj_cells_le ∅ (k := 0) ![] (by decide) (by decide) P8
      (r := 1) ![![0, 0, 0]] ![![]] (by decide) (fun _ _ => (![], 0)) (by decide))
    simp
  · refine le_trans (le_of_eq ?_) (proj_cells_le {0} (k := 1) ![0] (by decide) (by decide) P8
      (r := 1) ![![0, 0, 0]] ![![![2, 2, 2]]] (by decide) (fun _ _ => (![1], 0)) (by decide))
    simp [edgeZ]
  · refine le_trans (le_of_eq ?_) (proj_cells_le {1} (k := 1) ![1] (by decide) (by decide) P8
      (r := 1) ![![0, 0, 0]] ![![![0, 2, 1]]] (by decide) (fun _ _ => (![1], 0)) (by decide))
    simp [edgeZ]
  · refine le_trans (le_of_eq ?_) (proj_cells_le {2} (k := 1) ![2] (by decide) (by decide) P8
      (r := 1) ![![0, 0, 0]] ![![![2, 2, 3]]] (by decide) (fun _ _ => (![1], 0)) (by decide))
    simp [edgeZ]
  · refine le_trans (le_of_eq ?_) (proj_cells_le {0, 1} (k := 2) ![0, 1] (by decide) (by decide) P8
      (r := 1) ![![0, 0, 0]] ![![![0, 2, 1], ![2, 2, 2]]] (by decide) (fun _ _ => (![1, 0], 0))
      (by decide))
    simp [edgeZ, Matrix.det_fin_two]
    norm_num
  · refine le_trans (le_of_eq ?_) (proj_cells_le {0, 2} (k := 2) ![0, 2] (by decide) (by decide) P8
      (r := 2) ![![0, 0, 0], ![0, 2, 2]] ![![![0, 2, 2], ![2, 2, 2]], ![![2, 2, 2], ![2, 2, 3]]]
      (by decide) (fun _ _ => (![0, 1], 2)) (by decide))
    simp [edgeZ, Matrix.det_fin_two, Fin.sum_univ_succ]
    norm_num
  · refine le_trans (le_of_eq ?_) (proj_cells_le {1, 2} (k := 2) ![1, 2] (by decide) (by decide) P8
      (r := 2) ![![0, 0, 0], ![0, 0, 1]] ![![![0, 0, 1], ![0, 2, 1]], ![![0, 2, 1], ![2, 2, 3]]]
      (by decide) (fun _ _ => (![0, 1], 1)) (by decide))
    simp [edgeZ, Matrix.det_fin_two, Fin.sum_univ_succ]
    norm_num
  · refine le_trans (le_of_eq ?_) (proj_cells_le {0, 1, 2} (k := 3) ![0, 1, 2] (by decide)
      (by decide) P8 (r := 3) ![![0, 0, 0], ![0, 0, 1], ![0, 0, 1]]
      ![![![0, 0, 1], ![0, 2, 1], ![2, 2, 2]], ![![0, 2, 1], ![0, 2, 2], ![2, 2, 2]],
        ![![0, 2, 2], ![2, 2, 2], ![2, 2, 3]]]
      (by decide)
      ![![(![-1, 0, 2], 2), (![-1, 0, 2], 2), (![-1, 0, 2], 2)],
        ![(![0, -1, 2], 2), (![0, -1, 2], 2), (![0, -1, 2], 2)],
        ![(![0, -1, 2], 2), (![0, -1, 2], 2), (![0, -1, 2], 2)]] (by decide))
    simp [edgeZ, Matrix.det_fin_three, Fin.sum_univ_succ]
    norm_num

/-- A grown set of cells is a polycube. -/
lemma GrownZ.isPolycube {d : ℕ} {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) :
    DiscreteGeometry.Dim.IsPolycube S := by
  induction h with
  | single c =>
    have : Nonempty (({c} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := ⟨⟨c, by simp⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : u = v := Subtype.ext (by
      have h1 := u.2; have h2 := v.2; simp only [Finset.coe_singleton, mem_singleton_iff] at h1 h2
      rw [h1, h2])
    rw [hu]
  | @step S a h q hq i s hs hnew ih =>
    set x := q + s • Pi.single i 1
    set G := (cellGraph d).induce ((insert x S : Finset _) : Set (Fin d → ℤ))
    have hS : (S : Set (Fin d → ℤ)) ≤ ((insert x S : Finset _) : Set (Fin d → ℤ)) := by
      intro y hy; simp only [Finset.coe_insert]; exact mem_insert_of_mem _ hy
    let f := SimpleGraph.induceHomOfLE (G := cellGraph d) hS
    have hqm : q ∈ ((insert x S : Finset _) : Set (Fin d → ℤ)) := hS hq
    have hreach : ∀ u : ((insert x S : Finset _) : Set (Fin d → ℤ)), G.Reachable ⟨q, hqm⟩ u := by
      rintro ⟨u, hu⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · refine SimpleGraph.Adj.reachable ?_
        show (cellGraph d).Adj q (q + s • Pi.single i 1)
        refine ⟨?_, ?_⟩
        · intro he
          have := congrFun he i
          rcases hs with rfl | rfl <;> simp at this
        · rcases hs with rfl | rfl
          · exact Or.inl ⟨i, by simp⟩
          · exact Or.inr ⟨i, by simp⟩
      · exact (ih.preconnected ⟨q, hq⟩ ⟨u, hu'⟩).map f.toHom
    have : Nonempty ((insert x S : Finset _) : Set (Fin d → ℤ)) := ⟨⟨q, hqm⟩⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

lemma step' {d : ℕ} {S T : Finset (Fin d → ℤ)} {a b : Fin d → ℕ} (h : GrownZ S a)
    {q : Fin d → ℤ} (hq : q ∈ S) (i : Fin d) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hnew : q + s • Pi.single i 1 ∉ S) (hT : T = insert (q + s • Pi.single i 1) S)
    (hb : b = a + Pi.single i 1) : GrownZ T b := by
  subst hT hb; exact h.step hq i s hs hnew

/-- The path is grown with `a = (2, 2, 3)`. -/
lemma grown_P8 : GrownZ P8 ![2, 2, 3] := by
  have g1 : GrownZ {![0, 0, 0], ![0, 0, 1]} ![0, 0, 1] :=
    step' (GrownZ.single ![0, 0, 0]) (q := ![0, 0, 0]) (by decide) 2 1 (by decide) (by decide)
      (by decide) (by decide)
  have g2 : GrownZ {![0, 0, 0], ![0, 0, 1], ![0, 1, 1]} ![0, 1, 1] :=
    step' g1 (q := ![0, 0, 1]) (by decide) 1 1 (by decide) (by decide) (by decide) (by decide)
  have g3 : GrownZ {![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 2, 1]} ![0, 2, 1] :=
    step' g2 (q := ![0, 1, 1]) (by decide) 1 1 (by decide) (by decide) (by decide) (by decide)
  have g4 : GrownZ {![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 2, 1], ![0, 2, 2]} ![0, 2, 2] :=
    step' g3 (q := ![0, 2, 1]) (by decide) 2 1 (by decide) (by decide) (by decide) (by decide)
  have g5 : GrownZ {![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 2, 1], ![0, 2, 2], ![1, 2, 2]}
      ![1, 2, 2] :=
    step' g4 (q := ![0, 2, 2]) (by decide) 0 1 (by decide) (by decide) (by decide) (by decide)
  have g6 : GrownZ {![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 2, 1], ![0, 2, 2], ![1, 2, 2],
      ![2, 2, 2]} ![2, 2, 2] :=
    step' g5 (q := ![1, 2, 2]) (by decide) 0 1 (by decide) (by decide) (by decide) (by decide)
  exact step' g6 (q := ![2, 2, 2]) (by decide) 2 1 (by decide) (by decide) (by decide) (by decide)

lemma card_P8 : P8.card = 8 := by decide

/-- **The path of 8 cubes has hull volume 18.** -/
theorem path8_hull : volume (convexHull ℝ (cregion P8)) = ENNReal.ofReal 18 := by
  refine le_antisymm ?_ ?_
  · have := polycube_bound (by norm_num) (GrownZ.isPolycube grown_P8)
    rw [card_P8, DiscreteGeometry.Item03.F_three] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    simp [bal]; norm_num
  · rw [polycube_hull_eq, ← F_223, F, ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
    exact Finset.sum_le_sum fun J _ => term_le J

/-- **18 is the maximum** hull volume of a polycube with 8 cells in `d = 3`. -/
theorem path8_max {S : Finset (Fin 3 → ℤ)} (hS : DiscreteGeometry.Dim.IsPolycube S) (hc : S.card = 8) :
    volume (convexHull ℝ (cregion S)) ≤ volume (convexHull ℝ (cregion P8)) := by
  rw [path8_hull]
  have := polycube_bound (by norm_num) hS
  rw [hc, DiscreteGeometry.Item03.F_three] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  simp [bal]; norm_num

/-- `P` is a layer `P ∩ {xᵢ = t}` plus cells on at most two lines parallel to `eᵢ` through cells
of the layer. This is a consequence of the structural clause of Conjecture 1. -/
def LayerPlusArms {d : ℕ} (P : Finset (Fin d → ℤ)) : Prop :=
  ∃ i : Fin d, ∃ c₁ ∈ P, ∃ c₂ ∈ P, c₂ i = c₁ i ∧
    ∀ c ∈ P, c i = c₁ i ∨ (∃ s : ℤ, c = c₁ + s • Pi.single i 1) ∨
      (∃ s : ℤ, c = c₂ + s • Pi.single i 1)

/-- On a line parallel to `eᵢ` means equal in all other coordinates. -/
lemma on_line {d : ℕ} (i : Fin d) (c c₁ : Fin d → ℤ) :
    (∃ s : ℤ, c = c₁ + s • Pi.single i 1) ↔ ∀ j, j ≠ i → c j = c₁ j := by
  constructor
  · rintro ⟨s, rfl⟩ j hj; simp [hj]
  · intro h
    refine ⟨c i - c₁ i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h j hj]

/-- Some layer `P ∩ {xᵢ = t}` reaches the full extent of `P` in every other direction. The
structural clause of Conjecture 1 implies this, since the projection of `P′` must be extremal
for the extents of `P`. -/
def FullLayer {d : ℕ} (P : Finset (Fin d → ℤ)) : Prop :=
  ∃ i : Fin d, ∃ c₀ ∈ P, ∀ j, j ≠ i → ∀ c ∈ P,
    (∃ u ∈ P, u i = c₀ i ∧ u j ≤ c j) ∧ (∃ v ∈ P, v i = c₀ i ∧ c j ≤ v j)

lemma LayerPlusArms.fullLayer {d : ℕ} {P : Finset (Fin d → ℤ)} (h : LayerPlusArms P) :
    FullLayer P := by
  obtain ⟨i, c₁, h₁, c₂, h₂, h12, hP⟩ := h
  refine ⟨i, c₁, h₁, fun j hj c hc => ?_⟩
  rcases hP c hc with hl | hl | hl
  · exact ⟨⟨c, hc, hl, le_rfl⟩, ⟨c, hc, hl, le_rfl⟩⟩
  · rw [on_line] at hl
    exact ⟨⟨c₁, h₁, rfl, (hl j hj).ge⟩, ⟨c₁, h₁, rfl, (hl j hj).le⟩⟩
  · rw [on_line] at hl
    exact ⟨⟨c₂, h₂, h12, (hl j hj).ge⟩, ⟨c₂, h₂, h12, (hl j hj).le⟩⟩

/-- No layer of the path reaches the full extents in the other two directions. -/
lemma not_fullLayer : ¬ FullLayer P8 := by
  unfold FullLayer
  decide

lemma not_layerPlusArms : ¬ LayerPlusArms P8 := fun h => not_fullLayer h.fullLayer

/-- **Conjecture 1 is false.** The path of 8 cubes has the largest hull volume among all
polycubes with 8 cells in `d = 3`, and it is not a layer plus at most two arms. -/
theorem conjecture1_false :
    ∃ P : Finset (Fin 3 → ℤ), DiscreteGeometry.Dim.IsPolycube P ∧
      (∀ S : Finset (Fin 3 → ℤ), DiscreteGeometry.Dim.IsPolycube S → S.card = P.card →
        volume (convexHull ℝ (cregion S)) ≤ volume (convexHull ℝ (cregion P))) ∧
      ¬ FullLayer P ∧ ¬ LayerPlusArms P :=
  ⟨P8, GrownZ.isPolycube grown_P8, fun _ hS hc => path8_max hS (hc.trans card_P8),
    not_fullLayer, not_layerPlusArms⟩

end DiscreteGeometry.Item27
