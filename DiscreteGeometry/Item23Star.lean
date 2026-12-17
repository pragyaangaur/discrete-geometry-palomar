module

public import DiscreteGeometry.Item23
public import DiscreteGeometry.Plane.Fan
public import DiscreteGeometry.Item33

@[expose] public section

/-!
# Item 23, the lower bound: Source's stars

Source, Part II, Section II.8, Proposition (lower bound). The star `S(α, β, γ)` is the up cell
`O = (0, 0, 0)` with three straight arms of `α`, `β`, `γ` cells, each arm alternating down and up
cells. An arm with `α` cells has `⌈α/2⌉` down cells and `⌊α/2⌋` up cells. Here `gstar a1 b1 a2 b2
a3 b3` is the star whose arm `i` has `a i` down cells and `b i` up cells, with `b i ≤ a i ≤ b i + 1`.

Its hull contains six lattice points (the far corners of the arms), and the fan of triangles
from one of them gives the area bound `n + a₁b₃ + a₂b₁ + a₃b₂` cells (`gstar_hull_ge`). With
Source's choice of the arm lengths this is `⌊(n² + 10n + 4)/12⌋` for every `n ≥ 1`. Together with
the upper bound `polyiamond_hull_le` this proves `A₃(n) = ⌊(n² + 10n + 4)/12⌋`.
-/

namespace HullPlane

open MeasureTheory

/-- The star with arms of `a i` down cells and `b i` up cells. -/
def gstar (a1 b1 a2 b2 a3 b3 : ℕ) : Finset TCell :=
  {((0 : ℤ), (0 : ℤ), (0 : Fin 2))} ∪
  (Finset.range a1).image (fun i : ℕ => ((i : ℤ), (0 : ℤ), (1 : Fin 2))) ∪
  (Finset.range b1).image (fun i : ℕ => ((i : ℤ) + 1, (0 : ℤ), (0 : Fin 2))) ∪
  (Finset.range a2).image (fun i : ℕ => ((0 : ℤ), -(i : ℤ) - 1, (1 : Fin 2))) ∪
  (Finset.range b2).image (fun i : ℕ => ((0 : ℤ), -(i : ℤ) - 1, (0 : Fin 2))) ∪
  (Finset.range a3).image (fun i : ℕ => (-(i : ℤ) - 1, (i : ℤ), (1 : Fin 2))) ∪
  (Finset.range b3).image (fun i : ℕ => (-(i : ℤ) - 1, (i : ℤ) + 1, (0 : Fin 2)))

lemma gstar_card (a1 b1 a2 b2 a3 b3 : ℕ) :
    (gstar a1 b1 a2 b2 a3 b3).card = 1 + a1 + b1 + a2 + b2 + a3 + b3 := by
  have inj : ∀ {f : ℕ → TCell}, (∀ a b, f a = f b → a = b) → Function.Injective f :=
    fun h a b hab => h a b hab
  have c1 : ((Finset.range a1).image (fun i : ℕ => ((i : ℤ), (0 : ℤ), (1 : Fin 2)))).card = a1 := by
    rw [Finset.card_image_of_injective _ (inj (fun a b h => by simpa using h))]; simp
  have c2 : ((Finset.range b1).image (fun i : ℕ => ((i : ℤ) + 1, (0 : ℤ), (0 : Fin 2)))).card =
      b1 := by
    rw [Finset.card_image_of_injective _ (inj (fun a b h => by simp at h; omega))]; simp
  have c3 : ((Finset.range a2).image (fun i : ℕ => ((0 : ℤ), -(i : ℤ) - 1, (1 : Fin 2)))).card =
      a2 := by
    rw [Finset.card_image_of_injective _ (inj (fun a b h => by simp at h; omega))]; simp
  have c4 : ((Finset.range b2).image (fun i : ℕ => ((0 : ℤ), -(i : ℤ) - 1, (0 : Fin 2)))).card =
      b2 := by
    rw [Finset.card_image_of_injective _ (inj (fun a b h => by simp at h; omega))]; simp
  have c5 : ((Finset.range a3).image (fun i : ℕ => (-(i : ℤ) - 1, (i : ℤ), (1 : Fin 2)))).card =
      a3 := by
    rw [Finset.card_image_of_injective _ (inj (fun a b h => by simp at h; omega))]; simp
  have c6 : ((Finset.range b3).image
      (fun i : ℕ => (-(i : ℤ) - 1, (i : ℤ) + 1, (0 : Fin 2)))).card = b3 := by
    rw [Finset.card_image_of_injective _ (inj (fun a b h => by simp at h; omega))]; simp
  have dj : ∀ {s t : Finset TCell}, (∀ c ∈ s, c ∈ t → False) → Disjoint s t :=
    fun h => Finset.disjoint_left.mpr (fun {a} ha hb => h a ha hb)
  simp only [gstar]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    c1, c2, c3, c4, c5, c6, Finset.card_singleton]
  all_goals
    apply dj
    intro c hc hc'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hc hc'
    aesop (add norm (by omega))

/-- Reachability along one arm: down cells `dn i` and up cells `up i` alternate. -/
lemma arm_reach {S : Finset TCell} {o : TCell} (ho : o ∈ S) (dn up : ℕ → TCell) {a b : ℕ}
    (hab : b ≤ a) (hba : a ≤ b + 1) (hdn : ∀ i < a, dn i ∈ S) (hup : ∀ i < b, up i ∈ S)
    (h0 : iamondGraph.Adj o (dn 0)) (h1 : ∀ i, iamondGraph.Adj (dn i) (up i))
    (h2 : ∀ i, iamondGraph.Adj (up i) (dn (i + 1))) :
    ∀ i, (∀ hi : i < a, (iamondGraph.induce (S : Set TCell)).Reachable ⟨o, ho⟩ ⟨dn i, hdn i hi⟩) ∧
      (∀ hi : i < b, (iamondGraph.induce (S : Set TCell)).Reachable ⟨o, ho⟩ ⟨up i, hup i hi⟩) := by
  intro i
  induction i with
  | zero =>
    have hd : ∀ hi : 0 < a, (iamondGraph.induce (S : Set TCell)).Reachable ⟨o, ho⟩
        ⟨dn 0, hdn 0 hi⟩ := fun hi => SimpleGraph.Adj.reachable (G := iamondGraph.induce _) h0
    exact ⟨hd, fun hi => (hd (by omega)).trans
      (SimpleGraph.Adj.reachable (G := iamondGraph.induce _) (h1 0))⟩
  | succ i ih =>
    have hd : ∀ hi : i + 1 < a, (iamondGraph.induce (S : Set TCell)).Reachable ⟨o, ho⟩
        ⟨dn (i + 1), hdn (i + 1) hi⟩ := fun hi =>
      (ih.2 (by omega)).trans (SimpleGraph.Adj.reachable (G := iamondGraph.induce _) (h2 i))
    exact ⟨hd, fun hi => (hd (by omega)).trans
      (SimpleGraph.Adj.reachable (G := iamondGraph.induce _) (h1 (i + 1)))⟩

lemma adj_of_upDown {c d : TCell} (h : upDown c d) : iamondGraph.Adj c d := upDown_adj h
lemma adj_of_upDown' {c d : TCell} (h : upDown d c) : iamondGraph.Adj c d := upDown_adj' h

lemma gstar_polyiamond {a1 b1 a2 b2 a3 b3 : ℕ} (h1 : b1 ≤ a1) (h1' : a1 ≤ b1 + 1)
    (h2 : b2 ≤ a2) (h2' : a2 ≤ b2 + 1) (h3 : b3 ≤ a3) (h3' : a3 ≤ b3 + 1) :
    IsPolyiamond (gstar a1 b1 a2 b2 a3 b3) := by
  set S := gstar a1 b1 a2 b2 a3 b3
  have mem : ∀ c, c ∈ S ↔ c = ((0 : ℤ), (0 : ℤ), (0 : Fin 2)) ∨
      (∃ i < a1, ((i : ℤ), (0 : ℤ), (1 : Fin 2)) = c) ∨
      (∃ i < b1, ((i : ℤ) + 1, (0 : ℤ), (0 : Fin 2)) = c) ∨
      (∃ i < a2, ((0 : ℤ), -(i : ℤ) - 1, (1 : Fin 2)) = c) ∨
      (∃ i < b2, ((0 : ℤ), -(i : ℤ) - 1, (0 : Fin 2)) = c) ∨
      (∃ i < a3, (-(i : ℤ) - 1, (i : ℤ), (1 : Fin 2)) = c) ∨
      (∃ i < b3, (-(i : ℤ) - 1, (i : ℤ) + 1, (0 : Fin 2)) = c) := by
    intro c
    simp only [S, gstar, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton, or_assoc]
  have ho : ((0 : ℤ), (0 : ℤ), (0 : Fin 2)) ∈ S := (mem _).mpr (Or.inl rfl)
  have A1 := arm_reach ho (fun i : ℕ => ((i : ℤ), (0 : ℤ), (1 : Fin 2)))
    (fun i : ℕ => ((i : ℤ) + 1, (0 : ℤ), (0 : Fin 2))) h1 h1'
    (fun i hi => (mem _).mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
    (fun i hi => (mem _).mpr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
    (adj_of_upDown (by simp [upDown])) (fun i => adj_of_upDown' (by simp [upDown]))
    (fun i => adj_of_upDown (by simp [upDown]))
  have A2 := arm_reach ho (fun i : ℕ => ((0 : ℤ), -(i : ℤ) - 1, (1 : Fin 2)))
    (fun i : ℕ => ((0 : ℤ), -(i : ℤ) - 1, (0 : Fin 2))) h2 h2'
    (fun i hi => (mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))
    (fun i hi => (mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))))
    (adj_of_upDown (by simp [upDown])) (fun i => adj_of_upDown' (by simp [upDown]))
    (fun i => adj_of_upDown (by simp [upDown]; ring))
  have A3 := arm_reach ho (fun i : ℕ => (-(i : ℤ) - 1, (i : ℤ), (1 : Fin 2)))
    (fun i : ℕ => (-(i : ℤ) - 1, (i : ℤ) + 1, (0 : Fin 2))) h3 h3'
    (fun i hi => (mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))))
    (fun i hi => (mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))))))
    (adj_of_upDown (by simp [upDown])) (fun i => adj_of_upDown' (by simp [upDown]))
    (fun i => adj_of_upDown (by simp [upDown]; ring))
  refine ⟨⟨_, ho⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨_, ho⟩, ?_⟩
  rintro ⟨c, hc⟩
  rcases (mem c).mp hc with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rfl
  · exact (A1 i).1 hi
  · exact (A1 i).2 hi
  · exact (A2 i).1 hi
  · exact (A2 i).2 hi
  · exact (A3 i).1 hi
  · exact (A3 i).2 hi

/-- The six far corners of the star. -/
noncomputable def gPt (a1 b1 a2 b2 a3 b3 : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, -(b2 : ℝ))
  | 1 => (1, -(a2 : ℝ))
  | 2 => ((b1 : ℝ) + 1, 0)
  | 3 => ((a1 : ℝ), 1)
  | 4 => (-(b3 : ℝ), (b3 : ℝ) + 1)
  | _ => (-(a3 : ℝ), (a3 : ℝ))

/-- **The star lower bound.** The hull of the star has area at least
`n + a₁b₃ + a₂b₁ + a₃b₂` cells (measure at least half of that). -/
theorem gstar_hull_ge {a1 b1 a2 b2 a3 b3 : ℕ} (h1 : b1 ≤ a1) (h1' : a1 ≤ b1 + 1)
    (h2 : b2 ≤ a2) (h2' : a2 ≤ b2 + 1) (h3 : b3 ≤ a3) (h3' : a3 ≤ b3 + 1)
    (hne0 : 0 < a3 ∨ 0 < b2) :
    ENNReal.ofReal (((1 + a1 + b1 + a2 + b2 + a3 + b3 + a1 * b3 + a2 * b1 + a3 * b2 : ℕ) : ℝ) / 2)
      ≤ volume (convexHull ℝ (tregion (gstar a1 b1 a2 b2 a3 b3))) := by
  set S := gstar a1 b1 a2 b2 a3 b3
  have hK : Convex ℝ (convexHull ℝ (tregion S)) := convex_convexHull ℝ _
  have mem : ∀ c, c ∈ S ↔ c = ((0 : ℤ), (0 : ℤ), (0 : Fin 2)) ∨
      (∃ i < a1, ((i : ℤ), (0 : ℤ), (1 : Fin 2)) = c) ∨
      (∃ i < b1, ((i : ℤ) + 1, (0 : ℤ), (0 : Fin 2)) = c) ∨
      (∃ i < a2, ((0 : ℤ), -(i : ℤ) - 1, (1 : Fin 2)) = c) ∨
      (∃ i < b2, ((0 : ℤ), -(i : ℤ) - 1, (0 : Fin 2)) = c) ∨
      (∃ i < a3, (-(i : ℤ) - 1, (i : ℤ), (1 : Fin 2)) = c) ∨
      (∃ i < b3, (-(i : ℤ) - 1, (i : ℤ) + 1, (0 : Fin 2)) = c) := by
    intro c
    simp only [S, gstar, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton, or_assoc]
  have ho : ((0 : ℤ), (0 : ℤ), (0 : Fin 2)) ∈ S := (mem _).mpr (Or.inl rfl)
  obtain ⟨o1, o2, o3⟩ := up_corners ho
  have hin : ∀ w ∈ tregion S, w ∈ convexHull ℝ (tregion S) := fun w hw => subset_convexHull ℝ _ hw
  have hmem : ∀ i ≤ 5, gPt a1 b1 a2 b2 a3 b3 i ∈ convexHull ℝ (tregion S) := by
    intro i hi
    apply hin
    interval_cases i
    · -- the up cell `(0, -b2)`
      rcases Nat.eq_zero_or_pos b2 with hb | hb
      · subst hb; simpa [gPt] using o1
      · have := (up_corners ((mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨b2 - 1, by omega, rfl⟩))))))).1
        convert this using 1; ext <;> simp [gPt] <;> push_cast [Nat.cast_sub (by omega : 1 ≤ b2)] <;> ring
    · rcases Nat.eq_zero_or_pos a2 with ha | ha
      · subst ha; simpa [gPt] using o2
      · have := (down_corners ((mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a2 - 1, by omega, rfl⟩)))))).1
        convert this using 1; ext <;> simp [gPt] <;> push_cast [Nat.cast_sub (by omega : 1 ≤ a2)] <;> ring
    · rcases Nat.eq_zero_or_pos b1 with hb | hb
      · subst hb; simpa [gPt] using o2
      · have := (up_corners ((mem _).mpr (Or.inr (Or.inr (Or.inl
          ⟨b1 - 1, by omega, rfl⟩))))).2.1
        convert this using 1; ext <;> simp [gPt] <;> push_cast [Nat.cast_sub (by omega : 1 ≤ b1)] <;> ring
    · rcases Nat.eq_zero_or_pos a1 with ha | ha
      · subst ha; simpa [gPt] using o3
      · have := (down_corners ((mem _).mpr (Or.inr (Or.inl
          ⟨a1 - 1, by omega, rfl⟩)))).2.2
        convert this using 1; ext <;> simp [gPt] <;> push_cast [Nat.cast_sub (by omega : 1 ≤ a1)] <;> ring
    · rcases Nat.eq_zero_or_pos b3 with hb | hb
      · subst hb; simpa [gPt] using o3
      · have := (up_corners ((mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨b3 - 1, by omega, rfl⟩)))))))).2.2
        convert this using 1; ext <;> simp [gPt] <;> push_cast [Nat.cast_sub (by omega : 1 ≤ b3)] <;> ring
    · rcases Nat.eq_zero_or_pos a3 with ha | ha
      · subst ha; simpa [gPt] using o1
      · have := (down_corners ((mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a3 - 1, by omega, rfl⟩)))))))).2.1
        convert this using 1; ext <;> simp [gPt] <;> push_cast [Nat.cast_sub (by omega : 1 ≤ a3)] <;> ring
  -- write `a i = b i + t i`
  obtain ⟨t1, ht1, rfl⟩ : ∃ t, t ≤ 1 ∧ a1 = b1 + t := ⟨a1 - b1, by omega, by omega⟩
  obtain ⟨t2, ht2, rfl⟩ : ∃ t, t ≤ 1 ∧ a2 = b2 + t := ⟨a2 - b2, by omega, by omega⟩
  obtain ⟨t3, ht3, rfl⟩ : ∃ t, t ≤ 1 ∧ a3 = b3 + t := ⟨a3 - b3, by omega, by omega⟩
  have hb1 : (0 : ℝ) ≤ b1 := Nat.cast_nonneg _
  have hb2 : (0 : ℝ) ≤ b2 := Nat.cast_nonneg _
  have hb3 : (0 : ℝ) ≤ b3 := Nat.cast_nonneg _
  have ht1' : (0 : ℝ) ≤ t1 := Nat.cast_nonneg _
  have ht2' : (0 : ℝ) ≤ t2 := Nat.cast_nonneg _
  have ht3' : (0 : ℝ) ≤ t3 := Nat.cast_nonneg _
  have hu1 : (0 : ℝ) ≤ 1 - t1 := by have : (t1 : ℝ) ≤ 1 := by exact_mod_cast ht1
                                    linarith
  have hu2 : (0 : ℝ) ≤ 1 - t2 := by have : (t2 : ℝ) ≤ 1 := by exact_mod_cast ht2
                                    linarith
  have hdet : ∀ i j, 1 ≤ i → i < j → j ≤ 5 →
      0 ≤ det2 (gPt (b1 + t1) b1 (b2 + t2) b2 (b3 + t3) b3 i - gPt (b1 + t1) b1 (b2 + t2) b2 (b3 + t3) b3 0)
        (gPt (b1 + t1) b1 (b2 + t2) b2 (b3 + t3) b3 j - gPt (b1 + t1) b1 (b2 + t2) b2 (b3 + t3) b3 0) := by
    intro i j hi hij hj
    have hi4 : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;>
      simp only [gPt, det2, Prod.fst_sub, Prod.snd_sub, Nat.cast_add] <;>
      nlinarith [mul_nonneg hb1 ht2', mul_nonneg ht1' ht2', mul_nonneg hb3 hu2, mul_nonneg ht3' hu2,
        mul_nonneg hb2 hu1, mul_nonneg hb1 hb2, mul_nonneg hb1 hb3, mul_nonneg hb2 hb3,
        mul_nonneg hb1 ht3', mul_nonneg hb2 ht3', mul_nonneg hb2 ht1', mul_nonneg hb3 ht1',
        mul_nonneg ht1' ht3']
  have hne : ∀ i, 1 ≤ i → i ≤ 5 → gPt (b1 + t1) b1 (b2 + t2) b2 (b3 + t3) b3 i ≠
      gPt (b1 + t1) b1 (b2 + t2) b2 (b3 + t3) b3 0 := by
    intro i hi hi5
    have h1 : (1 : ℝ) ≤ b3 + t3 + b2 := by exact_mod_cast (by omega : 1 ≤ b3 + t3 + b2)
    interval_cases i <;> simp [gPt, Prod.ext_iff] <;> intros <;> first | linarith | omega
  have hf := fan_le_volume hK (gPt (b1 + t1) b1 (b2 + t2) b2 (b3 + t3) b3) 5 hmem hdet hne
  refine le_trans (le_of_eq ?_) hf
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gPt, det2, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

lemma div12 (N T r : ℤ) (h : N = 12 * T + r) (hr0 : 0 ≤ r) (hr : r < 12) : N / 12 = T := by
  rw [h]; omega

/-- For every `n ≥ 2`, a star with `n` cells whose hull has at least `⌊(n² + 10n + 4)/12⌋` cells. -/
lemma star_attains (n : ℕ) (hn : 2 ≤ n) : ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = n ∧
    ENNReal.ofReal (((((n : ℤ) ^ 2 + 10 * n + 4) / 12 : ℤ) : ℝ) / 2) ≤
      volume (convexHull ℝ (tregion S)) := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 6 ∧ n = 6 * k + j + 1 :=
    ⟨(n - 1) / 6, (n - 1) % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  have key : ∀ a1 b1 a2 b2 a3 b3 : ℕ, b1 ≤ a1 → a1 ≤ b1 + 1 → b2 ≤ a2 → a2 ≤ b2 + 1 → b3 ≤ a3 →
      a3 ≤ b3 + 1 → (0 < a3 ∨ 0 < b2) → 1 + a1 + b1 + a2 + b2 + a3 + b3 = 6 * k + j + 1 →
      (((6 * k + j + 1 : ℕ) : ℤ) ^ 2 + 10 * ((6 * k + j + 1 : ℕ) : ℤ) + 4) / 12 =
        ((1 + a1 + b1 + a2 + b2 + a3 + b3 + a1 * b3 + a2 * b1 + a3 * b2 : ℕ) : ℤ) →
      ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = 6 * k + j + 1 ∧
        ENNReal.ofReal ((((((6 * k + j + 1 : ℕ) : ℤ) ^ 2 + 10 * ((6 * k + j + 1 : ℕ) : ℤ) + 4) / 12
          : ℤ) : ℝ) / 2) ≤ volume (convexHull ℝ (tregion S)) := by
    intro a1 b1 a2 b2 a3 b3 h1 h1' h2 h2' h3 h3' h0 hc hF
    refine ⟨gstar a1 b1 a2 b2 a3 b3, gstar_polyiamond h1 h1' h2 h2' h3 h3', by
      rw [gstar_card]; omega, ?_⟩
    rw [hF]
    have := gstar_hull_ge h1 h1' h2 h2' h3 h3' h0
    simpa using this
  interval_cases j
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact key (k + 1) (k + 1) (k + 1) (k + 1) (k + 1) (k + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (div12 _ _ 3 (by push_cast; ring) (by norm_num) (by norm_num))
  · exact key k k k k (k + 1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (div12 _ _ 4 (by push_cast; ring) (by norm_num) (by norm_num))
  · exact key k k (k + 1) k (k + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (div12 _ _ 7 (by push_cast; ring) (by norm_num) (by norm_num))
  · exact key k k (k + 1) (k + 1) (k + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (div12 _ _ 0 (by push_cast; ring) (by norm_num) (by norm_num))
  · exact key k k (k + 1) (k + 1) (k + 1) (k + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (div12 _ _ 7 (by push_cast; ring) (by norm_num) (by norm_num))
  · exact key (k + 1) k (k + 1) (k + 1) (k + 1) (k + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (div12 _ _ 4 (by push_cast; ring) (by norm_num) (by norm_num))

lemma volume_hull_ne_top (S : Finset TCell) : volume (convexHull ℝ (tregion S)) ≠ ⊤ := by
  rw [hull_tregion]
  exact (((verts S).image toR).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne

/-- **Item 23 (Source, Part II, Section II.8).** For every `n ≥ 1` the maximum hull area of a
polyiamond with `n` cells is `⌊(n² + 10n + 4)/12⌋` cells: every polyiamond with `n` cells has at
most this area, and some polyiamond with `n` cells has exactly this area. Areas in cells are
twice the Lebesgue measure in lattice coordinates. -/
theorem polyiamond_max (n : ℕ) (hn : 1 ≤ n) :
    (∀ S : Finset TCell, IsPolyiamond S → S.card = n →
      2 * (volume (convexHull ℝ (tregion S))).toReal ≤ (((n : ℤ) ^ 2 + 10 * n + 4) / 12 : ℤ)) ∧
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = n ∧
      2 * (volume (convexHull ℝ (tregion S))).toReal = (((n : ℤ) ^ 2 + 10 * n + 4) / 12 : ℤ) := by
  have upper : ∀ S : Finset TCell, IsPolyiamond S → S.card = n →
      2 * (volume (convexHull ℝ (tregion S))).toReal ≤ (((n : ℤ) ^ 2 + 10 * n + 4) / 12 : ℤ) := by
    intro S hS hc
    have := polyiamond_hull_le S hS
    rwa [hc] at this
  refine ⟨upper, ?_⟩
  have lower : ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = n ∧
      ENNReal.ofReal (((((n : ℤ) ^ 2 + 10 * n + 4) / 12 : ℤ) : ℝ) / 2) ≤
        volume (convexHull ℝ (tregion S)) := by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · refine ⟨gstar 0 0 0 0 0 0, gstar_polyiamond le_rfl (by omega) le_rfl (by omega) le_rfl
        (by omega), by rw [gstar_card], ?_⟩
      have ho : ((0 : ℤ), (0 : ℤ), (0 : Fin 2)) ∈ gstar 0 0 0 0 0 0 := by simp [gstar]
      have hsub : tcell ((0 : ℤ), (0 : ℤ), (0 : Fin 2)) ⊆
          convexHull ℝ (tregion (gstar 0 0 0 0 0 0)) := by
        intro w hw
        apply subset_convexHull
        simp only [tregion, Set.mem_iUnion]
        exact ⟨_, ho, hw⟩
      have := measure_mono (μ := volume) hsub
      simp only [tcell, Fin.isValue, ite_true, volume_tri, det2] at this
      norm_num at this ⊢
      exact this
    · exact star_attains n h2
  obtain ⟨S, hS, hc, hlow⟩ := lower
  refine ⟨S, hS, hc, le_antisymm (upper S hS hc) ?_⟩
  have hfin := volume_hull_ne_top S
  have hF0 : (0 : ℝ) ≤ ((((n : ℤ) ^ 2 + 10 * n + 4) / 12 : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ ((n : ℤ) ^ 2 + 10 * n + 4) / 12 := by positivity
    exact_mod_cast this
  have := ENNReal.toReal_mono hfin hlow
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  linarith

/-- **Item 33, the converse.** Steffanová's bound `area ≤ (n² + 10n + 1)/12` cells holds for every
polyiamond whose number of cells `n` is not `4 (mod 6)`. With `DiscreteGeometry.steffanova_false` this
shows that the bound fails exactly when `n ≡ 4 (mod 6)`. -/
theorem steffanova_holds (S : Finset TCell) (hS : IsPolyiamond S) (hn : S.card % 6 ≠ 4) :
    2 * (volume (convexHull ℝ (tregion S))).toReal ≤
      ((S.card : ℝ) ^ 2 + 10 * S.card + 1) / 12 := by
  have h := polyiamond_hull_le S hS
  have hfl : (S.card ^ 2 + 10 * S.card + 4) / 12 = (S.card ^ 2 + 10 * S.card + 1) / 12 := by
    have := (DiscreteGeometry.steffanova_floor S.card).not.mpr hn
    have h2 : (S.card ^ 2 + 10 * S.card + 1) / 12 ≤ (S.card ^ 2 + 10 * S.card + 4) / 12 :=
      Nat.div_le_div_right (by omega)
    omega
  have hcast : (((S.card : ℤ) ^ 2 + 10 * S.card + 4) / 12 : ℤ) =
      (((S.card ^ 2 + 10 * S.card + 1) / 12 : ℕ) : ℤ) := by
    rw [← hfl]; push_cast; rfl
  rw [hcast, Int.cast_natCast] at h
  have h3 : (((S.card ^ 2 + 10 * S.card + 1) / 12 : ℕ) : ℝ) ≤
      ((S.card ^ 2 + 10 * S.card + 1 : ℕ) : ℝ) / 12 := Nat.cast_div_le
  have h4 : ((S.card ^ 2 + 10 * S.card + 1 : ℕ) : ℝ) = (S.card : ℝ) ^ 2 + 10 * S.card + 1 := by
    push_cast; ring
  rw [h4] at h3
  linarith

end HullPlane
