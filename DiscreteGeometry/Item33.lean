module

public import DiscreteGeometry.Plane.Iamond
public import DiscreteGeometry.Plane.Fan

@[expose] public section

/-!
# Item 33: Steffanová's polyiamond bound fails exactly when n ≡ 4 (mod 6)

V. Steffanová (master thesis, Charles University, 2014, Theorem 12) states that the convex hull
of a polyiamond with `n` cells has area at most `(n² + 10n + 1)/12` cells. Source (Part II,
Section II.8) shows this is false for every `n ≡ 4 (mod 6)`.

* `star_hull_ge`: for every `k` the star `S(2k, 2k+2, 2k+1)` (Source's notation) is a polyiamond
  with `n = 6k + 4` cells whose hull has area at least `(n² + 10n + 4)/12` cells.
* `steffanova_false`: hence for every `n ≡ 4 (mod 6)` some polyiamond with `n` cells has hull
  area strictly larger than `(n² + 10n + 1)/12` cells.
* `steffanova_floor`: `⌊(n² + 10n + 1)/12⌋ < ⌊(n² + 10n + 4)/12⌋` exactly when `n ≡ 4 (mod 6)`.

Areas are in lattice coordinates (see `Plane/Iamond.lean`), where one cell has area `1/2`, so an
area of `A` cells is a Lebesgue measure of `A/2`.
-/

open MeasureTheory HullPlane

namespace DiscreteGeometry

/-- Source's star `S(2k, 2k+2, 2k+1)`: the up cells `(i, 0)`, `0 ≤ i ≤ k`, and down cells `(i, 0)`,
`i < k` (arm 1 with the centre `O`); the cells `(0, -(i+1))` of both kinds, `i ≤ k` (arm 2); the
up cells `(-(i+1), i+1)`, `i < k`, and down cells `(-(i+1), i)`, `i ≤ k` (arm 3). -/
def starA (k : ℕ) : Finset TCell :=
  (Finset.range (k + 1)).image (fun i : ℕ => ((i : ℤ), (0 : ℤ), (0 : Fin 2)))

def starB (k : ℕ) : Finset TCell :=
  (Finset.range k).image (fun i : ℕ => ((i : ℤ), (0 : ℤ), (1 : Fin 2)))

def starC (k : ℕ) : Finset TCell :=
  (Finset.range (k + 1)).image (fun i : ℕ => ((0 : ℤ), -(i : ℤ) - 1, (0 : Fin 2)))

def starD (k : ℕ) : Finset TCell :=
  (Finset.range (k + 1)).image (fun i : ℕ => ((0 : ℤ), -(i : ℤ) - 1, (1 : Fin 2)))

def starE (k : ℕ) : Finset TCell :=
  (Finset.range k).image (fun i : ℕ => (-(i : ℤ) - 1, (i : ℤ) + 1, (0 : Fin 2)))

def starF (k : ℕ) : Finset TCell :=
  (Finset.range (k + 1)).image (fun i : ℕ => (-(i : ℤ) - 1, (i : ℤ), (1 : Fin 2)))

def star (k : ℕ) : Finset TCell :=
  starA k ∪ starB k ∪ starC k ∪ starD k ∪ starE k ∪ starF k

lemma star_card (k : ℕ) : (star k).card = 6 * k + 4 := by
  have inj : ∀ {f : ℕ → TCell}, (∀ a b, f a = f b → a = b) → Function.Injective f :=
    fun h a b hab => h a b hab
  have cA : (starA k).card = k + 1 := by
    rw [starA, Finset.card_image_of_injective _ (inj (fun a b h => by simpa using h))]; simp
  have cB : (starB k).card = k := by
    rw [starB, Finset.card_image_of_injective _ (inj (fun a b h => by simpa using h))]; simp
  have cC : (starC k).card = k + 1 := by
    rw [starC, Finset.card_image_of_injective _ (inj (fun a b h => by simp at h; omega))]; simp
  have cD : (starD k).card = k + 1 := by
    rw [starD, Finset.card_image_of_injective _ (inj (fun a b h => by simp at h; omega))]; simp
  have cE : (starE k).card = k := by
    rw [starE, Finset.card_image_of_injective _ (inj (fun a b h => by simp at h; omega))]; simp
  have cF : (starF k).card = k + 1 := by
    rw [starF, Finset.card_image_of_injective _ (inj (fun a b h => by simpa using h))]; simp
  have dj : ∀ {s t : Finset TCell}, (∀ c ∈ s, c ∈ t → False) → Disjoint s t :=
    fun h => Finset.disjoint_left.mpr (fun {a} ha hb => h a ha hb)
  simp only [star]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, cA, cB, cC, cD, cE, cF]
  · ring
  all_goals
    apply dj
    intro c hc hc'
    simp only [starA, starB, starC, starD, starE, starF, Finset.mem_union, Finset.mem_image,
      Finset.mem_range] at hc hc'
    aesop (add norm (by omega))

lemma star_polyiamond (k : ℕ) : IsPolyiamond (star k) := by
  have mA : ∀ i ≤ k, ((i : ℤ), (0 : ℤ), (0 : Fin 2)) ∈ star k := fun i hi => by
    simp only [star, starA, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, by omega, rfl⟩))))
  have mB : ∀ i < k, ((i : ℤ), (0 : ℤ), (1 : Fin 2)) ∈ star k := fun i hi => by
    simp only [star, starB, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))
  have mC : ∀ i ≤ k, ((0 : ℤ), -(i : ℤ) - 1, (0 : Fin 2)) ∈ star k := fun i hi => by
    simp only [star, starC, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))
  have mD : ∀ i ≤ k, ((0 : ℤ), -(i : ℤ) - 1, (1 : Fin 2)) ∈ star k := fun i hi => by
    simp only [star, starD, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩))
  have mE : ∀ i < k, (-(i : ℤ) - 1, (i : ℤ) + 1, (0 : Fin 2)) ∈ star k := fun i hi => by
    simp only [star, starE, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  have mF : ∀ i ≤ k, (-(i : ℤ) - 1, (i : ℤ), (1 : Fin 2)) ∈ star k := fun i hi => by
    simp only [star, starF, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨i, by omega, rfl⟩
  have m0 : ((0 : ℤ), (0 : ℤ), (0 : Fin 2)) ∈ star k := by simpa using mA 0 (Nat.zero_le _)
  set G := iamondGraph.induce (star k : Set TCell)
  set o : (star k : Set TCell) := ⟨_, m0⟩
  -- the adjacencies used
  have adj : ∀ {c d : TCell} (hc : c ∈ star k) (hd : d ∈ star k), upDown c d ∨ upDown d c →
      G.Adj ⟨c, hc⟩ ⟨d, hd⟩ := by
    intro c d hc hd h
    rcases h with h | h
    · exact upDown_adj h
    · exact upDown_adj' h
  -- arm 1
  have rA : ∀ i (hi : i ≤ k), G.Reachable o ⟨_, mA i hi⟩ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      refine ((ih (by omega)).trans (adj (mA i (by omega)) (mB i (by omega)) ?_).reachable).trans
        (adj (mB i (by omega)) (mA (i + 1) hi) ?_).reachable
      · left; simp [upDown]
      · right; simp [upDown]
  have rB : ∀ i (hi : i < k), G.Reachable o ⟨_, mB i hi⟩ := fun i hi =>
    (rA i hi.le).trans (adj (mA i hi.le) (mB i hi) (by left; simp [upDown])).reachable
  -- arm 2
  have rD : ∀ i (hi : i ≤ k), G.Reachable o ⟨_, mD i hi⟩ := by
    intro i hi
    induction i with
    | zero => exact (adj m0 (mD 0 hi) (by left; simp [upDown])).reachable
    | succ i ih =>
      refine ((ih (by omega)).trans (adj (mD i (by omega)) (mC i (by omega)) ?_).reachable).trans
        (adj (mC i (by omega)) (mD (i + 1) hi) ?_).reachable
      · right; simp [upDown]
      · left; simp [upDown]; ring
  have rC : ∀ i (hi : i ≤ k), G.Reachable o ⟨_, mC i hi⟩ := fun i hi =>
    (rD i hi).trans (adj (mD i hi) (mC i hi) (by right; simp [upDown])).reachable
  -- arm 3
  have rF : ∀ i (hi : i ≤ k), G.Reachable o ⟨_, mF i hi⟩ := by
    intro i hi
    induction i with
    | zero => exact (adj m0 (mF 0 hi) (by left; simp [upDown])).reachable
    | succ i ih =>
      refine ((ih (by omega)).trans (adj (mF i (by omega)) (mE i (by omega)) ?_).reachable).trans
        (adj (mE i (by omega)) (mF (i + 1) hi) ?_).reachable
      · right; simp [upDown]
      · left; simp [upDown]; ring
  have rE : ∀ i (hi : i < k), G.Reachable o ⟨_, mE i hi⟩ := fun i hi =>
    (rF i hi.le).trans (adj (mF i hi.le) (mE i hi) (by right; simp [upDown])).reachable
  refine ⟨⟨_, m0⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨o, ?_⟩
  rintro ⟨c, hc⟩
  simp only [star, starA, starB, starC, starD, starE, starF, Finset.coe_union, Finset.coe_image,
    Set.mem_union, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hc
  rcases hc with ((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩
  · exact rA i (by omega)
  · exact rB i hi
  · exact rC i (by omega)
  · exact rD i (by omega)
  · exact rE i hi
  · exact rF i (by omega)

/-- The six hull points of the star, with `m = k + 1`. -/
noncomputable def starPt (k : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, -((k : ℝ) + 1))
  | 1 => (1, -((k : ℝ) + 1))
  | 2 => ((k : ℝ) + 1, 0)
  | 3 => ((k : ℝ), 1)
  | 4 => (-(k : ℝ), (k : ℝ) + 1)
  | _ => (-((k : ℝ) + 1), (k : ℝ) + 1)

/-- **The star lower bound for `n = 6k + 4`.** The hull of `S(2k, 2k+2, 2k+1)` has area at least
`(n² + 10n + 4)/12 = 3k² + 9k + 5` cells, that is measure at least half of that. -/
theorem star_hull_ge (k : ℕ) :
    ENNReal.ofReal ((3 * (k : ℝ) ^ 2 + 9 * k + 5) / 2) ≤ volume (convexHull ℝ (tregion (star k))) := by
  have hK : Convex ℝ (convexHull ℝ (tregion (star k))) := convex_convexHull ℝ _
  have mA : ((k : ℤ), (0 : ℤ), (0 : Fin 2)) ∈ star k := by
    simp only [star, starA, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨k, by omega, rfl⟩))))
  have mC : ((0 : ℤ), -(k : ℤ) - 1, (0 : Fin 2)) ∈ star k := by
    simp only [star, starC, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, by omega, rfl⟩)))
  have mF : (-(k : ℤ) - 1, (k : ℤ), (1 : Fin 2)) ∈ star k := by
    simp only [star, starF, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨k, by omega, rfl⟩
  obtain ⟨a1, a2, a3⟩ := up_corners mA
  obtain ⟨c1, c2, _⟩ := up_corners mC
  obtain ⟨_, f2, f3⟩ := down_corners mF
  have hmem : ∀ i ≤ 5, starPt k i ∈ convexHull ℝ (tregion (star k)) := by
    intro i hi
    apply subset_convexHull
    interval_cases i
    · convert c1 using 1; simp [starPt]; ring
    · convert c2 using 1; simp [starPt]; ring
    · convert a2 using 1; simp [starPt]
    · convert a3 using 1; simp [starPt]
    · convert f3 using 1; simp [starPt]
    · convert f2 using 1; simp [starPt]; ring
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdet : ∀ i j, 1 ≤ i → i < j → j ≤ 5 →
      0 ≤ det2 (starPt k i - starPt k 0) (starPt k j - starPt k 0) := by
    intro i j hi hij hj
    have hi4 : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [starPt, det2] <;> nlinarith
  have hne : ∀ i, 1 ≤ i → i ≤ 5 → starPt k i ≠ starPt k 0 := by
    intro i hi hi5
    interval_cases i <;> simp [starPt, Prod.ext_iff] <;> intros <;> linarith
  have hf := fan_le_volume hK (starPt k) 5 hmem hdet hne
  refine le_trans (le_of_eq ?_) hf
  congr 1
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, starPt, det2]
  ring

/-- **Steffanová's Theorem 12 is false for every `n ≡ 4 (mod 6)`.** For each such `n` there is a
polyiamond with `n` cells whose hull has area (in cells, twice the lattice measure) strictly
larger than `(n² + 10n + 1)/12`. -/
theorem steffanova_false (n : ℕ) (hn : n % 6 = 4) :
    ∃ S : Finset TCell, IsPolyiamond S ∧ S.card = n ∧
      ENNReal.ofReal (((n : ℝ) ^ 2 + 10 * n + 1) / 12 / 2) < volume (convexHull ℝ (tregion S)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 4 := ⟨n / 6, by omega⟩
  refine ⟨star k, star_polyiamond k, star_card k, lt_of_lt_of_le ?_ (star_hull_ge k)⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  push_cast
  nlinarith

/-- **The integer parts.** `⌊(n² + 10n + 1)/12⌋ < ⌊(n² + 10n + 4)/12⌋` exactly when `n ≡ 4 (mod 6)`;
otherwise the two integer parts agree. -/
theorem steffanova_floor (n : ℕ) :
    (n ^ 2 + 10 * n + 1) / 12 < (n ^ 2 + 10 * n + 4) / 12 ↔ n % 6 = 4 := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 6 ∧ n = 6 * k + j := ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod n 6).symm⟩
  have e1 : (6 * k + j) ^ 2 + 10 * (6 * k + j) + 1 = 12 * (3 * k ^ 2 + k * j + 5 * k) + (j ^ 2 + 10 * j + 1) := by ring
  have e4 : (6 * k + j) ^ 2 + 10 * (6 * k + j) + 4 = 12 * (3 * k ^ 2 + k * j + 5 * k) + (j ^ 2 + 10 * j + 4) := by ring
  rw [e1, e4]
  interval_cases j <;> omega

end DiscreteGeometry
