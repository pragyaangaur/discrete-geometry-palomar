module

public import DiscreteGeometry.Plane.Triangle

@[expose] public section

/-!
# Item 22: the polyomino bound of Bezdek, Braß and Harborth

**Theorem (Bezdek, Braß and Harborth 1994; Theorem 1 of Source, Part I, for `d = 2`).** The convex
hull of an edge-to-edge connected system of `n` unit squares has area at most
`n + ½ ⌊(n-1)/2⌋ ⌊n/2⌋`.

Model. A cell is a closed unit square `[a, a+1] × [b, b+1]` with `(a, b) ∈ ℤ × ℤ`, and two cells
are edge-adjacent when their corners differ by a unit coordinate vector. A polyomino is a finite
nonempty set of cells that is connected in this adjacency graph. Area is Lebesgue measure on
`ℝ × ℝ`.

Proof. Choose a spanning tree with `H` horizontal and `V` vertical edges, `H + V = n - 1`. The
tree bound of `HullPlane.Growth.volume_hull_le` gives `area(conv C) ≤ HV/2` for the set `C` of
lower left corners, the coordinate ranges of `C` are at most `H` and `V`, and Lemma B
(`HullPlane.volume_hull_region_le`) adds `H + V + 1 = n`. Finally `HV ≤ ⌊(n-1)/2⌋ ⌊n/2⌋`.
-/

namespace DiscreteGeometry

open HullPlane MeasureTheory Set Finset

/-- Edge adjacency of unit squares: the lower left corners differ by a unit coordinate vector. -/
def squareGraph : SimpleGraph (ℤ × ℤ) where
  Adj x y := |x.1 - y.1| + |x.2 - y.2| = 1
  symm := ⟨fun x y (h : |x.1 - y.1| + |x.2 - y.2| = 1) => by
    show |y.1 - x.1| + |y.2 - x.2| = 1
    rw [abs_sub_comm y.1, abs_sub_comm y.2]; exact h⟩
  loopless := ⟨fun x (h : |x.1 - x.1| + |x.2 - x.2| = 1) => by simp at h⟩

/-- A polyomino: a finite nonempty edge-connected set of cells. -/
def IsPolyomino (S : Finset (ℤ × ℤ)) : Prop :=
  S.Nonempty ∧ (squareGraph.induce (S : Set (ℤ × ℤ))).Connected

lemma square_step {x y : ℤ × ℤ} (h : squareGraph.Adj x y) :
    |(y - x).1| + |(y - x).2| = 1 := by
  have h' : |x.1 - y.1| + |x.2 - y.2| = 1 := h
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [abs_sub_comm y.1, abs_sub_comm y.2]; exact h'

/-- For two unit coordinate steps, `|det(e, e')| = |e₁||e'₂| + |e₂||e'₁|`. -/
lemma abs_idet_square {e e' : ℤ × ℤ} (he : |e.1| + |e.2| = 1) (he' : |e'.1| + |e'.2| = 1) :
    |idet e e'| = |e.1| * |e'.2| + |e.2| * |e'.1| := by
  have k : ∀ z : ℤ, |z| + 0 ≤ 1 → z = 0 ∨ z = 1 ∨ z = -1 := fun z hz => by
    rcases abs_cases z with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have a1 := k e.1 (by linarith [abs_nonneg e.2])
  have a2 := k e.2 (by linarith [abs_nonneg e.1])
  have b1 := k e'.1 (by linarith [abs_nonneg e'.2])
  have b2 := k e'.2 (by linarith [abs_nonneg e'.1])
  unfold idet
  rcases a1 with h1 | h1 | h1 <;> rcases a2 with h2 | h2 | h2 <;>
    rcases b1 with h3 | h3 | h3 <;> rcases b2 with h4 | h4 | h4 <;>
    simp_all

namespace SquareGrowth

variable {S : Finset (ℤ × ℤ)} (g : Growth squareGraph S)

lemma e_unit {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ g.s) : |(g.e i).1| + |(g.e i).2| = 1 :=
  square_step (g.adj i h1 h2)

/-- Number of horizontal edges among `1..j`, as `∑ |e₁|`. -/
def H (j : ℕ) : ℤ := ∑ i ∈ Icc 1 j, |(g.e i).1|

/-- Number of vertical edges among `1..j`, as `∑ |e₂|`. -/
def V (j : ℕ) : ℤ := ∑ i ∈ Icc 1 j, |(g.e i).2|

lemma sum_succ (f : ℕ → ℤ) (j : ℕ) : ∑ i ∈ Icc 1 (j + 1), f i = ∑ i ∈ Icc 1 j, f i + f (j + 1) := by
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp), add_comm]

lemma pairSum_eq (j : ℕ) (hj : j ≤ g.s) : g.pairSum j = H g j * V g j := by
  induction j with
  | zero => simp [Growth.pairSum, H, V]
  | succ j ih =>
    rw [g.pairSum_succ, ih (by omega)]
    have he := e_unit g (i := j + 1) (by omega) hj
    have hsum : ∑ i ∈ Icc 1 j, |idet (g.e (j + 1)) (g.e i)|
        = |(g.e (j + 1)).1| * V g j + |(g.e (j + 1)).2| * H g j := by
      rw [H, V, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      exact abs_idet_square he (e_unit g hi.1 (by omega))
    have hH : H g (j + 1) = H g j + |(g.e (j + 1)).1| := sum_succ _ j
    have hV : V g (j + 1) = V g j + |(g.e (j + 1)).2| := sum_succ _ j
    rw [hsum, hH, hV]
    have h0 : |(g.e (j + 1)).1| * |(g.e (j + 1)).2| = 0 := by
      rcases (by
        rcases abs_cases (g.e (j + 1)).1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases (g.e (j + 1)).2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega :
          (g.e (j + 1)).1 = 0 ∨ (g.e (j + 1)).2 = 0) with h | h <;> simp [h]
    linear_combination -h0

lemma H_add_V : H g g.s + V g g.s = g.s := by
  rw [H, V, ← sum_add_distrib]
  rw [sum_congr rfl fun i hi => e_unit g (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2]
  simp

end SquareGrowth

/-- The arithmetic step: with `H + V = n - 1`, `HV/2 + n ≤ n + ½ ⌊(n-1)/2⌋ ⌊n/2⌋`. -/
lemma square_arith (H V : ℕ) : H * V ≤ ((H + V) / 2) * ((H + V + 1) / 2) := by
  rcases Nat.even_or_odd (H + V) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h1 : (H + V) / 2 = q := by omega
    have h2 : (H + V + 1) / 2 = q := by omega
    rw [h1, h2]
    have : (H : ℤ) + V = 2 * q := by exact_mod_cast (by omega : H + V = 2 * q)
    have : (H : ℤ) * V ≤ q * q := by nlinarith [sq_nonneg ((H : ℤ) - V)]
    exact_mod_cast this
  · have h1 : (H + V) / 2 = q := by omega
    have h2 : (H + V + 1) / 2 = q + 1 := by omega
    rw [h1, h2]
    have : (H : ℤ) + V = 2 * q + 1 := by exact_mod_cast hq
    have : (H : ℤ) * V ≤ q * (q + 1) := by
      have hd : ((H : ℤ) - V) ^ 2 ≥ 1 := by
        have : (H : ℤ) - V ≠ 0 := by omega
        have := Int.one_le_abs this
        nlinarith [sq_abs ((H : ℤ) - V)]
      nlinarith
    exact_mod_cast this

/-- **Bezdek, Braß and Harborth.** A polyomino with `n` cells has convex hull of area at most
`n + ½ ⌊(n-1)/2⌋ ⌊n/2⌋`. -/
theorem polyomino_hull_le (S : Finset (ℤ × ℤ)) (hS : IsPolyomino S) :
    volume (convexHull ℝ (region S))
      ≤ ENNReal.ofReal ((S.card : ℝ) + (((S.card - 1) / 2 * (S.card / 2) : ℕ) : ℝ) / 2) := by
  obtain ⟨g⟩ := exists_growth hS.1 hS.2
  obtain ⟨xlo, xhi, hxw, hx⟩ := g.range_le_all (fun c => c.1) (fun a b => rfl)
  obtain ⟨ylo, yhi, hyw, hy⟩ := g.range_le_all (fun c => c.2) (fun a b => rfl)
  have hreg := volume_hull_region_le S hx hy
  have htree := g.volume_hull_le
  rw [SquareGrowth.pairSum_eq g g.s le_rfl] at htree
  have hHV := SquareGrowth.H_add_V g
  have hH0 : 0 ≤ SquareGrowth.H g g.s := sum_nonneg fun _ _ => abs_nonneg _
  have hV0 : 0 ≤ SquareGrowth.V g g.s := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (h : ℤ) = SquareGrowth.H g g.s := ⟨_, Int.toNat_of_nonneg hH0⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = SquareGrowth.V g g.s := ⟨_, Int.toNat_of_nonneg hV0⟩
  have hcard : S.card = h + v + 1 := by
    have := g.card_eq; omega
  have hxw' : xhi - xlo ≤ (h : ℤ) := by rw [hh]; exact hxw
  have hyw' : yhi - ylo ≤ (v : ℤ) := by rw [hv]; exact hyw
  have hx0 : xlo ≤ xhi := by
    obtain ⟨c, hc⟩ := hS.1; exact (hx c hc).1.trans (hx c hc).2
  have hy0 : ylo ≤ yhi := by
    obtain ⟨c, hc⟩ := hS.1; exact (hy c hc).1.trans (hy c hc).2
  have ar := square_arith h v
  refine hreg.trans ?_
  refine (add_le_add (add_le_add htree le_rfl) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by rw [← hh, ← hv]; positivity) (by exact_mod_cast sub_nonneg.mpr hy0),
    ← ENNReal.ofReal_add (by rw [← hh, ← hv]; positivity) (by
      have : (0 : ℝ) ≤ ((xhi - xlo : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hx0
      linarith)]
  apply ENNReal.ofReal_le_ofReal
  rw [← hh, ← hv, hcard]
  have e1 : (h + v + 1 - 1) / 2 = (h + v) / 2 := by omega
  rw [e1]
  have ar' : ((h * v : ℕ) : ℝ) ≤ (((h + v) / 2 * ((h + v + 1) / 2) : ℕ) : ℝ) := by exact_mod_cast ar
  have hxw'' : ((xhi - xlo : ℤ) : ℝ) ≤ h := by exact_mod_cast hxw'
  have hyw'' : ((yhi - ylo : ℤ) : ℝ) ≤ v := by exact_mod_cast hyw'
  push_cast at ar' hxw'' hyw'' ⊢
  linarith

end DiscreteGeometry

namespace DiscreteGeometry

open HullPlane MeasureTheory Set Finset

/-- The L-shaped polyomino: a horizontal arm `(0,0), …, (h,0)` and a vertical arm
`(0,1), …, (0,v)`. -/
def lShape (h v : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (h + 1)).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))
    ∪ (Finset.Icc 1 v).image (fun j : ℕ => ((0 : ℤ), (j : ℤ)))

lemma lShape_card (h v : ℕ) : (lShape h v).card = h + v + 1 := by
  rw [lShape, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (by
      intro a b hab; simpa using hab), Finset.card_image_of_injective _ (by
      intro a b hab; simpa using hab)]
  · simp; omega
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, hji⟩ := hq
    simp only [Prod.mk.injEq] at hji
    omega

lemma lShape_mem_h {h v i : ℕ} (hi : i ≤ h) : ((i : ℤ), (0 : ℤ)) ∈ lShape h v := by
  simp only [lShape, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl ⟨i, by omega, rfl⟩

lemma lShape_mem_v {h v j : ℕ} (hj : j ≤ v) : ((0 : ℤ), (j : ℤ)) ∈ lShape h v := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using lShape_mem_h (h := h) (v := v) (i := 0) (Nat.zero_le _)
  simp only [lShape, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  exact Or.inr ⟨j, ⟨hj0, hj⟩, rfl⟩

lemma lShape_polyomino (h v : ℕ) : IsPolyomino (lShape h v) := by
  refine ⟨⟨_, lShape_mem_h (v := v) (Nat.zero_le h)⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(((0 : ℕ) : ℤ), (0 : ℤ)), lShape_mem_h (v := v) (Nat.zero_le h)⟩, ?_⟩
  -- every cell is reachable from the corner cell
  have hor : ∀ i (hi : i ≤ h), (squareGraph.induce (lShape h v : Set (ℤ × ℤ))).Reachable
      ⟨(((0 : ℕ) : ℤ), 0), lShape_mem_h (v := v) (Nat.zero_le h)⟩
      ⟨((i : ℤ), 0), lShape_mem_h hi⟩ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show |((i : ℤ)) - ((i + 1 : ℕ) : ℤ)| + |(0 : ℤ) - 0| = 1
      push_cast; simp
  have ver : ∀ j (hj : j ≤ v), (squareGraph.induce (lShape h v : Set (ℤ × ℤ))).Reachable
      ⟨(((0 : ℕ) : ℤ), 0), lShape_mem_h (v := v) (Nat.zero_le h)⟩
      ⟨((0 : ℤ), (j : ℤ)), lShape_mem_v hj⟩ := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show |(0 : ℤ) - 0| + |((j : ℤ)) - ((j + 1 : ℕ) : ℤ)| = 1
      push_cast; simp
  rintro ⟨p, hp⟩
  simp only [lShape, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.coe_range, Set.mem_Iio, Finset.coe_Icc, Set.mem_Icc] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact hor i (by omega)
  · exact ver j hj.2

lemma mem_region {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ S) {p : ℝ × ℝ}
    (h1 : (c.1 : ℝ) ≤ p.1 ∧ p.1 ≤ c.1 + 1) (h2 : (c.2 : ℝ) ≤ p.2 ∧ p.2 ≤ c.2 + 1) :
    p ∈ region S := by
  simp only [region, Set.mem_iUnion]
  exact ⟨c, hc, ⟨h1, h2⟩⟩

/-- The L-shape with arms `h` and `v` has hull area at least `h + v + 1 + hv/2`. -/
theorem lShape_hull_ge (h v : ℕ) :
    ENNReal.ofReal (((h + v + 1 : ℕ) : ℝ) + ((h * v : ℕ) : ℝ) / 2)
      ≤ volume (convexHull ℝ (region (lShape h v))) := by
  set K := convexHull ℝ (region (lShape h v))
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have mem : ∀ p ∈ region (lShape h v), p ∈ K := fun p hp => subset_convexHull ℝ _ hp
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have p0 : ((0 : ℝ), (0 : ℝ)) ∈ K := mem _ (mem_region (lShape_mem_h (v := v) (Nat.zero_le h))
    (by simp) (by simp))
  have p1 : ((h : ℝ) + 1, (0 : ℝ)) ∈ K := mem _ (mem_region (lShape_mem_h (v := v) le_rfl)
    (by simp) (by simp))
  have p2 : ((h : ℝ) + 1, (1 : ℝ)) ∈ K := mem _ (mem_region (lShape_mem_h (v := v) le_rfl)
    (by simp) (by simp))
  have p3 : ((1 : ℝ), (v : ℝ) + 1) ∈ K := mem _ (mem_region (lShape_mem_v (h := h) le_rfl)
    (by simp) (by simp))
  have p4 : ((0 : ℝ), (v : ℝ) + 1) ∈ K := mem _ (mem_region (lShape_mem_v (h := h) le_rfl)
    (by simp) (by simp))
  set A := tri (0, 0) ((h : ℝ) + 1, 0) ((h : ℝ) + 1, 1)
  set B := tri (0, 0) ((h : ℝ) + 1, 1) (1, (v : ℝ) + 1)
  set C := tri (0, 0) (1, (v : ℝ) + 1) (0, (v : ℝ) + 1)
  have hsub : A ∪ B ∪ C ⊆ K :=
    Set.union_subset (Set.union_subset (tri_subset hK p0 p1 p2) (tri_subset hK p0 p2 p3))
      (tri_subset hK p0 p3 p4)
  have hAge := tri_halfplane_ge (α := 1) (β := -((h : ℝ) + 1)) (γ := 0)
    (a := (0, 0)) (b := ((h : ℝ) + 1, 0)) (c := ((h : ℝ) + 1, 1)) (by simp) (by simp; linarith)
    (by simp)
  have hBle := tri_halfplane_le (α := 1) (β := -((h : ℝ) + 1)) (γ := 0)
    (a := (0, 0)) (b := ((h : ℝ) + 1, 1)) (c := (1, (v : ℝ) + 1)) (by simp) (by simp)
    (by simp; nlinarith)
  have hCle := tri_halfplane_le (α := 1) (β := -((h : ℝ) + 1)) (γ := 0)
    (a := (0, 0)) (b := (1, (v : ℝ) + 1)) (c := (0, (v : ℝ) + 1)) (by simp) (by simp; nlinarith)
    (by simp; nlinarith)
  have hBge := tri_halfplane_ge (α := (v : ℝ) + 1) (β := -1) (γ := 0)
    (a := (0, 0)) (b := ((h : ℝ) + 1, 1)) (c := (1, (v : ℝ) + 1)) (by simp) (by simp; nlinarith)
    (by simp)
  have hCle' := tri_halfplane_le (α := (v : ℝ) + 1) (β := -1) (γ := 0)
    (a := (0, 0)) (b := (1, (v : ℝ) + 1)) (c := (0, (v : ℝ) + 1)) (by simp) (by simp)
    (by simp; linarith)
  have nz : (1 : ℝ) ≠ 0 ∨ -((h : ℝ) + 1) ≠ 0 := Or.inl one_ne_zero
  have nz' : (v : ℝ) + 1 ≠ 0 ∨ (-1 : ℝ) ≠ 0 := Or.inr (by norm_num)
  have hAB : volume (A ∩ B) = 0 := by
    rw [Set.inter_comm]; exact volume_inter_halfplanes nz hBle hAge
  have hAC : volume (A ∩ C) = 0 := by
    rw [Set.inter_comm]; exact volume_inter_halfplanes nz hCle hAge
  have hBC : volume (B ∩ C) = 0 := by
    rw [Set.inter_comm]; exact volume_inter_halfplanes nz' hCle' hBge
  have hU := volume_union3 (measurableSet_tri _ _ _) (measurableSet_tri _ _ _) hAB hAC hBC
  rw [volume_tri, volume_tri, volume_tri] at hU
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [hU, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [det2, Prod.fst_sub, Prod.snd_sub, sub_zero]
  rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
  push_cast
  ring

/-- **Bezdek, Braß and Harborth, attainment.** For every `n ≥ 1` some polyomino with `n` cells has
hull area exactly `n + ½ ⌊(n-1)/2⌋ ⌊n/2⌋`, so this is the maximum. -/
theorem polyomino_hull_max_attained (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset (ℤ × ℤ), IsPolyomino S ∧ S.card = n ∧
      volume (convexHull ℝ (region S))
        = ENNReal.ofReal ((n : ℝ) + (((n - 1) / 2 * (n / 2) : ℕ) : ℝ) / 2) := by
  refine ⟨lShape ((n - 1) / 2) (n / 2), lShape_polyomino _ _, ?_, ?_⟩
  · rw [lShape_card]; omega
  · have hc : (lShape ((n - 1) / 2) (n / 2)).card = n := by rw [lShape_card]; omega
    apply le_antisymm
    · have := polyomino_hull_le _ (lShape_polyomino ((n - 1) / 2) (n / 2))
      rwa [hc] at this
    · have := lShape_hull_ge ((n - 1) / 2) (n / 2)
      have e : (n - 1) / 2 + n / 2 + 1 = n := by omega
      rwa [e] at this

end DiscreteGeometry
