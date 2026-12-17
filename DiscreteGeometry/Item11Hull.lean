module

public import DiscreteGeometry.Item22
public import DiscreteGeometry.Plane.Fan

@[expose] public section

/-!
# Item 11: the reflex-corner bound for polyominoes without holes

**Theorem.** Let `P` be a finite union of `n` distinct closed lattice unit squares in the plane
such that `ℝ² \ P` is connected. Let `r` be the number of lattice points `v` such that exactly
three of the four cells with corner `v` belong to `P`. Then `area(conv P) ≥ n + r/2`.

Model. Cells are indexed by their lower left corners `S : Finset (ℤ × ℤ)` and `P = region S`.
The four cells with corner `v` are `v - (1,1), v - (1,0), v - (0,1), v` (`cellsAt v`).
`reflexPts S` is the finite set of lattice points `v` with exactly three of these in `S`
(`mem_reflexPts` shows it contains every such point). The hole-free hypothesis is
`IsPreconnected (region S)ᶜ`, which is implied by connectedness of the complement, so the theorem
below is at least as strong as the statement. Connectivity of `P` is not assumed.
-/

namespace DiscreteGeometry

open HullPlane MeasureTheory

/-- The four cells with corner `v`. -/
def cellsAt (v : ℤ × ℤ) : Finset (ℤ × ℤ) := {v - (1, 1), v - (1, 0), v - (0, 1), v}

/-- The four corners of the cell `d`. -/
def cornersOf (d : ℤ × ℤ) : Finset (ℤ × ℤ) := {d, d + (1, 0), d + (0, 1), d + (1, 1)}

/-- `v` is a reflex point: exactly three of the four cells with corner `v` are in `S`. -/
def IsReflexPt (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : Prop := ((cellsAt v).filter (· ∈ S)).card = 3

instance (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : Decidable (IsReflexPt S v) := by
  unfold IsReflexPt; infer_instance

/-- The reflex points, as a finite set. -/
def reflexPts (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S.biUnion cornersOf).filter (IsReflexPt S)

lemma card_cellsAt (v : ℤ × ℤ) : (cellsAt v).card = 4 := by
  unfold cellsAt
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]

lemma mem_cellsAt {v d : ℤ × ℤ} :
    d ∈ cellsAt v ↔ d = v - (1, 1) ∨ d = v - (1, 0) ∨ d = v - (0, 1) ∨ d = v := by
  simp [cellsAt]

/-- `reflexPts S` is exactly the set of reflex points. -/
lemma mem_reflexPts {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ} : v ∈ reflexPts S ↔ IsReflexPt S v := by
  unfold reflexPts
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨d, hd⟩ : ((cellsAt v).filter (· ∈ S)).Nonempty := by
    rw [← Finset.card_pos]; unfold IsReflexPt at h; omega
  rw [Finset.mem_filter] at hd
  rw [Finset.mem_biUnion]
  refine ⟨d, hd.2, ?_⟩
  rcases mem_cellsAt.mp hd.1 with rfl | rfl | rfl | rfl <;> simp [cornersOf]

/-! ### Cells: area one, null pairwise intersections -/

lemma volume_cell (d : ℤ × ℤ) : volume (cell d) = 1 := by
  rw [cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; simp

lemma measurableSet_cell (d : ℤ × ℤ) : MeasurableSet (cell d) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma volume_cell_inter {d d' : ℤ × ℤ} (h : d ≠ d') : volume (cell d ∩ cell d') = 0 := by
  have key : ∀ d d' : ℤ × ℤ, d.1 < d'.1 → volume (cell d ∩ cell d') = 0 := by
    intro d d' hlt
    have hle : (d.1 : ℝ) + 1 ≤ d'.1 := by exact_mod_cast hlt
    refine volume_inter_halfplanes (a := 1) (b := 0) (c := (d.1 : ℝ) + 1) (Or.inl one_ne_zero)
      (fun p hp => by simp only [cell, Set.mem_prod, Set.mem_Icc] at hp; linarith [hp.1.2])
      (fun p hp => by simp only [cell, Set.mem_prod, Set.mem_Icc] at hp; linarith [hp.1.1])
  have key2 : ∀ d d' : ℤ × ℤ, d.2 < d'.2 → volume (cell d ∩ cell d') = 0 := by
    intro d d' hlt
    have hle : (d.2 : ℝ) + 1 ≤ d'.2 := by exact_mod_cast hlt
    refine volume_inter_halfplanes (a := 0) (b := 1) (c := (d.2 : ℝ) + 1) (Or.inr one_ne_zero)
      (fun p hp => by simp only [cell, Set.mem_prod, Set.mem_Icc] at hp; linarith [hp.2.2])
      (fun p hp => by simp only [cell, Set.mem_prod, Set.mem_Icc] at hp; linarith [hp.2.1])
  rcases lt_trichotomy d.1 d'.1 with h1 | h1 | h1
  · exact key d d' h1
  · rcases lt_trichotomy d.2 d'.2 with h2 | h2 | h2
    · exact key2 d d' h2
    · exact absurd (Prod.ext h1 h2) h
    · rw [Set.inter_comm]; exact key2 d' d h2
  · rw [Set.inter_comm]; exact key d' d h1

/-! ### The hole-free claim -/

/-- If the complement of `P` is preconnected, no missing cell has all four edge neighbours in `S`. -/
lemma not_surrounded {S : Finset (ℤ × ℤ)} (hS : IsPreconnected (region S)ᶜ) {c : ℤ × ℤ}
    (hc : c ∉ S) :
    ¬ (c - (1, 0) ∈ S ∧ c + (1, 0) ∈ S ∧ c - (0, 1) ∈ S ∧ c + (0, 1) ∈ S) := by
  rintro ⟨hL, hR, hB, hT⟩
  set a : ℝ := (c.1 : ℝ)
  set b : ℝ := (c.2 : ℝ)
  set U : Set (ℝ × ℝ) := Set.Ioo a (a + 1) ×ˢ Set.Ioo b (b + 1)
  set V : Set (ℝ × ℝ) := (cell c)ᶜ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hV : IsOpen V := (isClosed_Icc.prod isClosed_Icc).isOpen_compl
  have hcov : (region S)ᶜ ⊆ U ∪ V := by
    intro p hp
    by_contra hpq
    simp only [Set.mem_union, not_or, U, V, Set.mem_compl_iff, not_not, Set.mem_prod,
      Set.mem_Ioo, cell, Set.mem_Icc] at hpq
    obtain ⟨hpU, ⟨h1, h2⟩, h3, h4⟩ := hpq
    apply hp
    by_cases e1 : p.1 = a
    · exact mem_region hL (by simp [a] at e1 ⊢; constructor <;> linarith) (by simp; constructor <;> linarith)
    by_cases e2 : p.1 = a + 1
    · exact mem_region hR (by simp [a] at e2 ⊢; constructor <;> linarith) (by simp; constructor <;> linarith)
    by_cases e3 : p.2 = b
    · exact mem_region hB (by simp; constructor <;> linarith) (by simp [b] at e3 ⊢; constructor <;> linarith)
    by_cases e4 : p.2 = b + 1
    · exact mem_region hT (by simp; constructor <;> linarith) (by simp [b] at e4 ⊢; constructor <;> linarith)
    exact absurd ⟨⟨lt_of_le_of_ne h1 (Ne.symm e1), lt_of_le_of_ne h2 e2⟩,
      ⟨lt_of_le_of_ne h3 (Ne.symm e3), lt_of_le_of_ne h4 e4⟩⟩ hpU
  have hcU : ((region S)ᶜ ∩ U).Nonempty := by
    refine ⟨(a + 1/2, b + 1/2), ?_, ⟨by constructor <;> linarith, by constructor <;> linarith⟩⟩
    intro hp
    simp only [region, Set.mem_iUnion, cell, Set.mem_prod, Set.mem_Icc] at hp
    obtain ⟨d, hd, ⟨h1, h2⟩, h3, h4⟩ := hp
    have e1 : d.1 = c.1 := by
      have : (d.1 : ℝ) < c.1 + 1 := by simp [a] at h1; linarith
      have : (c.1 : ℝ) < d.1 + 1 := by simp [a] at h2; linarith
      have : d.1 < c.1 + 1 := by exact_mod_cast (by assumption : (d.1 : ℝ) < c.1 + 1)
      have : c.1 < d.1 + 1 := by exact_mod_cast (by assumption : (c.1 : ℝ) < d.1 + 1)
      omega
    have e2 : d.2 = c.2 := by
      have : (d.2 : ℝ) < c.2 + 1 := by simp [b] at h3; linarith
      have : (c.2 : ℝ) < d.2 + 1 := by simp [b] at h4; linarith
      have : d.2 < c.2 + 1 := by exact_mod_cast (by assumption : (d.2 : ℝ) < c.2 + 1)
      have : c.2 < d.2 + 1 := by exact_mod_cast (by assumption : (c.2 : ℝ) < d.2 + 1)
      omega
    exact hc (by rw [← Prod.ext e1 e2]; exact hd)
  have hcV : ((region S)ᶜ ∩ V).Nonempty := by
    have hcomp : IsCompact (region S ∪ cell c) := by
      refine IsCompact.union ?_ (isCompact_Icc.prod isCompact_Icc)
      exact S.finite_toSet.isCompact_biUnion fun d _ => isCompact_Icc.prod isCompact_Icc
    obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).mp hcomp.ne_univ
    simp only [Set.mem_union, not_or] at hp
    exact ⟨p, hp.1, hp.2⟩
  obtain ⟨p, -, hpU, hpV⟩ := hS U V hU hV hcov hcU hcV
  apply hpV
  simp only [U, Set.mem_prod, Set.mem_Ioo] at hpU
  simp only [cell, Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨hpU.1.1.le, hpU.1.2.le⟩, hpU.2.1.le, hpU.2.2.le⟩

/-! ### The local bound at one missing cell -/

/-- Three or four points as a sequence. -/
def pts4 (p0 p1 p2 p3 : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | _ => p3

lemma tri_lower {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {p0 p1 p2 : ℝ × ℝ} (h0 : p0 ∈ K)
    (h1 : p1 ∈ K) (h2 : p2 ∈ K) (hd : det2 (p1 - p0) (p2 - p0) = 1) :
    ENNReal.ofReal (1 / 2) ≤ volume K := by
  have n1 : p1 ≠ p0 := by intro h; rw [h, sub_self] at hd; simp [det2] at hd
  have n2 : p2 ≠ p0 := by intro h; rw [h, sub_self] at hd; simp [det2] at hd
  have := fan_le_volume hK (pts4 p0 p1 p2 p2) 2
    (by intro i hi; interval_cases i <;> simpa [pts4])
    (by intro i j hi hij hj; have : i ≤ 1 := by omega
        interval_cases i; interval_cases j; simp [pts4, hd])
    (by intro i hi hi2; interval_cases i <;> simpa [pts4])
  simpa [pts4, hd] using this

lemma sq_lower {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {a b : ℝ} (h0 : (a, b) ∈ K)
    (h1 : (a + 1, b) ∈ K) (h2 : (a + 1, b + 1) ∈ K) (h3 : (a, b + 1) ∈ K) :
    ENNReal.ofReal 1 ≤ volume K := by
  have := fan_le_volume hK (pts4 (a, b) (a + 1, b) (a + 1, b + 1) (a, b + 1)) 3
    (by intro i hi; interval_cases i <;> simpa [pts4])
    (by intro i j hi hij hj; have : i ≤ 2 := by omega
        interval_cases i <;> interval_cases j <;> simp [pts4, det2])
    (by intro i hi hi3; interval_cases i <;> simp [pts4, Prod.ext_iff])
  convert this using 2
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, det2, pts4]

/-- The local bound: a missing cell `c` meets `conv P` in area at least half the number of its
counted corners. The corner predicates only need to imply the stated edge neighbours. -/
lemma local_bound (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (k00 k10 k01 k11 : Prop)
    [Decidable k00] [Decidable k10] [Decidable k01] [Decidable k11]
    (h00 : k00 → c - (1, 0) ∈ S ∧ c - (0, 1) ∈ S) (h10 : k10 → c - (0, 1) ∈ S ∧ c + (1, 0) ∈ S)
    (h01 : k01 → c - (1, 0) ∈ S ∧ c + (0, 1) ∈ S) (h11 : k11 → c + (0, 1) ∈ S ∧ c + (1, 0) ∈ S)
    (hole : ¬ (c - (1, 0) ∈ S ∧ c + (1, 0) ∈ S ∧ c - (0, 1) ∈ S ∧ c + (0, 1) ∈ S)) :
    ENNReal.ofReal ((((if k00 then 1 else 0) + (if k10 then 1 else 0) + (if k01 then 1 else 0)
      + (if k11 then 1 else 0) : ℕ) : ℝ) / 2)
      ≤ volume (cell c ∩ convexHull ℝ (region S)) := by
  set K := cell c ∩ convexHull ℝ (region S)
  have hK : Convex ℝ K := ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_convexHull ℝ _)
  set a : ℝ := (c.1 : ℝ)
  set b : ℝ := (c.2 : ℝ)
  have inK : ∀ {d : ℤ × ℤ} {q : ℝ × ℝ}, d ∈ S → (d.1 : ℝ) ≤ q.1 → q.1 ≤ d.1 + 1 →
      (d.2 : ℝ) ≤ q.2 → q.2 ≤ d.2 + 1 → a ≤ q.1 → q.1 ≤ a + 1 → b ≤ q.2 → q.2 ≤ b + 1 →
      q ∈ K := by
    intro d q hd h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨⟨⟨h5, h6⟩, h7, h8⟩, subset_convexHull ℝ _ (mem_region hd ⟨h1, h2⟩ ⟨h3, h4⟩)⟩
  -- the four corners of `c` from the four edge neighbours
  have cL : c - (1, 0) ∈ S → (a, b) ∈ K ∧ (a, b + 1) ∈ K := fun h =>
    ⟨inK h (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b]) (by simp) (by simp) (by simp)
      (by simp), inK h (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b]) (by simp) (by simp)
      (by simp) (by simp)⟩
  have cR : c + (1, 0) ∈ S → (a + 1, b) ∈ K ∧ (a + 1, b + 1) ∈ K := fun h =>
    ⟨inK h (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b]) (by simp) (by simp) (by simp)
      (by simp), inK h (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b]) (by simp) (by simp)
      (by simp) (by simp)⟩
  have cB : c - (0, 1) ∈ S → (a, b) ∈ K ∧ (a + 1, b) ∈ K := fun h =>
    ⟨inK h (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b]) (by simp) (by simp) (by simp)
      (by simp), inK h (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b]) (by simp) (by simp)
      (by simp) (by simp)⟩
  have cT : c + (0, 1) ∈ S → (a, b + 1) ∈ K ∧ (a + 1, b + 1) ∈ K := fun h =>
    ⟨inK h (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b]) (by simp) (by simp) (by simp)
      (by simp), inK h (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b]) (by simp) (by simp)
      (by simp) (by simp)⟩
  have half : ∀ {p0 p1 p2 : ℝ × ℝ}, p0 ∈ K → p1 ∈ K → p2 ∈ K → det2 (p1 - p0) (p2 - p0) = 1 →
      ENNReal.ofReal ((1 : ℝ) / 2) ≤ volume K := fun h0 h1 h2 hd => tri_lower hK h0 h1 h2 hd
  by_cases a00 : k00 <;> by_cases a10 : k10 <;> by_cases a01 : k01 <;> by_cases a11 : k11 <;>
    simp only [a00, a10, a01, a11, ite_true, ite_false]
  -- opposite corners force a hole
  all_goals first
    | (exfalso; exact hole ⟨(h00 a00).1, (h11 a11).2, (h00 a00).2, (h11 a11).1⟩)
    | (exfalso; exact hole ⟨(h01 a01).1, (h10 a10).2, (h10 a10).1, (h01 a01).2⟩)
    | skip
  all_goals first
    | (simp; done)
    | (have := h11 a11
       simpa using half (cT this.1).2 (cT this.1).1 (cR this.2).1 (by simp [det2]))
    | (have := h01 a01
       simpa using half (cL this.1).2 (cL this.1).1 (cT this.2).2 (by simp [det2]))
    | (have := h10 a10
       simpa using half (cB this.1).2 (cR this.2).2 (cB this.1).1 (by simp [det2]))
    | (have := h00 a00
       simpa using half (cL this.1).1 (cB this.2).2 (cL this.1).2 (by simp [det2]))
    | (have := h01 a01; have h' := h11 a11
       simpa using sq_lower hK (cL this.1).1 (cR h'.2).1 (cT h'.1).2 (cT h'.1).1)
    | (have := h10 a10; have h' := h11 a11
       simpa using sq_lower hK (cB this.1).1 (cB this.1).2 (cR this.2).2 (cT h'.1).1)
    | (have := h00 a00; have h' := h01 a01
       simpa using sq_lower hK (cL this.1).1 (cB this.2).2 (cT h'.2).2 (cL this.1).2)
    | (have := h00 a00; have h' := h10 a10
       simpa using sq_lower hK (cL this.1).1 (cB this.2).2 (cR h'.2).2 (cL this.1).2)

/-! ### Assembling the bound -/

/-- The corner `c + δ` of the missing cell `c` is counted: the other three cells at it are in `S`. -/
def kpred (S : Finset (ℤ × ℤ)) (c δ : ℤ × ℤ) : Prop := ∀ d ∈ cellsAt (c + δ), d ≠ c → d ∈ S

instance (S : Finset (ℤ × ℤ)) (c δ : ℤ × ℤ) : Decidable (kpred S c δ) := by
  unfold kpred; infer_instance

/-- The four corner offsets of a cell. -/
def D4 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}

lemma card_D4_filter (p : ℤ × ℤ → Prop) [DecidablePred p] :
    (D4.filter p).card = (if p (0, 0) then 1 else 0) + (if p (1, 0) then 1 else 0)
      + (if p (0, 1) then 1 else 0) + (if p (1, 1) then 1 else 0) := by
  rw [Finset.card_filter, D4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

/-- At a reflex point, every cell other than the missing one is in `S`. -/
lemma reflex_others {S : Finset (ℤ × ℤ)} {v c d : ℤ × ℤ} (hv : IsReflexPt S v)
    (hc : c ∈ cellsAt v) (hcS : c ∉ S) (hd : d ∈ cellsAt v) (hdc : d ≠ c) : d ∈ S := by
  have hsub : (cellsAt v).filter (· ∈ S) ⊆ (cellsAt v).erase c := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_erase.mpr ⟨fun h => hcS (h ▸ hx.2), hx.1⟩
  have hcard : ((cellsAt v).erase c).card ≤ ((cellsAt v).filter (· ∈ S)).card := by
    rw [Finset.card_erase_of_mem hc, card_cellsAt]; unfold IsReflexPt at hv; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : d ∈ (cellsAt v).filter (· ∈ S) := by rw [heq]; exact Finset.mem_erase.mpr ⟨hdc, hd⟩
  exact (Finset.mem_filter.mp this).2

lemma reflex_missing {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ} (hv : IsReflexPt S v) :
    ∃ c ∈ cellsAt v, c ∉ S := by
  by_contra h
  push Not at h
  have : (cellsAt v).filter (· ∈ S) = cellsAt v := Finset.filter_true_of_mem h
  unfold IsReflexPt at hv
  rw [this, card_cellsAt] at hv
  omega

lemma isCompact_region (S : Finset (ℤ × ℤ)) : IsCompact (region S) :=
  S.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc.prod isCompact_Icc

/-- **The reflex-corner bound.** If `ℝ² \ P` is (pre)connected, then
`area(conv P) ≥ n + r/2`. -/
theorem reflex_bound (S : Finset (ℤ × ℤ)) (hS : IsPreconnected (region S)ᶜ) :
    ENNReal.ofReal ((S.card : ℝ) + ((reflexPts S).card : ℝ) / 2)
      ≤ volume (convexHull ℝ (region S)) := by
  classical
  set R := reflexPts S
  set M := (R.biUnion cellsAt).filter (· ∉ S)
  set K := convexHull ℝ (region S)
  set kc : ℤ × ℤ → ℕ := fun c => (D4.filter (kpred S c)).card
  -- Step A: counting
  have hA1 : R.card ≤ ∑ c ∈ M, (R.filter (fun v => c ∈ cellsAt v)).card := by
    calc R.card = ∑ v ∈ R, 1 := by simp
      _ ≤ ∑ v ∈ R, (M.filter (fun c => c ∈ cellsAt v)).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨c, hc, hcS⟩ := reflex_missing (mem_reflexPts.mp hv)
          rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hcS⟩, hc⟩⟩
          exact Finset.mem_biUnion.mpr ⟨v, hv, hc⟩
      _ = ∑ c ∈ M, (R.filter (fun v => c ∈ cellsAt v)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  have hA2 : ∀ c ∈ M, (R.filter (fun v => c ∈ cellsAt v)).card ≤ kc c := by
    intro c hc
    have hcS : c ∉ S := (Finset.mem_filter.mp hc).2
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun δ => c + δ))
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvR, hcv⟩ := hv
    have hrefl := mem_reflexPts.mp hvR
    rw [Finset.mem_image]
    refine ⟨v - c, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
    · rcases mem_cellsAt.mp hcv with h | h | h | h <;> subst h <;> simp [D4, Prod.ext_iff]
    · intro d hd hdc
      simp only [add_sub_cancel] at hd
      exact reflex_others hrefl hcv hcS hd hdc
  -- Step B: local bound
  have hB : ∀ c ∈ M, ENNReal.ofReal ((kc c : ℝ) / 2) ≤ volume (cell c ∩ K) := by
    intro c hc
    have hcS : c ∉ S := (Finset.mem_filter.mp hc).2
    have get : ∀ δ d, kpred S c δ → d ∈ cellsAt (c + δ) → d ≠ c → d ∈ S :=
      fun δ d h hd hne => h d hd hne
    have mem : ∀ δ d : ℤ × ℤ, (d.1 = c.1 + δ.1 - 1 ∨ d.1 = c.1 + δ.1) →
        (d.2 = c.2 + δ.2 - 1 ∨ d.2 = c.2 + δ.2) → d ∈ cellsAt (c + δ) := by
      intro δ d h1 h2
      simp only [cellsAt, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
        Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      omega
    have ne : ∀ d : ℤ × ℤ, (d.1 ≠ c.1 ∨ d.2 ≠ c.2) → d ≠ c := fun d h hdc => by
      subst hdc; tauto
    have := local_bound S c (kpred S c (0, 0)) (kpred S c (1, 0)) (kpred S c (0, 1))
      (kpred S c (1, 1))
      (fun k => ⟨get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp)),
        get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp))⟩)
      (fun k => ⟨get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp)),
        get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp))⟩)
      (fun k => ⟨get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp)),
        get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp))⟩)
      (fun k => ⟨get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp)),
        get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp))⟩)
      (not_surrounded hS hcS)
    simpa only [kc, card_D4_filter] using this
  -- Step C: additivity over the cells of `S` and the missing cells
  have hdisj : Disjoint S M := by
    rw [Finset.disjoint_left]; intro d hd hdM; exact (Finset.mem_filter.mp hdM).2 hd
  set A : ℤ × ℤ → Set (ℝ × ℝ) := fun d => if d ∈ S then cell d else cell d ∩ K
  have hAsub : ∀ d, A d ⊆ cell d := fun d => by
    simp only [A]; split_ifs
    · exact le_rfl
    · exact Set.inter_subset_left
  have hKm : MeasurableSet K := by
    have hseg : ∀ u : ℝ × ℝ, IsCompact (segment ℝ 0 u) := fun u => by
      rw [← convexHull_pair]; exact (Set.toFinite _).isCompact_convexHull ℝ
    have : IsCompact K := by
      simp only [K]
      rw [convexHull_region]
      exact ((((S.finite_toSet.image _).isCompact_convexHull ℝ).add (hseg _)).add (hseg _))
    exact this.isClosed.measurableSet
  have hC : volume (⋃ d ∈ S ∪ M, A d) = ∑ d ∈ S ∪ M, volume (A d) := by
    rw [measure_biUnion_finset₀]
    · intro i _ j _ hij
      exact measure_mono_null (Set.inter_subset_inter (hAsub i) (hAsub j)) (volume_cell_inter hij)
    · intro d _
      simp only [A]; split_ifs
      · exact (measurableSet_cell d).nullMeasurableSet
      · exact ((measurableSet_cell d).inter hKm).nullMeasurableSet
  have hUsub : (⋃ d ∈ S ∪ M, A d) ⊆ K := by
    refine Set.iUnion₂_subset fun d hd => ?_
    simp only [A]; split_ifs with h
    · exact fun p hp => subset_convexHull ℝ _ (Set.mem_biUnion h hp)
    · exact Set.inter_subset_right
  have hsum : ∑ d ∈ S ∪ M, volume (A d)
      = (S.card : ENNReal) + ∑ c ∈ M, volume (cell c ∩ K) := by
    rw [Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ENNReal)) (fun d hd => by
        simp only [A, if_pos hd, volume_cell])]; simp
    · exact Finset.sum_congr rfl fun d hd => by
        simp only [A, if_neg (Finset.mem_filter.mp hd).2]
  -- arithmetic
  have hAr : (R.card : ℝ) ≤ ∑ c ∈ M, (kc c : ℝ) := by
    have : R.card ≤ ∑ c ∈ M, kc c := hA1.trans (Finset.sum_le_sum hA2)
    exact_mod_cast this
  calc ENNReal.ofReal ((S.card : ℝ) + (R.card : ℝ) / 2)
      ≤ ENNReal.ofReal ((S.card : ℝ) + ∑ c ∈ M, (kc c : ℝ) / 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.sum_div]; linarith
    _ = (S.card : ENNReal) + ∑ c ∈ M, ENNReal.ofReal ((kc c : ℝ) / 2) := by
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp
    _ ≤ (S.card : ENNReal) + ∑ c ∈ M, volume (cell c ∩ K) := by
        gcongr with c hc; exact hB c hc
    _ = volume (⋃ d ∈ S ∪ M, A d) := by rw [hC, hsum]
    _ ≤ volume K := measure_mono hUsub

end DiscreteGeometry
