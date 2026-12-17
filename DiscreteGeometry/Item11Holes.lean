module

public import DiscreteGeometry.Item11Hull

@[expose] public section

/-! A reflex-corner bound without a topological hypothesis. -/
namespace DiscreteGeometry
open HullPlane MeasureTheory

set_option maxHeartbeats 1000000 in
lemma local_quarter_bound (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (k00 k10 k01 k11 : Prop)
    [Decidable k00] [Decidable k10] [Decidable k01] [Decidable k11]
    (h00 : k00 → c - (1, 0) ∈ S ∧ c - (0, 1) ∈ S) (h10 : k10 → c - (0, 1) ∈ S ∧ c + (1, 0) ∈ S)
    (h01 : k01 → c - (1, 0) ∈ S ∧ c + (0, 1) ∈ S) (h11 : k11 → c + (0, 1) ∈ S ∧ c + (1, 0) ∈ S)
    :
    ENNReal.ofReal ((((if k00 then 1 else 0) + (if k10 then 1 else 0) + (if k01 then 1 else 0)
      + (if k11 then 1 else 0) : ℕ) : ℝ) / 4)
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
  by_cases hole : c - (1, 0) ∈ S ∧ c + (1, 0) ∈ S ∧ c - (0, 1) ∈ S ∧ c + (0, 1) ∈ S
  · have hsquare := sq_lower hK (cL hole.1).1 (cR hole.2.1).1
      (cR hole.2.1).2 (cL hole.1).2
    refine le_trans ?_ hsquare
    apply ENNReal.ofReal_le_ofReal
    split_ifs <;> norm_num
  · have hhalf := local_bound S c k00 k10 k01 k11 h00 h10 h01 h11 hole
    refine le_trans ?_ hhalf
    apply ENNReal.ofReal_le_ofReal
    have hnonneg : (0 : ℝ) ≤ ↑((if k00 then 1 else 0) + (if k10 then 1 else 0) + (if k01 then 1 else 0) + (if k11 then 1 else 0) : ℕ) := by positivity
    linarith


/-- Every finite square-cell union, including unions with holes, satisfies area ≥ n+r/4. -/
theorem reflex_bound_with_holes (S : Finset (ℤ × ℤ)) :
    ENNReal.ofReal ((S.card : ℝ) + ((reflexPts S).card : ℝ) / 4)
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
  have hB : ∀ c ∈ M, ENNReal.ofReal ((kc c : ℝ) / 4) ≤ volume (cell c ∩ K) := by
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
    have := local_quarter_bound S c (kpred S c (0, 0)) (kpred S c (1, 0)) (kpred S c (0, 1))
      (kpred S c (1, 1))
      (fun k => ⟨get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp)),
        get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp))⟩)
      (fun k => ⟨get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp)),
        get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp))⟩)
      (fun k => ⟨get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp)),
        get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp))⟩)
      (fun k => ⟨get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp)),
        get _ _ k (mem _ _ (by simp) (by simp)) (ne _ (by simp))⟩)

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
        simp only [A, ite_eq_left hd, volume_cell])]; simp
    · exact Finset.sum_congr rfl fun d hd => by
        simp only [A, ite_eq_right (Finset.mem_filter.mp hd).2]
  -- arithmetic
  have hAr : (R.card : ℝ) ≤ ∑ c ∈ M, (kc c : ℝ) := by
    have : R.card ≤ ∑ c ∈ M, kc c := hA1.trans (Finset.sum_le_sum hA2)
    exact_mod_cast this
  calc ENNReal.ofReal ((S.card : ℝ) + (R.card : ℝ) / 4)
      ≤ ENNReal.ofReal ((S.card : ℝ) + ∑ c ∈ M, (kc c : ℝ) / 4) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.sum_div]; linarith
    _ = (S.card : ENNReal) + ∑ c ∈ M, ENNReal.ofReal ((kc c : ℝ) / 4) := by
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp
    _ ≤ (S.card : ENNReal) + ∑ c ∈ M, volume (cell c ∩ K) := by
        gcongr with c hc; exact hB c hc
    _ = volume (⋃ d ∈ S ∪ M, A d) := by rw [hC, hsum]
    _ ≤ volume K := measure_mono hUsub

end DiscreteGeometry
