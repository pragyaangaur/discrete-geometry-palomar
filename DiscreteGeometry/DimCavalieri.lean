module

public import Mathlib

@[expose] public section

/-!
# Cavalieri's principle for adding a unit segment in `ℝ^d`

**Theorem (`volume_add_unit_segment`).** Let `K ⊆ ℝ^(n+1)` be compact and convex and let `eᵢ`
be a coordinate unit vector. Then

  `vol(K + [0, eᵢ]) = vol K + vol_n(πᵢ K)`,

where `πᵢ` forgets the `i`-th coordinate. This is the basic step of Lemma B of Source in every
dimension: adding the unit cube one edge at a time adds the volumes of projections.

Proof. Split `ℝ^(n+1) = ℝ × ℝ^n` along coordinate `i` (a measure preserving map). Every fibre
of `K` along `eᵢ` is a compact interval `[a, b]` (or empty), and the fibre of `K + [0, eᵢ]` is
`[a, b + 1]`. Integrating the fibre lengths over `ℝ^n` gives the formula, since the fibre is
nonempty exactly over `πᵢ K`.
-/

open MeasureTheory Set
open scoped Pointwise

namespace DiscreteGeometry.Dim

variable {n : ℕ}

/-- A nonempty compact convex subset of `ℝ` is a closed interval. -/
lemma eq_Icc_of_convex {F : Set ℝ} (hc : IsCompact F) (hconv : Convex ℝ F) (hne : F.Nonempty) :
    F = Icc (sInf F) (sSup F) := by
  apply Subset.antisymm
  · intro t ht
    exact ⟨csInf_le hc.bddBelow ht, le_csSup hc.bddAbove ht⟩
  · exact (hconv.ordConnected).out (hc.sInf_mem hne) (hc.sSup_mem hne)

/-- The fibre of a set over `y`, along the inserted coordinate `i`. -/
def fib (i : Fin (n + 1)) (K : Set (Fin (n + 1) → ℝ)) (y : Fin n → ℝ) : Set ℝ :=
  {t | Fin.insertNth (α := fun _ => ℝ) i t y ∈ K}

attribute [local instance] Classical.propDecidable

lemma insertNth_sub_single (i : Fin (n + 1)) (t s : ℝ) (y : Fin n → ℝ) :
    Fin.insertNth i t y - s • Pi.single i (1 : ℝ) = Fin.insertNth i (t - s) y := by
  funext j
  induction j using Fin.succAboveCases i with
  | x => simp
  | p k => simp [Pi.single_apply, Fin.succAbove_ne]

lemma mem_add_segment {K : Set (Fin (n + 1) → ℝ)} {i : Fin (n + 1)} {x : Fin (n + 1) → ℝ} :
    x ∈ K + segment ℝ 0 (Pi.single i (1 : ℝ)) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, x - s • Pi.single i (1 : ℝ) ∈ K := by
  rw [segment_eq_image']
  simp only [sub_zero, zero_add, mem_add, mem_image]
  constructor
  · rintro ⟨a, ha, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by simpa using ha⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨_, hx, _, ⟨s, hs, rfl⟩, by abel⟩

lemma fib_add_segment (i : Fin (n + 1)) (K : Set (Fin (n + 1) → ℝ)) (y : Fin n → ℝ) :
    fib i (K + segment ℝ 0 (Pi.single i (1 : ℝ))) y
      = {t | ∃ s ∈ Icc (0 : ℝ) 1, t - s ∈ fib i K y} := by
  ext t
  simp only [fib, mem_setOf_eq, mem_add_segment, insertNth_sub_single]

lemma convex_fib {K : Set (Fin (n + 1) → ℝ)} (hK : Convex ℝ K) (i : Fin (n + 1))
    (y : Fin n → ℝ) : Convex ℝ (fib i K y) := by
  intro t ht u hu a b ha hb hab
  show Fin.insertNth i (a • t + b • u) y ∈ K
  have : Fin.insertNth i (a • t + b • u) y = a • Fin.insertNth i t y + b • Fin.insertNth i u y := by
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp
    | p k =>
      simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
  rw [this]; exact hK ht hu ha hb hab

lemma isCompact_fib {K : Set (Fin (n + 1) → ℝ)} (hKc : IsCompact K) (i : Fin (n + 1))
    (y : Fin n → ℝ) : IsCompact (fib i K y) := by
  have hcont : Continuous fun t : ℝ => Fin.insertNth (α := fun _ => ℝ) i t y := by
    apply continuous_pi
    intro j
    induction j using Fin.succAboveCases i with
    | x => simpa using continuous_id'
    | p k => simpa using continuous_const
  refine Metric.isCompact_of_isClosed_isBounded (hKc.isClosed.preimage hcont) ?_
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun t ht => ?_
  have h := hR ht
  rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
  calc ‖t‖ = ‖(Fin.insertNth (α := fun _ => ℝ) i t y) i‖ := by simp
    _ ≤ ‖Fin.insertNth (α := fun _ => ℝ) i t y‖ :=
        norm_le_pi_norm (Fin.insertNth (α := fun _ => ℝ) i t y) i
    _ ≤ R := h

/-- The length of the fibre of `K + [0, eᵢ]` is the length of the fibre of `K` plus one, when
the fibre is nonempty. -/
lemma volume_fib_add_segment {K : Set (Fin (n + 1) → ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K)
    (i : Fin (n + 1)) (y : Fin n → ℝ) :
    volume (fib i (K + segment ℝ 0 (Pi.single i (1 : ℝ))) y)
      = volume (fib i K y) + (if (fib i K y).Nonempty then 1 else 0) := by
  rw [fib_add_segment]
  split_ifs with hne
  · have hI := eq_Icc_of_convex (isCompact_fib hKc i y) (convex_fib hK i y) hne
    set a := sInf (fib i K y)
    set b := sSup (fib i K y)
    have hab : a ≤ b := by
      obtain ⟨t, ht⟩ := hne; rw [hI] at ht; exact ht.1.trans ht.2
    have hset : {t | ∃ s ∈ Icc (0 : ℝ) 1, t - s ∈ fib i K y} = Icc a (b + 1) := by
      rw [hI]
      ext t
      simp only [mem_setOf_eq, mem_Icc]
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        by_cases htb : t ≤ b
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith, by linarith⟩
        · exact ⟨t - b, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [hset, hI, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by linarith) zero_le_one]
    congr 1; ring
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

/-- **Cavalieri for a unit segment.** For a compact convex `K ⊆ ℝ^(n+1)`,
`vol(K + [0, eᵢ]) = vol K + vol(πᵢ K)`, where `πᵢ x = x ∘ i.succAbove` forgets coordinate `i`. -/
theorem volume_add_unit_segment {K : Set (Fin (n + 1) → ℝ)} (hK : Convex ℝ K)
    (hKc : IsCompact K) (i : Fin (n + 1)) :
    volume (K + segment ℝ 0 (Pi.single i (1 : ℝ)))
      = volume K + volume ((fun x : Fin (n + 1) → ℝ => fun j => x (i.succAbove j)) '' K) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hsymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.insertNth i p.1 p.2 := fun p => rfl
  -- volumes through the product decomposition
  have key : ∀ L : Set (Fin (n + 1) → ℝ), MeasurableSet L →
      volume L = ∫⁻ y, volume (fib i L y) := by
    intro L hL
    have hL' : MeasurableSet (e.symm ⁻¹' L) := e.symm.measurable hL
    have : L = e ⁻¹' (e.symm ⁻¹' L) := by
      ext x; simp
    conv_lhs => rw [this]
    rw [← MeasurableEquiv.map_apply, he.map_eq, Measure.volume_eq_prod,
      Measure.prod_apply_symm hL']
    congr 1
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hseg : IsCompact (segment ℝ (0 : Fin (n + 1) → ℝ) (Pi.single i 1)) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hK'm : MeasurableSet (K + segment ℝ 0 (Pi.single i (1 : ℝ))) :=
    (hKc.add hseg).isClosed.measurableSet
  set π := fun x : Fin (n + 1) → ℝ => fun j => x (i.succAbove j)
  have hπK : IsCompact (π '' K) := hKc.image (by fun_prop)
  have hπ : ∀ y, (fib i K y).Nonempty ↔ y ∈ π '' K := by
    intro y
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨_, ht, by funext j; simp [π]⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x i, ?_⟩
      show Fin.insertNth (α := fun _ => ℝ) i (x i) (fun j => x (i.succAbove j)) ∈ K
      have h : Fin.insertNth (α := fun _ => ℝ) i (x i) (fun j => x (i.succAbove j)) = x :=
        Fin.insertNth_self_removeNth i x
      rw [h]; exact hx
  rw [key _ hK'm, key _ hKm]
  simp_rw [volume_fib_add_segment hK hKc i]
  have hind : ∀ y, (if (fib i K y).Nonempty then (1 : ENNReal) else 0) = (π '' K).indicator 1 y := by
    intro y
    by_cases h : (fib i K y).Nonempty
    · rw [if_pos h, indicator_of_mem ((hπ y).mp h)]; rfl
    · rw [if_neg h, indicator_of_notMem (fun h' => h ((hπ y).mpr h'))]
  simp_rw [hind]
  have hfib : ∀ y, fib i K y = (fun t => (t, y)) ⁻¹' (e.symm ⁻¹' K) := fun y => by
    ext t; simp only [fib, mem_ofPred_eq, mem_preimage, hsymm]
  have hmeas : Measurable fun y => volume (fib i K y) := by
    simp_rw [hfib]
    exact measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (e.symm.measurable hKm)
  rw [lintegral_add_left hmeas, lintegral_indicator_one hπK.isClosed.measurableSet]
