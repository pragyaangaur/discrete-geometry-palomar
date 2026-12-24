module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RankMetricExtension

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The common kernel of two evaluation maps permits an equivalence between
 their images; an equivalence of subspaces extends to the ambient space. -/
theorem extend_equal_kernels {C : Type*} [AddCommGroup C] [Module K C]
    (E F : C →ₗ[K] V) (h : LinearMap.ker E = LinearMap.ker F) :
    ∃ A : V ≃ₗ[K] V, ∀ c, A (E c) = F c := by
  let e : LinearMap.range E ≃ₗ[K] LinearMap.range F :=
    E.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq E.ker F.ker h ≪≫ₗ F.quotKerEquivRange
  obtain ⟨A, hA⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨A, fun c => ?_⟩
  have he : e (E.rangeRestrict c) = F.rangeRestrict c := by
    have hE : E.quotKerEquivRange (Submodule.Quotient.mk c) = E.rangeRestrict c :=
      Subtype.ext (E.quotKerEquivRange_apply_mk c)
    have hF : F.quotKerEquivRange (Submodule.Quotient.mk c) = F.rangeRestrict c :=
      Subtype.ext (F.quotKerEquivRange_apply_mk c)
    rw [← hE, ← hF]
    simp [e, Submodule.quotEquivOfEq_mk]
  have hh := hA (E.rangeRestrict c)
  rw [he] at hh
  exact hh.symm

/-- For a rank-one generated code, a simultaneous nonzero evaluation of all
 row functionals forces the normalized isometry to extend on the left. -/
theorem extension_of_common_evaluation {ι : Type*}
    (u : ι → U →ₗ[K] K) (v : ι → V)
    (C : Submodule K (U →ₗ[K] V))
    (hC : C = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))))
    (ψ : C →ₗ[K] (U →ₗ[K] V))
    (hker : ∀ c : C, LinearMap.ker (ψ c) = LinearMap.ker c.val)
    (x : U) (hx : ∀ i, u i x ≠ 0) :
    ∃ A : V ≃ₗ[K] V, ∀ c : C, ψ c = A.toLinearMap.comp c.val := by
  let E : C →ₗ[K] V :=
    { toFun := fun c => c.val x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let F : C →ₗ[K] V :=
    { toFun := fun c => ψ c x
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by intro a b; rw [map_smul]; rfl }
  have hk : LinearMap.ker E = LinearMap.ker F := by
    ext c
    simp only [LinearMap.mem_ker]
    change c.val x = 0 ↔ ψ c x = 0
    rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, hker]
  obtain ⟨A, hA⟩ := extend_equal_kernels E F hk
  have hgen (i : ι) : (u i).smulRight (v i) ∈ C := by
    rw [hC]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hgen_eq (i : ι) : ψ ⟨(u i).smulRight (v i), hgen i⟩ =
      A.toLinearMap.comp ((u i).smulRight (v i)) := by
    let c : C := ⟨(u i).smulRight (v i), hgen i⟩
    have hev : A (u i x • v i) = ψ c x := hA c
    ext y
    have hz : c.val (y - (u i y / u i x) • x) = 0 := by
      change (u i).smulRight (v i) (y - (u i y / u i x) • x) = 0
      rw [LinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hx i), sub_self, zero_smul]
    have hz' : ψ c (y - (u i y / u i x) • x) = 0 := by
      rw [← LinearMap.mem_ker, hker, LinearMap.mem_ker]
      exact hz
    rw [map_sub, map_smul, sub_eq_zero] at hz'
    change ψ c y = A (u i y • v i)
    rw [hz', ← hev, map_smul, map_smul, ← smul_assoc, smul_eq_mul, div_mul_cancel₀ _ (hx i)]
  refine ⟨A, fun c => ?_⟩
  have hc : c.val ∈ Submodule.span K (Set.range (fun i => (u i).smulRight (v i))) := hC ▸ c.property
  -- Induct on the span, carrying membership in C.
  have H : ∀ (w : U →ₗ[K] V) (hw : w ∈ Submodule.span K (Set.range (fun i => (u i).smulRight (v i)))),
      ψ ⟨w, hC.symm ▸ hw⟩ = A.toLinearMap.comp w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      exact hgen_eq i
    | zero => change ψ (0 : C) = A.toLinearMap.comp 0; simp
    | add w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
      change ψ (⟨w₁, hC.symm ▸ hw₁⟩ + ⟨w₂, hC.symm ▸ hw₂⟩) = _
      rw [map_add, ih₁, ih₂, LinearMap.comp_add]
    | smul a w hw ih =>
      change ψ (a • ⟨w, hC.symm ▸ hw⟩) = _
      rw [map_smul, ih, LinearMap.comp_smul]
  exact H c.val hc

/-- Fewer nonzero linear functionals than field elements have a common
 non-vanishing evaluation. -/
theorem exists_common_evaluation [Fintype K] {ι : Type*} (u : ι → U →ₗ[K] K)
    (s : Finset ι) (hs : s.card < Fintype.card K) (hu : ∀ i ∈ s, u i ≠ 0) :
    ∃ x, ∀ i ∈ s, u i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hsmall : s.card < Fintype.card K := by
      rw [Finset.card_insert_of_notMem ha] at hs
      omega
    obtain ⟨x,hx⟩ := ih hsmall (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    have hua : u a ≠ 0 := hu a (Finset.mem_insert_self _ _)
    obtain ⟨y,hy⟩ : ∃ y, u a y ≠ 0 := by
      by_contra! H
      apply hua
      ext y
      exact H y
    let bad (i : ι) : Finset K := Finset.univ.filter (fun t => u i (x + t • y) = 0)
    have hbad (i : ι) (hi : i ∈ insert a s) : (bad i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t ht t' ht'
      have h1 : u i x + t * u i y = 0 := by
        simpa [bad, map_add, map_smul, smul_eq_mul] using ht
      have h2 : u i x + t' * u i y = 0 := by
        simpa [bad, map_add, map_smul, smul_eq_mul] using ht'
      have hny : u i y ≠ 0 := by
        intro hh
        have hzero : u i x = 0 := by simpa [hh] using h1
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hy hh
        · exact hx i hi hzero
      apply mul_right_cancel₀ hny
      linear_combination h1 - h2
    let B := (insert a s).biUnion bad
    have hB : B.card < Fintype.card K := by
      calc
        B.card ≤ (insert a s).card * 1 := Finset.card_biUnion_le_card_mul _ _ _ hbad
        _ = (insert a s).card := Nat.mul_one _
        _ < Fintype.card K := hs
    obtain ⟨t,ht⟩ : ∃ t : K, t ∉ B := by
      by_contra! H
      have htop : B = Finset.univ := Finset.eq_univ_of_forall H
      rw [htop, Finset.card_univ] at hB
      exact (lt_irrefl _ hB)
    refine ⟨x+t • y, fun i hi hi0 => ht ?_⟩
    exact Finset.mem_biUnion.mpr ⟨i,hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi0⟩⟩

/-- A normalized kernel-preserving linear isometry of a rank-one generated
 code extends by left multiplication whenever the alphabet is larger than
 the number of generators. No assumption on the image spaces is needed. -/
theorem extension_large_field [Fintype K] {ι : Type*} [Fintype ι]
    (u : ι → U →ₗ[K] K) (v : ι → V)
    (hu : ∀ i, u i ≠ 0) (hq : Fintype.card ι < Fintype.card K)
    (C : Submodule K (U →ₗ[K] V))
    (hC : C = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))))
    (ψ : C →ₗ[K] (U →ₗ[K] V))
    (hker : ∀ c : C, LinearMap.ker (ψ c) = LinearMap.ker c.val) :
    ∃ A : V ≃ₗ[K] V, ∀ c : C, ψ c = A.toLinearMap.comp c.val := by
  obtain ⟨x, hx⟩ := exists_common_evaluation u Finset.univ (by simpa using hq) (by simpa using hu)
  exact extension_of_common_evaluation u v C hC ψ hker x (by simpa using hx)


end DiscreteGeometry.RankMetricExtension
