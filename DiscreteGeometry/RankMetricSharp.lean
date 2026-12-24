module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RankMetricSharp

variable (K : Type*) [Field K]

abbrev Domain := K × K
abbrev Target := K → K
abbrev Params := (K → K) × K

/-- A matrix with each row a separate multiple of (1,-k),
 plus the same multiple of the final row functional (0,1). -/
def matrix (p : Params K) : Domain K →ₗ[K] Target K where
  toFun x k := p.1 k * (x.1 - k*x.2) + p.2*x.2
  map_add' x y := by ext k; simp; ring
  map_smul' a x := by ext k; simp; ring

@[simp] theorem matrix_apply (p : Params K) (x : Domain K) (k : K) :
    matrix K p x k = p.1 k * (x.1 - k*x.2) + p.2*x.2 := rfl

/-- The parameterization of the code is linear. -/
def param : Params K →ₗ[K] (Domain K →ₗ[K] Target K) where
  toFun := matrix K
  map_add' p q := by
    apply LinearMap.ext
    intro x
    funext k
    change matrix K (p+q) x k = matrix K p x k + matrix K q x k
    simp; ring
  map_smul' a p := by
    apply LinearMap.ext
    intro x
    funext k
    change matrix K (a • p) x k = a * matrix K p x k
    simp; ring

theorem param_injective : Function.Injective (param K) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    funext k
    have he := congrArg (fun M : Domain K →ₗ[K] Target K => M (1,0) k) h
    change matrix K p (1,0) k = matrix K q (1,0) k at he
    simpa using he
  have h2 : p.2 = q.2 := by
    have he := congrArg (fun M : Domain K →ₗ[K] Target K => M (0,1) 0) h
    change matrix K p (0,1) 0 = matrix K q (0,1) 0 at he
    simpa using he
  exact Prod.ext h1 h2

abbrev C := LinearMap.range (param K)

noncomputable def paramEquiv : Params K ≃ₗ[K] C K := LinearEquiv.ofInjective (param K) (param_injective K)

/-- Changing the shared final parameter by a nonzero scalar. -/
def changeParam (a : K) : Params K →ₗ[K] Params K where
  toFun p := (p.1,a*p.2)
  map_add' p q := by simp [mul_add]
  map_smul' b p := by simp [mul_left_comm]

/-- Linear normalized code map with the altered shared parameter. -/
noncomputable def psi (a : K) : C K →ₗ[K] (Domain K →ₗ[K] Target K) :=
  (param K).comp ((changeParam K a).comp (paramEquiv K).symm.toLinearMap)

@[simp] theorem psi_param (a : K) (p : Params K) :
    psi K a (paramEquiv K p) = matrix K (p.1,a*p.2) := by
  simp [psi,changeParam,param]

theorem kernel_eq (a : K) (ha : a ≠ 0) (p : Params K) :
    LinearMap.ker (matrix K (p.1,a*p.2)) = LinearMap.ker (matrix K p) := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor <;> intro h
  · by_cases ht : x.2 = 0
    · ext k
      have he := congrFun h k
      simpa [ht] using he
    · have h0 := congrFun h (x.1 / x.2)
      simp only [matrix_apply, Pi.zero_apply] at h0
      rw [div_mul_cancel₀ _ ht, sub_self, mul_zero, zero_add] at h0
      have hp : p.2 = 0 := (mul_eq_zero.mp (mul_eq_zero.mp h0 |>.resolve_right ht)).resolve_left ha
      ext k
      have he := congrFun h k
      simpa [hp] using he
  · by_cases ht : x.2 = 0
    · ext k
      have he := congrFun h k
      simpa [ht] using he
    · have h0 := congrFun h (x.1 / x.2)
      simp only [matrix_apply, Pi.zero_apply] at h0
      rw [div_mul_cancel₀ _ ht, sub_self, mul_zero, zero_add] at h0
      have hp : p.2 = 0 := (mul_eq_zero.mp h0).resolve_right ht
      ext k
      have he := congrFun h k
      simpa [hp] using he

theorem normalized_kernel_preserving (a : K) (ha : a ≠ 0) (c : C K) :
    LinearMap.ker (psi K a c) = LinearMap.ker c.val := by
  obtain ⟨p,rfl⟩ := (paramEquiv K).surjective c
  rw [psi_param]
  exact kernel_eq K a ha p

/-- Every finite-row parameter can be recovered by evaluating at (1,0).
 No universal left composition can alter the shared row parameter alone. -/
theorem no_left_extension (a : K) (ha : a ≠ 1) :
    ¬ ∃ A : Target K ≃ₗ[K] Target K, ∀ c : C K,
      psi K a c = A.toLinearMap.comp c.val := by
  rintro ⟨A,hA⟩
  have hfix (v : Target K) : A v = v := by
    have he := LinearMap.congr_fun (hA (paramEquiv K (v,0))) (1,0)
    have h1 : matrix K (v,0) (1,0) = v := by ext k; simp
    rw [psi_param] at he
    change matrix K (v,a*0) (1,0) = A (matrix K (v,0) (1,0)) at he
    simpa [h1] using he.symm
  have he := LinearMap.congr_fun (hA (paramEquiv K (0,1))) (0,1)
  rw [psi_param] at he
  change matrix K (0,a*1) (0,1) = A (matrix K (0,1) (0,1)) at he
  rw [hfix] at he
  have ht := congrFun he 0
  exact ha (by simpa using ht)

/-- The q+1 generator row functionals. -/
def row (i : Option K) : Domain K →ₗ[K] K where
  toFun x := match i with
    | none => x.2
    | some k => x.1 - k*x.2
  map_add' x y := by cases i <;> simp; ring
  map_smul' a x := by cases i <;> simp; ring

/-- q coordinate columns, and the all-one column. -/
noncomputable def column (i : Option K) : Target K := by
  classical
  exact match i with
    | none => fun _ => 1
    | some k => Pi.single k 1

theorem column_nonzero (i : Option K) : column K i ≠ 0 := by
  classical
  intro h
  cases i with
  | none => have he := congrFun h 0; simp [column] at he
  | some j => have he := congrFun h j; simp [column] at he

theorem generator_none : (row K none).smulRight (column K none) = matrix K (0,1) := by
  apply LinearMap.ext
  intro x
  funext k
  simp [row, column, LinearMap.smulRight_apply]

theorem generator_some (j : K) : (row K (some j)).smulRight (column K (some j)) = matrix K (column K (some j),0) := by
  classical
  apply LinearMap.ext
  intro x
  funext k
  by_cases h : k = j
  · subst k
    simp [row,column,LinearMap.smulRight_apply]
  · simp [row,column,LinearMap.smulRight_apply,Pi.single_eq_of_ne h]

theorem row_nonzero (i : Option K) : row K i ≠ 0 := by
  intro h
  cases i with
  | none =>
    have he := LinearMap.congr_fun h (0,1)
    simp [row] at he
  | some j =>
    have he := LinearMap.congr_fun h (1,0)
    simp [row] at he

theorem span_generators [Fintype K] : C K =
    Submodule.span K (Set.range (fun i : Option K => (row K i).smulRight (column K i))) := by
  classical
  let S := Submodule.span K (Set.range (fun i : Option K => (row K i).smulRight (column K i)))
  have hg (i : Option K) : (row K i).smulRight (column K i) ∈ S := Submodule.subset_span (Set.mem_range_self i)
  apply le_antisymm
  · intro M hM
    obtain ⟨p,rfl⟩ := hM
    have hp : p = (∑ j : K, p.1 j • (column K (some j), 0)) + p.2 • ((0 : Target K),1) := by
      apply Prod.ext
      · funext k
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp [column]
        · intro j _ hj
          simp [column, Pi.single_eq_of_ne (Ne.symm hj)]
        · simp
      · simp [Prod.snd_sum]
    change param K p ∈ S
    rw [hp]
    rw [map_add, map_sum, map_smul]
    apply S.add_mem
    · apply S.sum_mem
      intro j _
      rw [map_smul]
      apply S.smul_mem
      change matrix K (column K (some j),0) ∈ S
      rw [← generator_some]
      exact hg _
    · apply S.smul_mem
      change matrix K (0,1) ∈ S
      rw [← generator_none]
      exact hg _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact ⟨(0,1), (generator_none K).symm⟩
    | some j => exact ⟨(column K (some j),0), (generator_some K j).symm⟩

/-- The q coordinate columns already span the q-dimensional target. -/
theorem span_columns [Fintype K] : Submodule.span K (Set.range (column K)) = ⊤ := by
  classical
  apply le_antisymm le_top
  rw [← (Pi.basisFun K K).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨some j, by simp [column, Pi.basisFun_apply]⟩

/-- A sharp boundary example over every finite field of size at least three.
 The code is generated by q+1 maps with nonzero row functionals; all columns
 span a space of dimension q, yet a kernel-preserving map has no left extension. -/
theorem sharp_column_dimension [Fintype K] (hq : 3 ≤ Fintype.card K) :
    ∃ (u : Option K → Domain K →ₗ[K] K) (v : Option K → Target K)
      (C' : Submodule K (Domain K →ₗ[K] Target K))
      (Ψ : C' →ₗ[K] (Domain K →ₗ[K] Target K)),
      (∀ i, u i ≠ 0) ∧
      C' = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))) ∧
      Module.finrank K (Submodule.span K (Set.range v)) = Fintype.card K ∧
      (∀ c : C', LinearMap.ker (Ψ c) = LinearMap.ker c.val) ∧
      ¬ ∃ A : Target K ≃ₗ[K] Target K, ∀ c : C', Ψ c = A.toLinearMap.comp c.val := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : K, a ∉ ({0,1} : Finset K) := by
    by_contra! H
    have he : ({0,1} : Finset K) = Finset.univ := Finset.eq_univ_of_forall H
    have hc := congrArg Finset.card he
    rw [Finset.card_pair zero_ne_one, Finset.card_univ] at hc
    omega
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have ha1 : a ≠ 1 := fun h => ha (by simp [h])
  refine ⟨row K, column K, C K, psi K a, row_nonzero K, span_generators K, ?_, normalized_kernel_preserving K a ha0, no_left_extension K a ha1⟩
  rw [span_columns]
  simp [Module.finrank_fintype_fun_eq_card]

/-- Kernel-preservation alone does not suffice even for a two-sided extension.
 The right factor would have to fix every row-kernel line in the two-space,
 hence would be scalar; the q-dimensional target example excludes that. -/
theorem no_two_sided_extension (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ¬ ∃ (A : Target K ≃ₗ[K] Target K) (B : Domain K ≃ₗ[K] Domain K),
      ∀ c : C K, psi K a c = A.toLinearMap.comp (c.val.comp B.toLinearMap) := by
  classical
  rintro ⟨A,B,h⟩
  have hfix (c : C K) (x : Domain K) (hx : c.val x=0) : c.val (B x)=0 := by
    have hpsi : psi K a c x=0 := by
      rw [← LinearMap.mem_ker,normalized_kernel_preserving K a ha0,LinearMap.mem_ker]
      exact hx
    have he := LinearMap.congr_fun (h c) x
    rw [hpsi] at he
    apply A.injective
    simpa using he.symm
  have hB10 : (B (1,0)).2=0 := by
    have he := hfix (paramEquiv K (0,1)) (1,0) (by change matrix K (0,1) (1,0)=0; ext j; simp)
    have h' := congrFun he 0
    change matrix K (0,1) (B (1,0)) 0=0 at h'
    simpa using h'
  have hB01 : (B (0,1)).1=0 := by
    have he := hfix (paramEquiv K (Pi.single 0 1,0)) (0,1) (by
      change matrix K (Pi.single 0 1,0) (0,1)=0
      funext k
      by_cases hk : k=0 <;> simp [hk])
    have h' := congrFun he 0
    change matrix K (Pi.single 0 1,0) (B (0,1)) 0=0 at h'
    simpa using h'
  have hB11 : (B (1,1)).1=(B (1,1)).2 := by
    have he := hfix (paramEquiv K (Pi.single 1 1,0)) (1,1) (by
      change matrix K (Pi.single 1 1,0) (1,1)=0
      funext k
      by_cases hk : k=1 <;> simp [hk])
    have h' := congrFun he 1
    change matrix K (Pi.single 1 1,0) (B (1,1)) 1=0 at h'
    simpa [sub_eq_zero] using h'
  let d := (B (1,0)).1
  have h10 : B (1,0)=(d,0) := Prod.ext rfl hB10
  have h01 : B (0,1)=(0,d) := by
    have he : B (1,1)=B (1,0)+B (0,1) := by
      have hh : ((1,1):Domain K)=(1,0)+(0,1) := by apply Prod.ext <;> simp
      rw [hh,map_add]
    rw [he,h10] at hB11
    have hlast : (B (0,1)).2=d := by simpa [hB01] using hB11.symm
    exact Prod.ext hB01 hlast
  have hA (v : Target K) : A (d • v)=v := by
    have he := LinearMap.congr_fun (h (paramEquiv K (v,0))) (1,0)
    rw [psi_param] at he
    change matrix K (v,a*0) (1,0)=A (matrix K (v,0) (B (1,0))) at he
    rw [h10] at he
    have h₁ : matrix K (v,a*0) (1,0)=v := by ext j; simp
    have h₂ : matrix K (v,0) (d,0)=d • v := by ext j; simp [mul_comm]
    rw [h₁,h₂] at he
    exact he.symm
  have he := LinearMap.congr_fun (h (paramEquiv K (0,1))) (0,1)
  rw [psi_param] at he
  change matrix K (0,a*1) (0,1)=A (matrix K (0,1) (B (0,1))) at he
  rw [h01] at he
  have h₂ : matrix K (0,1) (0,d)=d • (1 : Target K) := by ext j; simp
  rw [h₂,hA] at he
  exact ha1 (by simpa using congrFun he 0)

/-- The counterexample is an isometry (rank preservation from equal kernels). -/
theorem preserves_rank [Fintype K] (a : K) (ha : a≠0) (c : C K) :
    Module.finrank K (LinearMap.range (psi K a c))=Module.finrank K (LinearMap.range c.val) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (psi K a c)
  have h₂ := LinearMap.finrank_range_add_finrank_ker c.val
  rw [normalized_kernel_preserving K a ha] at h₁
  omega

theorem code_dim [Fintype K] : Module.finrank K (C K)=Fintype.card K+1 := by
  rw [← (paramEquiv K).finrank_eq,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_self]

/-- Scaling the final coefficient is an automorphism of the parameter space. -/
noncomputable def parameterScale (a : K) (ha : a≠0) : Params K ≃ₗ[K] Params K where
  toFun p := (p.1,a*p.2)
  invFun p := (p.1,a⁻¹*p.2)
  left_inv p := by simp [←mul_assoc,inv_mul_cancel₀ ha]
  right_inv p := by simp [←mul_assoc,mul_inv_cancel₀ ha]
  map_add' p q := by simp [mul_add]
  map_smul' b p := by simp [mul_left_comm]

noncomputable def psiEquiv (a : K) (ha : a≠0) : C K ≃ₗ[K] C K :=
  (paramEquiv K).symm ≪≫ₗ parameterScale K a ha ≪≫ₗ paramEquiv K

@[simp] theorem psiEquiv_val (a : K) (ha : a≠0) (c : C K) :
    (psiEquiv K a ha c).val=psi K a c := rfl

/-- At the boundary the map fails to preserve the column space, explaining
 why it does not satisfy the full structural hypothesis. -/
theorem fails_image_preservation (a : K) (ha0 : a≠0) (ha1 : a≠1) :
    ∃ c : C K, LinearMap.range (psi K a c) ≠ LinearMap.range c.val := by
  classical
  let p : Params K := (Pi.single 0 1 + Pi.single 1 1,1)
  let c := paramEquiv K p
  refine ⟨c,?_⟩
  intro h
  have hm : psi K a c (0,1) ∈ LinearMap.range c.val := by rw [←h]; exact LinearMap.mem_range_self _ _
  obtain ⟨x,hx⟩ := hm
  have hparam : matrix K p x = matrix K (p.1,a*p.2) (0,1) := by
    change matrix K p x = psi K a (paramEquiv K p) (0,1) at hx
    rwa [psi_param] at hx
  have hta := congrFun hparam a
  simp [p,ha0,ha1] at hta
  have hs0 := congrFun hparam 0
  simp [p,zero_ne_one] at hs0
  have hs1 := congrFun hparam 1
  simp [p,one_ne_zero] at hs1
  exact ha1 (by linear_combination hs0 - hta - hs1)

/-- Every nonbinary finite field has a q-by-2 rank-one-generated code with
 q+1 generators and a kernel-preserving rank isometry with no two-sided extension. -/
theorem sharp_kernel_only [Fintype K] (hq : 3≤Fintype.card K) :
    ∃ (u : Option K → Domain K →ₗ[K] K) (v : Option K → Target K)
      (C' : Submodule K (Domain K →ₗ[K] Target K))
      (Ψ : C' ≃ₗ[K] C'),
      (∀ i, u i≠0 ∧ v i≠0) ∧
      C'=Submodule.span K (Set.range (fun i => (u i).smulRight (v i))) ∧
      Module.finrank K C'=Fintype.card K+1 ∧
      Module.finrank K (Submodule.span K (Set.range v))=Fintype.card K ∧
      (∀ c : C', LinearMap.ker (Ψ c).val=LinearMap.ker c.val) ∧
      (∀ c : C', Module.finrank K (LinearMap.range (Ψ c).val)=Module.finrank K (LinearMap.range c.val)) ∧
      (∃ c : C', LinearMap.range (Ψ c).val ≠ LinearMap.range c.val) ∧
      ¬ ∃ (A : Target K ≃ₗ[K] Target K) (B : Domain K ≃ₗ[K] Domain K), ∀ c : C',
        (Ψ c).val=A.toLinearMap.comp (c.val.comp B.toLinearMap) := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : K, a∉({0,1}:Finset K) := by
    by_contra! H
    have he : ({0,1}:Finset K)=Finset.univ := Finset.eq_univ_of_forall H
    have hc := congrArg Finset.card he
    rw [Finset.card_pair zero_ne_one,Finset.card_univ] at hc
    omega
  have ha0 : a≠0 := fun h => ha (by simp [h])
  have ha1 : a≠1 := fun h => ha (by simp [h])
  refine ⟨row K,column K,C K,psiEquiv K a ha0,fun i => ⟨row_nonzero K i,column_nonzero K i⟩,
    span_generators K,code_dim K,?_,?_,?_,?_,?_⟩
  · rw [span_columns]
    simp [Module.finrank_fintype_fun_eq_card]
  · simpa using normalized_kernel_preserving K a ha0
  · intro c
    change Module.finrank K (LinearMap.range (psi K a c)) = Module.finrank K (LinearMap.range c.val)
    exact preserves_rank K a ha0 c
  · simpa using fails_image_preservation K a ha0 ha1
  · simpa using no_two_sided_extension K a ha0 ha1

end DiscreteGeometry.RankMetricSharp
