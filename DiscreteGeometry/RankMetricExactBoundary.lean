module

public import DiscreteGeometry.RankMetricBoundary
public import Mathlib.LinearAlgebra.StdBasis
@[expose] public section

namespace DiscreteGeometry.RankMetricExactBoundary

variable (K : Type*) [Field K] [Fintype K]
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option linter.unusedSectionVars false

abbrev I := Option K
abbrev Domain := K × K × K
abbrev Target := I K → K
abbrev Params := Target K × K

def row (i : I K) : Domain K →ₗ[K] K where
  toFun x := match i with
    | none => x.2.1
    | some k => x.1-k*x.2.1
  map_add' x y := by cases i <;> simp; ring
  map_smul' a x := by cases i <;> simp; ring

def extraRow : Domain K →ₗ[K] K where
  toFun x := x.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def e (i : I K) : Target K := Pi.single i 1

def rowGen (i : Option (I K)) : Domain K →ₗ[K] K :=
  match i with | none => extraRow K | some j => row K j

def column (i : Option (I K)) : Target K :=
  match i with | none => 1 | some j => e K j

theorem column_nonzero (i : Option (I K)) : column K i ≠ 0 := by
  intro h
  cases i with
  | none => have he := congrFun h none; simp [column] at he
  | some j => have he := congrFun h j; simp [column,e] at he

theorem exists_row_zero (x : Domain K) : ∃ i : I K, row K i x=0 := by
  by_cases hx : x.2.1=0
  · exact ⟨none,hx⟩
  · exact ⟨some (x.1/x.2.1),by simp [row,div_mul_cancel₀ _ hx]⟩

theorem row_eval_one (i : I K) : ∃ x : Domain K, row K i x=1 ∧ extraRow K x=0 := by
  cases i with
  | none => exact ⟨(0,1,0),rfl,rfl⟩
  | some t => exact ⟨(1,0,0),by simp [row],rfl⟩

theorem row_nonzero (i : Option (I K)) : rowGen K i ≠ 0 := by
  intro h
  cases i with
  | none =>
    have he := LinearMap.congr_fun h (0,0,1)
    simp [rowGen,extraRow] at he
  | some j =>
    obtain ⟨x,hx,_⟩ := row_eval_one K j
    have he := LinearMap.congr_fun h x
    simp [rowGen,hx] at he

def matrix (p : Params K) : Domain K →ₗ[K] Target K where
  toFun x i := p.1 i * row K i x + p.2 * extraRow K x
  map_add' x y := by ext i; simp; ring
  map_smul' a x := by ext i; simp; ring

@[simp] theorem matrix_apply (p : Params K) (x : Domain K) (i : I K) :
    matrix K p x i = p.1 i * row K i x + p.2 * extraRow K x := rfl

def param : Params K →ₗ[K] (Domain K →ₗ[K] Target K) where
  toFun := matrix K
  map_add' p q := by
    apply LinearMap.ext
    intro x
    funext i
    change matrix K (p+q) x i = matrix K p x i + matrix K q x i
    simp; ring
  map_smul' a p := by
    apply LinearMap.ext
    intro x
    funext i
    change matrix K (a • p) x i = a * matrix K p x i
    simp; ring

theorem param_injective : Function.Injective (param K) := by
  intro p q h
  have h1 : p.1=q.1 := by
    funext i
    obtain ⟨x,hx,hz⟩ := row_eval_one K i
    have he := congrArg (fun M : Domain K →ₗ[K] Target K => M x i) h
    change matrix K p x i = matrix K q x i at he
    simpa [hx,hz] using he
  have h2 : p.2=q.2 := by
    have he := congrArg (fun M : Domain K →ₗ[K] Target K => M (0,0,1) none) h
    change matrix K p (0,0,1) none = matrix K q (0,0,1) none at he
    simpa [row,extraRow] using he
  exact Prod.ext h1 h2

abbrev C := LinearMap.range (param K)

def paramEquiv : Params K ≃ₗ[K] C K := LinearEquiv.ofInjective (param K) (param_injective K)

def changeParam (a : K) : Params K →ₗ[K] Params K where
  toFun p := (p.1,a*p.2)
  map_add' p q := by simp [mul_add]
  map_smul' b p := by simp [mul_left_comm]

def psi (a : K) : C K →ₗ[K] (Domain K →ₗ[K] Target K) :=
  (param K).comp ((changeParam K a).comp (paramEquiv K).symm.toLinearMap)

@[simp] theorem psi_param (a : K) (p : Params K) :
    psi K a (paramEquiv K p)=matrix K (p.1,a*p.2) := by
  simp [psi,changeParam,param]

theorem kernel_eq (a : K) (ha : a≠0) (p : Params K) :
    LinearMap.ker (matrix K (p.1,a*p.2)) = LinearMap.ker (matrix K p) := by
  ext x
  simp only [LinearMap.mem_ker]
  obtain ⟨i,hi⟩ := exists_row_zero K x
  constructor <;> intro h
  · have he := congrFun h i
    simp only [matrix_apply,hi,mul_zero,zero_add,Pi.zero_apply] at he
    have hz : p.2*extraRow K x=0 := by
      apply (mul_eq_zero.mp _).resolve_left ha
      simpa [mul_assoc] using he
    funext j
    have hj := congrFun h j
    simpa [matrix_apply,mul_assoc,hz] using hj
  · have he := congrFun h i
    simp only [matrix_apply,hi,mul_zero,zero_add,Pi.zero_apply] at he
    funext j
    have hj := congrFun h j
    simpa [matrix_apply,mul_assoc,he] using hj

theorem image_eq (a : K) (ha : a≠0) (p : Params K) :
    LinearMap.range (matrix K (p.1,a*p.2)) = LinearMap.range (matrix K p) := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨(x.1,x.2.1,a*x.2.2),?_⟩
    funext i
    cases i <;> simp [row,extraRow] <;> ring
  · rintro ⟨x,rfl⟩
    refine ⟨(x.1,x.2.1,a⁻¹*x.2.2),?_⟩
    funext i
    cases i <;> simp [row,extraRow] <;> field_simp

theorem normalized_kernel_preserving (a : K) (ha : a≠0) (c : C K) :
    LinearMap.ker (psi K a c)=LinearMap.ker c.val := by
  obtain ⟨p,rfl⟩ := (paramEquiv K).surjective c
  rw [psi_param]
  exact kernel_eq K a ha p

theorem normalized_image_preserving (a : K) (ha : a≠0) (c : C K) :
    LinearMap.range (psi K a c)=LinearMap.range c.val := by
  obtain ⟨p,rfl⟩ := (paramEquiv K).surjective c
  rw [psi_param]
  exact image_eq K a ha p

theorem generator_extra : (rowGen K none).smulRight (column K none) = matrix K (0,1) := by
  apply LinearMap.ext
  intro x
  funext i
  simp [rowGen,column,LinearMap.smulRight_apply]

theorem generator_coordinate (j : I K) :
    (rowGen K (some j)).smulRight (column K (some j)) = matrix K (e K j,0) := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases h : i=j
  · subst i
    simp [rowGen,column,e,LinearMap.smulRight_apply]
  · simp [rowGen,column,e,LinearMap.smulRight_apply,Pi.single_eq_of_ne h]

theorem span_generators : C K =
    Submodule.span K (Set.range (fun i : Option (I K) => (rowGen K i).smulRight (column K i))) := by
  let S := Submodule.span K (Set.range (fun i : Option (I K) => (rowGen K i).smulRight (column K i)))
  have hg (i : Option (I K)) : (rowGen K i).smulRight (column K i)∈S := Submodule.subset_span (Set.mem_range_self i)
  apply le_antisymm
  · intro M hM
    obtain ⟨p,rfl⟩ := hM
    have hp : p=(∑ j : I K, p.1 j • (e K j,0)) + p.2 • ((0 : Target K),1) := by
      apply Prod.ext
      · funext i
        simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sum,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_zero,add_zero]
        rw [Finset.sum_apply,Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hj; simp [e,Pi.single_eq_of_ne (Ne.symm hj)]
        · simp
      · simp [Prod.snd_sum]
    change param K p∈S
    rw [hp,map_add,map_sum,map_smul]
    apply S.add_mem
    · apply S.sum_mem
      intro j _
      rw [map_smul]
      apply S.smul_mem
      change matrix K (e K j,0)∈S
      rw [← generator_coordinate]
      exact hg _
    · apply S.smul_mem
      change matrix K (0,1)∈S
      rw [← generator_extra]
      exact hg _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact ⟨(0,1),(generator_extra K).symm⟩
    | some j => exact ⟨(e K j,0),(generator_coordinate K j).symm⟩

theorem span_columns : Submodule.span K (Set.range (column K))=⊤ := by
  apply le_antisymm le_top
  rw [← (Pi.basisFun K (I K)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨some j,by simp [column,e,Pi.basisFun_apply]⟩

theorem no_left_extension (a : K) (ha : a≠1) :
    ¬ ∃ A : Target K ≃ₗ[K] Target K, ∀ c : C K,
      psi K a c = A.toLinearMap.comp c.val := by
  rintro ⟨A,hA⟩
  have hfix (i : I K) : A (e K i)=e K i := by
    obtain ⟨x,hx,hz⟩ := row_eval_one K i
    have he := LinearMap.congr_fun (hA (paramEquiv K (e K i,0))) x
    rw [psi_param] at he
    change matrix K (e K i,a*0) x = A (matrix K (e K i,0) x) at he
    have hh : matrix K (e K i,0) x=e K i := by
      funext j
      by_cases h : j=i
      · subst j; simp [e,hx]
      · simp [e,Pi.single_eq_of_ne h]
    simpa [hh] using he.symm
  have hsum : (1:Target K)=∑ i : I K,e K i := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hi; simp [e,Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  have h1 : A (1:Target K)=1 := by rw [hsum,map_sum]; simp [hfix]
  have he := LinearMap.congr_fun (hA (paramEquiv K (0,1))) (0,0,1)
  rw [psi_param] at he
  change matrix K (0,a*1) (0,0,1)=A (matrix K (0,1) (0,0,1)) at he
  have hh : matrix K (0,1) (0,0,1)=(1:Target K) := by funext j; simp [extraRow]
  rw [hh,h1] at he
  exact ha (by simpa [extraRow] using congrFun he none)

/-- Scaling the last domain coordinate supplies a right extension. -/
def rightEquiv (a : K) (ha : a≠0) : Domain K ≃ₗ[K] Domain K where
  toFun x := (x.1,x.2.1,a*x.2.2)
  invFun x := (x.1,x.2.1,a⁻¹*x.2.2)
  left_inv := by
    rintro ⟨x,y,z⟩
    simp [ha]
  right_inv := by
    rintro ⟨x,y,z⟩
    simp [ha]
  map_add' x y := by simp [mul_add]
  map_smul' b x := by simp [mul_left_comm]

theorem right_extension (a : K) (ha : a≠0) (c : C K) :
    psi K a c = c.val.comp (rightEquiv K a ha).toLinearMap := by
  obtain ⟨p,rfl⟩ := (paramEquiv K).surjective c
  rw [psi_param]
  apply LinearMap.ext
  intro x
  funext i
  change matrix K (p.1,a*p.2) x i = matrix K p (x.1,x.2.1,a*x.2.2) i
  cases i <;> simp [row,extraRow] <;> ring

theorem code_dimension : Module.finrank K (C K)=Fintype.card K+2 := by
  rw [← (paramEquiv K).finrank_eq,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_self,Fintype.card_option]

theorem sharp_both_column_dimension (hq : 3≤Fintype.card K) :
    ∃ (u : Option (I K) → Domain K →ₗ[K] K) (v : Option (I K) → Target K)
      (C' : Submodule K (Domain K →ₗ[K] Target K))
      (Ψ : C' →ₗ[K] (Domain K →ₗ[K] Target K)),
      (∀ i, u i≠0 ∧ v i≠0) ∧
      C' = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))) ∧
      Module.finrank K C'=Fintype.card K+2 ∧
      Module.finrank K (Submodule.span K (Set.range v))=Fintype.card K+1 ∧
      (∀ c : C', LinearMap.ker (Ψ c)=LinearMap.ker c.val ∧
        LinearMap.range (Ψ c)=LinearMap.range c.val) ∧
      (¬ ∃ A : Target K ≃ₗ[K] Target K, ∀ c : C', Ψ c=A.toLinearMap.comp c.val) ∧
      (∃ B : Domain K ≃ₗ[K] Domain K, ∀ c : C', Ψ c=c.val.comp B.toLinearMap) := by
  obtain ⟨a,ha⟩ : ∃ a : K, a ∉ ({0,1} : Finset K) := by
    by_contra! H
    have he : ({0,1} : Finset K)=Finset.univ := Finset.eq_univ_of_forall H
    have hc := congrArg Finset.card he
    rw [Finset.card_pair zero_ne_one,Finset.card_univ] at hc
    omega
  have ha0 : a≠0 := fun h => ha (by simp [h])
  have ha1 : a≠1 := fun h => ha (by simp [h])
  refine ⟨rowGen K,column K,C K,psi K a,(fun i => ⟨row_nonzero K i,column_nonzero K i⟩),span_generators K,code_dimension K,?_,
    fun c => ⟨normalized_kernel_preserving K a ha0 c,normalized_image_preserving K a ha0 c⟩,
    no_left_extension K a ha1,⟨rightEquiv K a ha0,right_extension K a ha0⟩⟩
  rw [span_columns]
  simp [Module.finrank_fintype_fun_eq_card]

end
end DiscreteGeometry.RankMetricExactBoundary
