module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RankMetricCounterexample

variable (K : Type*) [Field K] [Fintype K]

noncomputable section

local instance : DecidableEq K := Classical.decEq K

set_option linter.unusedSectionVars false

abbrev I := Option K
abbrev Space := (I K → K) × K
abbrev Params := (I K → K) × (I K → K)

/-- The q+1 coordinate vectors, one further coordinate, and the sum of the coordinate vectors. -/
def e (i : I K) : Space K := by classical exact (Pi.single i 1,0)
def t : Space K := (0,1)
def s : Space K := (1,0)

def coord (i : I K) : Space K →ₗ[K] K where
  toFun x := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def row (i : I K) : Space K →ₗ[K] K where
  toFun x := match i with
    | none => x.2
    | some k => (∑ j, x.1 j) - k*x.2
  map_add' x y := by
    cases i with
    | none => rfl
    | some k =>
      change (∑ j, (x+y).1 j) - k*(x+y).2 = ((∑ j, x.1 j)-k*x.2) + ((∑ j, y.1 j)-k*y.2)
      simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, Finset.sum_add_distrib]
      ring
  map_smul' a x := by
    cases i with
    | none => rfl
    | some k =>
      change (∑ j, (a • x).1 j) - k*(a • x).2 = a * ((∑ j, x.1 j)-k*x.2)
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd, ← Finset.mul_sum]
      ring

def pencil (i : I K) : Space K := match i with
  | none => t K
  | some k => s K - k • t K

@[simp] theorem coord_e (i j : I K) : coord K i (e K j) = if i=j then 1 else 0 := by
  classical
  simp [coord,e,Pi.single_apply]

@[simp] theorem coord_t (i : I K) : coord K i (t K) = 0 := rfl
@[simp] theorem coord_s (i : I K) : coord K i (s K) = 1 := rfl

@[simp] theorem e_snd (i : I K) : (e K i).2 = 0 := by classical rfl

@[simp] theorem row_e (i j : I K) : row K i (e K j) = if i.isSome then 1 else 0 := by
  classical
  cases i with
  | none => rfl
  | some k =>
    change (∑ j', Pi.single j 1 j') - k*0 = 1
    simp only [mul_zero,sub_zero,Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem row_nonzero (i : I K) : row K i ≠ 0 := by
  intro h
  cases i with
  | none => have h' := LinearMap.congr_fun h (t K); simp [row,t] at h'
  | some k => have h' := LinearMap.congr_fun h (e K none); simp at h'

theorem e_nonzero (i : I K) : e K i ≠ 0 := by
  intro h
  have h' := congrArg (coord K i) h
  simp at h'

theorem pencil_nonzero (i : I K) : pencil K i ≠ 0 := by
  intro h
  cases i with
  | none => have h' := congrArg Prod.snd h; simp [pencil,t] at h'
  | some k => have h' := congrArg (coord K none) h; simp [pencil] at h'

theorem coord_nonzero (i : I K) : coord K i ≠ 0 := by
  intro h
  have h' := LinearMap.congr_fun h (e K i)
  simp at h'

/-- The full pencil of row functionals covers the domain by its kernels. -/
theorem exists_row_zero (x : Space K) : ∃ i, row K i x = 0 := by
  by_cases hx : x.2 = 0
  · exact ⟨none,hx⟩
  · refine ⟨some ((∑ j, x.1 j)/x.2), ?_⟩
    simp [row, div_mul_cancel₀ _ hx]

/-- The full pencil of column vectors is met by the kernel of every linear functional. -/
theorem exists_pencil_zero (f : Space K →ₗ[K] K) : ∃ i, f (pencil K i) = 0 := by
  by_cases hf : f (t K) = 0
  · exact ⟨none,hf⟩
  · refine ⟨some (f (s K) / f (t K)), ?_⟩
    simp [pencil, smul_eq_mul, div_mul_cancel₀ _ hf]

/-- Two families of rank-one operators, related by transposition in the coordinate basis. -/
def Rgen (i : I K) : Space K →ₗ[K] Space K := (row K i).smulRight (e K i)
def Sgen (i : I K) : Space K →ₗ[K] Space K := (coord K i).smulRight (pencil K i)

def R : (I K → K) →ₗ[K] (Space K →ₗ[K] Space K) := Fintype.linearCombination K (Rgen K)
def S : (I K → K) →ₗ[K] (Space K →ₗ[K] Space K) := Fintype.linearCombination K (Sgen K)

def param : Params K →ₗ[K] (Space K →ₗ[K] Space K) :=
  (R K).comp (LinearMap.fst K _ _) + (S K).comp (LinearMap.snd K _ _)

@[simp] theorem param_apply (a b : I K → K) : param K (a,b) = R K a + S K b := rfl

@[simp] theorem R_coord (a : I K → K) (x : Space K) (i : I K) :
    coord K i (R K a x) = a i * row K i x := by
  classical
  simp only [R, Fintype.linearCombination_apply, LinearMap.sum_apply, map_sum, Rgen,
    LinearMap.smulRight_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, coord_e]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

@[simp] theorem R_snd (a : I K → K) (x : Space K) : (R K a x).2 = 0 := by
  classical
  simp [R,Fintype.linearCombination_apply,LinearMap.sum_apply,Rgen,LinearMap.smulRight_apply,
    LinearMap.smul_apply,Prod.snd_sum,Prod.smul_snd]

theorem S_coord_constant (b : I K → K) (x : Space K) (i j : I K) :
    coord K i (S K b x) = coord K j (S K b x) := by
  classical
  simp only [S,Fintype.linearCombination_apply,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,
    map_smul,Sgen,LinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro k _
  cases k <;> simp [pencil]

/-- At every input, the two summands cannot cancel except when both are zero. -/
theorem evaluation_separation (a b : I K → K) (x : Space K) :
    (R K a + S K b) x = 0 ↔ R K a x = 0 ∧ S K b x = 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := exists_row_zero K x
    have hr : coord K i (R K a x) = 0 := by simp [hi]
    have hs : coord K i (S K b x) = 0 := by
      have hh := congrArg (coord K i) h
      simpa [hr] using hh
    have hs0 : S K b x = 0 := by
      apply Prod.ext
      · funext j
        exact (S_coord_constant K b x j i).trans hs
      · have hh := congrArg Prod.snd h
        simpa using hh
    refine ⟨?_,hs0⟩
    simpa [hs0] using h
  · rintro ⟨ha,hb⟩
    simp [ha,hb]

theorem vector_decomposition (x : Space K) :
    x = (∑ i : I K, x.1 i • e K i) + x.2 • t K := by
  classical
  apply Prod.ext
  · funext j
    simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sum,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul]
    simp only [e,t,Pi.single_apply,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_zero,add_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · simp [t,Prod.snd_sum]

/-- Every functional is determined by the coordinate vectors and the last vector. -/
theorem functional_zero (f : Space K →ₗ[K] K) (he : ∀ i, f (e K i) = 0)
    (ht : f (t K) = 0) : f = 0 := by
  apply LinearMap.ext
  intro x
  conv_lhs => rw [vector_decomposition K x]
  simp [he,ht]

theorem S_e (b : I K → K) (i : I K) : S K b (e K i) = b i • pencil K i := by
  classical
  simp only [S,Fintype.linearCombination_apply,LinearMap.sum_apply,Sgen,LinearMap.smulRight_apply,
    LinearMap.smul_apply,coord_e]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

@[simp] theorem S_t (b : I K → K) : S K b (t K) = 0 := by
  simp [S,Fintype.linearCombination_apply,LinearMap.sum_apply,Sgen,LinearMap.smulRight_apply,
    LinearMap.smul_apply]

theorem R_e_constant (a : I K → K) (i j : I K) : R K a (e K i) = R K a (e K j) := by
  apply Prod.ext
  · funext k
    change coord K k (R K a (e K i)) = coord K k (R K a (e K j))
    simp
  · simp

/-- At every output functional, the two pullbacks cannot cancel except when both vanish. -/
theorem dual_separation (a b : I K → K) (f : Space K →ₗ[K] K) :
    f.comp (R K a + S K b) = 0 ↔ f.comp (R K a) = 0 ∧ f.comp (S K b) = 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := exists_pencil_zero K f
    have hs : f (S K b (e K i)) = 0 := by rw [S_e,map_smul,hi,smul_zero]
    have hr : f (R K a (e K i)) = 0 := by
      have hh := LinearMap.congr_fun h (e K i)
      simpa [hs] using hh
    have hr_e (j : I K) : f (R K a (e K j)) = 0 := by rw [R_e_constant K a j i,hr]
    have hr_t : f (R K a (t K)) = 0 := by
      have hh := LinearMap.congr_fun h (t K)
      simpa using hh
    have hR : f.comp (R K a) = 0 := functional_zero K _ hr_e hr_t
    exact ⟨hR, by simpa [LinearMap.comp_add,hR] using h⟩
  · rintro ⟨ha,hb⟩
    simp [LinearMap.comp_add,ha,hb]

theorem R_eq_zero (a : I K → K) (h : R K a = 0) : a = 0 := by
  funext i
  obtain ⟨x,hx⟩ : ∃ x, row K i x ≠ 0 := by
    by_contra! H
    apply row_nonzero K i
    apply LinearMap.ext
    intro x
    exact H x
  have hh := congrArg (fun M : Space K →ₗ[K] Space K => coord K i (M x)) h
  have ha : a i * row K i x = 0 := by simpa using hh
  exact (mul_eq_zero.mp ha).resolve_right hx

theorem S_eq_zero (b : I K → K) (h : S K b = 0) : b = 0 := by
  funext i
  have hh := LinearMap.congr_fun h (e K i)
  rw [S_e] at hh
  exact (smul_eq_zero.mp (by simpa using hh)).resolve_right (pencil_nonzero K i)

theorem param_injective : Function.Injective (param K) := by
  intro p q h
  have hz : param K (p-q) = 0 := by rw [map_sub,h,sub_self]
  generalize hdiff : p-q = z at hz
  obtain ⟨a,b⟩ := z
  have hr (x : Space K) := (evaluation_separation K a b x).mp (by simpa using LinearMap.congr_fun hz x)
  have hR : R K a = 0 := LinearMap.ext (fun x => (hr x).1)
  have hS : S K b = 0 := LinearMap.ext (fun x => (hr x).2)
  apply sub_eq_zero.mp
  rw [hdiff]
  exact Prod.ext (R_eq_zero K a hR) (S_eq_zero K b hS)

abbrev C := LinearMap.range (param K)

def paramEquiv : Params K ≃ₗ[K] C K := LinearEquiv.ofInjective (param K) (param_injective K)

/-- Multiply the second set of generator coefficients by a nonzero scalar. -/
def scale (lmb : K) (hlmb : lmb ≠ 0) : Params K ≃ₗ[K] Params K where
  toFun p := (p.1, lmb • p.2)
  invFun p := (p.1, lmb⁻¹ • p.2)
  left_inv p := by simp [smul_smul,inv_mul_cancel₀ hlmb]
  right_inv p := by simp [smul_smul,mul_inv_cancel₀ hlmb]
  map_add' p q := by simp [smul_add]
  map_smul' a p := by simp [smul_comm lmb a]

def psi (lmb : K) (hlmb : lmb ≠ 0) : C K ≃ₗ[K] C K :=
  (paramEquiv K).symm ≪≫ₗ scale K lmb hlmb ≪≫ₗ paramEquiv K

@[simp] theorem psi_param (lmb : K) (hlmb : lmb ≠ 0) (a b : I K → K) :
    (psi K lmb hlmb (paramEquiv K (a,b))).val = R K a + S K (lmb • b) := by
  simp [psi,scale,paramEquiv]

theorem preserves_kernel (lmb : K) (hlmb : lmb ≠ 0) (c : C K) :
    LinearMap.ker (psi K lmb hlmb c).val = LinearMap.ker c.val := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (paramEquiv K).surjective c
  rw [psi_param]
  change LinearMap.ker (R K a + S K (lmb • b)) = LinearMap.ker (R K a + S K b)
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,evaluation_separation,evaluation_separation]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_zero, hlmb, false_or]

theorem preserves_range (lmb : K) (hlmb : lmb ≠ 0) (c : C K) :
    LinearMap.range (psi K lmb hlmb c).val = LinearMap.range c.val := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (paramEquiv K).surjective c
  rw [psi_param]
  change LinearMap.range (R K a + S K (lmb • b)) = LinearMap.range (R K a + S K b)
  apply (Subspace.dualAnnihilator_inj).mp
  rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range, ← LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  ext f
  change f.comp (R K a + S K (lmb • b)) = 0 ↔ f.comp (R K a + S K b) = 0
  rw [dual_separation,dual_separation]
  simp only [map_smul, LinearMap.comp_smul, smul_eq_zero, hlmb, false_or]

/-- The coordinate and pencil columns are eigenvectors of the left factor in any two-sided extension. -/
theorem eigen_of_rank_one (A B : Space K ≃ₗ[K] Space K) (f : Space K →ₗ[K] K) (hf : f ≠ 0)
    (v : Space K) (hv : v ≠ 0) (c : K)
    (h : ∀ x, A (f (B x) • v) = c • f x • v) :
    ∃ d : K, d ≠ 0 ∧ A v = d • v := by
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! H
    apply hf
    apply LinearMap.ext
    intro x
    exact H x
  have he := h (B.symm y)
  rw [B.apply_symm_apply,map_smul,← smul_assoc,smul_eq_mul] at he
  have hA : A v = ((f y)⁻¹ * (c * f (B.symm y))) • v := by
    have hh := congrArg (fun z : Space K => (f y)⁻¹ • z) he
    simpa [smul_smul,inv_mul_cancel₀ hy] using hh
  refine ⟨_,?_,hA⟩
  intro hd
  apply hv
  apply A.injective
  simpa [hd] using hA

/-- If an automorphism preserves every coordinate and pencil line, it is scalar. -/
theorem scalar_from_lines (A : Space K ≃ₗ[K] Space K)
    (he : ∀ i : I K, ∃ c : K, c ≠ 0 ∧ A (e K i) = c • e K i)
    (hp : ∀ i : I K, ∃ c : K, c ≠ 0 ∧ A (pencil K i) = c • pencil K i) :
    ∃ d : K, d ≠ 0 ∧ ∀ x, A x = d • x := by
  obtain ⟨d,hd,hAs⟩ := hp (some 0)
  simp [pencil] at hAs
  obtain ⟨c,hc,hAt⟩ := hp none
  change A (t K) = c • t K at hAt
  obtain ⟨b,hb,hAb⟩ := hp (some 1)
  simp only [pencil,one_smul,map_sub,hAs,hAt,smul_sub] at hAb
  have hdb : d = b := by
    have hh := congrArg (coord K none) hAb
    simpa [smul_eq_mul] using hh
  have hcb : c = b := by
    have hh := congrArg Prod.snd hAb
    change d*0 - c*1 = b*0 - b*1 at hh
    simpa using hh
  have hAt' : A (t K) = d • t K := by rw [hAt,hcb,← hdb]
  choose a ha hA using he
  have hs : s K = ∑ i : I K, e K i := by
    have h := vector_decomposition K (s K)
    simpa [s] using h
  have hdiag : ∑ i : I K, a i • e K i = d • s K := by
    have hh := hAs
    conv_lhs at hh => rw [hs,map_sum]
    simp_rw [hA] at hh
    exact hh
  have hi (i : I K) : a i = d := by
    have hh := congrArg (coord K i) hdiag
    simp only [map_sum,map_smul,coord_e,smul_eq_mul,coord_s,mul_one] at hh
    rw [Finset.sum_eq_single i] at hh
    · simpa using hh
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  refine ⟨d,hd,fun x => ?_⟩
  conv_lhs => rw [vector_decomposition K x,map_add,map_sum]
  conv_rhs => rw [vector_decomposition K x,smul_add,Finset.smul_sum]
  simp_rw [map_smul,hA,hAt',hi,smul_comm d]

@[simp] theorem param_Rgen (i : I K) : param K (Pi.single i 1,0) = Rgen K i := by
  simp [param,R]
@[simp] theorem param_Sgen (i : I K) : param K (0,Pi.single i 1) = Sgen K i := by
  simp [param,S]

/-- The isometry cannot be the restriction of any two-sided linear map. -/
theorem no_two_sided (lmb : K) (hlmb : lmb ≠ 0) (hlmb1 : lmb ≠ 1) :
    ¬ ∃ A B : Space K ≃ₗ[K] Space K, ∀ c : C K,
      (psi K lmb hlmb c).val = A.toLinearMap.comp (c.val.comp B.toLinearMap) := by
  rintro ⟨A,B,h⟩
  have hR (i : I K) (x : Space K) : A (row K i (B x) • e K i) = row K i x • e K i := by
    have hh := LinearMap.congr_fun (h (paramEquiv K (Pi.single i 1,0))) x
    rw [psi_param] at hh
    change (R K (Pi.single i 1) + S K (lmb • 0)) x = A ((param K (Pi.single i 1,0)) (B x)) at hh
    simpa [R,Rgen,LinearMap.smulRight_apply] using hh.symm
  have hS (i : I K) (x : Space K) : A (coord K i (B x) • pencil K i) = lmb • coord K i x • pencil K i := by
    have hh := LinearMap.congr_fun (h (paramEquiv K (0,Pi.single i 1))) x
    rw [psi_param] at hh
    change (R K 0 + S K (lmb • Pi.single i 1)) x = A ((param K (0,Pi.single i 1)) (B x)) at hh
    simpa [S,Sgen,LinearMap.smulRight_apply] using hh.symm
  have he (i : I K) := eigen_of_rank_one K A B (row K i) (row_nonzero K i) (e K i) (e_nonzero K i) 1 (by simpa using hR i)
  have hp (i : I K) := eigen_of_rank_one K A B (coord K i) (coord_nonzero K i) (pencil K i) (pencil_nonzero K i) lmb (hS i)
  obtain ⟨d,hd,hdA⟩ := scalar_from_lines K A he hp
  have hrow (i : I K) (x : Space K) : d * row K i (B x) = row K i x := by
    have hh := hR i x
    rw [hdA,smul_smul] at hh
    exact smul_left_injective K (e_nonzero K i) hh
  have hcoord (i : I K) (x : Space K) : d * coord K i (B x) = lmb * coord K i x := by
    have hh := hS i x
    rw [hdA,smul_smul,smul_smul] at hh
    exact smul_left_injective K (pencil_nonzero K i) hh
  have hsum : d * (∑ j : I K, (B (e K none)).1 j) = lmb * (∑ j : I K, (e K none).1 j) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hcoord j (e K none))
  have h0 := hrow (some 0) (e K none)
  change d * ((∑ j : I K, (B (e K none)).1 j) - 0*(B (e K none)).2) = ((∑ j : I K, (e K none).1 j) - 0*(e K none).2) at h0
  simp only [zero_mul,sub_zero] at h0
  rw [h0] at hsum
  have hone : (∑ j : I K, (e K none).1 j) = 1 := by
    have hh := row_e K (some 0) none
    change (∑ j : I K, (e K none).1 j) - (0 : K)*(e K none).2 = 1 at hh
    simpa using hh
  rw [hone,mul_one] at hsum
  exact hlmb1 hsum.symm

/-- Transposition exchanges the two generator families. -/
def transposeCode : C K ≃ₗ[K] C K :=
  (paramEquiv K).symm ≪≫ₗ LinearEquiv.prodComm K _ _ ≪≫ₗ paramEquiv K

@[simp] theorem transpose_param (a b : I K → K) :
    (transposeCode K (paramEquiv K (a,b))).val = R K b + S K a := by
  simp [transposeCode,paramEquiv]

/-- Each coordinate vector of the square ambient space, including the final coordinate. -/
def basisVector (i : Option (I K)) : Space K := match i with
  | none => t K
  | some j => e K j

def basisCoord (i : Option (I K)) : Space K →ₗ[K] K := match i with
  | none => LinearMap.snd K _ _
  | some j => coord K j

theorem row_pencil_pairing (i : I K) (j : Option (I K)) :
    row K i (basisVector K j) = basisCoord K j (pencil K i) := by
  cases j with
  | none => cases i <;> simp [row,pencil,basisVector,basisCoord,s,t]
  | some j => cases i <;> simp [pencil,basisVector,basisCoord]

theorem coord_e_pairing (i : I K) (j : Option (I K)) :
    coord K i (basisVector K j) = basisCoord K j (e K i) := by
  cases j <;> simp [basisVector,basisCoord,eq_comm]

theorem transpose_generator (i : I K) (j k : Option (I K)) :
    basisCoord K j (Rgen K i (basisVector K k)) =
      basisCoord K k (Sgen K i (basisVector K j)) := by
  simp only [Rgen,Sgen,LinearMap.smulRight_apply,map_smul,smul_eq_mul]
  rw [row_pencil_pairing,coord_e_pairing,mul_comm]

theorem transpose_family (a : I K → K) (j k : Option (I K)) :
    basisCoord K j (R K a (basisVector K k)) =
      basisCoord K k (S K a (basisVector K j)) := by
  simp only [R,S,Fintype.linearCombination_apply,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,map_smul]
  exact Finset.sum_congr rfl (fun i _ => by rw [transpose_generator])

/-- TransposeCode is the actual matrix transpose in the displayed coordinate basis. -/
theorem transpose_coefficients (c : C K) (j k : Option (I K)) :
    basisCoord K j ((transposeCode K c).val (basisVector K k)) =
      basisCoord K k (c.val (basisVector K j)) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (paramEquiv K).surjective c
  rw [transpose_param]
  change basisCoord K j ((R K b + S K a) (basisVector K k)) =
      basisCoord K k ((R K a + S K b) (basisVector K j))
  simp only [LinearMap.add_apply,map_add]
  rw [transpose_family K b j k,← transpose_family K a k j,add_comm]

/-- A transformed rank-one map has its column vector in the target column line. -/
theorem column_image (A B : Space K ≃ₗ[K] Space K) (f g : Space K →ₗ[K] K) (hf : f ≠ 0)
    (v w : Space K) (hv : v ≠ 0)
    (h : ∀ x, A (f (B x) • v) = g x • w) :
    ∃ d : K, d ≠ 0 ∧ A v = d • w := by
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! H
    apply hf
    apply LinearMap.ext
    intro x
    exact H x
  have he := h (B.symm y)
  rw [B.apply_symm_apply,map_smul] at he
  have hA : A v = ((f y)⁻¹ * g (B.symm y)) • w := by
    have hh := congrArg (fun z : Space K => (f y)⁻¹ • z) he
    simpa [smul_smul,inv_mul_cancel₀ hy] using hh
  refine ⟨_,?_,hA⟩
  intro hd
  apply hv
  apply A.injective
  simpa [hd] using hA

/-- Transposed two-sided maps fail already on three generators: their pencil
 columns satisfy a relation, whereas the three corresponding coordinate columns do not. -/
theorem no_transposed_extension (lmb : K) (hlmb : lmb ≠ 0) :
    ¬ ∃ A B : Space K ≃ₗ[K] Space K, ∀ c : C K,
      (psi K lmb hlmb c).val = A.toLinearMap.comp ((transposeCode K c).val.comp B.toLinearMap) := by
  rintro ⟨A,B,h⟩
  have hR (i : I K) (x : Space K) : A (coord K i (B x) • pencil K i) = row K i x • e K i := by
    have hh := LinearMap.congr_fun (h (paramEquiv K (Pi.single i 1,0))) x
    rw [psi_param,transpose_param] at hh
    simpa [R,S,Rgen,Sgen,LinearMap.smulRight_apply] using hh.symm
  have hcol (i : I K) := column_image K A B (coord K i) (row K i) (coord_nonzero K i) (pencil K i) (e K i) (pencil_nonzero K i) (hR i)
  obtain ⟨d0,_,h0⟩ := hcol (some 0)
  obtain ⟨d1,hd1,h1⟩ := hcol (some 1)
  obtain ⟨di,_,hi⟩ := hcol none
  have hrel : pencil K (some 1) = pencil K (some 0) - pencil K none := by simp [pencil]
  have hh := congrArg A hrel
  rw [map_sub,h0,h1,hi] at hh
  have hcoord := congrArg (coord K (some 1)) hh
  simp [smul_eq_mul,one_ne_zero] at hcoord
  exact hd1 hcoord

/-- The actual code is the span of its rank-one generators. -/
def generators (i : I K ⊕ I K) : Space K →ₗ[K] Space K := Sum.elim (Rgen K) (Sgen K) i

def generator_rows (i : I K ⊕ I K) : Space K →ₗ[K] K := Sum.elim (row K) (coord K) i

def generator_columns (i : I K ⊕ I K) : Space K := Sum.elim (e K) (pencil K) i

theorem generator_outer_product (i : I K ⊕ I K) :
    generators K i = (generator_rows K i).smulRight (generator_columns K i) := by cases i <;> rfl

theorem generator_rows_nonzero (i : I K ⊕ I K) : generator_rows K i ≠ 0 := by
  cases i with
  | inl j => exact row_nonzero K j
  | inr j => exact coord_nonzero K j

theorem generator_columns_nonzero (i : I K ⊕ I K) : generator_columns K i ≠ 0 := by
  cases i with
  | inl j => exact e_nonzero K j
  | inr j => exact pencil_nonzero K j

theorem code_span : C K = Submodule.span K (Set.range (generators K)) := by
  let W := Submodule.span K (Set.range (generators K))
  have hR (i : I K) : Rgen K i ∈ W := Submodule.subset_span (Set.mem_range_self (Sum.inl i))
  have hS (i : I K) : Sgen K i ∈ W := Submodule.subset_span (Set.mem_range_self (Sum.inr i))
  apply le_antisymm
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    change R K a + S K b ∈ W
    simp only [R,S,Fintype.linearCombination_apply]
    apply W.add_mem
    · exact W.sum_mem (fun i _ => W.smul_mem _ (hR i))
    · exact W.sum_mem (fun i _ => W.smul_mem _ (hS i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl j => exact ⟨(Pi.single j 1,0),param_Rgen K j⟩
    | inr j => exact ⟨(0,Pi.single j 1),param_Sgen K j⟩

theorem is_rank_one_generated :
    C K = Submodule.span K (Set.range (fun i : I K ⊕ I K =>
      (generator_rows K i).smulRight (generator_columns K i))) := by
  rw [code_span]
  exact congrArg (fun f => Submodule.span K (Set.range f)) (funext (generator_outer_product K))

theorem code_finrank : Module.finrank K (C K) = 2 * (Fintype.card K + 1) := by
  rw [← (paramEquiv K).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_option]
  omega

theorem ambient_finrank : Module.finrank K (Space K) = Fintype.card K + 2 := by
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_option,Module.finrank_self]

/-- For every finite field with more than two elements, a rank-one generated
 code admits a linear automorphism preserving every kernel and every range but
 admitting neither a two-sided nor a transposed two-sided extension. -/
theorem rank_one_extension_counterexample (hq : 3 ≤ Fintype.card K) :
    ∃ lmb : K, ∃ hlmb : lmb ≠ 0, lmb ≠ 1 ∧
      (∀ c : C K, LinearMap.ker (psi K lmb hlmb c).val = LinearMap.ker c.val) ∧
      (∀ c : C K, LinearMap.range (psi K lmb hlmb c).val = LinearMap.range c.val) ∧
      (∀ i, generator_rows K i ≠ 0 ∧ generator_columns K i ≠ 0) ∧
      C K = Submodule.span K (Set.range (fun i : I K ⊕ I K =>
        (generator_rows K i).smulRight (generator_columns K i))) ∧
      (¬ ∃ A B : Space K ≃ₗ[K] Space K, ∀ c : C K,
        (psi K lmb hlmb c).val = A.toLinearMap.comp (c.val.comp B.toLinearMap)) ∧
      (¬ ∃ A B : Space K ≃ₗ[K] Space K, ∀ c : C K,
        (psi K lmb hlmb c).val = A.toLinearMap.comp ((transposeCode K c).val.comp B.toLinearMap)) := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : K, a ∉ ({0,1} : Finset K) := by
    by_contra! H
    have he : ({0,1} : Finset K) = Finset.univ := Finset.eq_univ_of_forall H
    have hc := congrArg Finset.card he
    rw [Finset.card_pair zero_ne_one, Finset.card_univ] at hc
    omega
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have ha1 : a ≠ 1 := fun h => ha (by simp [h])
  exact ⟨a,ha0,ha1,preserves_kernel K a ha0,preserves_range K a ha0,
    fun i => ⟨generator_rows_nonzero K i,generator_columns_nonzero K i⟩,
    is_rank_one_generated K,no_two_sided K a ha0 ha1,no_transposed_extension K a ha0⟩

/-- Explicit spot checks identify the coordinate functions as the dual basis. -/
theorem basis_kronecker (i j : Option (I K)) :
    basisCoord K i (basisVector K j) = if i=j then 1 else 0 := by
  classical
  cases i with
  | none => cases j <;> simp [basisCoord,basisVector,t]
  | some i => cases j <;> simp [basisCoord,basisVector]

/-- Existential form of the extension counterexample, including its rank,
 dimension, transpose interpretation and all codeword kernel and image conditions. -/
theorem exists_rank_metric_counterexample (hq : 3 ≤ Fintype.card K) :
    ∃ (D : Submodule K (Space K →ₗ[K] Space K)) (Ψ T : D ≃ₗ[K] D)
      (u : I K ⊕ I K → Space K →ₗ[K] K) (v : I K ⊕ I K → Space K),
      Module.finrank K (Space K) = Fintype.card K + 2 ∧
      Module.finrank K D = 2 * (Fintype.card K + 1) ∧
      (∀ i, u i ≠ 0 ∧ v i ≠ 0) ∧
      D = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))) ∧
      (∀ c : D, LinearMap.ker (Ψ c).val = LinearMap.ker c.val) ∧
      (∀ c : D, LinearMap.range (Ψ c).val = LinearMap.range c.val) ∧
      (∀ c : D, Module.finrank K (LinearMap.range (Ψ c).val) = Module.finrank K (LinearMap.range c.val)) ∧
      (∀ (c : D) (j k : Option (I K)),
        basisCoord K j ((T c).val (basisVector K k)) = basisCoord K k (c.val (basisVector K j))) ∧
      (¬ ∃ A B : Space K ≃ₗ[K] Space K, ∀ c : D,
        (Ψ c).val = A.toLinearMap.comp (c.val.comp B.toLinearMap)) ∧
      (¬ ∃ A B : Space K ≃ₗ[K] Space K, ∀ c : D,
        (Ψ c).val = A.toLinearMap.comp ((T c).val.comp B.toLinearMap)) := by
  obtain ⟨a,ha0,_,hker,him,hgen,hspan,hn,ht⟩ := rank_one_extension_counterexample K hq
  exact ⟨C K, psi K a ha0, transposeCode K, generator_rows K, generator_columns K,
    ambient_finrank K,code_finrank K,hgen,hspan,hker,him,
    fun c => congrArg (fun W : Submodule K (Space K) => Module.finrank K W) (him c),
    transpose_coefficients K,hn,ht⟩

end
end DiscreteGeometry.RankMetricCounterexample
