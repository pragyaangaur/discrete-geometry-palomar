module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic
open scoped BigOperators
set_option linter.unusedSectionVars false
@[expose] public section

namespace DiscreteGeometry.SaturationFive
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]

def coeff (α : F) (a b : K) : F :=
  algebraMap K F a + algebraMap K F b * α

def coeffMap (α : F) : K × K →ₗ[K] F where
  toFun p := coeff α p.1 p.2
  map_add' p q := by simp [coeff, add_mul]; ring
  map_smul' c p := by simp [coeff, Algebra.smul_def]; ring

def W (α : F) : Submodule K F := (coeffMap (K := K) α).range

theorem mem_W (α x : F) : x ∈ W (K := K) α ↔ ∃ a b : K, coeff α a b = x := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨(a,b),h⟩

def Independent (α : F) : Prop :=
  LinearIndependent K (fun i : Fin 4 => α ^ (i : ℕ))

theorem coeff_zero {α : F} (h : Independent (K := K) α) (a b c d : K)
    (he : algebraMap K F a + algebraMap K F b * α +
      algebraMap K F c * α^2 + algebraMap K F d * α^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h' := (Fintype.linearIndependent_iff.mp h) ![a,b,c,d]
  have hs : ∑ i : Fin 4, (![a,b,c,d] : Fin 4 → K) i • α ^ (i : ℕ) = 0 := by
    simpa [Fin.sum_univ_four, Algebra.smul_def, add_assoc] using he
  have hh := h' hs
  exact ⟨hh 0,hh 1,hh 2,hh 3⟩

theorem coeff_eq_zero {α : F} (h : Independent (K := K) α) (a b : K)
    (he : coeff α a b = 0) : a = 0 ∧ b = 0 := by
  have hh := coeff_zero h a b 0 0 (by simpa [coeff] using he)
  exact ⟨hh.1,hh.2.1⟩

theorem alpha_ne_zero {α : F} (h : Independent (K := K) α) : α ≠ 0 := by
  intro he
  have hh := coeff_eq_zero h 0 1 (by simp [coeff, he])
  exact one_ne_zero hh.2

theorem dim_W {α : F} (h : Independent (K := K) α) :
    Module.finrank K (W (K := K) α) = 2 := by
  have hi : Function.Injective (coeffMap (K := K) α) := by
    intro x y he
    have hz : coeff α (x.1-y.1) (x.2-y.2) = 0 := by
      change coeff α x.1 x.2 = coeff α y.1 y.2 at he
      simp only [coeff,map_sub] at *
      linear_combination he
    obtain ⟨h1,h2⟩ := coeff_eq_zero h _ _ hz
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  rw [W,LinearMap.finrank_range_of_inj hi,Module.finrank_prod,Module.finrank_self]

def denom (α : F) : Option K → F
  | none => α
  | some t => coeff α 1 t

theorem denom_ne_zero {α : F} (h : Independent (K := K) α) (i : Option K) :
    denom α i ≠ 0 := by
  cases i with
  | none => exact alpha_ne_zero h
  | some t =>
    intro he
    exact one_ne_zero (coeff_eq_zero h 1 t he).1

def ratios (α : F) (i : Option K) : Finset F :=
  Finset.univ.image (fun p : K × K => coeff α p.1 p.2 / denom α i)

def scalars : Finset F := Finset.univ.image (algebraMap K F)

def bad (α : F) : Finset F := Finset.univ.biUnion (ratios (K := K) α)

theorem scalars_card : (scalars (K := K) (F := F)).card = Fintype.card K := by
  rw [scalars,Finset.card_image_of_injective _ (algebraMap K F).injective,Finset.card_univ]

theorem scalars_subset {α : F} (h : Independent (K := K) α) (i : Option K) :
    scalars (K := K) (F := F) ⊆ ratios α i := by
  intro x hx
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
  apply Finset.mem_image.mpr
  refine ⟨(match i with | none => 0 | some _ => k,
      match i with | none => k | some t => k*t),Finset.mem_univ _,?_⟩
  apply (div_eq_iff (denom_ne_zero h i)).mpr
  cases i <;> simp [coeff,denom]; ring

theorem ratios_card (α : F) (i : Option K) :
    (ratios α i).card ≤ Fintype.card K * Fintype.card K := by
  calc
    _ ≤ (Finset.univ : Finset (K × K)).card := Finset.card_image_le
    _ = _ := by simp

theorem bad_card {α : F} (h : Independent (K := K) α) :
    (bad (K := K) α).card ≤ Fintype.card K ^ 3 := by
  let q := Fintype.card K
  let S : Finset F := scalars (K := K)
  let D : Finset F := Finset.univ.biUnion (fun i : Option K => ratios α i \ S)
  have hs : (bad (K := K) α) ⊆ S ∪ D := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hi,hxS⟩⟩)
  have hS : S.card = q := scalars_card
  have hD : D.card ≤ (q+1)*(q*q-q) := by
    change (Finset.univ.biUnion _).card ≤ _
    rw [← Fintype.card_option, ← Finset.card_univ]
    apply Finset.card_biUnion_le_card_mul
    intro i _
    rw [Finset.card_sdiff_of_subset (scalars_subset h i),hS]
    exact Nat.sub_le_sub_right (ratios_card α i) _
  have hq : 0 < q := Fintype.card_pos
  have hle : q ≤ q*q := by nlinarith
  have he : q + (q+1)*(q*q-q) = q^3 := by
    rw [Nat.mul_sub_left_distrib, ← Nat.add_sub_assoc (Nat.mul_le_mul_left _ hle)]
    have he' : q + (q+1)*(q*q) = q^3 + (q+1)*q := by ring
    rw [he',Nat.add_sub_cancel]
  calc
    _ ≤ (S ∪ D).card := Finset.card_le_card hs
    _ ≤ S.card + D.card := Finset.card_union_le _ _
    _ ≤ q + (q+1)*(q*q-q) := by omega
    _ = _ := he

theorem mem_bad {α : F} (h : Independent (K := K) α) (z : F) :
    z ∈ bad (K := K) α ↔ ∃ x ∈ W (K := K) α, ∃ y ∈ W (K := K) α, y ≠ 0 ∧ z*y=x := by
  constructor
  · intro hl
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨⟨a,b⟩,_,he⟩ := Finset.mem_image.mp hi
    have hy : denom α i ∈ W (K := K) α := by
      apply (mem_W _ _).mpr
      cases i with
      | none => exact ⟨0,1,by simp [coeff,denom]⟩
      | some t => exact ⟨1,t,rfl⟩
    refine ⟨coeff α a b,(mem_W _ _).mpr ⟨a,b,rfl⟩,denom α i,hy,denom_ne_zero h i,?_⟩
    exact (div_eq_iff (denom_ne_zero h i)).mp he |>.symm
  · rintro ⟨x,hx,y,hy,hn,he⟩
    obtain ⟨a,b,rfl⟩ := (mem_W _ _).mp hx
    obtain ⟨c,d,rfl⟩ := (mem_W _ _).mp hy
    by_cases hc : c=0
    · subst c
      have hd : d≠0 := by intro hd; exact hn (by simp [coeff,hd])
      have hd' : algebraMap K F d ≠ 0 := (map_ne_zero _).mpr hd
      refine Finset.mem_biUnion.mpr ⟨none,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨(a/d,b/d),Finset.mem_univ _,?_⟩⟩
      apply (div_eq_iff (denom_ne_zero h none)).mpr
      simp only [coeff,denom,map_div₀,map_zero,zero_add] at *
      field_simp
      linear_combination -he
    · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
      refine Finset.mem_biUnion.mpr ⟨some (d/c),Finset.mem_univ _,Finset.mem_image.mpr
        ⟨(a/c,b/c),Finset.mem_univ _,?_⟩⟩
      apply (div_eq_iff (denom_ne_zero h (some (d/c)))).mpr
      simp only [coeff,denom,map_div₀,map_one] at *
      field_simp
      linear_combination -he

theorem one_mem_W (α : F) : (1:F) ∈ W (K := K) α :=
  (mem_W _ _).mpr ⟨1,0,by simp [coeff]⟩

theorem alpha_mem_W (α : F) : α ∈ W (K := K) α :=
  (mem_W _ _).mpr ⟨0,1,by simp [coeff]⟩

theorem bad_not_additive {α : F} (h : Independent (K := K) α) :
    α ∈ bad (K := K) α ∧ α⁻¹ ∈ bad (K := K) α ∧ α+α⁻¹ ∉ bad (K := K) α := by
  have hn := alpha_ne_zero h
  refine ⟨(mem_bad h _).mpr ⟨α,alpha_mem_W _,1,one_mem_W _,one_ne_zero,by simp⟩,
    (mem_bad h _).mpr ⟨1,one_mem_W _,α,alpha_mem_W _,hn,by simp [hn]⟩,?_⟩
  intro hb
  obtain ⟨x,hx,y,hy,hy0,he⟩ := (mem_bad h _).mp hb
  obtain ⟨c,d,rfl⟩ := (mem_W _ _).mp hx
  obtain ⟨a,b,rfl⟩ := (mem_W _ _).mp hy
  have he' : algebraMap K F a + algebraMap K F (b-c)*α +
      algebraMap K F (a-d)*α^2 + algebraMap K F b*α^3 = 0 := by
    simp only [coeff] at he
    field_simp at he
    simp only [map_sub]
    linear_combination he
  obtain ⟨ha,_,_,hb⟩ := coeff_zero h _ _ _ _ he'
  exact hy0 (by simp [coeff,ha,hb])


variable [FiniteDimensional K F]

def mulEquiv (z : F) (hz : z ≠ 0) : F ≃ₗ[K] F where
  toFun x := z*x
  invFun x := z⁻¹*x
  left_inv x := by dsimp; rw [← mul_assoc,inv_mul_cancel₀ hz,one_mul]
  right_inv x := by dsimp; rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul]
  map_add' x y := mul_add z x y
  map_smul' c x := by simp [Algebra.smul_def]; ring

theorem extend_rank (d : ℕ) (hd : d ≤ Module.finrank K F)
    (S : Submodule K F) (hS : Module.finrank K S ≤ d) :
    ∃ H : Submodule K F, S ≤ H ∧ Module.finrank K H = d := by
  induction d with
  | zero => exact ⟨S,le_rfl,by omega⟩
  | succ d ih =>
    by_cases h : Module.finrank K S = d+1
    · exact ⟨S,le_rfl,h⟩
    · obtain ⟨T,hST,hT⟩ := ih (by omega) (by omega)
      have hlt : Module.finrank K T < Module.finrank K F := by omega
      obtain ⟨v,hv⟩ := T.exists_of_finrank_lt hlt
      have hv' : v ∉ T := by simpa using hv (1 : K) one_ne_zero
      exact ⟨T ⊔ Submodule.span K {v},hST.trans le_sup_left,
        by rw [Submodule.finrank_sup_span_singleton hv',hT]⟩

theorem escape_bad {α : F} (h : Independent (K := K) α) (T : Submodule K F)
    (hT : 3 ≤ Module.finrank K T) :
    ∃ z ∈ T, z ∉ bad (K := K) α := by
  classical
  let A := Finset.univ.filter (fun x : F => x ∈ T)
  have hA : A.card = Fintype.card K ^ Module.finrank K T := by
    let : Fintype T := Fintype.ofFinite _
    rw [← Module.card_eq_pow_finrank (K := K) (V := T)]
    let e : (↑A : Type _) ≃ T := Equiv.subtypeEquivRight (fun x => by simp [A])
    exact (Fintype.card_coe A).symm.trans (Fintype.card_congr e)
  by_contra! he
  have hs : A ⊆ bad (K := K) α := by
    intro x hx
    exact he x (Finset.mem_filter.mp hx).2
  have hcard : (bad (K := K) α).card ≤ A.card := by
    calc
      _ ≤ Fintype.card K ^ 3 := bad_card h
      _ ≤ Fintype.card K ^ Module.finrank K T := Nat.pow_le_pow_right Fintype.card_pos hT
      _ = _ := hA.symm
  have heq : A = bad (K := K) α := Finset.eq_of_subset_of_card_le hs hcard
  obtain ⟨ha,hi,hsum⟩ := bad_not_additive h
  have ha' : α ∈ T := (Finset.mem_filter.mp (show α∈A from heq ▸ ha)).2
  have hi' : α⁻¹ ∈ T := (Finset.mem_filter.mp (show α⁻¹∈A from heq ▸ hi)).2
  exact hsum (he _ (T.add_mem ha' hi'))

theorem span_two_in_hyperplane {α : F} (h : Independent (K := K) α)
    (hd : Module.finrank K F = 5) (a b : F) :
    ∃ z : F, ∃ x y u v : F,
      x ∈ W (K := K) α ∧ y ∈ W (K := K) α ∧
      u ∈ W (K := K) α ∧ v ∈ W (K := K) α ∧
      a=x+z*y ∧ b=u+z*v := by
  let S := W (K := K) α ⊔ Submodule.span K {a}
  let S' := S ⊔ Submodule.span K {b}
  have hS : Module.finrank K S ≤ 3 := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq (W (K := K) α) (Submodule.span K {a})
    have hs : Module.finrank K (Submodule.span K {a}) ≤ 1 := by simpa using (finrank_span_le_card (R := K) ({a} : Set F))
    rw [dim_W h] at he
    change Module.finrank K S + _ = _ at he
    omega
  have hS' : Module.finrank K S' ≤ 4 := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span K {b})
    have hs : Module.finrank K (Submodule.span K {b}) ≤ 1 := by simpa using (finrank_span_le_card (R := K) ({b} : Set F))
    change Module.finrank K S' + _ = _ at he
    omega
  obtain ⟨H,hSH,hH⟩ := extend_rank 4 (by omega) S' hS'
  have hWH : W (K := K) α ≤ H := le_sup_left.trans (le_sup_left.trans hSH)
  have haH : a ∈ H := hSH ((le_sup_left : S ≤ S' ) ((le_sup_right : Submodule.span K {a} ≤ S) (Submodule.mem_span_singleton_self a)))
  have hbH : b ∈ H := hSH ((le_sup_right : Submodule.span K {b} ≤ S') (Submodule.mem_span_singleton_self b))
  let E := mulEquiv (K := K) α (alpha_ne_zero h)
  let H' := H.map E.symm.toLinearMap
  have hH' : Module.finrank K H' = 4 := (E.symm.finrank_map_eq H).trans hH
  let T := H ⊓ H'
  have hT : 3 ≤ Module.finrank K T := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq H H'
    have hs := Submodule.finrank_le (H ⊔ H' : Submodule K F)
    change Module.finrank K (H ⊔ H' : Submodule K F) + Module.finrank K T = _ at he
    omega
  obtain ⟨z,hz,hbad⟩ := escape_bad h T hT
  have hz0 : z ≠ 0 := by
    intro he
    subst z
    exact hbad ((mem_bad h 0).mpr ⟨0,(W α).zero_mem,1,one_mem_W _,one_ne_zero,by simp⟩)
  have hzH : z ∈ H := hz.1
  have hzaH : α*z ∈ H := by
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hz.2
    have hw' : E z = w := by rw [← he]; exact E.apply_symm_apply w
    change E z ∈ H
    rw [hw']
    exact hw
  let Z := (W (K := K) α).map (mulEquiv (K := K) z hz0).toLinearMap
  have hZ : Module.finrank K Z = 2 :=
    ((mulEquiv (K := K) z hz0).finrank_map_eq (W α)).trans (dim_W h)
  have hZH : Z ≤ H := by
    rintro v ⟨w,hw,rfl⟩
    obtain ⟨c,d,rfl⟩ := (mem_W _ _).mp hw
    change z * coeff α c d ∈ H
    have he : z * coeff α c d = c • z + d • (α*z) := by
      simp [coeff,Algebra.smul_def]; ring
    rw [he]
    exact H.add_mem (H.smul_mem c hzH) (H.smul_mem d hzaH)
  have hinf : W (K := K) α ⊓ Z = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hv.2
    have he' : z*w=v := he
    have hw0 : w≠0 := by intro he0; apply hne; simpa [he0] using he'.symm
    exact hbad ((mem_bad h _).mpr ⟨v,hv.1,w,hw,hw0,he'⟩)
  have heq : W (K := K) α ⊔ Z = H := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hWH hZH)
    have he := Submodule.finrank_sup_add_finrank_inf_eq (W (K := K) α) Z
    rw [hinf,finrank_bot,dim_W h,hZ] at he
    omega
  rw [← heq] at haH hbH
  obtain ⟨x,hx,y,hy,ha⟩ := Submodule.mem_sup.mp haH
  obtain ⟨u,hu,v,hv,hb⟩ := Submodule.mem_sup.mp hbH
  obtain ⟨y',hy',rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨v',hv',rfl⟩ := Submodule.mem_map.mp hv
  exact ⟨z,x,y',u,v',hx,hy',hu,hv',ha.symm,hb.symm⟩


def scalarSpace : Submodule K F := (Algebra.linearMap K F).range

theorem dim_scalarSpace : Module.finrank K (scalarSpace (K := K) (F := F)) = 1 := by
  have hi : Function.Injective (Algebra.linearMap K F) := (algebraMap K F).injective
  rw [scalarSpace,LinearMap.finrank_range_of_inj hi,Module.finrank_self]

theorem one_mem_scalarSpace : (1:F) ∈ scalarSpace (K := K) :=
  ⟨1,by simp⟩

def candidate (α : F) : Submodule K (F × F × F) :=
  (W (K := K) α).prod ((W (K := K) α).prod (scalarSpace (K := K)))

def RankTwoSaturating (U : Submodule K (F × F × F)) : Prop :=
  ∀ v : F × F × F, ∃ u ∈ U, ∃ w ∈ U, ∃ a b : F, v = a • u + b • w

theorem dim_candidate {α : F} (h : Independent (K := K) α) :
    Module.finrank K (candidate (K := K) α) = 5 := by
  unfold candidate
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,
    (Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,dim_W h,dim_scalarSpace]

theorem candidate_saturating {α : F} (h : Independent (K := K) α)
    (hd : Module.finrank K F = 5) : RankTwoSaturating (candidate (K := K) α) := by
  rintro ⟨a,b,c⟩
  by_cases hc : c=0
  · refine ⟨(1,0,0),⟨one_mem_W _,(W α).zero_mem,(scalarSpace (K := K)).zero_mem⟩,
      (0,1,0),⟨(W α).zero_mem,one_mem_W _,(scalarSpace (K := K)).zero_mem⟩,
      a,b,?_⟩
    simp [hc]
  · obtain ⟨z,x,y,u,v,hx,hy,hu,hv,ha,hb⟩ := span_two_in_hyperplane h hd (a/c) (b/c)
    refine ⟨(x,u,1),⟨hx,hu,one_mem_scalarSpace⟩,
      (y,v,0),⟨hy,hv,(scalarSpace (K := K)).zero_mem⟩,c,c*z,?_⟩
    have ha' : a = c*x + (c*z)*y := by field_simp at ha; linear_combination ha
    have hb' : b = c*u + (c*z)*v := by field_simp at hb; linear_combination hb
    exact Prod.ext ha' (Prod.ext hb' (by simp))

theorem exists_independent (hd : Module.finrank K F = 5) :
    ∃ α : F, Independent (K := K) α := by
  let P := Field.powerBasisOfFiniteOfSeparable K F
  have hdim : P.dim = 5 := P.finrank.symm.trans hd
  let f : Fin 4 → Fin P.dim := fun i => ⟨i,by omega⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Fin.ext
    exact congrArg (fun i : Fin P.dim => i.val) h
  refine ⟨P.gen,?_⟩
  have he := P.basis.linearIndependent.comp f hf
  unfold Independent
  have hfun : (fun i : Fin 4 => P.gen ^ (i : ℕ)) = P.basis ∘ f := by
    funext i
    exact (P.basis_eq_pow (f i)).symm
  rw [hfun]
  exact he

def RankOneSaturating (U : Submodule K (F × F × F)) : Prop :=
  ∀ v : F × F × F, ∃ u ∈ U, ∃ a : F, v = a • u

theorem candidate_not_rank_one {α : F} (h : Independent (K := K) α)
    (hd : Module.finrank K F = 5) : ¬ RankOneSaturating (candidate (K := K) α) := by
  intro hs
  have hlt : Module.finrank K (W (K := K) α) < Module.finrank K F := by rw [dim_W h,hd]; decide
  obtain ⟨a,ha⟩ := (W (K := K) α).exists_of_finrank_lt hlt
  have ha' : a ∉ W (K := K) α := by simpa using ha (1:K) one_ne_zero
  obtain ⟨⟨x,y,z⟩,hu,t,he⟩ := hs (a,0,1)
  have hx : x ∈ W (K := K) α := hu.1
  have hz : z ∈ scalarSpace (K := K) := hu.2.2
  obtain ⟨k,hk⟩ := hz
  change algebraMap K F k = z at hk
  have h1 : a=t*x := congrArg Prod.fst he
  have h2 : (1:F)=t*z := congrArg (fun p : F × F × F => p.2.2) he
  have hk0 : k ≠ 0 := by
    intro h0
    simp [h0] at hk
    simp [← hk] at h2
  have ht : t=algebraMap K F k⁻¹ := by
    rw [← hk] at h2
    rw [map_inv₀, ← one_div]
    exact (eq_div_iff ((map_ne_zero _).mpr hk0)).mpr h2.symm
  apply ha'
  rw [h1,ht,← Algebra.smul_def]
  exact (W α).smul_mem _ hx

/-- A degree-five finite-field extension always has a five-dimensional
base-field subspace of the ternary ambient space saturating in rank two. -/
theorem saturation_dimension_five (hd : Module.finrank K F = 5) :
    ∃ U : Submodule K (F × F × F), Module.finrank K U = 5 ∧ RankTwoSaturating U ∧ ¬ RankOneSaturating U := by
  obtain ⟨α,hα⟩ := exists_independent hd
  exact ⟨candidate α,dim_candidate hα,candidate_saturating hα hd,candidate_not_rank_one hα hd⟩

end DiscreteGeometry.SaturationFive
