module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.RegulusCompletion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
abbrev Index (K : Type*) := Option K
abbrev Vec (K : Type*) := K × K
abbrev Mat (K : Type*) := Vec K × Vec K

def rep : Index K → Vec K
  | none => (0,1)
  | some a => (1,a)

def cross (x y : Vec K) : K := x.1 * y.2 - x.2 * y.1

def outer (u v : Index K) : Mat K := ((rep u).1 • rep v,(rep u).2 • rep v)

def left (u : Index K) (M : Mat K) : Vec K := -(rep u).2 • M.1+(rep u).1 • M.2

def right (v : Index K) (M : Mat K) : Vec K := (cross M.1 (rep v),cross M.2 (rep v))

def plane (u v : Index K) : Mat K →ₗ[K] K where
  toFun M := cross (left u M) (rep v)
  map_add' M N := by simp [left,cross,Prod.smul_mk]; ring
  map_smul' a M := by simp [left,cross,Prod.smul_mk,smul_eq_mul]; ring

theorem cross_rep_ne {u v : Index K} (h : u≠v) : cross (rep u) (rep v)≠0 := by
  cases u <;> cases v <;> simp_all [cross,rep,sub_eq_zero]
  exact fun he => h he.symm

theorem rep_nonzero (u : Index K) : rep u ≠ 0 := by cases u <;> simp [rep,Prod.ext_iff]

theorem rep_injective : Function.Injective (rep (K:=K)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [rep,Prod.ext_iff]

theorem outer_nonzero (u v : Index K) : outer u v≠0 := by
  cases u <;> cases v <;> simp [outer,rep,Prod.ext_iff]

theorem outer_injective : Function.Injective (fun uv : Index K × Index K => outer uv.1 uv.2) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  cases u <;> cases u' <;> cases v <;> cases v' <;> simp_all [outer,rep,Prod.ext_iff,smul_eq_mul]

theorem left_outer (u v w : Index K) : left u (outer v w)=cross (rep u) (rep v) • rep w := by
  apply Prod.ext <;> simp [left,outer,cross,Prod.smul_mk,smul_eq_mul] <;> ring

theorem left_outer_self (u v : Index K) : left u (outer u v)=0 := by
  rw [left_outer]
  have he : cross (rep u) (rep u)=0 := by unfold cross; ring
  rw [he,zero_smul]

theorem right_outer (u v : Index K) : right v (outer u v)=0 := by
  apply Prod.ext <;> simp [right,outer,cross,Prod.smul_mk,smul_eq_mul] <;> ring

theorem plane_zero_iff (u v : Index K) (M : Mat K) : plane u v M=0 ↔
    -(rep u).2 * (right v M).1+(rep u).1*(right v M).2=0 := by
  change cross (left u M) (rep v)=0 ↔ _
  have h : cross (left u M) (rep v)=-(rep u).2*(right v M).1+(rep u).1*(right v M).2 := by
    simp [cross,left,right,Prod.smul_mk,smul_eq_mul]; ring
  rw [h]

theorem separate_left {u v : Index K} (huv : u≠v) (M : Mat K)
    (hu : left u M=0) (hv : left v M=0) : M=0 := by
  have h1 := congrArg Prod.fst hu
  have h2 := congrArg Prod.snd hu
  have h3 := congrArg Prod.fst hv
  have h4 := congrArg Prod.snd hv
  simp [left,Prod.smul_mk,smul_eq_mul] at h1 h2 h3 h4
  have hcross := cross_rep_ne huv
  have hx : cross (rep u) (rep v)*M.1.1=0 := by unfold cross; linear_combination (rep v).1*h1-(rep u).1*h3
  have hy : cross (rep u) (rep v)*M.1.2=0 := by unfold cross; linear_combination (rep v).1*h2-(rep u).1*h4
  have hz : cross (rep u) (rep v)*M.2.1=0 := by unfold cross; linear_combination (rep v).2*h1-(rep u).2*h3
  have hw : cross (rep u) (rep v)*M.2.2=0 := by unfold cross; linear_combination (rep v).2*h2-(rep u).2*h4
  exact Prod.ext (Prod.ext ((mul_eq_zero.mp hx).resolve_left hcross) ((mul_eq_zero.mp hy).resolve_left hcross))
    (Prod.ext ((mul_eq_zero.mp hz).resolve_left hcross) ((mul_eq_zero.mp hw).resolve_left hcross))

theorem cross_left_inj {M : Mat K} {u v w : Index K} (hv : left u M≠0)
    (h1 : plane u v M=0) (h2 : plane u w M=0) : v=w := by
  by_contra hne
  have hcross := cross_rep_ne hne
  change cross (left u M) (rep v)=0 at h1
  change cross (left u M) (rep w)=0 at h2
  have hx : cross (rep v) (rep w)*(left u M).1=0 := by unfold cross at *; linear_combination (rep v).1*h2-(rep w).1*h1
  have hy : cross (rep v) (rep w)*(left u M).2=0 := by unfold cross at *; linear_combination (rep v).2*h2-(rep w).2*h1
  exact hv (Prod.ext ((mul_eq_zero.mp hx).resolve_left hcross) ((mul_eq_zero.mp hy).resolve_left hcross))

theorem right_of_other_left {M : Mat K} {u u' v : Index K} (hne : u≠u')
    (hleft : left u' M=0) (hplane : plane u v M=0) : right v M=0 := by
  have h1 := (plane_zero_iff u v M).mp hplane
  have h2 : plane u' v M=0 := by change cross (left u' M) (rep v)=0; simp [hleft,cross]
  have h2' := (plane_zero_iff u' v M).mp h2
  have hcross := cross_rep_ne hne
  have hx : cross (rep u) (rep u')*(right v M).1=0 := by unfold cross; linear_combination (rep u').1*h1-(rep u).1*h2'
  have hy : cross (rep u) (rep u')*(right v M).2=0 := by unfold cross; linear_combination (rep u').2*h1-(rep u).2*h2'
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hcross) ((mul_eq_zero.mp hy).resolve_left hcross)

theorem exists_cross_zero (x : Vec K) : ∃ v : Index K, cross x (rep v)=0 := by
  by_cases hx : x.1=0
  · exact ⟨none,by simp [cross,rep,hx]⟩
  · exact ⟨some (x.2/x.1),by simp [cross,rep,hx,mul_div_cancel₀]⟩

theorem right_exists_of_left {M : Mat K} {u : Index K} (h : left u M=0) : ∃ v : Index K, right v M=0 := by
  cases u with
  | none =>
    have h1 : M.1=0 := by simpa [left,rep] using h
    obtain ⟨v,hv⟩ := exists_cross_zero M.2
    refine ⟨v,Prod.ext ?_ hv⟩
    change cross M.1 (rep v)=0
    simp [h1,cross]
  | some a =>
    have h2 : M.2=a • M.1 := by
      have h' : -a • M.1 + M.2 = 0 := by simpa [left,rep] using h
      rw [neg_smul] at h'
      exact eq_neg_of_add_eq_zero_right h' |>.trans (neg_neg _)
    obtain ⟨v,hv⟩ := exists_cross_zero M.1
    refine ⟨v,Prod.ext hv ?_⟩
    change cross M.2 (rep v)=0
    rw [h2]
    have he : cross (a • M.1) (rep v)=a*cross M.1 (rep v) := by simp [cross,Prod.smul_mk,smul_eq_mul]; ring
    rw [he,hv,mul_zero]


def rightLinear (v : Index K) : Mat K →ₗ[K] Vec K where
  toFun := right v
  map_add' M N := by apply Prod.ext <;> simp [right,cross] <;> ring
  map_smul' a M := by apply Prod.ext <;> simp [right,cross,Prod.smul_mk,smul_eq_mul] <;> ring

theorem exists_other (u : Index K) : ∃ v : Index K, v≠u := by
  cases u with
  | none => exact ⟨some 0,by simp⟩
  | some a => exact ⟨none,by simp⟩

theorem plane_outer (u v a b : Index K) : plane u v (outer a b)=cross (rep u) (rep a)*cross (rep b) (rep v) := by
  change cross (left u (outer a b)) (rep v)=_
  rw [left_outer]
  simp [cross,Prod.smul_mk,smul_eq_mul]
  ring

theorem plane_nonzero (u v : Index K) : plane u v≠0 := by
  obtain ⟨a,ha⟩ := exists_other u
  obtain ⟨b,hb⟩ := exists_other v
  intro h
  have hh := LinearMap.congr_fun h (outer a b)
  rw [plane_outer,LinearMap.zero_apply] at hh
  exact (mul_ne_zero (cross_rep_ne ha.symm) (cross_rep_ne hb)) hh

theorem plane_rank (u v : Index K) : Module.finrank K (plane u v).ker=3 := by
  have hr := LinearMap.finrank_range_add_finrank_ker (plane u v)
  have hsurj : Function.Surjective (plane u v) := (plane u v).surjective (plane_nonzero u v)
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self] at hr
  have hd : Module.finrank K (Mat K)=4 := by norm_num [Mat,Vec,Module.finrank_prod,Module.finrank_self]
  rw [hd] at hr
  omega

theorem right_outer_other (u v w : Index K) (h : w≠v) : right v (outer u w)≠0 := by
  have hh : right v (outer u w)=cross (rep w) (rep v) • rep u := by
    apply Prod.ext <;> simp [right,outer,cross,Prod.smul_mk,smul_eq_mul] <;> ring
  rw [hh]
  exact smul_ne_zero (cross_rep_ne h) (rep_nonzero u)

/-- Every plane meets the point set in a spanning set of its vectors. -/
def Cutting (B : Finset (Mat K)) : Prop :=
  ∀ H : Submodule K (Mat K), Module.finrank K H=3 →
    Submodule.span K {M | M∈B ∧ M∈H}=H

theorem cutting_flag {B : Finset (Mat K)} (hB : Cutting B) (u v : Index K) :
    ∃ M∈B, plane u v M=0 ∧ right v M≠0 := by
  classical
  let H := (plane u v).ker
  let G := rightLinear v
  have hH := hB H (plane_rank u v)
  by_contra! h
  have hsub : Submodule.span K {M | M∈B ∧ M∈H} ≤ G.ker := by
    rw [Submodule.span_le]
    intro M hM
    obtain ⟨hmB,hmH⟩ := hM
    change G M=0
    exact h M hmB (LinearMap.mem_ker.mp hmH)
  rw [hH] at hsub
  obtain ⟨w,hw⟩ := exists_other v
  have hmH : outer u w∈H := by
    change cross (left u (outer u w)) (rep v)=0
    rw [left_outer_self]; simp [cross]
  exact right_outer_other u v w hw (LinearMap.mem_ker.mp (hsub hmH))

def wholeLines (R : Finset (Index K)) : Finset (Mat K) :=
  (R ×ˢ (Finset.univ : Finset (Index K))).image fun uv => outer uv.1 uv.2

theorem wholeLines_card (R : Finset (Index K)) : (wholeLines R).card=R.card*(Fintype.card K+1) := by
  rw [wholeLines,Finset.card_image_of_injective _ outer_injective,Finset.card_product,Finset.card_univ]
  simp [Index,Fintype.card_option]

theorem flag_in_extras {B : Finset (Mat K)} {R : Finset (Index K)} {u v : Index K} (hu : u∉R)
    {M : Mat K} (hM : M∈B) (hplane : plane u v M=0) (hright : right v M≠0) : M∈B\wholeLines R := by
  apply Finset.mem_sdiff.mpr
  refine ⟨hM,?_⟩
  intro hm
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hm
  have ha : a∈R := (Finset.mem_product.mp hab).1
  have hne : u≠a := fun e => hu (e.symm ▸ ha)
  exact hright (right_of_other_left hne (left_outer_self a b) hplane)

theorem missing_has_left {B : Finset (Mat K)} (hB : Cutting B) {R : Finset (Index K)}
    {u : Index K} (hu : u∉R) (hsize : (B\wholeLines R).card < Fintype.card K+1) :
    ∃ M∈B\wholeLines R, M≠0 ∧ left u M=0 := by
  classical
  by_contra! h
  have hflag (v : Index K) := cutting_flag hB u v
  choose f hfB hfplane hfright using hflag
  have hfx (v : Index K) := flag_in_extras hu (hfB v) (hfplane v) (hfright v)
  have hfne (v : Index K) : f v≠0 := by intro he; exact hfright v (by simp [he,right,cross])
  have hleft (v : Index K) : left u (f v)≠0 := h (f v) (hfx v) (hfne v)
  have hi : Function.Injective f := by
    intro v w he
    exact cross_left_inj (hleft v) (hfplane v) (he.symm ▸ hfplane w)
  have hsub : (Finset.univ.image f)⊆B\wholeLines R := by
    intro a ha; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha; exact hfx v
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_option] at hc
  omega

/-- Any nonempty proper family of r complete ruling lines requires at least
 q+2-r additional points in a cutting completion. -/
theorem ruling_lower (B : Finset (Mat K)) (R : Finset (Index K)) (hR : 1≤R.card)
    (hq : R.card≤Fintype.card K) (hB : Cutting B) (hsub : wholeLines R⊆B) :
    R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1≤B.card := by
  classical
  let X := B\wholeLines R
  let missing := (Finset.univ : Finset (Index K))\R
  have hmiss : missing.card=(Fintype.card K)+1-R.card := by
    change ((Finset.univ : Finset (Index K))\R).card=(Fintype.card K)+1-R.card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R),Finset.card_univ,Fintype.card_option]
  have hbase := wholeLines_card R
  have hX : X.card+R.card*((Fintype.card K)+1)=B.card := by
    change (B\wholeLines R).card+R.card*((Fintype.card K)+1)=B.card
    rw [Finset.card_sdiff_of_subset hsub,hbase]
    have hh := Finset.card_le_card hsub
    rw [hbase] at hh
    omega
  by_contra! h
  have hsmall : X.card<(Fintype.card K)+1 := by omega
  have hevery (u : missing) : ∃ M∈X, M≠0 ∧ left (u:Index K) M=0 := by
    have hu := (Finset.mem_sdiff.mp u.property).2
    exact missing_has_left hB hu hsmall
  choose f hfX hfne hfl using hevery
  have hfi : Function.Injective f := by
    intro u v he
    by_contra hne
    have hne' : (u:Index K)≠(v:Index K) := fun h => hne (Subtype.ext h)
    exact hfne u (separate_left hne' (f u) (hfl u) (he.symm ▸ hfl v))
  have hsubX : missing.attach.image f ⊆ X := by
    intro x hx; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx; exact hfX u
  have hcard : (missing.attach.image f).card=missing.card := by simp [Finset.card_image_of_injective _ hfi]
  have hall : missing.attach.image f=X := by
    apply Finset.eq_of_subset_of_card_le hsubX
    rw [hcard,hmiss]
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<missing.card by omega)
  let u' : missing := ⟨u,hu⟩
  obtain ⟨v,hv⟩ := right_exists_of_left (hfl u')
  obtain ⟨M,hMB,hplane,hright⟩ := cutting_flag hB u v
  have hMx : M∈X := flag_in_extras (Finset.mem_sdiff.mp hu).2 hMB hplane hright
  rw [←hall] at hMx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hMx
  by_cases ha : (a:Index K)=u
  · have he : a=u' := Subtype.ext ha
    rw [he] at hright
    exact hright hv
  · exact hright (right_of_other_left (Ne.symm ha) (hfl a) hplane)


theorem three_ruling_lower (B : Finset (Mat K)) (R : Finset (Index K)) (hR : R.card=3)
    (hq : 3≤Fintype.card K) (hB : Cutting B) (hsub : wholeLines R⊆B) :
    4*Fintype.card K+2≤B.card := by
  have h := ruling_lower B R (by omega) (by omega) hB hsub
  rw [hR] at h
  omega


def missingLines (R : Finset (Index K)) : Finset (Index K) := Finset.univ\R

def extraPoints (B : Finset (Mat K)) (R : Finset (Index K)) : Finset (Mat K) := B\wholeLines R

/-- Equality forces the unique exterior point and one point on each missing
 ruling line, aligned with the plane determined by that exterior point.
 The hypotheses require at least two prescribed and two missing lines. -/
theorem ruling_equality (B : Finset (Mat K)) (R : Finset (Index K))
    (hR : 2≤R.card) (hq : R.card+1≤Fintype.card K)
    (hB : Cutting B) (hsub : wholeLines R⊆B)
    (hcard : B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1) :
    ∃ X₀ : Mat K, ∃ f : missingLines R → Mat K,
      X₀∈extraPoints B R ∧ (∀ a : Index K, left a X₀≠0) ∧ Function.Injective f ∧
      (∀ u, f u∈extraPoints B R ∧ f u≠0 ∧ left (u:Index K) (f u)=0 ∧ f u≠X₀ ∧
        ∀ v, right v (f u)=0 → plane (u:Index K) v X₀=0 ∧ right v X₀≠0) ∧
      extraPoints B R=insert X₀ ((missingLines R).attach.image f) := by
  classical
  let X := extraPoints B R
  let missing := missingLines R
  have hmiss : missing.card=Fintype.card K+1-R.card := by
    change ((Finset.univ : Finset (Index K))\R).card=Fintype.card K+1-R.card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R),Finset.card_univ,Fintype.card_option]
  have hX : X.card=missing.card+1 := by
    change (B\wholeLines R).card=missing.card+1
    rw [Finset.card_sdiff_of_subset hsub,hcard,wholeLines_card,hmiss]
    omega
  have hsmall : X.card<Fintype.card K+1 := by omega
  have hevery (u : missing) : ∃ M∈X, M≠0 ∧ left (u:Index K) M=0 := by
    have hu := (Finset.mem_sdiff.mp u.property).2
    exact missing_has_left hB hu hsmall
  choose f hfX hfne hfl using hevery
  have hfi : Function.Injective f := by
    intro u v he
    by_contra hne
    have hne' : (u:Index K)≠(v:Index K) := fun h => hne (Subtype.ext h)
    exact hfne u (separate_left hne' (f u) (hfl u) (he.symm ▸ hfl v))
  let Y := missing.attach.image f
  have hYsub : Y⊆X := by
    intro x hx; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx; exact hfX u
  have hY : Y.card=missing.card := by simp [Y,Finset.card_image_of_injective _ hfi]
  obtain ⟨X₀,h0X,h0Y⟩ : ∃ x∈X, x∉Y := by
    by_contra! H
    have hc := Finset.card_le_card H
    omega
  have hset : X=insert X₀ Y := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset h0X hYsub)
    rw [Finset.card_insert_of_notMem h0Y,hY,hX]
  have hf0 (u : missing) : f u≠X₀ := by
    intro h
    apply h0Y
    exact h ▸ Finset.mem_image_of_mem f (Finset.mem_attach _ u)
  have halign (u : missing) (v : Index K) (hv : right v (f u)=0) :
      plane (u:Index K) v X₀=0 ∧ right v X₀≠0 := by
    obtain ⟨M,hMB,hplane,hright⟩ := cutting_flag hB (u:Index K) v
    have hMx : M∈X := flag_in_extras (Finset.mem_sdiff.mp u.property).2 hMB hplane hright
    rw [hset] at hMx
    rcases Finset.mem_insert.mp hMx with rfl|hM
    · exact ⟨hplane,hright⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hM
    by_cases ha : (a:Index K)=(u:Index K)
    · have he : a=u := Subtype.ext ha
      exact (hright (he.symm ▸ hv)).elim
    · exact (hright (right_of_other_left (Ne.symm ha) (hfl a) hplane)).elim
  have houtside (a : Index K) : left a X₀≠0 := by
    intro ha
    obtain ⟨u,hu,hua⟩ := Finset.exists_mem_ne (s:=missing) (by omega) a
    let u' : missing := ⟨u,hu⟩
    obtain ⟨v,hv⟩ := right_exists_of_left (hfl u')
    obtain ⟨hplane,hright⟩ := halign u' v hv
    exact hright (right_of_other_left hua ha hplane)
  exact ⟨X₀,f,h0X,houtside,hfi,fun u => ⟨hfX u,hfne u,hfl u,hf0 u,halign u⟩,hset⟩


/-- A vector on one line from each ruling is a scalar multiple of their
 unique projective intersection. -/
theorem intersection_factor (u v : Index K) (M : Mat K) (hl : left u M=0) (hr : right v M=0) :
    ∃ c : K, M=c • outer u v := by
  have h1 := congrArg Prod.fst hl
  have h2 := congrArg Prod.snd hl
  have h3 := congrArg Prod.fst hr
  have h4 := congrArg Prod.snd hr
  cases u <;> cases v <;> simp [left,right,rep,cross,smul_eq_mul,Prod.smul_mk] at h1 h2 h3 h4
  · refine ⟨M.2.2,?_⟩
    apply Prod.ext <;> apply Prod.ext <;> simp_all [outer,rep,Prod.smul_mk,smul_eq_mul]
  · refine ⟨M.2.1,?_⟩
    apply Prod.ext <;> apply Prod.ext <;> simp_all [outer,rep,Prod.smul_mk,smul_eq_mul,sub_eq_zero]
  · refine ⟨M.1.2,?_⟩
    apply Prod.ext <;> apply Prod.ext <;> simp_all [outer,rep,Prod.smul_mk,smul_eq_mul,sub_eq_zero] <;> linear_combination h2
  · refine ⟨M.1.1,?_⟩
    apply Prod.ext <;> apply Prod.ext <;> simp [outer,rep,Prod.smul_mk,smul_eq_mul]
    · linear_combination -h3
    · linear_combination h1
    · rename_i a b
      linear_combination h2 - a*h3

/-- The intersection remains a nonzero projective vector if M is nonzero. -/
theorem nonzero_intersection_factor (u v : Index K) (M : Mat K) (hl : left u M=0) (hr : right v M=0)
    (hm : M≠0) : ∃ c : K, c≠0 ∧ M=c • outer u v := by
  obtain ⟨c,hc⟩ := intersection_factor u v M hl hr
  exact ⟨c,fun h => hm (by simp [hc,h]),hc⟩


/-- First nonzero coordinate equal to one, in row-major order. -/
def Normalized (M : Mat K) : Prop := M.1.1=1 ∨
  (M.1.1=0 ∧ M.1.2=1) ∨
  (M.1.1=0 ∧ M.1.2=0 ∧ M.2.1=1) ∨
  (M.1.1=0 ∧ M.1.2=0 ∧ M.2.1=0 ∧ M.2.2=1)

theorem outer_normalized (u v : Index K) : Normalized (outer u v) := by
  cases u <;> cases v <;> simp [Normalized,outer,rep,Prod.smul_mk,smul_eq_mul]

def pivot (M : Mat K) : K :=
  if M.1.1≠0 then M.1.1 else if M.1.2≠0 then M.1.2 else if M.2.1≠0 then M.2.1 else M.2.2

theorem pivot_normalized {M : Mat K} (h : Normalized M) : pivot M=1 := by
  rcases h with h|⟨h,h'⟩|⟨h,h',h''⟩|⟨h,h',h'',h'''⟩ <;> simp [pivot, *]

theorem pivot_smul (c : K) (hc : c≠0) (M : Mat K) : pivot (c • M)=c*pivot M := by
  by_cases h1 : M.1.1=0 <;> by_cases h2 : M.1.2=0 <;> by_cases h3 : M.2.1=0 <;>
    simp [pivot,Prod.smul_mk,smul_eq_mul,hc,h1,h2,h3]

theorem normalized_eq_of_smul {M N : Mat K} (hM : Normalized M) (hN : Normalized N)
    {c : K} (hc : c≠0) (he : M=c • N) : M=N := by
  have hp := pivot_normalized hM
  rw [he,pivot_smul c hc,pivot_normalized hN,mul_one] at hp
  simp [he,hp]

theorem ruling_equality_normalized (B : Finset (Mat K)) (R : Finset (Index K))
    (hR : 2≤R.card) (hq : R.card+1≤Fintype.card K)
    (hB : Cutting B) (hsub : wholeLines R⊆B) (hn : ∀ M∈B, Normalized M)
    (hcard : B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1) :
    ∃ X₀ : Mat K, ∃ v : missingLines R → Index K,
      X₀∈extraPoints B R ∧ (∀ a : Index K, left a X₀≠0) ∧
      (∀ u : missingLines R, plane (u:Index K) (v u) X₀=0 ∧
        ∀ w, plane (u:Index K) w X₀=0 → w=v u) ∧
      extraPoints B R=insert X₀ ((missingLines R).attach.image fun (u : missingLines R) => outer (u:Index K) (v u)) := by
  classical
  obtain ⟨X₀,f,h0,hout,hfi,hf,he⟩ := ruling_equality B R hR hq hB hsub hcard
  have hv (u : missingLines R) := right_exists_of_left (hf u).2.2.1
  choose v hv using hv
  have hfeq (u : missingLines R) : f u=outer (u:Index K) (v u) := by
    obtain ⟨c,hc,hc'⟩ := nonzero_intersection_factor u (v u) (f u) (hf u).2.2.1 (hv u) (hf u).2.1
    exact normalized_eq_of_smul (hn _ (Finset.mem_sdiff.mp (hf u).1).1) (outer_normalized u (v u)) hc hc'
  refine ⟨X₀,v,h0,hout,?_,?_⟩
  · intro u
    have hp := ((hf u).2.2.2.2 (v u) (hv u)).1
    exact ⟨hp,fun w hw => cross_left_inj (hout u) hw hp⟩
  · rw [he]
    congr 1
    exact Finset.image_congr (fun u _ => hfeq u)

end DiscreteGeometry.RegulusCompletion
