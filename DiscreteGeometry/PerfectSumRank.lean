module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Tactic

open scoped BigOperators LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
@[expose] public section

namespace DiscreteGeometry.PerfectSumRank
abbrev K := ZMod 2
abbrev Mat := Matrix (Fin 2) (Fin 2) K
abbrev SyndSix := Fin 6 → K

def RankOne (A : Mat) : Prop :=
  A ≠ 0 ∧ A 0 0 * A 1 1 = A 0 1 * A 1 0

instance (A : Mat) : Decidable (RankOne A) := inferInstanceAs (Decidable (_ ∧ _))

theorem rank_zero_iff (A : Mat) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [Matrix.rank_eq_finrank_span_cols,Submodule.finrank_eq_zero] at h
    ext i j
    have hc : A.col j ∈ Submodule.span K (Set.range A.col) := Submodule.subset_span (Set.mem_range_self j)
    rw [h,Submodule.mem_bot] at hc
    exact congrFun hc i
  · rintro rfl
    exact Matrix.rank_zero

theorem rankOne_outer (A : Mat) :
    RankOne A → ∃ u v : Fin 2 → K, A = Matrix.vecMulVec u v := by
  revert A
  decide

theorem rankOne_iff_rank (A : Mat) : RankOne A ↔ A.rank=1 := by
  constructor
  · intro h
    obtain ⟨u,v,he⟩ := rankOne_outer A h
    have hl : A.rank≤1 := he.symm ▸ Matrix.rank_vecMulVec_le u v
    have hn : A.rank≠0 := fun he => h.1 ((rank_zero_iff A).mp he)
    omega
  · intro h
    have hn : A≠0 := fun he => by simp [he] at h
    refine ⟨hn,?_⟩
    have hd : A.det=0 := by
      by_contra he
      have hr := Matrix.rank_of_det_ne_zero he
      simp [h] at hr
    rw [Matrix.det_fin_two,sub_eq_zero] at hd
    exact hd

def bits (n : ℕ) : SyndSix := fun i => if n / 2^i.val % 2 = 0 then 0 else 1

def seedColumns : Fin 7 → Fin 4 → ℕ :=
  ![![1,2,12,6],![5,11,27,45],![7,8,19,32],![16,33,34,48],
    ![21,42,43,61],![24,44,47,53],![28,37,39,58]]

def seedValue (i : Fin 7) (A : Mat) : SyndSix := fun j =>
  A 0 0 * bits (seedColumns i 0) j + A 0 1 * bits (seedColumns i 1) j +
    A 1 0 * bits (seedColumns i 2) j + A 1 1 * bits (seedColumns i 3) j

def seedMap (i : Fin 7) : Mat →ₗ[K] SyndSix where
  toFun := seedValue i
  map_add' A B := by ext j; simp [seedValue,add_mul]; ring
  map_smul' c A := by ext j; simp [seedValue]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_nonzero : ∀ (i : Fin 7) (A : Mat), RankOne A → seedMap i A≠0 := by
  change ∀ (i : Fin 7) (A : Mat), RankOne A → seedValue i A≠0
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_card_one : ∀ v : SyndSix, v≠0 →
    (Finset.univ.filter (fun p : Fin 7 × Mat => RankOne p.2 ∧ seedMap p.1 p.2=v)).card=1 := by
  change ∀ v : SyndSix, v≠0 → (Finset.univ.filter (fun p : Fin 7 × Mat => RankOne p.2 ∧ seedValue p.1 p.2=v)).card=1
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_injective : ∀ i : Fin 7, Function.Injective (seedMap i) := by
  change ∀ i : Fin 7, ∀ A B : Mat, seedValue i A=seedValue i B → A=B
  decide

theorem seed_partition (v : SyndSix) (hv : v≠0) :
    ∃! p : Fin 7 × Mat, RankOne p.2 ∧ seedMap p.1 p.2=v := by
  have h := Finset.card_eq_one_iff_existsUnique.mp (seed_card_one v hv)
  simpa using h

theorem rankOne_card : Fintype.card {A : Mat // RankOne A}=9 := by
  decide


variable {L : Type*} [Field L] [Algebra K L]

abbrev Syndrome (L : Type*) (m : ℕ) := Fin m → L
abbrev Pt (L : Type*) [Field L] (m : ℕ) := ℙ L (Syndrome L m)
abbrev BlockIndex (L : Type*) [Field L] (m : ℕ) := Pt L m × Fin 7

noncomputable def spreadEmbed {m : ℕ} (p : Pt L m) : L →ₗ[K] Syndrome L m where
  toFun z := z • p.rep
  map_add' z t := add_smul z t p.rep
  map_smul' c z := smul_assoc c z p.rep

theorem spreadEmbed_injective {m : ℕ} (p : Pt L m) :
    Function.Injective (spreadEmbed p) :=
  smul_left_injective L p.rep_ne_zero

noncomputable def liftedMap {m : ℕ} (e : SyndSix ≃ₗ[K] L) (i : BlockIndex L m) :
    Mat →ₗ[K] Syndrome L m :=
  (spreadEmbed i.1).comp (e.toLinearMap.comp (seedMap i.2))

theorem liftedMap_injective {m : ℕ} (e : SyndSix ≃ₗ[K] L) (i : BlockIndex L m) :
    Function.Injective (liftedMap e i) :=
  (spreadEmbed_injective i.1).comp (e.injective.comp (seed_injective i.2))

theorem liftedMap_nonzero {m : ℕ} (e : SyndSix ≃ₗ[K] L) (i : BlockIndex L m) (A : Mat)
    (hA : RankOne A) : liftedMap e i A ≠ 0 := by
  intro he
  have hi := spreadEmbed_injective i.1
  have hz : e (seedMap i.2 A)=0 := hi (by simpa [liftedMap] using he)
  exact seed_nonzero i.2 A hA (e.injective (by simpa using hz))

theorem lifted_partition {m : ℕ} (e : SyndSix ≃ₗ[K] L) (v : Syndrome L m) (hv : v≠0) :
    ∃! p : BlockIndex L m × Mat, RankOne p.2 ∧ liftedMap e p.1 p.2=v := by
  let P := Projectivization.mk L v hv
  have hP : Projectivization.mk L P.rep P.rep_ne_zero = Projectivization.mk L v hv := P.mk_rep
  obtain ⟨z,hz⟩ := (Projectivization.mk_eq_mk_iff' L _ _ _ _).mp hP.symm
  have hz0 : z≠0 := by intro he; exact hv (by simpa [he] using hz.symm)
  let u := e.symm z
  have hu : u≠0 := by intro he; exact hz0 (by simpa [u] using congrArg e he)
  obtain ⟨⟨i,A⟩,⟨hA,hseed⟩,huniq⟩ := seed_partition u hu
  have hseed' : seedMap i A = u := hseed
  refine ⟨((P,i),A),⟨hA,?_⟩,?_⟩
  · change (e (seedMap i A)) • P.rep = v
    rw [hseed']; simpa [u] using hz
  · rintro ⟨⟨Q,j⟩,B⟩ ⟨hB,hBv⟩
    have hBv' : (e (seedMap j B)) • Q.rep = v := hBv
    have heQ : Projectivization.mk L v hv = Q := by
      rw [← Q.mk_rep,Projectivization.mk_eq_mk_iff']
      exact ⟨e (seedMap j B),hBv'⟩
    have hQP : Q=P := heQ.symm
    subst Q
    have he : e (seedMap j B)=z := (smul_left_injective L P.rep_ne_zero) (hBv'.trans hz.symm)
    have hJB : (j,B)=(i,A) := huniq (j,B) ⟨hB,e.injective (by simpa [u] using he)⟩
    exact Prod.ext (Prod.ext rfl (congrArg (fun x : Fin 7 × Mat => x.1) hJB)) (congrArg (fun x : Fin 7 × Mat => x.2) hJB)

section Ball
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def weight (v : I → Mat) : ℕ := ∑ i, (v i).rank

def Error (I : Type*) := Option (I × {A : Mat // RankOne A})

instance : Fintype (Error I) := inferInstanceAs (Fintype (Option (I × {A : Mat // RankOne A})))

def errorVec : Error I → (I → Mat)
  | none => 0
  | some (i,A) => Pi.single i A.val

theorem errorVec_injective : Function.Injective (errorVec (I := I)) := by
  intro e f he
  cases e with
  | none =>
    cases f with
    | none => rfl
    | some p =>
      have h := congrFun he p.1
      exact (p.2.property.1 (by simpa [errorVec] using h.symm)).elim
  | some p =>
    cases f with
    | none =>
      have h := congrFun he p.1
      exact (p.2.property.1 (by simpa [errorVec] using h)).elim
    | some q =>
      have hi : p.1=q.1 := by
        by_contra h
        have hz := congrFun he p.1
        exact p.2.property.1 (by simpa [errorVec,Pi.single_eq_of_ne h] using hz)
      have he' := congrFun he p.1
      have hv : p.2.val=q.2.val := by simpa [errorVec,hi] using he'
      exact congrArg some (Prod.ext hi (Subtype.ext hv))

theorem errorVec_ball (e : Error I) : weight (errorVec e)≤1 := by
  cases e with
  | none => simp [errorVec,weight,Matrix.rank_zero]
  | some p =>
    unfold weight
    rw [Finset.sum_eq_single p.1]
    · simp [errorVec,(rankOne_iff_rank p.2.val).mp p.2.property]
    · intro j _ hj
      simp [errorVec,Pi.single_eq_of_ne hj]
    · simp

theorem ball_errorVec (v : I → Mat) (hv : weight v≤1) : ∃ e : Error I, errorVec e=v := by
  classical
  by_cases h : v=0
  · exact ⟨none,h.symm⟩
  · have hne : ∃ i, v i≠0 := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hne
    have hi0 : (v i).rank≠0 := fun he => hi ((rank_zero_iff _).mp he)
    have hi1 : (v i).rank=1 := by
      have hle : (v i).rank ≤ weight v := Finset.single_le_sum (f := fun j => (v j).rank) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hj0 : ∀ j≠i, v j=0 := by
      intro j hj
      have hsum : (v i).rank+(v j).rank≤weight v := by
        calc
          _ = ∑ k∈({i,j}:Finset I), (v k).rank := by simp [Ne.symm hj]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      exact (rank_zero_iff _).mp (by omega)
    refine ⟨some (i,⟨v i,(rankOne_iff_rank _).mpr hi1⟩),?_⟩
    funext j
    by_cases hj : j=i
    · subst j; simp [errorVec]
    · simp [errorVec,Pi.single_eq_of_ne hj,hj0 j hj]

noncomputable def errorEquiv : Error I ≃ {v : I → Mat // weight v≤1} :=
  Equiv.ofBijective (fun e => ⟨errorVec e,errorVec_ball e⟩)
    ⟨fun a b h => errorVec_injective (congrArg Subtype.val h),fun v => by
      obtain ⟨e,he⟩ := ball_errorVec v.val v.property
      exact ⟨e,Subtype.ext he⟩⟩

theorem ball_card : Nat.card {v : I → Mat // weight v≤1}=1+9*Fintype.card I := by
  rw [← Nat.card_congr (errorEquiv (I := I)),← Fintype.card_eq_nat_card]
  change Fintype.card (Option (I × {A : Mat // RankOne A}))=_
  rw [Fintype.card_option,Fintype.card_prod,rankOne_card]
  ring

def Perfect (C : Set (I → Mat)) : Prop :=
  ∀ v : I → Mat, ∃! c : I → Mat, c∈C ∧ weight (v-c)≤1

end Ball

section SyndromeConstruction
variable {m : ℕ} [Fintype (BlockIndex L m)] [DecidableEq (BlockIndex L m)]

noncomputable def syndromeMap (e : SyndSix ≃ₗ[K] L) :
    (BlockIndex L m → Mat) →ₗ[K] Syndrome L m where
  toFun v := ∑ i, liftedMap e i (v i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum]

theorem syndromeMap_apply (e : SyndSix ≃ₗ[K] L) (v : BlockIndex L m → Mat) :
    syndromeMap e v = ∑ j : BlockIndex L m, liftedMap e j (v j) := rfl

theorem syndrome_single (e : SyndSix ≃ₗ[K] L) (i : BlockIndex L m) (A : Mat) :
    syndromeMap e (Pi.single i A) = liftedMap e i A := by
  rw [syndromeMap_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem syndrome_error_bijective (e : SyndSix ≃ₗ[K] L) :
    Function.Bijective (fun a : Error (BlockIndex L m) => syndromeMap e (errorVec a)) := by
  constructor
  · intro a b he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some p =>
        have h : liftedMap e p.1 p.2.val=0 := by simpa [errorVec,syndrome_single] using he.symm
        exact (liftedMap_nonzero e p.1 p.2.val p.2.property h).elim
    | some p =>
      cases b with
      | none =>
        have h : liftedMap e p.1 p.2.val=0 := by simpa [errorVec,syndrome_single] using he
        exact (liftedMap_nonzero e p.1 p.2.val p.2.property h).elim
      | some q =>
        have h : liftedMap e p.1 p.2.val=liftedMap e q.1 q.2.val := by
          simpa [errorVec,syndrome_single] using he
        have hn := liftedMap_nonzero e p.1 p.2.val p.2.property
        obtain ⟨r,hr,hu⟩ := lifted_partition e _ hn
        have hp := hu (p.1,p.2.val) ⟨p.2.property,rfl⟩
        have hq := hu (q.1,q.2.val) ⟨q.2.property,h.symm⟩
        have hpq := hp.trans hq.symm
        exact congrArg some (Prod.ext (congrArg (fun x : BlockIndex L m × Mat => x.1) hpq) (Subtype.ext (congrArg (fun x : BlockIndex L m × Mat => x.2) hpq)))
  · intro v
    by_cases hv : v=0
    · exact ⟨none,by simp [errorVec,hv]⟩
    · obtain ⟨⟨i,A⟩,⟨hA,he⟩,_⟩ := lifted_partition e v hv
      exact ⟨some (i,⟨A,hA⟩),by simpa [errorVec,syndrome_single] using he⟩

theorem syndrome_surjective (e : SyndSix ≃ₗ[K] L) :
    Function.Surjective (syndromeMap (m := m) e) := by
  intro v
  obtain ⟨a,ha⟩ := (syndrome_error_bijective (m := m) e).2 v
  exact ⟨errorVec a,ha⟩

theorem kernel_codimension (e : SyndSix ≃ₗ[K] L) :
    Module.finrank K (LinearMap.ker (syndromeMap (m := m) e)) + 6*m =
      4*Fintype.card (BlockIndex L m) := by
  have h := LinearMap.finrank_range_add_finrank_ker (syndromeMap (m := m) e)
  rw [LinearMap.range_eq_top.mpr (syndrome_surjective e),finrank_top] at h
  letI : Module.Finite K L := Module.Finite.of_surjective e.toLinearMap e.surjective
  have hL : Module.finrank K L=6 := by rw [← e.finrank_eq,Module.finrank_fintype_fun_eq_card]; simp
  have hS : Module.finrank K (Syndrome L m)=6*m := by
    change Module.finrank K (Fin m → L)=_
    rw [Module.finrank_pi_fintype]
    simp [hL,Nat.mul_comm]
  have hM : Module.finrank K Mat=4 := by
    change Module.finrank K (Fin 2 → Fin 2 → K)=_
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  have hB : Module.finrank K (BlockIndex L m → Mat)=4*Fintype.card (BlockIndex L m) := by
    rw [Module.finrank_pi_fintype]
    simp [hM,Nat.mul_comm]
  rw [hS,hB] at h
  omega

theorem perfect_kernel (e : SyndSix ≃ₗ[K] L) :
    Perfect ((LinearMap.ker (syndromeMap (m := m) e)) : Set (BlockIndex L m → Mat)) := by
  intro v
  obtain ⟨a,ha⟩ := (syndrome_error_bijective (m := m) e).2 (syndromeMap e v)
  change syndromeMap e (errorVec a) = syndromeMap e v at ha
  let c := v-errorVec a
  have hc : c∈LinearMap.ker (syndromeMap e) := by
    rw [LinearMap.mem_ker,map_sub,ha,sub_self]
  have hv : v-c=errorVec a := by simp [c]
  refine ⟨c,⟨hc,by rw [hv]; exact errorVec_ball a⟩,?_⟩
  intro d hd
  obtain ⟨hd,hw⟩ := hd
  obtain ⟨b,hb⟩ := ball_errorVec (v-d) hw
  have hds : syndromeMap e d=0 := hd
  have hb' : syndromeMap e (errorVec b)=syndromeMap e (errorVec a) := by
    rw [hb,map_sub,hds,sub_zero,ha]
  have hsame := (syndrome_error_bijective (m := m) e).1 hb'
  subst b
  rw [← hv] at hb
  simpa only [sub_right_inj] using hb.symm

end SyndromeConstruction

local instance primeTwoFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev F64 := GaloisField 2 6

noncomputable def seedEquiv : SyndSix ≃ₗ[K] F64 :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fintype_fun_eq_card,GaloisField.finrank 2 (by decide)]
    simp)

theorem block_card (m : ℕ) :
    Nat.card (BlockIndex F64 m) = (2^(6*m)-1)/9 := by
  have hc := Projectivization.card' F64 (Syndrome F64 m)
  have hF : Nat.card F64=64 := GaloisField.card 2 6 (by decide)
  rw [Nat.card_fun,Nat.card_fin,hF] at hc
  have hpow : 64^m=2^(6*m) := by rw [pow_mul]; norm_num
  rw [hpow] at hc
  change 2^(6*m)=Nat.card (Pt F64 m)*(64-1)+1 at hc
  rw [Nat.card_prod,Nat.card_fin]
  omega

section Reindex
variable {I J : Type*} [Fintype I] [Fintype J]

def reindex (e : I ≃ J) : (I → Mat) ≃ₗ[K] (J → Mat) where
  toFun f j := f (e.symm j)
  invFun f i := f (e i)
  left_inv f := by funext i; simp
  right_inv f := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reindex_weight (e : I ≃ J) (v : I → Mat) :
    weight (reindex e v)=weight v := by
  unfold weight
  exact Fintype.sum_equiv e.symm _ _ (by intro j; rfl)

theorem perfect_reindex (C : Submodule K (I → Mat)) (e : I ≃ J) (h : Perfect (C : Set (I → Mat))) :
    Perfect ((C.map (reindex e).toLinearMap) : Set (J → Mat)) := by
  intro v
  let E := reindex e
  obtain ⟨c,⟨hc,hw⟩,hu⟩ := h (E.symm v)
  refine ⟨E c,⟨⟨c,hc,rfl⟩,?_⟩,?_⟩
  · have he : v-E c=E (E.symm v-c) := by simp [map_sub]
    rw [he,reindex_weight]
    exact hw
  · rintro d ⟨⟨c',hc',rfl⟩,hd⟩
    have he : v-E c'=E (E.symm v-c') := by simp [map_sub]
    change weight (v-E c')≤1 at hd
    rw [he,reindex_weight] at hd
    have he' := hu c' ⟨hc',hd⟩
    exact congrArg E he'

end Reindex

/-- Binary perfect radius-one sum-rank codes with two-by-two blocks at
every positive sphere-packing length. -/
theorem perfect_at_length (m : ℕ) :
    ∃ C : Submodule K (Fin ((2^(6*m)-1)/9) → Mat),
      Perfect (C : Set (Fin ((2^(6*m)-1)/9) → Mat)) := by
  classical
  letI : Fintype (BlockIndex F64 m) := Fintype.ofFinite _
  let e : BlockIndex F64 m ≃ Fin ((2^(6*m)-1)/9) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_eq_nat_card,block_card,Fintype.card_fin])
  let C := LinearMap.ker (syndromeMap (m := m) seedEquiv)
  refine ⟨C.map (reindex e).toLinearMap,?_⟩
  exact perfect_reindex C e (perfect_kernel seedEquiv)

theorem perfect_at_length_dimension (m : ℕ) :
    ∃ C : Submodule K (Fin ((2^(6*m)-1)/9) → Mat),
      Perfect (C : Set (Fin ((2^(6*m)-1)/9) → Mat)) ∧
      Module.finrank K C + 6*m = 4*((2^(6*m)-1)/9) := by
  classical
  letI : Fintype (BlockIndex F64 m) := Fintype.ofFinite _
  let e : BlockIndex F64 m ≃ Fin ((2^(6*m)-1)/9) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_eq_nat_card,block_card,Fintype.card_fin])
  let C := LinearMap.ker (syndromeMap (m := m) seedEquiv)
  refine ⟨C.map (reindex e).toLinearMap,perfect_reindex C e (perfect_kernel seedEquiv),?_⟩
  rw [(reindex e).finrank_map_eq C]
  have h := kernel_codimension (m := m) seedEquiv
  change Module.finrank K C + 6*m = 4*Fintype.card (BlockIndex F64 m) at h
  rw [Fintype.card_eq_nat_card,block_card] at h
  exact h

section Necessity
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def tilingEquiv (C : Set (I → Mat)) (h : Perfect C) :
    C × {x : I → Mat // weight x≤1} ≃ (I → Mat) := by
  refine Equiv.ofBijective (fun p => p.1.val+p.2.val) ⟨?_,?_⟩
  · rintro ⟨⟨a,ha⟩,⟨u,hu⟩⟩ ⟨⟨b,hb⟩,⟨v,hv⟩⟩ he
    change a+u=b+v at he
    obtain ⟨c,hc,huniq⟩ := h (a+u)
    have ha' := huniq a ⟨ha,by simpa using hu⟩
    have hb' := huniq b ⟨hb,by rw [he]; simpa using hv⟩
    have hab := ha'.trans hb'.symm
    have he' : a+u=a+v := he.trans (congrArg (fun x => x+v) hab.symm)
    have huv : u=v := add_left_cancel he'
    exact Prod.ext (Subtype.ext hab) (Subtype.ext huv)
  · intro v
    obtain ⟨c,⟨hc,hw⟩,_⟩ := h v
    exact ⟨(⟨c,hc⟩,⟨v-c,hw⟩),by simp⟩

theorem sphere_card_divides (C : Set (I → Mat)) (h : Perfect C) :
    (1+9*Fintype.card I) ∣ 2^(4*Fintype.card I) := by
  have he := Nat.card_congr (tilingEquiv C h)
  rw [Nat.card_prod,ball_card,Nat.card_fun,← Fintype.card_eq_nat_card (α := I),
    ← Fintype.card_eq_nat_card (α := Mat)] at he
  have hmat : Fintype.card Mat=16 := by decide
  rw [hmat,show 16=2^4 by decide,← pow_mul] at he
  exact ⟨Nat.card C,by rw [← he,mul_comm]⟩

theorem six_dvd_of_pow_mod_nine (r : ℕ) (hr : 2^r %9=1) : 6∣r := by
  have h6 : 2^6 ≡ 1 [MOD 9] := by decide
  have he : 2^r ≡ 2^(r%6) [MOD 9] := by
    calc
      2^r = 2^(r%6)*(2^6)^(r/6) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ ≡ 2^(r%6)*1^(r/6) [MOD 9] := (Nat.ModEq.refl _).mul (h6.pow _)
      _ = 2^(r%6) := by simp
  have hrem : 2^(r%6)%9=1 := he.symm.trans (show 2^r ≡ 1 [MOD 9] from hr)
  have hn : r%6=0 := by
    let k := r%6
    have hk : k<6 := Nat.mod_lt _ (by decide)
    change 2^k%9=1 at hrem
    change k=0
    interval_cases k <;> norm_num at hrem; rfl
  exact Nat.dvd_of_mod_eq_zero hn

theorem perfect_necessary {t : ℕ} (C : Set (Fin t → Mat)) (h : Perfect C) :
    ∃ m : ℕ, t=(2^(6*m)-1)/9 := by
  have hdiv := sphere_card_divides C h
  rw [Fintype.card_fin] at hdiv
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have he : 2^r%9=1 := by omega
  obtain ⟨m,hm⟩ := six_dvd_of_pow_mod_nine r he
  refine ⟨m,?_⟩
  rw [hm] at hr
  omega

/-- The sphere-packing lengths are necessary even for nonlinear codes
and sufficient for linear codes. -/
theorem perfect_lengths (t : ℕ) :
    (∃ C : Set (Fin t → Mat), Perfect C) ↔ ∃ m : ℕ, t=(2^(6*m)-1)/9 := by
  constructor
  · rintro ⟨C,h⟩
    exact perfect_necessary C h
  · rintro ⟨m,rfl⟩
    obtain ⟨C,h⟩ := perfect_at_length m
    exact ⟨C,h⟩

theorem positive_perfect_lengths (t : ℕ) (ht : 0<t) :
    (∃ C : Set (Fin t → Mat), Perfect C) ↔
      ∃ m : ℕ, 0<m ∧ t=(2^(6*m)-1)/9 := by
  rw [perfect_lengths]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_ ,hm⟩
    by_contra! hz
    have he : m=0 := by omega
    simp [he] at hm
    omega
  · rintro ⟨m,_,hm⟩
    exact ⟨m,hm⟩

end Necessity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankOne_sum_generation : ∀ A : Mat, ∃ B C : Mat,
    RankOne B ∧ RankOne C ∧ A=B+C := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_single_intersection : ∀ v : SyndSix,
    (∃ A : Mat, RankOne A ∧ seedValue 1 A=v) →
    (∃ B : Mat, seedValue 2 B=v) → v=bits 27 := by
  decide

theorem seed_single_witness : ∃ A B : Mat, RankOne A ∧
    seedMap 1 A=bits 27 ∧ seedMap 2 B=bits 27 := by
  change ∃ A B : Mat, RankOne A ∧ seedValue 1 A=bits 27 ∧ seedValue 2 B=bits 27
  decide

/-- No binary-linear operator satisfying the quadratic equation for a
nontrivial F4 scalar can preserve every lifted rank-one syndrome block. -/
theorem no_common_order_three_scalar {m : ℕ} (e : SyndSix ≃ₗ[K] L)
    (p : Pt L m) :
    ¬ ∃ J : Syndrome L m →ₗ[K] Syndrome L m,
      (∀ x, J (J x)+J x+x=0) ∧
      (∀ i : BlockIndex L m, ∀ A : Mat, RankOne A →
        ∃ B : Mat, RankOne B ∧ J (liftedMap e i A)=liftedMap e i B) := by
  rintro ⟨J,hpoly,hstable⟩
  obtain ⟨A,B,hA,ha,hb⟩ := seed_single_witness
  let y := liftedMap e (p,1) A
  have hy : y≠0 := liftedMap_nonzero e (p,1) A hA
  have hyB : liftedMap e (p,2) B=y := by
    change (e (seedMap 2 B)) • p.rep = (e (seedMap 1 A)) • p.rep
    rw [ha,hb]
  obtain ⟨A',hA',heA⟩ := hstable (p,1) A hA
  obtain ⟨B1,B2,hB1,hB2,hBsum⟩ := rankOne_sum_generation B
  obtain ⟨B1',_,heB1⟩ := hstable (p,2) B1 hB1
  obtain ⟨B2',_,heB2⟩ := hstable (p,2) B2 hB2
  have heB : J y=liftedMap e (p,2) (B1'+B2') := by
    rw [← hyB,hBsum,map_add,map_add,heB1,heB2,map_add]
  have heA' : J y=liftedMap e (p,1) A' := heA
  have he : seedMap 1 A'=seedMap 2 (B1'+B2') :=
    e.injective (spreadEmbed_injective p (heA'.symm.trans heB))
  have hunique : seedMap 1 A'=bits 27 :=
    seed_single_intersection _ ⟨A',hA',rfl⟩ ⟨B1'+B2',he.symm⟩
  have hfix : J y=y := by
    rw [heA']
    change (e (seedMap 1 A')) • p.rep = (e (seedMap 1 A)) • p.rep
    rw [hunique,ha]
  have hp := hpoly y
  simp only [hfix] at hp
  rw [← two_smul K y] at hp
  have ht : (2:K)=0 := by decide
  simp [ht] at hp
  exact hy hp

theorem nonprojective_all_positive_lengths (m : ℕ) (hm : 0<m) :
    ¬ ∃ J : Syndrome F64 m →ₗ[K] Syndrome F64 m,
      (∀ x, J (J x)+J x+x=0) ∧
      (∀ i : BlockIndex F64 m, ∀ A : Mat, RankOne A →
        ∃ B : Mat, RankOne B ∧ J (liftedMap seedEquiv i A)=liftedMap seedEquiv i B) := by
  let v : Syndrome F64 m := 1
  have hv : v≠0 := by intro he; exact one_ne_zero (congrFun he ⟨0,hm⟩)
  exact no_common_order_three_scalar seedEquiv (Projectivization.mk F64 v hv)

end DiscreteGeometry.PerfectSumRank
