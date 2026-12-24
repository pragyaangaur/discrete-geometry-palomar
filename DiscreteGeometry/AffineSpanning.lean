module

public import DiscreteGeometry.AffineStrictGap
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

namespace DiscreteGeometry.AffineAvoiders

open scoped BigOperators
open Submodule

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

/-- An affine spanning condition via homogeneous coordinates. -/
def AffineSpans (S : Finset V) : Prop :=
  Submodule.span F (Set.range (fun x : S => ((x : V), (1 : F)))) = ⊤

noncomputable def evalLift (S : Finset V) : Module.Dual F (V × F) →ₗ[F] (S → F) where
  toFun g x := g ((x : V), 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalLift_injective {S : Finset V} (hS : AffineSpans S) : Function.Injective (evalLift S) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro g hg
  apply LinearMap.ext
  intro v
  change g v = 0
  have hs : Submodule.span F (Set.range (fun x : S => ((x : V), (1 : F)))) ≤ LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun hg x)
  rw [hS] at hs
  exact LinearMap.mem_ker.mp (hs (Submodule.mem_top : v ∈ (⊤ : Submodule F (V × F))))


/-- For nonempty sets, homogeneous spanning is equivalent to avoiding every
proper affine hyperplane. -/
theorem affineSpans_iff_no_constant {S : Finset V} (hS : S.Nonempty) :
    AffineSpans S ↔ ¬ ∃ (g : V →ₗ[F] F), g ≠ 0 ∧ ∃ b ∈ S, ∀ y ∈ S, g y = g b := by
  classical
  constructor
  · intro hspan ⟨g,hg,b,hb,hconst⟩
    let h : (V×F) →ₗ[F] F := g.comp (LinearMap.fst F V F) - g b • LinearMap.snd F V F
    have hh : ∀ x : S, h ((x:V),1)=0 := by
      intro x
      simp [h,hconst x x.property]
    have he : evalLift S h = 0 := funext hh
    have hzero : h = 0 := evalLift_injective hspan (by simpa using he)
    apply hg
    ext v
    have hval := DFunLike.congr_fun hzero (v,0)
    simpa [h] using hval
  · intro hnot
    by_contra! hn
    let W := Submodule.span F (Set.range (fun x : S => ((x:V),(1:F))))
    have hproper : W ≠ ⊤ := hn
    obtain ⟨v,hv⟩ : ∃ v : V×F, v∉W := by
      by_contra! h
      exact hproper (eq_top_iff.mpr (fun x _ => h x))
    obtain ⟨h,hhW,hhv⟩ := functional_separates W hv
    let g := h.comp (LinearMap.inl F V F)
    obtain ⟨b,hb⟩ := hS
    have hz (y : V) (hy : y∈S) : h (y,1)=0 := hhW _ (Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩)
    have hdecomp (y : V) (c : F) : h (y,c)=g y+c*h (0,1) := by
      have he : (y,c)=(y,(0:F))+c • ((0:V),(1:F)) := by simp
      conv_lhs => rw [he,map_add,map_smul]
      rfl
    have hc : ∀ y∈S, g y=g b := by
      intro y hy
      have h1 := hz y hy
      have h2 := hz b hb
      rw [hdecomp,one_mul] at h1 h2
      exact add_right_cancel (h1.trans h2.symm)
    have hg : g≠0 := by
      intro hg0
      have hb0 := hz b hb
      rw [hdecomp,hg0,LinearMap.zero_apply,zero_add,one_mul] at hb0
      apply hhv
      rcases v with ⟨y,c⟩
      rw [hdecomp,hg0,LinearMap.zero_apply,hb0,mul_zero,add_zero]
    exact hnot ⟨g,hg,b,hb,hc⟩


theorem evalLift_rank {S : Finset V} (hS : AffineSpans S) :
    Module.finrank F (LinearMap.range (evalLift S)) = Module.finrank F V + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (evalLift S)
  rw [LinearMap.ker_eq_bot.mpr (evalLift_injective hS),finrank_bot,add_zero,
    Subspace.dual_finrank_eq,Module.finrank_prod,Module.finrank_self] at h
  exact h

theorem evalLift_one (S : Finset V) : (1 : S → F) ∈ LinearMap.range (evalLift S) := by
  exact ⟨LinearMap.snd F V F, rfl⟩

theorem evalLift_no_single {S : Finset V} (hS : IsAvoider (Module.finrank F V - 1) S)
    (hcard : 2 ≤ S.card) (x : S) : Pi.single x (1:F) ∉ LinearMap.range (evalLift S) := by
  classical
  rintro ⟨g,hg⟩
  let f : V →ₗ[F] F := g.comp (LinearMap.inl F V F)
  have hx : g ((x:V),1) = 1 := by
    have h := congrFun hg x
    simpa [evalLift] using h
  have hy (y : S) (h : y ≠ x) : g ((y:V),1)=0 := by
    have hh := congrFun hg y
    simpa [evalLift,Pi.single_eq_of_ne h] using hh
  have hdiff (y : S) : f ((y:V)-(x:V)) = g ((y:V),1)-g ((x:V),1) := by
    rw [←map_sub]
    rfl
  have hf : f ≠ 0 := by
    intro hf
    obtain ⟨y,hyS,hyx⟩ := Finset.exists_mem_ne hcard (x:V)
    let z : S := ⟨y,hyS⟩
    have hz : z ≠ x := fun h => hyx (congrArg Subtype.val h)
    have h := hdiff z
    rw [hf,LinearMap.zero_apply,hy z hz,hx] at h
    exact (by decide : (0:F) ≠ 0-1) h
  have hker := finrank_ker_one f hf
  change Module.finrank (ZMod 2) f.ker + 1 = Module.finrank (ZMod 2) V at hker
  obtain ⟨y,hyS,hyx,hyker⟩ := hS (x:V) x.property f.ker (by change Module.finrank (ZMod 2) f.ker = Module.finrank (ZMod 2) V - 1; omega)
  let z : S := ⟨y,hyS⟩
  have hz : z ≠ x := fun h => hyx (congrArg Subtype.val h)
  have h := hdiff z
  rw [LinearMap.mem_ker.mp hyker,hy z hz,hx] at h
  exact (by decide : (0:F) ≠ 0-1) h

theorem spanning_lower {S : Finset V} (hn : 2 ≤ Module.finrank F V)
    (hS : IsAvoider (Module.finrank F V - 1) S) (hspan : AffineSpans S) :
    Module.finrank F V + 2 ≤ S.card := by
  classical
  let W := LinearMap.range (evalLift S)
  have hr : Module.finrank F W = Module.finrank F V + 1 := evalLift_rank hspan
  have hdim : Module.finrank F (S → F) = S.card := by simp [Module.finrank_pi_fintype]
  have hl := Submodule.finrank_le W
  rw [hr,hdim] at hl
  have hcard : 2 ≤ S.card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have hproper : W ≠ ⊤ := by
    intro h
    apply evalLift_no_single hS hcard (⟨x,hx⟩:S)
    change Pi.single (⟨x,hx⟩:S) (1:F) ∈ W
    rw [h]
    exact Submodule.mem_top
  have hlt := Submodule.finrank_lt hproper
  rw [hr,hdim] at hlt
  omega

theorem spanning_equality_even {S : Finset V} (hn : 2 ≤ Module.finrank F V)
    (hS : IsAvoider (Module.finrank F V - 1) S) (hspan : AffineSpans S)
    (hcard : S.card = Module.finrank F V + 2) : Even S.card := by
  classical
  let W := LinearMap.range (evalLift S)
  have hr : Module.finrank F W = Module.finrank F V + 1 := evalLift_rank hspan
  have hdim : Module.finrank F (S → F) = S.card := by simp [Module.finrank_pi_fintype]
  have hs2 : 2≤S.card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨g,hgW,hgx⟩ := functional_separates W (evalLift_no_single hS hs2 (⟨x,hx⟩:S))
  have hgn : g≠0 := fun h => hgx (by simp [h])
  have hle : W ≤ g.ker := fun y hy => LinearMap.mem_ker.mpr (hgW y hy)
  have hgdim := finrank_ker_one g hgn
  rw [hdim] at hgdim
  have heq : W = g.ker := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hall (i : S) : g (Pi.single i (1:F))=1 := by
    have hh := evalLift_no_single hS hs2 i
    rw [show LinearMap.range (evalLift S)=W from rfl,heq,LinearMap.mem_ker] at hh
    exact ((by decide : ∀ a:F, a≠0 → a=1) _ hh)
  have hsum : (∑ i : S, Pi.single i (1:F)) = (1 : S → F) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hz : g (1 : S → F)=0 := hgW _ (evalLift_one S)
  rw [←hsum,map_sum] at hz
  simp only [hall,Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_one] at hz
  simpa [ZMod.natCast_eq_zero_iff, Fintype.card_coe, even_iff_two_dvd] using hz


/-- A cover by even zero-sum subsets guarantees hyperplane avoidance. -/
theorem even_circuits_avoider {S : Finset V} (hn : 1 ≤ Module.finrank F V)
    (hc : ∀ x ∈ S, ∃ C : Finset V, C ⊆ S ∧ x ∈ C ∧ Even C.card ∧ ∑ y ∈ C, y = 0) :
    IsAvoider (Module.finrank F V - 1) S := by
  classical
  intro x hx W hW
  change Module.finrank F W = Module.finrank F V - 1 at hW
  by_contra! H
  obtain ⟨C,hCS,hxC,hEven,hSum⟩ := hc x hx
  have hproper : W≠⊤ := by
    intro he
    rw [he,finrank_top] at hW
    omega
  obtain ⟨v,hv⟩ : ∃ v : V, v∉W := by
    by_contra! h
    exact hproper (eq_top_iff.mpr (fun y _ => h y))
  obtain ⟨g,hg,hgv⟩ := functional_separates W hv
  have hgn : g≠0 := fun h => hgv (by simp [h])
  have heq : W=g.ker := by
    apply Submodule.eq_of_le_of_finrank_eq (fun y hy => LinearMap.mem_ker.mpr (hg y hy))
    have hr := finrank_ker_one g hgn
    omega
  have hy (y : V) (hyC : y∈C) (hyx : y≠x) : g y - g x = 1 := by
    have hh := H y (hCS hyC) hyx
    rw [heq,LinearMap.mem_ker,map_sub] at hh
    exact (by decide : ∀ x:F, x≠0 → x=1) _ hh
  have he : ∑ y ∈ C, (1 + (g y - g x)) = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y hcy hne
      rw [hy y hcy hne]
      decide
    · exact fun h => (h hxC).elim
  have hcast : (C.card:F)=0 := by
    simpa [ZMod.natCast_eq_zero_iff, even_iff_two_dvd] using hEven
  have hzero : ∑ y ∈ C, (1 + (g y - g x)) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,←map_sum,hSum,map_zero]
    simp [hcast, nsmul_eq_mul]
  exact (by decide : (1:F)≠0) (he.symm.trans hzero)

section Concrete

variable {n : ℕ}

abbrev Coord (n : ℕ) := Fin n → F

def unitVec (i : Fin n) : Coord n := Pi.single i 1

def subsetVec (T : Finset (Fin n)) : Coord n := fun i => if i∈T then 1 else 0

theorem unitVec_injective : Function.Injective (unitVec (n:=n)) := by
  intro i j h
  by_contra hij
  have hh := congrFun h i
  simp [unitVec,Pi.single_apply,hij] at hh

theorem unitVec_nonzero (i : Fin n) : unitVec i ≠ 0 := by
  intro h
  have hh := congrFun h i
  simp [unitVec] at hh

theorem subsetVec_injective : Function.Injective (subsetVec (n:=n)) := by
  intro T U h
  ext i
  have hh := congrFun h i
  by_cases ht : i∈T <;> by_cases hu : i∈U <;> simp_all [subsetVec]

theorem subsetVec_ne_zero (T : Finset (Fin n)) (hT : T.Nonempty) : subsetVec T ≠ 0 := by
  obtain ⟨i,hi⟩ := hT
  intro h
  have hh := congrFun h i
  simp [subsetVec,hi] at hh

theorem subsetVec_ne_unit (T : Finset (Fin n)) (hT : 2≤T.card) (i : Fin n) : subsetVec T ≠ unitVec i := by
  obtain ⟨j,hj,hji⟩ := Finset.exists_mem_ne (show 1<T.card by omega) i
  intro h
  have hh := congrFun h j
  simp [subsetVec,unitVec,hj,Pi.single_apply,Ne.symm hji] at hh

theorem sum_units (T : Finset (Fin n)) : ∑ i ∈ T, unitVec i = subsetVec T := by
  funext j
  by_cases h : j∈T
  · simp [Finset.sum_apply,unitVec,Pi.single_apply,subsetVec,h]
  · simp [Finset.sum_apply,unitVec,Pi.single_apply,subsetVec,h]

def frame (n : ℕ) : Finset (Coord n) := insert 0 (Finset.univ.image unitVec)

theorem card_frame (n : ℕ) : (frame n).card=n+1 := by
  rw [frame,Finset.card_insert_of_notMem,Finset.card_image_of_injective _ unitVec_injective,
    Finset.card_univ,Fintype.card_fin]
  · simp [unitVec_nonzero]

theorem subsetVec_not_frame (T : Finset (Fin n)) (hT : 2≤T.card) : subsetVec T ∉ frame n := by
  simp [frame,subsetVec_ne_zero T (Finset.card_pos.mp (by omega)),fun i => Ne.symm (subsetVec_ne_unit T hT i)]

theorem frame_spans (n : ℕ) : AffineSpans (frame n) := by
  classical
  let U := Submodule.span F (Set.range (fun x : frame n => ((x : Coord n),(1:F))))
  have hz : ((0:Coord n),(1:F)) ∈ U := Submodule.subset_span ⟨⟨0,by simp [frame]⟩,rfl⟩
  have he (i : Fin n) : (unitVec i,(0:F)) ∈ U := by
    have h : (unitVec i,(1:F)) ∈ U := Submodule.subset_span ⟨⟨unitVec i,by simp [frame]⟩,rfl⟩
    simpa using U.sub_mem h hz
  rw [AffineSpans,eq_top_iff]
  intro v _
  change v∈U
  have hv : (v.1,(0:F)) ∈ U := by
    have h : ∑ i : Fin n, v.1 i • (unitVec i,(0:F)) ∈ U := U.sum_mem (fun i _ => U.smul_mem _ (he i))
    have hs : (∑ i : Fin n, v.1 i • (unitVec i,(0:F)))=(v.1,(0:F)) := by
      apply Prod.ext
      · funext j
        simp [Prod.fst_sum, Finset.sum_apply,unitVec,Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hs] at h
    exact h
  have hh : ((0:Coord n),v.2)∈U := by simpa using U.smul_mem v.2 hz
  simpa using U.add_mem hv hh

theorem affineSpans_mono {S T : Finset V} (hS : AffineSpans S) (h : S⊆T) : AffineSpans T := by
  unfold AffineSpans at *
  have hh : Submodule.span F (Set.range (fun x : S => ((x:V),(1:F)))) ≤
    Submodule.span F (Set.range (fun x : T => ((x:V),(1:F)))) := by
    apply Submodule.span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,h x.property⟩,rfl⟩
  rw [hS] at hh
  exact eq_top_iff.mpr hh

/-- The origin, unit vectors in T, and their sum form an even circuit when T is even and nontrivial. -/
def circuit (T : Finset (Fin n)) : Finset (Coord n) := insert (subsetVec T) (insert 0 (T.image unitVec))

theorem circuit_sum_card (T : Finset (Fin n)) (hT : 2≤T.card) :
    (circuit T).card=T.card+2 ∧ ∑ y ∈ circuit T, y=0 := by
  have hnz : (0:Coord n) ∉ T.image unitVec := by simp [unitVec_nonzero]
  have hne : subsetVec T ∉ insert 0 (T.image unitVec) := by
    simp [subsetVec_ne_zero T (Finset.card_pos.mp (by omega)),fun i => Ne.symm (subsetVec_ne_unit T hT i)]
  constructor
  · rw [circuit,Finset.card_insert_of_notMem hne,Finset.card_insert_of_notMem hnz,
      Finset.card_image_of_injective _ unitVec_injective]
  · rw [circuit,Finset.sum_insert hne,Finset.sum_insert hnz,zero_add,Finset.sum_image (fun i _ j _ h => unitVec_injective h),sum_units]
    exact (by funext i; exact (by decide : ∀ a:F, a+a=0) _)


theorem circuit_subset_insert_frame (T : Finset (Fin n)) : circuit T ⊆ insert (subsetVec T) (frame n) := by
  intro x hx
  simp only [circuit, Finset.mem_insert, Finset.mem_image] at hx
  rcases hx with h|h|⟨i,hi,rfl⟩
  · subst x; exact Finset.mem_insert_self _ _
  · subst x
    simp [frame]
  · simp [frame]

theorem even_attainment (n : ℕ) (hn : 2≤n) (he : Even n) :
    ∃ S : Finset (Coord n), AffineSpans S ∧ IsAvoider (n-1) S ∧ S.card=n+2 := by
  classical
  let T : Finset (Fin n) := Finset.univ
  let S := circuit T
  have hc : T.card=n := by simp [T]
  have hT : 2≤T.card := by omega
  have h := circuit_sum_card T hT
  refine ⟨S,?_,?_,by change (circuit T).card=n+2; omega⟩
  · apply affineSpans_mono (frame_spans n)
    intro x hx
    simp only [frame, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl|⟨i,rfl⟩ <;> simp [S,circuit,T]
  · have hd : Module.finrank F (Coord n)=n := by simp [Coord]
    have hh : IsAvoider (Module.finrank F (Coord n)-1) S := by
      apply even_circuits_avoider (by omega)
      intro x hx
      refine ⟨S,Finset.Subset.rfl,hx,?_,h.2⟩
      change Even (circuit T).card
      rw [h.1,hc]
      exact he.add (by decide)
    simpa [hd] using hh

theorem odd_attainment (n : ℕ) (hn : 3≤n) (ho : Odd n) :
    ∃ S : Finset (Coord n), AffineSpans S ∧ IsAvoider (n-1) S ∧ S.card=n+3 := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i≠j := by intro h; have hh := congrArg Fin.val h; simp [i,j] at hh
  let T : Finset (Fin n) := Finset.univ.erase i
  let U : Finset (Fin n) := Finset.univ.erase j
  have hT : T.card=n-1 := by simp [T]
  have hU : U.card=n-1 := by simp [U]
  have hT2 : 2≤T.card := by omega
  have hU2 : 2≤U.card := by omega
  have hne : subsetVec T≠subsetVec U := by
    intro h
    have he := subsetVec_injective h
    have hh : i ∈ U := by simp [U,hij]
    rw [←he] at hh
    simp [T] at hh
  let S := insert (subsetVec T) (insert (subsetVec U) (frame n))
  have hcard : S.card=n+3 := by
    have hnot : subsetVec T∉insert (subsetVec U) (frame n) := by
      simp [hne,subsetVec_not_frame T hT2]
    change (insert (subsetVec T) (insert (subsetVec U) (frame n))).card=n+3
    rw [Finset.card_insert_of_notMem hnot,Finset.card_insert_of_notMem (subsetVec_not_frame U hU2),card_frame]
  have hsub : frame n ⊆ S := by intro x hx; simp [S,hx]
  have hCS : circuit T ⊆ S := by
    intro x hx
    have hh := circuit_subset_insert_frame T hx
    simp only [Finset.mem_insert] at hh
    rcases hh with rfl|hx
    · simp [S]
    · exact hsub hx
  have hDS : circuit U ⊆ S := by
    intro x hx
    have hh := circuit_subset_insert_frame U hx
    simp only [Finset.mem_insert] at hh
    rcases hh with rfl|hx
    · simp [S]
    · exact hsub hx
  have hom := Nat.odd_iff.mp ho
  have heT : Even T.card := Nat.even_iff.mpr (by omega)
  have heU : Even U.card := Nat.even_iff.mpr (by omega)
  have ht := circuit_sum_card T hT2
  have hu := circuit_sum_card U hU2
  have hcover : ∀ x∈S, x∈circuit T ∨ x∈circuit U := by
    intro x hx
    simp only [S,Finset.mem_insert,frame,Finset.mem_image,Finset.mem_univ,true_and] at hx
    rcases hx with rfl|rfl|rfl|⟨k,rfl⟩
    · left; simp [circuit]
    · right; simp [circuit]
    · left; simp [circuit]
    · by_cases hk : k=i
      · right
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image_of_mem
        simp [U,hk,hij]
      · left
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image_of_mem
        simp [T,hk]
  refine ⟨S,affineSpans_mono (frame_spans n) hsub,?_,hcard⟩
  have hd : Module.finrank F (Coord n)=n := by simp [Coord]
  have hh : IsAvoider (Module.finrank F (Coord n)-1) S := by
    apply even_circuits_avoider (by omega)
    intro x hx
    rcases hcover x hx with hx|hx
    · exact ⟨circuit T,hCS,hx,ht.1.symm ▸ heT.add (by decide),ht.2⟩
    · exact ⟨circuit U,hDS,hx,hu.1.symm ▸ heU.add (by decide),hu.2⟩
  simpa [hd] using hh

/-- Exact minimum cardinality of an affinely spanning binary hyperplane avoider. -/
theorem spanning_hyperplane_minimum (n : ℕ) (hn : 2≤n) :
    let m := if Even n then n+2 else n+3
    (∀ S : Finset (Coord n), AffineSpans S → IsAvoider (n-1) S → m≤S.card) ∧
    (∃ S : Finset (Coord n), AffineSpans S ∧ IsAvoider (n-1) S ∧ S.card=m) := by
  classical
  have hd : Module.finrank F (Coord n)=n := by simp [Coord]
  by_cases he : Even n
  · simp only [he,if_pos]
    exact ⟨fun S hspan hS => by
      have h := spanning_lower (V:=Coord n) (by omega) (by simpa [hd] using hS) hspan
      omega,even_attainment n hn he⟩
  · simp only [he,if_false]
    have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hom := Nat.odd_iff.mp ho
    refine ⟨?_,odd_attainment n (by omega) ho⟩
    intro S hspan hS
    have h := spanning_lower (V:=Coord n) (by omega) (by simpa [hd] using hS) hspan
    by_contra! hlt
    have hc : S.card = Module.finrank F (Coord n)+2 := by omega
    have hh := spanning_equality_even (V:=Coord n) (by omega) (by simpa [hd] using hS) hspan hc
    have hhm := Nat.even_iff.mp hh
    omega

end Concrete

end DiscreteGeometry.AffineAvoiders
