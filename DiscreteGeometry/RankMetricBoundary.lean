module

public import DiscreteGeometry.RankMetricExtension
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

namespace DiscreteGeometry.RankMetricExtension

variable {K U V : Type*} [Field K] [Fintype K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In a covering family of at most q+1 nonzero functionals, each pair
has distinct kernels, and every triple of distinct members admits a
nontrivial linear relation. -/
theorem cover_kernel_intersection {ι : Type*} (u : ι → U →ₗ[K] K)
    (s : Finset ι) (hs : s.card≤Fintype.card K+1) (hu : ∀ j∈s, u j≠0)
    (hcover : ∀ x : U, ∃ j∈s, u j x=0)
    {i j k : ι} (hi : i∈s) (hj : j∈s) (hk : k∈s)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∀ y : U, u j y=0 → u k y=0 → u i y=0 := by
  classical
  intro y hjy hky
  by_contra hiy
  have hsize : (s.erase i).card≤Fintype.card K := by
    rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨x,hx⟩ := exists_common_evaluation_le u (s.erase i) hsize (fun l hl => hu l (Finset.mem_of_mem_erase hl))
  have hix : u i x=0 := by
    obtain ⟨l,hl,hle⟩ := hcover x
    by_cases h : l=i
    · simpa [h] using hle
    · exact (hx l (Finset.mem_erase.mpr ⟨h,hl⟩) hle).elim
  let T := (s.erase j).erase k
  have hT : T.card<Fintype.card K := by
    change ((s.erase j).erase k).card<Fintype.card K
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hjk,hk⟩), Finset.card_erase_of_mem hj]
    have hq : 1<Fintype.card K := Fintype.one_lt_card
    omega
  let bad (l : ι) : Finset K := Finset.univ.filter (fun t => u l (x+t • y)=0)
  have hbad (l : ι) (hl : l∈T) : (bad l).card≤1 := by
    apply Finset.card_le_one.mpr
    intro t ht t' ht'
    have he : u l x+t*u l y=0 := by simpa [bad,smul_eq_mul] using ht
    have he' : u l x+t'*u l y=0 := by simpa [bad,smul_eq_mul] using ht'
    have hly : u l y≠0 := by
      intro hly
      by_cases hli : l=i
      · exact hiy (hli ▸ hly)
      · exact hx l (Finset.mem_erase.mpr ⟨hli,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)⟩) (by simpa [hly] using he)
    apply mul_right_cancel₀ hly
    linear_combination he-he'
  let B := T.biUnion bad
  have hB : B.card<Fintype.card K := (Finset.card_biUnion_le_card_mul _ _ _ hbad).trans_lt (by simpa using hT)
  obtain ⟨t,ht⟩ : ∃ t : K, t∉B := by
    by_contra! h
    have he : B=Finset.univ := Finset.eq_univ_of_forall h
    rw [he,Finset.card_univ] at hB
    exact (lt_irrefl _) hB
  obtain ⟨l,hl,hle⟩ := hcover (x+t • y)
  by_cases hlj : l=j
  · exact hx j (Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩) (by simpa [hlj,hjy,smul_eq_mul] using hle)
  by_cases hlk : l=k
  · exact hx k (Finset.mem_erase.mpr ⟨Ne.symm hik,hk⟩) (by simpa [hlk,hky,smul_eq_mul] using hle)
  exact ht (Finset.mem_biUnion.mpr ⟨l,Finset.mem_erase.mpr ⟨hlk,Finset.mem_erase.mpr ⟨hlj,hl⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩⟩)

theorem cover_pair_separate {ι : Type*} (u : ι → U →ₗ[K] K)
    (s : Finset ι) (hs : s.card≤Fintype.card K+1) (hu : ∀ i∈s, u i≠0)
    (hcover : ∀ x : U, ∃ i∈s, u i x=0) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    ∃ x : U, u i x≠0 ∧ u j x=0 := by
  classical
  have hsize : (s.erase j).card≤Fintype.card K := by rw [Finset.card_erase_of_mem hj]; omega
  obtain ⟨x,hx⟩ := exists_common_evaluation_le u (s.erase j) hsize (fun l hl => hu l (Finset.mem_of_mem_erase hl))
  refine ⟨x,hx i (Finset.mem_erase.mpr ⟨hij,hi⟩),?_⟩
  obtain ⟨l,hl,hle⟩ := hcover x
  by_cases h : l=j
  · simpa [h] using hle
  · exact (hx l (Finset.mem_erase.mpr ⟨h,hl⟩) hle).elim

theorem cover_triple_relation {ι : Type*} (u : ι → U →ₗ[K] K)
    (s : Finset ι) (hs : s.card≤Fintype.card K+1) (hu : ∀ i∈s, u i≠0)
    (hcover : ∀ x : U, ∃ i∈s, u i x=0)
    {i j k : ι} (hi : i∈s) (hj : j∈s) (hk : k∈s)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∃ a b : K, a≠0 ∧ b≠0 ∧ u i = a • u j + b • u k := by
  have hsep (a b : ι) (ha : a∈s) (hb : b∈s) (hab : a≠b) := cover_pair_separate u s hs hu hcover ha hb hab
  obtain ⟨x,hjx,hkx⟩ := hsep j k hj hk hjk
  obtain ⟨y,hky,hjy⟩ := hsep k j hk hj (Ne.symm hjk)
  let a := u i x / u j x
  let b := u i y / u k y
  have he : u i = a • u j + b • u k := by
    ext z
    let w := z - (u j z/u j x) • x - (u k z/u k y) • y
    have hjw : u j w=0 := by simp [w,map_sub,map_smul,smul_eq_mul,hjy,div_mul_cancel₀ _ hjx]
    have hkw : u k w=0 := by simp [w,map_sub,map_smul,smul_eq_mul,hkx,div_mul_cancel₀ _ hky]
    have hiw := cover_kernel_intersection u s hs hu hcover hi hj hk hij hik hjk w hjw hkw
    change u i z = a * u j z + b * u k z
    simp only [w,map_sub,map_smul,smul_eq_mul] at hiw
    dsimp [a,b]
    linear_combination hiw
  refine ⟨a,b,?_,?_,he⟩
  · intro ha
    obtain ⟨z,hiz,hkz⟩ := hsep i k hi hk hik
    have hh := LinearMap.congr_fun he z
    simp [ha,hkz] at hh
    exact hiz hh
  · intro hb
    obtain ⟨z,hiz,hjz⟩ := hsep i j hi hj hij
    have hh := LinearMap.congr_fun he z
    simp [hb,hjz] at hh
    exact hiz hh


/-- A linear map with the same kernel and image as a rank-one matrix
is a nonzero scalar multiple of that matrix. -/
theorem rankOne_scale (u : U →ₗ[K] K) (v : V) (hu : u≠0) (M : U →ₗ[K] V)
    (hker : M.ker=(u.smulRight v).ker) (himage : M.range=(u.smulRight v).range) :
    ∃ a : K, a≠0 ∧ M=a • (u.smulRight v) := by
  by_cases hv : v=0
  · have he : M=0 := by
      ext x
      have hx : x∈M.ker := by rw [hker,LinearMap.mem_ker]; simp [hv]
      exact LinearMap.mem_ker.mp hx
    exact ⟨1,one_ne_zero,by simp [he,hv]⟩
  obtain ⟨x,hx⟩ : ∃ x : U, u x=1 := u.surjective hu 1
  have hm : M x∈M.range := LinearMap.mem_range_self M x
  rw [himage,LinearMap.mem_range] at hm
  obtain ⟨y,hy⟩ := hm
  let a := u y
  have he : M x=a • v := hy.symm
  have ha : a≠0 := by
    intro ha
    have hxM : x∈M.ker := LinearMap.mem_ker.mpr (by simp [he,ha])
    rw [hker,LinearMap.mem_ker,LinearMap.smulRight_apply,hx,one_smul] at hxM
    exact hv hxM
  refine ⟨a,ha,?_⟩
  ext z
  have hz : z-(u z) • x ∈ M.ker := by
    rw [hker,LinearMap.mem_ker,LinearMap.smulRight_apply,map_sub,map_smul,smul_eq_mul,hx,mul_one,sub_self,zero_smul]
  have hmz := LinearMap.mem_ker.mp hz
  rw [map_sub,map_smul,sub_eq_zero,he] at hmz
  change M z = a • (u z • v)
  rw [hmz,smul_comm]

/-- Three independent column vectors with distinct rank-two row functionals
force their normalized scalar multipliers to agree under image preservation. -/
theorem image_triple_scale (u₀ u₁ u₂ : U →ₗ[K] K) (v₀ v₁ v₂ : V)
    (a b c₀ c₁ c₂ : K) (ha : a≠0)
    (hrow : u₀=a • u₁+b • u₂)
    (hv : ∀ x y z : K, x • v₀ + y • v₁ + z • v₂=0 → x=0 ∧ y=0 ∧ z=0)
    (hx : ∃ x : U, u₁ x=1 ∧ u₂ x=0)
    (himage : ((c₀ • u₀.smulRight v₀) + (c₁ • u₁.smulRight v₁) + (c₂ • u₂.smulRight v₂)).range =
      (u₀.smulRight v₀ + u₁.smulRight v₁ + u₂.smulRight v₂).range) : c₀=c₁ := by
  obtain ⟨x,hx₁,hx₂⟩ := hx
  have hx₀ : u₀ x=a := by rw [hrow]; simp [hx₁,hx₂,smul_eq_mul]
  let M := (c₀ • u₀.smulRight v₀) + (c₁ • u₁.smulRight v₁) + (c₂ • u₂.smulRight v₂)
  let N := u₀.smulRight v₀ + u₁.smulRight v₁ + u₂.smulRight v₂
  have hy₀ : M x∈N.range := by rw [←himage]; exact LinearMap.mem_range_self M x
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hy₀
  have hh : (u₀ y-c₀*a) • v₀ + (u₁ y-c₁) • v₁ + u₂ y • v₂=0 := by
    have hy' : u₀ y • v₀ + u₁ y • v₁ + u₂ y • v₂ = (c₀*a) • v₀ + c₁ • v₁ := by
      simpa [M,N,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_smul,hx₀,hx₁,hx₂] using hy
    rw [sub_smul,sub_smul]
    calc
      _ = (u₀ y • v₀ + u₁ y • v₁ + u₂ y • v₂) - ((c₀*a) • v₀ + c₁ • v₁) := by abel
      _ = 0 := sub_eq_zero.mpr hy'
  obtain ⟨h₀,h₁,h₂⟩ := hv _ _ _ hh
  have hy' := LinearMap.congr_fun hrow y
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hy'
  rw [sub_eq_zero.mp h₀,sub_eq_zero.mp h₁,h₂,mul_zero,add_zero] at hy'
  apply mul_left_cancel₀ ha
  simpa [mul_comm] using hy'


theorem smul_eq_zero_of_not_mem {W : Submodule K V} {v : V} (hv : v∉W) {a : K} (h : a • v∈W) : a=0 := by
  by_contra ha
  apply hv
  have hh := W.smul_mem a⁻¹ h
  simpa [smul_smul,inv_mul_cancel₀ ha] using hh

/-- The boundary column-span dimension q is sufficient when the images,
 as well as the kernels, are preserved. -/
theorem extension_column_span_le_field [Fact (3≤Fintype.card K)] {ι : Type*}
    (u : ι → U →ₗ[K] K) (v : ι → V) (hu : ∀ i, u i ≠ 0)
    (hDim : Module.finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card K)
    (C : Submodule K (U →ₗ[K] V))
    (hC : C = Submodule.span K (Set.range (fun i => (u i).smulRight (v i))))
    (ψ : C →ₗ[K] (U →ₗ[K] V))
    (hker : ∀ c : C, LinearMap.ker (ψ c) = LinearMap.ker c.val)
    (himage : ∀ c : C, LinearMap.range (ψ c) = LinearMap.range c.val) :
    ∃ A : V ≃ₗ[K] V, ∀ c : C, ψ c = A.toLinearMap.comp c.val := by
  classical
  let q := Fintype.card K
  have hq : 3≤q := Fact.out
  obtain ⟨b,hb,hspan,hLI⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose g hg using hb
  let s : Finset ι := Finset.univ.image g
  have hs : s.card ≤ Module.finrank K (Submodule.span K (Set.range v)) := Finset.card_image_le.trans (by simp)
  have hS : Submodule.span K (v '' (s : Set ι)) = Submodule.span K (Set.range v) := by
    rw [←hspan]
    congr 1
    ext z
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨k,(hg k).symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨g k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,hg k⟩
  have hbnot (j : ι) (hj : j∈s) : v j ∉ Submodule.span K (v '' (↑(s.erase j) : Set ι)) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [hg i]
    have hle : v '' (↑(s.erase (g i)) : Set ι) ⊆ b '' ({i}ᶜ : Set _) := by
      rintro _ ⟨j,hj,rfl⟩
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hj)
      refine ⟨k,?_,(hg k).symm⟩
      intro e
      exact (Finset.mem_erase.mp hj).1 (congrArg g e)
    intro hv
    exact hLI.notMem_span i (Submodule.span_mono hle hv)
  have hgen (i : ι) : (u i).smulRight (v i) ∈ C := by
    rw [hC]
    exact Submodule.subset_span (Set.mem_range_self i)
  let G (i : ι) : C := ⟨(u i).smulRight (v i),hgen i⟩
  have hscale (i : ι) := rankOne_scale (u i) (v i) (hu i) (ψ (G i)) (hker (G i)) (himage (G i))
  choose c hc0 hc using hscale
  obtain ⟨x,hx⟩ := exists_common_evaluation_le u s (by omega) (fun i _ => hu i)
  obtain ⟨A,hA⟩ := extend_on_evaluated_generators u v C hgen ψ hker x
  have hAcol (j : ι) (hj : j∈s) : A (v j)=c j • v j := by
    obtain ⟨y,hy⟩ := (u j).surjective (hu j) 1
    have he := LinearMap.congr_fun ((hA j (hx j hj)).symm.trans (hc j)) y
    simpa [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,hy] using he
  have span_mem (i : ι) : v i ∈ Submodule.span K (v '' (s : Set ι)) := by
    rw [hS]; exact Submodule.subset_span (Set.mem_range_self i)
  have glue (i : ι) (T : Finset ι) (hTs : T⊆s)
      (hi : v i ∈ Submodule.span K (v '' (T : Set ι)))
      (y : U) (hy : ∀ j∈insert i T, u j y≠0) :
      ψ (G i) = A.toLinearMap.comp ((u i).smulRight (v i)) := by
    obtain ⟨B,hB⟩ := extend_on_evaluated_generators u v C hgen ψ hker y
    have hsub : Submodule.span K (v '' (T : Set ι)) ≤ LinearMap.ker (A.toLinearMap - B.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨j,hj,rfl⟩
      change v j ∈ LinearMap.ker (A.toLinearMap-B.toLinearMap)
      rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
      exact eq_of_comp_rankOne A B (u j) (hu j) (v j) ((hA j (hx j (hTs hj))).symm.trans (hB j (hy j (Finset.mem_insert_of_mem hj))))
    have hAB := hsub hi
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] at hAB
    change ψ ⟨(u i).smulRight (v i),hgen i⟩ = _
    rw [hB i (hy i (Finset.mem_insert_self _ _))]
    ext z
    change B (u i z • v i)=A (u i z • v i)
    change A (v i)=B (v i) at hAB
    rw [map_smul,map_smul,hAB]
  have hgen_eq (i : ι) : ψ (G i) = A.toLinearMap.comp ((u i).smulRight (v i)) := by
    by_cases heval : ∃ y, ∀ j∈insert i s, u j y≠0
    · obtain ⟨y,hy⟩ := heval
      exact glue i s (Finset.Subset.rfl) (span_mem i) y hy
    have hcover : ∀ y, ∃ j∈insert i s, u j y=0 := by
      intro y
      by_contra! h
      exact heval ⟨y,h⟩
    have hi : i∉s := fun hi => heval ⟨x,fun j hj => hx j (by simpa [Finset.insert_eq_of_mem hi] using hj)⟩
    have hsize : s.card=q := by
      by_contra hn
      have hh : (insert i s).card≤Fintype.card K := by rw [Finset.card_insert_of_notMem hi]; omega
      exact heval (exists_common_evaluation_le u (insert i s) hh (fun j _ => hu j))
    by_cases hpartial : ∃ j∈s, v i∈Submodule.span K (v '' (↑(s.erase j) : Set ι))
    · obtain ⟨j,hj,hv⟩ := hpartial
      have hsmall : (insert i (s.erase j)).card≤Fintype.card K := by
        have hh := Finset.card_insert_le (a:=i) (s:=s.erase j)
        rw [Finset.card_erase_of_mem hj,hsize] at hh
        omega
      obtain ⟨y,hy⟩ := exists_common_evaluation_le u (insert i (s.erase j)) hsmall (fun j _ => hu j)
      exact glue i (s.erase j) (Finset.erase_subset j s) hv y hy
    push Not at hpartial
    have hscalars (j : ι) (hj : j∈s) : c i=c j := by
      obtain ⟨k,hk,hkj⟩ := Finset.exists_mem_ne (show 1<s.card by omega) j
      obtain ⟨l,hl,hlk⟩ := Finset.exists_mem_ne (s:=s.erase j) (by rw [Finset.card_erase_of_mem hj,hsize]; omega) k
      have hl' := Finset.mem_of_mem_erase hl
      have hlj := (Finset.mem_erase.mp hl).1
      have hij : i≠j := fun e => hi (e.symm ▸ hj)
      have hik : i≠k := fun e => hi (e.symm ▸ hk)
      have htrip (a b d : K) (he : a • v i+b • v j+d • v k=0) : a=0 ∧ b=0 ∧ d=0 := by
        let W := Submodule.span K (v '' (↑(s.erase l) : Set ι))
        have hjW : v j∈W := Submodule.subset_span ⟨j,Finset.mem_erase.mpr ⟨Ne.symm hlj,hj⟩,rfl⟩
        have hkW : v k∈W := Submodule.subset_span ⟨k,Finset.mem_erase.mpr ⟨Ne.symm hlk,hk⟩,rfl⟩
        have haW : a • v i∈W := by
          have h : a • v i=-(b • v j+d • v k) := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using he)
          rw [h]
          exact W.neg_mem (W.add_mem (W.smul_mem _ hjW) (W.smul_mem _ hkW))
        have ha := smul_eq_zero_of_not_mem (hpartial l hl') haW
        rw [ha,zero_smul,zero_add] at he
        let W' := Submodule.span K (v '' (↑(s.erase j) : Set ι))
        have hkW' : v k∈W' := Submodule.subset_span ⟨k,Finset.mem_erase.mpr ⟨hkj,hk⟩,rfl⟩
        have hbW : b • v j ∈ W' := by
          rw [eq_neg_of_add_eq_zero_left he]
          exact W'.neg_mem (W'.smul_mem _ hkW')
        have hb := smul_eq_zero_of_not_mem (hbnot j hj) hbW
        rw [hb,zero_smul,zero_add] at he
        have hvk : v k≠0 := fun e => hbnot k hk (e.symm ▸ Submodule.zero_mem _)
        exact ⟨ha,hb,(smul_eq_zero.mp he).resolve_right hvk⟩
      let S := insert i s
      have hSsize : S.card≤Fintype.card K+1 := by rw [show S=insert i s from rfl,Finset.card_insert_of_notMem hi,hsize]
      have hii : i∈S := Finset.mem_insert_self _ _
      have hji : j∈S := Finset.mem_insert_of_mem hj
      have hki : k∈S := Finset.mem_insert_of_mem hk
      obtain ⟨a,b,ha,hb,hrow⟩ := cover_triple_relation u S hSsize (fun j _ => hu j) hcover hii hji hki hij hik (Ne.symm hkj)
      obtain ⟨y,hyj,hyk⟩ := cover_pair_separate u S hSsize (fun j _ => hu j) hcover hji hki (Ne.symm hkj)
      have he : ∃ z : U, u j z=1 ∧ u k z=0 := ⟨(u j y)⁻¹ • y,by simp [smul_eq_mul,hyj],by simp [smul_eq_mul,hyk]⟩
      have himage' := himage (G i+G j+G k)
      rw [map_add,map_add,hc,hc,hc] at himage'
      change ((c i • (u i).smulRight (v i))+(c j • (u j).smulRight (v j))+(c k • (u k).smulRight (v k))).range = _ at himage'
      exact image_triple_scale (u i) (u j) (u k) (v i) (v j) (v k) a b (c i) (c j) (c k) ha hrow htrip he himage'
    let B : V →ₗ[K] V := c i • LinearMap.id
    have hsub : Submodule.span K (v '' (s : Set ι)) ≤ LinearMap.ker (A.toLinearMap - B) := by
      rw [Submodule.span_le]
      rintro _ ⟨j,hj,rfl⟩
      change v j ∈ LinearMap.ker (A.toLinearMap-B)
      rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
      change A (v j)=c i • v j
      rw [hAcol j hj,hscalars j hj]
    have hv := hsub (span_mem i)
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] at hv
    change A (v i)=c i • v i at hv
    rw [hc i]
    ext z
    change c i • (u i z • v i)=A (u i z • v i)
    rw [map_smul,hv,smul_comm]
  exact ⟨A, extension_of_generator_agreement u v C hC hgen ψ A hgen_eq⟩

end DiscreteGeometry.RankMetricExtension
