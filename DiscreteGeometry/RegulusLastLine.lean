module

public import DiscreteGeometry.RegulusSufficiency

@[expose] public section

namespace DiscreteGeometry.RegulusCompletion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem missingLines_card (R : Finset (Index K)) : (missingLines R).card=Fintype.card K+1-R.card := by
  unfold missingLines
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ R),Finset.card_univ,Fintype.card_option]

theorem extra_optimal_card (R : Finset (Index K)) {B : Finset (Mat K)} (hB : B∈optimalCompletions R) :
    (extraPoints B R).card=(missingLines R).card+1 := by
  classical
  have h := (Finset.mem_filter.mp hB).2
  unfold extraPoints
  rw [Finset.card_sdiff_of_subset h.2.1,h.2.2.2,wholeLines_card,missingLines_card]
  omega

theorem normalized_nonzero {M : Mat K} (h : Normalized M) : M≠0 := by
  intro he
  have hp := pivot_normalized h
  simp [he,pivot] at hp

theorem normalized_on_ruling (M : Mat K) (u : Index K) (hn : Normalized M) (hl : left u M=0) :
    ∃ v : Index K, M=outer u v := by
  obtain ⟨v,hv⟩ := right_exists_of_left hl
  obtain ⟨c,hc,hc'⟩ := nonzero_intersection_factor u v M hl hv (normalized_nonzero hn)
  exact ⟨v,normalized_eq_of_smul hn (outer_normalized u v) hc hc'⟩

theorem missing_singleton (R : Finset (Index K)) (hR : R.card=Fintype.card K) :
    ∃ u : Index K, missingLines R={u} := by
  apply Finset.card_eq_one.mp
  rw [missingLines_card,hR]
  omega

/-- With only one missing line, any minimum completion having an exterior
 point consists of that point and its uniquely aligned missing-line point. -/
theorem last_exterior_shape (R : Finset (Index K)) (hR : R.card=Fintype.card K)
    (hq : 3≤Fintype.card K) (u : Index K) (hu : missingLines R={u}) {B : Finset (Mat K)}
    (hB : B∈optimalCompletions R) {X : Mat K} (hX : Exterior X) (hXB : X∈extraPoints B R) :
    ∃ v : Index K, plane u v X=0 ∧ extraPoints B R={X,outer u v} := by
  classical
  have hc := (Finset.mem_filter.mp hB).2
  have hsize := extra_optimal_card R hB
  rw [hu,Finset.card_singleton] at hsize
  have huR : u∉R := by
    have h : u∈missingLines R := by rw [hu]; simp
    exact (Finset.mem_sdiff.mp h).2
  have hsmall : (B\wholeLines R).card<Fintype.card K+1 := by
    change (extraPoints B R).card<_
    omega
  obtain ⟨M,hMB,hMne,hMl⟩ := missing_has_left hc.1 huR hsmall
  have hMnorm : Normalized M := hc.2.2.1 _ (Finset.mem_sdiff.mp hMB).1
  obtain ⟨v,rfl⟩ := normalized_on_ruling M u hMnorm hMl
  have hne : X≠outer u v := fun he => hX u (he.symm ▸ left_outer_self u v)
  have hs : ({X,outer u v} : Finset (Mat K))⊆extraPoints B R := by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl|hP
    · exact hXB
    · have he := Finset.mem_singleton.mp hP
      exact he.symm ▸ hMB
  have he : extraPoints B R={X,outer u v} := by
    apply (Finset.eq_of_subset_of_card_le hs ?_).symm
    rw [hsize,Finset.card_insert_of_notMem]
    · simp
    · simpa using hne
  obtain ⟨P,hPB,hPp,hPr⟩ := cutting_flag hc.1 u v
  have hPE : P∈extraPoints B R := flag_in_extras huR hPB hPp hPr
  rw [he] at hPE
  rcases Finset.mem_insert.mp hPE with rfl|hP
  · exact ⟨v,hPp,he⟩
  · have hh := Finset.mem_singleton.mp hP
    exact (hPr (hh.symm ▸ right_outer u v)).elim

noncomputable def withExterior (R : Finset (Index K)) : Finset (Finset (Mat K)) := by
  classical exact (optimalCompletions R).filter fun B => ∃ X∈extraPoints B R, Exterior X

theorem last_with_exterior_card (R : Finset (Index K)) (hR : R.card=Fintype.card K) (hq : 3≤Fintype.card K) :
    (withExterior R).card=Fintype.card K*(Fintype.card K+1)*(Fintype.card K-1) := by
  classical
  obtain ⟨u,hu⟩ := missing_singleton R hR
  have hex (X : exteriorPoints (K:=K)) : ∃ B : withExterior R, (X:Mat K)∈extraPoints B R := by
    have hx := (Finset.mem_filter.mp X.property).2
    obtain ⟨B,hB,hsub,hn,hcard,hmem⟩ := exterior_completion R (by omega) (by omega) X hx.2 hx.1
    have hopt : B∈optimalCompletions R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB,hsub,hn,hcard⟩
    exact ⟨⟨B,Finset.mem_filter.mpr ⟨hopt,⟨X,hmem,hx.2⟩⟩⟩,hmem⟩
  choose f hf using hex
  have hfi : Function.Injective f := by
    intro X Y h
    have hX := (Finset.mem_filter.mp X.property).2.2
    have hY := (Finset.mem_filter.mp Y.property).2.2
    have he : (Y:Mat K)∈extraPoints (f X) R := h.symm ▸ hf Y
    obtain ⟨v,hv,heq⟩ := last_exterior_shape R hR hq u hu (Finset.mem_filter.mp (f X).property).1 hX (hf X)
    rw [heq] at he
    rcases Finset.mem_insert.mp he with he|he
    · exact Subtype.ext he.symm
    · exact (hY u ((Finset.mem_singleton.mp he).symm ▸ left_outer_self u v)).elim
  have hfs : Function.Surjective f := by
    intro B
    obtain ⟨hopt,X,hXB,hX⟩ := Finset.mem_filter.mp B.property
    have hn := (Finset.mem_filter.mp hopt).2.2.2.1 _ (Finset.mem_sdiff.mp hXB).1
    let x : exteriorPoints (K:=K) := ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,hX⟩⟩
    obtain ⟨v,hv,heB⟩ := last_exterior_shape R hR hq u hu hopt hX hXB
    obtain ⟨w,hw,heC⟩ := last_exterior_shape R hR hq u hu (Finset.mem_filter.mp (f x).property).1 hX (hf x)
    have he : v=w := cross_left_inj (hX u) hv hw
    subst w
    have hex : extraPoints (f x) R=extraPoints B R := heC.trans heB.symm
    have hBunion : (B : Finset (Mat K))=wholeLines R∪extraPoints B R := (Finset.union_sdiff_of_subset (Finset.mem_filter.mp hopt).2.2.1).symm
    have hCunion : (f x : Finset (Mat K))=wholeLines R∪extraPoints (f x) R := (Finset.union_sdiff_of_subset (Finset.mem_filter.mp (Finset.mem_filter.mp (f x).property).1).2.2.1).symm
    refine ⟨x,Subtype.ext ?_⟩
    rw [hCunion,hBunion,hex]
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hfi,hfs⟩)
  simpa [Fintype.card_coe,exterior_points_card] using he.symm


noncomputable def withoutExterior (R : Finset (Index K)) : Finset (Finset (Mat K)) := by
  classical exact (optimalCompletions R).filter fun B => ¬ ∃ X∈extraPoints B R, Exterior X

def lastLineChoices (R : Finset (Index K)) : Finset (Finset (Mat K)) :=
  ((wholeLines (missingLines R)).powersetCard 2).image fun Y => wholeLines R∪Y

theorem whole_missing_disjoint (R : Finset (Index K)) : Disjoint (wholeLines R) (wholeLines (missingLines R)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro M hM hM'
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨⟨c,d⟩,hc,he⟩ := Finset.mem_image.mp hM'
  have hh : (c,d)=(a,b) := outer_injective he
  have hca := congrArg Prod.fst hh
  exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hc).1).2 (hca.symm ▸ (Finset.mem_product.mp ha).1)

theorem extra_union_missing {R : Finset (Index K)} {Y : Finset (Mat K)} (hY : Y⊆wholeLines (missingLines R)) :
    extraPoints (wholeLines R∪Y) R=Y := by
  classical
  ext M
  rw [extraPoints,Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro ⟨h,hnot⟩
    exact h.resolve_left hnot
  · intro hM
    exact ⟨Or.inr hM,fun h => (Finset.disjoint_left.mp (whole_missing_disjoint R)) h (hY hM)⟩

theorem last_without_equation (R : Finset (Index K)) (hR : R.card=Fintype.card K) (hq : 3≤Fintype.card K) :
    withoutExterior R=lastLineChoices R := by
  classical
  obtain ⟨u,hu⟩ := missing_singleton R hR
  ext B
  constructor
  · intro hB
    obtain ⟨hopt,hno⟩ := Finset.mem_filter.mp hB
    have hc := (Finset.mem_filter.mp hopt).2
    have hsize := extra_optimal_card R hopt
    rw [hu,Finset.card_singleton] at hsize
    have hsub : extraPoints B R⊆wholeLines (missingLines R) := by
      intro M hM
      have hn := hc.2.2.1 _ (Finset.mem_sdiff.mp hM).1
      have hne : ¬ Exterior M := fun h => hno ⟨M,hM,h⟩
      obtain ⟨a,ha⟩ : ∃ a : Index K, left a M=0 := by
        unfold Exterior at hne
        push Not at hne
        exact hne
      obtain ⟨v,rfl⟩ := normalized_on_ruling M a hn ha
      have haR : a∉R := by
        intro h
        exact (Finset.mem_sdiff.mp hM).2 (Finset.mem_image.mpr ⟨(a,v),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩)
      exact Finset.mem_image.mpr ⟨(a,v),Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,haR⟩,Finset.mem_univ _⟩,rfl⟩
    have he : wholeLines R∪extraPoints B R=B := Finset.union_sdiff_of_subset hc.2.1
    exact Finset.mem_image.mpr ⟨extraPoints B R,Finset.mem_powersetCard.mpr ⟨hsub,hsize⟩,he⟩
  · intro hB
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hYsub,hYcard⟩ := Finset.mem_powersetCard.mp hY
    let B := wholeLines R∪Y
    have hsub : wholeLines R⊆B := Finset.subset_union_left
    have hn : ∀ M∈B, Normalized M := by
      intro M hM
      rcases Finset.mem_union.mp hM with hM|hM
      · obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hM
        exact outer_normalized a b
      · obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp (hYsub hM)
        exact outer_normalized a b
    have hdis : Disjoint (wholeLines R) Y := Disjoint.mono_right hYsub (whole_missing_disjoint R)
    have hcard : B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1 := by
      change (wholeLines R∪Y).card=_
      rw [Finset.card_union_of_disjoint hdis,wholeLines_card,hYcard,hR]
      have hh : Fintype.card K+1-Fintype.card K=1 := by omega
      rw [hh]
    have hflag (a v : Index K) : ∃ M∈B, plane a v M=0 ∧ right v M≠0 := by
      by_cases ha : a∈R
      · obtain ⟨w,hw⟩ := exists_other v
        have hm : outer a w∈wholeLines R := Finset.mem_image.mpr ⟨(a,w),Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩,rfl⟩
        refine ⟨outer a w,Finset.mem_union_left _ hm,?_,right_outer_other a v w hw⟩
        change cross (left a (outer a w)) (rep v)=0
        rw [left_outer_self]; simp [cross]
      · have ha' : a∈missingLines R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩
        have he : a=u := Finset.mem_singleton.mp (hu ▸ ha')
        obtain ⟨M,hM,hne⟩ := Finset.exists_mem_ne (show 1<Y.card by omega) (outer a v)
        obtain ⟨⟨c,w⟩,hc,hr⟩ := Finset.mem_image.mp (hYsub hM)
        have hcu : c=u := Finset.mem_singleton.mp (hu ▸ (Finset.mem_product.mp hc).1)
        have hca : c=a := hcu.trans he.symm
        have hw : w≠v := by
          intro h
          apply hne
          rw [←hr,hca,h]
        refine ⟨M,Finset.mem_union_right _ hM,?_,?_⟩
        · rw [←hr,hca]
          change cross (left a (outer a w)) (rep v)=0
          rw [left_outer_self]; simp [cross]
        · rw [←hr,hca]
          exact right_outer_other a v w hw
    have hCut : Cutting B := cutting_of_flags B R (by omega) hsub hflag
    have hno : ¬∃ X∈extraPoints B R, Exterior X := by
      rintro ⟨X,hX,hE⟩
      have hX' : X∈Y := (extra_union_missing hYsub) ▸ hX
      obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp (hYsub hX')
      exact hE a (left_outer_self a b)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCut,hsub,hn,hcard⟩,hno⟩

theorem last_choices_card (R : Finset (Index K)) (hR : R.card=Fintype.card K) :
    (lastLineChoices R).card=(Fintype.card K+1).choose 2 := by
  classical
  have hi : Set.InjOn (fun Y : Finset (Mat K) => wholeLines R∪Y) (↑((wholeLines (missingLines R)).powersetCard 2) : Set (Finset (Mat K))) := by
    intro X hX Y hY he
    have hx := (Finset.mem_powersetCard.mp hX).1
    have hy := (Finset.mem_powersetCard.mp hY).1
    have he' := congrArg (fun B => extraPoints B R) he
    rw [extra_union_missing hx,extra_union_missing hy] at he'
    exact he'
  unfold lastLineChoices
  rw [Finset.card_image_iff.mpr hi,Finset.card_powersetCard,wholeLines_card,missingLines_card,hR]
  have hh : Fintype.card K+1-Fintype.card K=1 := by omega
  rw [hh,one_mul]

theorem last_optimal_completion_count (R : Finset (Index K)) (hR : R.card=Fintype.card K) (hq : 3≤Fintype.card K) :
    (optimalCompletions R).card=Fintype.card K*(Fintype.card K+1)*(Fintype.card K-1)+(Fintype.card K+1).choose 2 := by
  classical
  have hdis : Disjoint (withExterior R) (withoutExterior R) := by
    apply Finset.disjoint_left.mpr
    intro B hB hB'
    exact (Finset.mem_filter.mp hB').2 (Finset.mem_filter.mp hB).2
  have he : optimalCompletions R=withExterior R∪withoutExterior R := by
    ext B
    rw [Finset.mem_union]
    constructor
    · intro hB
      by_cases h : ∃ X∈extraPoints B R, Exterior X
      · exact Or.inl (Finset.mem_filter.mpr ⟨hB,h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hB,h⟩)
    · rintro (h|h) <;> exact (Finset.mem_filter.mp h).1
  rw [he,Finset.card_union_of_disjoint hdis,last_with_exterior_card R hR hq,last_without_equation R hR hq,last_choices_card R hR]

/-- The labeled minimum-completion count for every proper prescribed family
of at least three lines, including the single missing-line boundary. -/
theorem all_minimum_completion_counts (R : Finset (Index K)) (hR : 3≤R.card) (hq : R.card≤Fintype.card K) :
    (optimalCompletions R).card=Fintype.card K*(Fintype.card K+1)*(Fintype.card K-1)+
      if R.card=Fintype.card K then (Fintype.card K+1).choose 2 else 0 := by
  by_cases he : R.card=Fintype.card K
  · rw [if_pos he]
    exact last_optimal_completion_count R he (by omega)
  · rw [if_neg he,add_zero]
    exact optimal_completion_count R hR (by omega)

end DiscreteGeometry.RegulusCompletion
