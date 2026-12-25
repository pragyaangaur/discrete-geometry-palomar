module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace DiscreteGeometry.AsymmetricCover

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Codewords are supports. A target is covered by an upper support differing in at most two positions. -/
def Covers (A : Finset ι) (C : Finset (Finset ι)) : Prop :=
  (∀ c ∈ C, c ⊆ A) ∧ ∀ x ⊆ A, ∃ c ∈ C, x ⊆ c ∧ c.card ≤ x.card+2

def rankBall (r : ℕ) (c : Finset ι) : Finset (Finset ι) :=
  if c.card≤r+2 then c.powersetCard r else ∅

theorem rankBall_card (r : ℕ) (c : Finset ι) : (rankBall r c).card =
    if c.card≤r+2 then c.card.choose r else 0 := by
  by_cases h : c.card≤r+2 <;> simp [rankBall,h,Finset.card_powersetCard]

theorem rank_inequality {A : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) (r : ℕ) :
    A.card.choose r ≤ ∑ c ∈ C, if c.card≤r+2 then c.card.choose r else 0 := by
  classical
  have hsub : A.powersetCard r ⊆ C.biUnion (rankBall r) := by
    intro x hx
    obtain ⟨hxa,hxr⟩ := Finset.mem_powersetCard.mp hx
    obtain ⟨c,hc,hxc,hcard⟩ := hC.2 x hxa
    rw [hxr] at hcard
    exact Finset.mem_biUnion.mpr ⟨c,hc,by simp [rankBall,hcard,hxc,hxr]⟩
  calc
    A.card.choose r = (A.powersetCard r).card := (Finset.card_powersetCard _ _).symm
    _ ≤ (C.biUnion (rankBall r)).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C, (rankBall r c).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl (fun c _ => rankBall_card r c)

def contain (C : Finset (Finset ι)) (J : Finset ι) : Finset (Finset ι) := C.filter (J⊆·)

def puncture (C : Finset (Finset ι)) (J : Finset ι) : Finset (Finset ι) :=
  (contain C J).image fun c => c\J

theorem puncture_covers {A J : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) (hJ : J⊆A) :
    Covers (A\J) (puncture C J) := by
  classical
  constructor
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨b,hb,rfl⟩
    exact Finset.sdiff_subset_sdiff (hC.1 b (Finset.mem_filter.mp hb).1) (fun _ h => h)
  · intro x hx
    have hxA : x⊆A := hx.trans Finset.sdiff_subset
    have hdis : Disjoint x J := Finset.disjoint_left.mpr (fun a ha hj => (Finset.mem_sdiff.mp (hx ha)).2 hj)
    obtain ⟨c,hc,hxc,hcard⟩ := hC.2 (x∪J) (Finset.union_subset hxA hJ)
    have hJc : J⊆c := Finset.subset_union_right.trans hxc
    have hxc' : x⊆c\J := fun a ha => Finset.mem_sdiff.mpr ⟨hxc (Finset.mem_union_left _ ha),(Finset.disjoint_left.mp hdis ha)⟩
    refine ⟨c\J,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc,hJc⟩),hxc',?_⟩
    rw [Finset.card_sdiff_of_subset hJc,Finset.card_union_of_disjoint hdis] at *
    omega

theorem contain_card_lower {A J : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) (hJ : J⊆A)
    (d : ℕ) (hmin : ∀ D, Covers (A\J) D → d≤D.card) : d≤(contain C J).card := by
  exact (hmin _ (puncture_covers hC hJ)).trans Finset.card_image_le

theorem puncture_inequality {A : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) (j d : ℕ)
    (hmin : ∀ J ∈ A.powersetCard j, ∀ D, Covers (A\J) D → d≤D.card) :
    A.card.choose j*d ≤ ∑ c∈C, c.card.choose j := by
  classical
  have hcount : ∑ J ∈ A.powersetCard j, (contain C J).card = ∑ c∈C, c.card.choose j := by
    have hl : ∑ J ∈ A.powersetCard j, (contain C J).card = ∑ J ∈ A.powersetCard j, ∑ c∈C, if J⊆c then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro J hJ
      simp [contain,Finset.sum_ite,Finset.filter_filter]
    rw [hl,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    have he : (A.powersetCard j).filter (fun J => J⊆c) = c.powersetCard j := by
      ext J
      simp only [Finset.mem_filter,Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hJA,hcard⟩,hJc⟩
        exact ⟨hJc,hcard⟩
      · rintro ⟨hJc,hcard⟩
        exact ⟨⟨hJc.trans (hC.1 c hc),hcard⟩,hJc⟩
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one,he,Finset.card_powersetCard]
  calc
    A.card.choose j*d = ∑ J ∈ A.powersetCard j, d := by simp [Finset.card_powersetCard]
    _ ≤ ∑ J ∈ A.powersetCard j, (contain C J).card := by
      apply Finset.sum_le_sum
      intro J hJ
      exact contain_card_lower hC (Finset.mem_powersetCard.mp hJ).1 d (hmin J hJ)
    _ = _ := hcount


def layer (C : Finset (Finset ι)) (i : ℕ) : ℕ := (C.filter fun c => c.card=i).card

theorem sum_layers {A : Finset ι} {C : Finset (Finset ι)} (hC : ∀ c∈C, c⊆A) (f : ℕ → ℕ) :
    ∑ c∈C, f c.card = ∑ i∈Finset.range (A.card+1), layer C i * f i := by
  classical
  rw [←Finset.sum_fiberwise_of_maps_to (s:=C) (t:=Finset.range (A.card+1)) (g:=Finset.card)
    (fun c hc => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (hC c hc)))) (fun c => f c.card)]
  apply Finset.sum_congr rfl
  intro i hi
  have he : ∑ c∈C.filter (fun c => c.card=i), f c.card = ∑ c∈C.filter (fun c => c.card=i), f i := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [(Finset.mem_filter.mp hc).2]
  rw [he,Finset.sum_const,nsmul_eq_mul,layer]
  simp

theorem sum_layer_card {A : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) :
    C.card = ∑ i∈Finset.range (A.card+1), layer C i := by
  simpa using sum_layers hC.1 (fun _ => 1)

theorem top_layer {A : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) : layer C A.card=1 := by
  have hA : A∈C := by
    obtain ⟨c,hc,hAc,_⟩ := hC.2 A (Finset.Subset.rfl)
    exact (Finset.Subset.antisymm hAc (hC.1 c hc)) ▸ hc
  have h : C.filter (fun c => c.card=A.card) = {A} := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro hc
      exact Finset.eq_of_subset_of_card_le (hC.1 c hc.1) (by omega)
    · rintro rfl; exact ⟨hA,rfl⟩
  simp [layer,h]

theorem rank_profile {A : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) (r : ℕ) :
    A.card.choose r ≤ ∑ i∈Finset.range (A.card+1), layer C i * (if i≤r+2 then i.choose r else 0) := by
  simpa [sum_layers hC.1 (fun i => if i≤r+2 then i.choose r else 0)] using rank_inequality hC r

theorem puncture_profile {A : Finset ι} {C : Finset (Finset ι)} (hC : Covers A C) (j d : ℕ)
    (hmin : ∀ J ∈ A.powersetCard j, ∀ D, Covers (A\J) D → d≤D.card) :
    A.card.choose j*d ≤ ∑ i∈Finset.range (A.card+1), layer C i * i.choose j := by
  simpa [sum_layers hC.1 (fun i => i.choose j)] using puncture_inequality hC j d hmin

set_option maxHeartbeats 0 in
theorem lower3_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=3) (hC : Covers A C) : 2≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2
  omega

set_option maxHeartbeats 0 in
theorem lower4_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=4) (hC : Covers A C) : 3≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hp1 := puncture_profile hC 1 2 (fun J hJ D hD => lower3_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hp1
  omega

set_option maxHeartbeats 0 in
theorem lower5_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=5) (hC : Covers A C) : 5≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hp1 := puncture_profile hC 1 3 (fun J hJ D hD => lower4_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp2 := puncture_profile hC 2 2 (fun J hJ D hD => lower3_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hp1 hp2
  omega

set_option maxHeartbeats 0 in
theorem lower6_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=6) (hC : Covers A C) : 8≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hr5 := rank_profile hC 5
  have hp1 := puncture_profile hC 1 5 (fun J hJ D hD => lower5_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp2 := puncture_profile hC 2 3 (fun J hJ D hD => lower4_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp3 := puncture_profile hC 3 2 (fun J hJ D hD => lower3_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hr5 hp1 hp2 hp3
  omega

set_option maxHeartbeats 0 in
theorem lower7_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=7) (hC : Covers A C) : 13≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hr5 := rank_profile hC 5
  have hr6 := rank_profile hC 6
  have hp1 := puncture_profile hC 1 8 (fun J hJ D hD => lower6_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp2 := puncture_profile hC 2 5 (fun J hJ D hD => lower5_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp3 := puncture_profile hC 3 3 (fun J hJ D hD => lower4_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp4 := puncture_profile hC 4 2 (fun J hJ D hD => lower3_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hr5 hr6 hp1 hp2 hp3 hp4
  omega

set_option maxHeartbeats 0 in
theorem lower8_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=8) (hC : Covers A C) : 20≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hr5 := rank_profile hC 5
  have hr6 := rank_profile hC 6
  have hr7 := rank_profile hC 7
  have hp1 := puncture_profile hC 1 13 (fun J hJ D hD => lower7_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp2 := puncture_profile hC 2 8 (fun J hJ D hD => lower6_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp3 := puncture_profile hC 3 5 (fun J hJ D hD => lower5_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp4 := puncture_profile hC 4 3 (fun J hJ D hD => lower4_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp5 := puncture_profile hC 5 2 (fun J hJ D hD => lower3_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hp1 hp2 hp3 hp4 hp5
  omega

set_option maxHeartbeats 0 in
theorem lower9_profile {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=9) (hC : Covers A C) : 33≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hr5 := rank_profile hC 5
  have hr6 := rank_profile hC 6
  have hr7 := rank_profile hC 7
  have hr8 := rank_profile hC 8
  have hp1 := puncture_profile hC 1 20 (fun J hJ D hD => lower8_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp2 := puncture_profile hC 2 13 (fun J hJ D hD => lower7_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp3 := puncture_profile hC 3 8 (fun J hJ D hD => lower6_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp4 := puncture_profile hC 4 5 (fun J hJ D hD => lower5_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp5 := puncture_profile hC 5 3 (fun J hJ D hD => lower4_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp6 := puncture_profile hC 6 2 (fun J hJ D hD => lower3_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hp1 hp2 hp3 hp4 hp5 hp6
  omega

set_option maxHeartbeats 0 in
theorem lower8_from7 {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=8) (hC : Covers A C)
    (h7 : ∀ B : Finset ι, B.card=7 → ∀ D, Covers B D → 14≤D.card)
    : 22≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hr5 := rank_profile hC 5
  have hr6 := rank_profile hC 6
  have hr7 := rank_profile hC 7
  have hp1 := puncture_profile hC 1 14 (fun J hJ D hD => h7 (A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) D hD)
  have hp2 := puncture_profile hC 2 8 (fun J hJ D hD => lower6_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp3 := puncture_profile hC 3 5 (fun J hJ D hD => lower5_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp4 := puncture_profile hC 4 3 (fun J hJ D hD => lower4_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp5 := puncture_profile hC 5 2 (fun J hJ D hD => lower3_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hp1 hp2 hp3 hp4 hp5
  omega

set_option maxHeartbeats 0 in
theorem lower9_from7 {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=9) (hC : Covers A C)
    (h7 : ∀ B : Finset ι, B.card=7 → ∀ D, Covers B D → 14≤D.card)
    : 35≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hr5 := rank_profile hC 5
  have hr6 := rank_profile hC 6
  have hr7 := rank_profile hC 7
  have hr8 := rank_profile hC 8
  have hp1 := puncture_profile hC 1 22 (fun J hJ D hD => lower8_from7 (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD h7)
  have hp2 := puncture_profile hC 2 14 (fun J hJ D hD => h7 (A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) D hD)
  have hp3 := puncture_profile hC 3 8 (fun J hJ D hD => lower6_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp4 := puncture_profile hC 4 5 (fun J hJ D hD => lower5_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp5 := puncture_profile hC 5 3 (fun J hJ D hD => lower4_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp6 := puncture_profile hC 6 2 (fun J hJ D hD => lower3_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hp1 hp2 hp3 hp4 hp5 hp6
  omega

set_option maxHeartbeats 0 in
theorem lower9_conditional {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card=9) (hC : Covers A C)
    (h8 : ∀ B : Finset ι, B.card=8 → ∀ D, Covers B D → 23≤D.card)
    (h7 : ∀ B : Finset ι, B.card=7 → ∀ D, Covers B D → 14≤D.card)
    : 36≤C.card := by
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hr5 := rank_profile hC 5
  have hr6 := rank_profile hC 6
  have hr7 := rank_profile hC 7
  have hr8 := rank_profile hC 8
  have hp1 := puncture_profile hC 1 23 (fun J hJ D hD => h8 (A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) D hD)
  have hp2 := puncture_profile hC 2 14 (fun J hJ D hD => h7 (A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) D hD)
  have hp3 := puncture_profile hC 3 8 (fun J hJ D hD => lower6_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp4 := puncture_profile hC 4 5 (fun J hJ D hD => lower5_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  have hp5 := puncture_profile hC 5 3 (fun J hJ D hD => lower4_profile (C:=D) (A:=A\J) (by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hs,hA,hc]) hD)
  norm_num [hA,Finset.sum_range_succ,Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hp1 hp2 hp3 hp4 hp5
  omega

def support (n a : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => a.testBit i.val

def fromWords (n : ℕ) (W : List ℕ) : Finset (Finset (Fin n)) := W.toFinset.image (support n)

instance {n : ℕ} (A : Finset (Fin n)) (C : Finset (Finset (Fin n))) : Decidable (Covers A C) := by
  unfold Covers
  infer_instance

def code3 := fromWords 3 [6, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code3_covers : Covers Finset.univ code3 := by decide
theorem code3_card : code3.card=2 := by decide

theorem minimum3 : (∃ C : Finset (Finset (Fin 3)), Covers Finset.univ C ∧ C.card=2) ∧
    (∀ C : Finset (Finset (Fin 3)), Covers Finset.univ C → 2≤C.card) :=
  ⟨⟨code3,code3_covers,code3_card⟩,fun _ h => lower3_profile (by simp) h⟩

def code4 := fromWords 4 [3, 14, 15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code4_covers : Covers Finset.univ code4 := by decide
theorem code4_card : code4.card=3 := by decide

theorem minimum4 : (∃ C : Finset (Finset (Fin 4)), Covers Finset.univ C ∧ C.card=3) ∧
    (∀ C : Finset (Finset (Fin 4)), Covers Finset.univ C → 3≤C.card) :=
  ⟨⟨code4,code4_covers,code4_card⟩,fun _ h => lower4_profile (by simp) h⟩

def code5 := fromWords 5 [7, 24, 26, 29, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5_covers : Covers Finset.univ code5 := by decide
theorem code5_card : code5.card=5 := by decide

theorem minimum5 : (∃ C : Finset (Finset (Fin 5)), Covers Finset.univ C ∧ C.card=5) ∧
    (∀ C : Finset (Finset (Fin 5)), Covers Finset.univ C → 5≤C.card) :=
  ⟨⟨code5,code5_covers,code5_card⟩,fun _ h => lower5_profile (by simp) h⟩

def code6 := fromWords 6 [10, 13, 23, 39, 56, 59, 62, 63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6_covers : Covers Finset.univ code6 := by decide
theorem code6_card : code6.card=8 := by decide

theorem minimum6 : (∃ C : Finset (Finset (Fin 6)), Covers Finset.univ C ∧ C.card=8) ∧
    (∀ C : Finset (Finset (Fin 6)), Covers Finset.univ C → 8≤C.card) :=
  ⟨⟨code6,code6_covers,code6_card⟩,fun _ h => lower6_profile (by simp) h⟩

def code7 := fromWords 7 [6, 47, 49, 53, 59, 75, 87, 92, 103, 104, 114, 125, 126, 127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code7_covers : Covers Finset.univ code7 := by decide
theorem code7_card : code7.card=14 := by decide

theorem upper7 : ∃ C : Finset (Finset (Fin 7)), Covers Finset.univ C ∧ C.card=14 := ⟨code7,code7_covers,code7_card⟩

def code8 := fromWords 8 [31, 41, 46, 66, 79, 101, 111, 115, 124, 143, 147, 148, 189, 190, 216, 221, 222, 227, 236, 240, 247, 251, 255]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code8_covers : Covers Finset.univ code8 := by decide
theorem code8_card : code8.card=23 := by decide

theorem upper8 : ∃ C : Finset (Finset (Fin 8)), Covers Finset.univ C ∧ C.card=23 := ⟨code8,code8_covers,code8_card⟩

def code9 := fromWords 9 [55, 57, 75, 103, 115, 126, 133, 136, 155, 166, 175, 212, 221, 246, 247, 248, 269, 274, 302, 315, 348, 352, 374, 379, 383, 396, 415, 423, 433, 445, 451, 463, 469, 474, 489, 493, 506, 507, 510, 511]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code9_covers : Covers Finset.univ code9 := by decide
theorem code9_card : code9.card=40 := by decide

theorem upper9 : ∃ C : Finset (Finset (Fin 9)), Covers Finset.univ C ∧ C.card=40 := ⟨code9,code9_covers,code9_card⟩


end DiscreteGeometry.AsymmetricCover
