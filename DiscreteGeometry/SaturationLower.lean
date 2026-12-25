module

public import DiscreteGeometry.SaturationFive
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Projectivization.Subspace
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open scoped BigOperators
@[expose] public section

namespace DiscreteGeometry.SaturationLower
variable {P : Type*} [DecidableEq P]

theorem pair_budget (S : Finset P) (L : Finset (Finset P))
    (hi : ∀ l∈L, ∀ k∈L, l≠k → (l∩k).card ≤ 1) :
    (∑ l∈L, (S∩l).offDiag.card) ≤ S.offDiag.card := by
  have hd : (L : Set (Finset P)).PairwiseDisjoint (fun l => (S∩l).offDiag) := by
    intro l hl k hk hn
    apply Finset.disjoint_left.mpr
    intro xy hx hy
    obtain ⟨hx1,hx2,hne⟩ := Finset.mem_offDiag.mp hx
    obtain ⟨hy1,hy2,_⟩ := Finset.mem_offDiag.mp hy
    have hx' : xy.1 ∈ l∩k := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).2,(Finset.mem_inter.mp hy1).2⟩
    have hy' : xy.2 ∈ l∩k := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx2).2,(Finset.mem_inter.mp hy2).2⟩
    exact hne (Finset.card_le_one_iff.mp (hi l hl k hk hn) hx' hy')
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro xy h
  obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp h
  exact Finset.offDiag_mono Finset.inter_subset_left hl

theorem offdiag_mono_card {n : ℕ} (S : Finset P) (hn : n ≤ S.card) :
    n * (n-1) ≤ S.offDiag.card := by
  rw [Finset.offDiag_card,← Nat.mul_sub_one]
  exact Nat.mul_le_mul hn (Nat.sub_le_sub_right hn 1)

theorem through_point_budget (S : Finset P) (L : Finset (Finset P))
    (hi : ∀ l∈L, ∀ k∈L, l≠k → (l∩k).card ≤ 1)
    (hthree : ∀ l∈L, 3 ≤ (S∩l).card)
    (l : Finset P) (hl : l∈L) (p : P) (hp : p∈S∩l) (hs : S.card≤15) :
    ((L.erase l).filter (fun k => p∈k)).card ≤ 6 := by
  let K := (L.erase l).filter (fun k => p∈k)
  have hdis : (K : Set (Finset P)).PairwiseDisjoint (fun k => (S∩k).erase p) := by
    intro k hk k' hk' hne
    obtain ⟨hkL,hkp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkL',hkp'⟩ := Finset.mem_filter.mp hk'
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨hxp,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨_,hx'⟩ := Finset.mem_erase.mp hx'
    exact hxp (Finset.card_le_one_iff.mp
      (hi k (Finset.mem_erase.mp hkL).2 k' (Finset.mem_erase.mp hkL').2 hne)
      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hx').2⟩)
      (Finset.mem_inter.mpr ⟨hkp,hkp'⟩))
  have hsub : K.biUnion (fun k => (S∩k).erase p) ⊆ S \ l := by
    intro x hx
    obtain ⟨k,hk,hxk⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hkL,hkp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hneq,hkL⟩ := Finset.mem_erase.mp hkL
    obtain ⟨hxp,hxk⟩ := Finset.mem_erase.mp hxk
    obtain ⟨hxS,hxk⟩ := Finset.mem_inter.mp hxk
    refine Finset.mem_sdiff.mpr ⟨hxS,?_⟩
    intro hxl
    exact hxp (Finset.card_le_one_iff.mp (hi k hkL l hl hneq)
      (Finset.mem_inter.mpr ⟨hxk,hxl⟩)
      (Finset.mem_inter.mpr ⟨hkp,(Finset.mem_inter.mp hp).2⟩))
  have hsum : (∑ k∈K, ((S∩k).erase p).card) ≤ 12 := by
    rw [← Finset.card_biUnion hdis]
    have h := Finset.card_le_card hsub
    rw [Finset.card_sdiff,Finset.inter_comm] at h
    have ht := hthree l hl
    omega
  have htwo : 2*K.card ≤ ∑ k∈K, ((S∩k).erase p).card := by
    calc
      _ = ∑ _k∈K, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hkL,hkp⟩ := Finset.mem_filter.mp hk
        have ht := hthree k (Finset.mem_erase.mp hkL).2
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1,hkp⟩)]
        omega
  change K.card ≤ 6
  omega

theorem binary_plane_obstruction (S : Finset P) (L : Finset (Finset P))
    (hs : S.card ≤ 15)
    (hl : ∀ l∈L, l.card = 33)
    (hthree : ∀ l∈L, 3 ≤ (S∩l).card)
    (hi : ∀ l∈L, ∀ k∈L, l≠k → (l∩k).card = 1) :
    (S ∪ L.biUnion id).card < 1057 := by
  have hil : ∀ l∈L, ∀ k∈L, l≠k → (l∩k).card ≤ 1 := by
    intro l hl k hk hneq; exact (hi l hl k hk hneq).le
  have hbudget := pair_budget S L hil
  have hSoff : S.offDiag.card ≤ 210 := by
    rw [Finset.offDiag_card,← Nat.mul_sub_one]
    exact (Nat.mul_le_mul hs (Nat.sub_le_sub_right hs 1)).trans (by decide)
  have hpair : ∀ l∈L, 6 ≤ (S∩l).offDiag.card := by
    intro l hl
    exact offdiag_mono_card _ (hthree l hl)
  have hcount : 6*L.card ≤ 210 := by
    calc
      _ = ∑ _l∈L, 6 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hpair
      _ ≤ _ := hbudget.trans hSoff
  have hcover : (S ∪ L.biUnion id) ⊆ S ∪ L.biUnion (fun l => l \ S) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact Finset.mem_union_left _ hp
    · obtain ⟨l,hl,hp⟩ := Finset.mem_biUnion.mp hp
      by_cases he : p∈S
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_sdiff.mpr ⟨hp,he⟩⟩)
  have h30 : ∀ l∈L, (l\S).card ≤ 30 := by
    intro l h
    rw [Finset.card_sdiff,hl l h]
    have ht := hthree l h
    omega
  have hbase : (S ∪ L.biUnion id).card ≤ 15 + L.card*30 := by
    calc
      _ ≤ (S ∪ L.biUnion (fun l => l\S)).card := Finset.card_le_card hcover
      _ ≤ S.card + (L.biUnion (fun l => l\S)).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add hs (Finset.card_biUnion_le_card_mul L _ _ h30)
  by_cases hsmall : L.card ≤ 34
  · omega
  have h35 : L.card = 35 := by omega
  have hexact : ∀ l∈L, (S∩l).card = 3 := by
    intro l hl
    have ht := hthree l hl
    by_contra he
    have hbig : 12 ≤ (S∩l).offDiag.card := offdiag_mono_card _ (by omega : 4≤(S∩l).card)
    have hrest : 6*(L.erase l).card ≤ ∑ k∈L.erase l, (S∩k).offDiag.card := by
      calc
        _ = ∑ _k∈L.erase l, 6 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun k hk => hpair k (Finset.mem_erase.mp hk).2)
    have heq := Finset.sum_erase_add L (fun k => (S∩k).offDiag.card) hl
    rw [Finset.card_erase_of_mem hl,h35] at hrest
    omega
  obtain ⟨l,hl0⟩ := Finset.card_pos.mp (by omega : 0<L.card)
  let M := L.erase l
  let I := M.filter (fun k => ∃ p∈S∩l, p∈k)
  have hM : M.card=34 := by simp [M,hl0,h35]
  have hI : I.card ≤ 18 := by
    have hsub : I ⊆ (S∩l).biUnion (fun p => M.filter (fun k => p∈k)) := by
      intro k hk
      obtain ⟨hk,p,hp,hpk⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hk,hpk⟩⟩
    calc
      _ ≤ ((S∩l).biUnion (fun p => M.filter (fun k => p∈k))).card := Finset.card_le_card hsub
      _ ≤ (S∩l).card * 6 := Finset.card_biUnion_le_card_mul _ _ _ (fun p hp =>
        through_point_budget S L hil hthree l hl0 p hp hs)
      _ = _ := by rw [hexact l hl0]
  let B := S ∪ l
  have hB : B.card ≤ 45 := by
    change (S ∪ l).card ≤ 45
    have he := Finset.card_union_add_card_inter S l
    rw [hl l hl0,hexact l hl0] at he
    omega
  have houtside : ∀ k∈M\I, (k\B).card ≤ 29 := by
    intro k hk
    obtain ⟨hkM,hkI⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hne,hkL⟩ := Finset.mem_erase.mp hkM
    have h := hi k hkL l hl0 hne
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<(k∩l).card)
    have hpS : p∉S := by
      intro hpS
      exact hkI (Finset.mem_filter.mpr ⟨hkM,p,
        Finset.mem_inter.mpr ⟨hpS,(Finset.mem_inter.mp hp).2⟩,(Finset.mem_inter.mp hp).1⟩)
    have hp' : p∈k\S := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hp).1,hpS⟩
    have hsub : k\B ⊆ (k\S).erase p := by
      intro x hx
      obtain ⟨hxk,hxB⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_sdiff.mpr ⟨hxk,?_⟩⟩
      · intro he; subst x; exact hxB (Finset.mem_union_right _ (Finset.mem_inter.mp hp).2)
      · intro hxS; exact hxB (Finset.mem_union_left _ hxS)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp'] at hle
    have h30k := h30 k hkL
    omega
  have hinside : ∀ k∈I, (k\B).card ≤ 30 := by
    intro k hk
    have hkL := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).2
    refine (Finset.card_le_card (fun x hx => ?_ : k\B ⊆ k\S)).trans (h30 k hkL)
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)⟩
  have hIn : I ⊆ M := Finset.filter_subset _ _
  have hIeq : I ∪ (M\I) = M := by
    exact Finset.union_sdiff_of_subset hIn
  have hcover' : S ∪ L.biUnion id ⊆ B ∪ (I.biUnion (fun k => k\B) ∪ (M\I).biUnion (fun k => k\B)) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    · obtain ⟨k,hk,hpk⟩ := Finset.mem_biUnion.mp hp
      by_cases hpB : p∈B
      · exact Finset.mem_union_left _ hpB
      · have hne : k≠l := by intro he; subst k; exact hpB (Finset.mem_union_right _ hpk)
        have hkM : k∈M := Finset.mem_erase.mpr ⟨hne,hk⟩
        rw [← hIeq,Finset.mem_union] at hkM
        apply Finset.mem_union_right
        rcases hkM with hkI|hkO
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k,hkI,Finset.mem_sdiff.mpr ⟨hpk,hpB⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,hkO,Finset.mem_sdiff.mpr ⟨hpk,hpB⟩⟩)
  have hfinal : (S ∪ L.biUnion id).card ≤ 45 + I.card*30 + (M\I).card*29 := by
    calc
      _ ≤ (B ∪ (I.biUnion (fun k => k\B) ∪ (M\I).biUnion (fun k => k\B))).card := Finset.card_le_card hcover'
      _ ≤ B.card + (I.biUnion (fun k => k\B) ∪ (M\I).biUnion (fun k => k\B)).card := Finset.card_union_le _ _
      _ ≤ B.card + ((I.biUnion (fun k => k\B)).card + ((M\I).biUnion (fun k => k\B)).card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ _ := by
        have h1 := Finset.card_biUnion_le_card_mul I _ _ hinside
        have h2 := Finset.card_biUnion_le_card_mul (M\I) _ _ houtside
        omega
  rw [Finset.card_sdiff_of_subset hIn,hM] at hfinal
  omega

open scoped LinearAlgebra.Projectivization
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
variable [FiniteDimensional K F]

abbrev V (F : Type*) := F × F × F
abbrev Pt (F : Type*) [Field F] := ℙ F (V F)

noncomputable local instance : DecidableEq (Pt F) := Classical.decEq _

noncomputable def points (H : Submodule F (V F)) : Finset (Pt F) := by
  classical
  letI : Fintype (Pt F) := Fintype.ofFinite _
  exact Finset.univ.filter (fun p => p.submodule ≤ H)

theorem mem_points (H : Submodule F (V F)) (p : Pt F) :
    p ∈ points H ↔ p.submodule ≤ H := by
  classical
  simp [points]

theorem mk_mem_points (H : Submodule F (V F)) (v : V F) (hv : v≠0) :
    Projectivization.mk F v hv ∈ points H ↔ v∈H := by
  rw [mem_points,Projectivization.submodule_mk,Submodule.span_singleton_le_iff_mem]

theorem points_card (H : Submodule F (V F)) :
    (points H).card = Nat.card (ℙ F H) := by
  classical
  letI : Fintype (ℙ F H) := Fintype.ofFinite _
  let f := Projectivization.map H.subtype H.subtype_injective
  have he : points H = Finset.univ.image f := by
    ext p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [mk_mem_points]
      constructor
      · intro hvH
        let w : H := ⟨v,hvH⟩
        have hw : w≠0 := by intro he; exact hv (congrArg Subtype.val he)
        exact Finset.mem_image.mpr ⟨Projectivization.mk F w hw,Finset.mem_univ _,by
          simp only [f,Projectivization.map_mk]
          rfl⟩
      · intro hp
        obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hp
        induction p using Projectivization.ind with
        | h w hw =>
          simp only [f,Projectivization.map_mk] at hp
          change Projectivization.mk F (w : V F) (_ : (w : V F) ≠ 0) = Projectivization.mk F v hv at hp
          have hm := (mk_mem_points H (w : V F) (by simpa using hw)).mpr w.property
          rw [hp] at hm
          exact (mk_mem_points H v hv).mp hm
  rw [he,Finset.card_image_of_injective _ (Projectivization.map_injective H.subtype H.subtype_injective),
    Finset.card_univ,Fintype.card_eq_nat_card]

theorem points_inf (H J : Submodule F (V F)) :
    points H ∩ points J = points (H⊓J) := by
  classical
  ext p
  simp [mem_points,le_inf_iff]

theorem ambient_dim : Module.finrank F (V F) = 3 := by
  change Module.finrank F (F × F × F) = 3
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]

theorem line_inf_dim (H J : Submodule F (V F))
    (hH : Module.finrank F H=2) (hJ : Module.finrank F J=2) (hne : H≠J) :
    Module.finrank F (H⊓J : Submodule F (V F))=1 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq H J
  have hs := Submodule.finrank_le (H⊔J : Submodule F (V F))
  rw [ambient_dim] at hs
  have hlt : 2 < Module.finrank F (H⊔J : Submodule F (V F)) := by
    by_contra! hle
    have hHle := Submodule.finrank_mono (le_sup_left : H ≤ H⊔J)
    have hH' := Submodule.eq_of_le_of_finrank_eq (le_sup_left : H ≤ H⊔J) (by omega)
    have hJ' := Submodule.eq_of_le_of_finrank_eq (le_sup_right : J ≤ H⊔J) (by omega)
    exact hne (hH'.trans hJ'.symm)
  omega

theorem point_sup_dim (p q : Pt F) (hne : p≠q) :
    Module.finrank F (p.submodule⊔q.submodule : Submodule F (V F))=2 := by
  have hp := Projectivization.finrank_submodule p
  have hq := Projectivization.finrank_submodule q
  have he := Submodule.finrank_sup_add_finrank_inf_eq p.submodule q.submodule
  have hi : Module.finrank F (p.submodule⊓q.submodule : Submodule F (V F))=0 := by
    by_contra! h
    have hle := Submodule.finrank_mono (inf_le_left : p.submodule⊓q.submodule ≤ p.submodule)
    have hep := Submodule.eq_of_le_of_finrank_eq (inf_le_left : p.submodule⊓q.submodule ≤ p.submodule) (by omega)
    have heq := Submodule.eq_of_le_of_finrank_eq (inf_le_right : p.submodule⊓q.submodule ≤ q.submodule) (by omega)
    exact hne (Projectivization.submodule_injective (hep.symm.trans heq))
  omega

noncomputable def imagePoints (U : Submodule K (V F)) : Finset (Pt F) := by
  classical
  letI : Fintype {v : U // v ≠ 0} := Fintype.ofFinite _
  exact Finset.univ.image (fun v : {v : U // v ≠ 0} => Projectivization.mk F (v.val : V F) (fun h => v.property (Subtype.ext h)))

theorem mem_imagePoints (U : Submodule K (V F)) (p : Pt F) :
    p ∈ imagePoints U ↔ ∃ v∈U, ∃ hv : v≠0, Projectivization.mk F v hv = p := by
  classical
  constructor
  · intro h
    obtain ⟨⟨⟨v,hu⟩,hv⟩,_,he⟩ := Finset.mem_image.mp h
    exact ⟨v,hu,fun h => hv (Subtype.ext h),he⟩
  · rintro ⟨v,hu,hv,he⟩
    refine Finset.mem_image.mpr ⟨⟨⟨v,hu⟩,fun h => hv (congrArg Subtype.val h)⟩,?_,he⟩
    simp

theorem imagePoints_card_le (U : Submodule K (V F)) :
    (imagePoints U).card ≤ Fintype.card K ^ Module.finrank K U - 1 := by
  classical
  letI : Fintype U := Fintype.ofFinite _
  letI : Fintype {v : U // v ≠ 0} := Fintype.ofFinite _
  have hi : (imagePoints U).card ≤ Nat.card {v : U // v ≠ 0} := by
    unfold imagePoints
    calc
      _ ≤ (Finset.univ : Finset {v : U // v ≠ 0}).card := Finset.card_image_le
      _ = Nat.card {v : U // v ≠ 0} := by rw [Finset.card_univ,Fintype.card_eq_nat_card]
  have hcard : Nat.card {v : U // v ≠ 0} = Fintype.card U - 1 := by
    rw [← Fintype.card_eq_nat_card,Fintype.card_subtype_compl (fun v : U => v=0)]
    simp
  rw [Module.card_eq_pow_finrank (K := K)] at hcard
  omega

noncomputable def secants (U : Submodule K (V F)) : Finset (Finset (Pt F)) := by
  classical
  letI : Fintype (Submodule F (V F)) := Fintype.ofFinite _
  exact (Finset.univ.filter (fun H : Submodule F (V F) =>
    Module.finrank F H=2 ∧ 2≤(imagePoints U∩points H).card)).image points

theorem mem_secants (U : Submodule K (V F)) (l : Finset (Pt F)) :
    l ∈ secants U ↔ ∃ H : Submodule F (V F),
      Module.finrank F H=2 ∧ 2≤(imagePoints U∩points H).card ∧ points H=l := by
  classical
  simp [secants,Finset.mem_image,Finset.mem_filter,and_assoc]

theorem secant_three (U : Submodule K (V F)) (l : Finset (Pt F))
    (hl : l∈secants U) :
    3≤(imagePoints U∩l).card := by
  classical
  obtain ⟨H,hH,h2,rfl⟩ := (mem_secants U l).mp hl
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (imagePoints U∩points H).card)
  obtain ⟨u,hu,hu0,heU⟩ := (mem_imagePoints U p).mp (Finset.mem_inter.mp hp).1
  obtain ⟨v,hv,hv0,heV⟩ := (mem_imagePoints U q).mp (Finset.mem_inter.mp hq).1
  have huH := (mk_mem_points H u hu0).mp (heU ▸ (Finset.mem_inter.mp hp).2)
  have hvH := (mk_mem_points H v hv0).mp (heV ▸ (Finset.mem_inter.mp hq).2)
  have huv : u+v≠0 := by
    intro he
    apply hne
    rw [← heU,← heV,Projectivization.mk_eq_mk_iff']
    exact ⟨-1,by rw [neg_one_smul]; exact (eq_neg_of_add_eq_zero_left he).symm⟩
  let r := Projectivization.mk F (u+v) huv
  have hr : r∈imagePoints U∩points H := Finset.mem_inter.mpr
    ⟨(mem_imagePoints U r).mpr ⟨u+v,U.add_mem hu hv,huv,rfl⟩,
      (mk_mem_points H _ huv).mpr (H.add_mem huH hvH)⟩
  have hrp : r≠p := by
    intro he
    have he' : Projectivization.mk F (u+v) huv = Projectivization.mk F u hu0 := he.trans heU.symm
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he'
    have hv' : (a-1) • u = v := by
      rw [sub_smul,one_smul,ha,add_comm u v,add_sub_cancel_right]
    apply hne
    rw [← heU,← heV,eq_comm,Projectivization.mk_eq_mk_iff']
    exact ⟨a-1,hv'⟩
  have hrq : r≠q := by
    intro he
    have he' : Projectivization.mk F (u+v) huv = Projectivization.mk F v hv0 := he.trans heV.symm
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he'
    have hu' : (a-1) • v = u := by rw [sub_smul,one_smul,ha,add_sub_cancel_right]
    apply hne
    rw [← heU,← heV,Projectivization.mk_eq_mk_iff']
    exact ⟨a-1,hu'⟩
  have hs : ({r,p,q} : Finset (Pt F)) ⊆ imagePoints U∩points H := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hcard := Finset.card_le_card hs
  simpa [hrp,hrq,hne] using hcard

theorem saturating_cover (U : Submodule K (V F))
    (hs : SaturationFive.RankTwoSaturating U) (p : Pt F) :
    p ∈ imagePoints U ∪ (secants U).biUnion id := by
  classical
  by_cases hp : p∈imagePoints U
  · exact Finset.mem_union_left _ hp
  · obtain ⟨u,hu,w,hw,a,b,he⟩ := hs p.rep
    have hu0 : u≠0 := by
      intro he0
      rw [he0,smul_zero,zero_add] at he
      have hw0 : w≠0 := by intro h; simp [h] at he; exact p.rep_ne_zero he
      apply hp
      apply (mem_imagePoints U p).mpr
      refine ⟨w,hw,hw0,?_⟩
      rw [← p.mk_rep,eq_comm,Projectivization.mk_eq_mk_iff']
      exact ⟨b,he.symm⟩
    have hw0 : w≠0 := by
      intro he0
      rw [he0,smul_zero,add_zero] at he
      apply hp
      apply (mem_imagePoints U p).mpr
      refine ⟨u,hu,hu0,?_⟩
      rw [← p.mk_rep,eq_comm,Projectivization.mk_eq_mk_iff']
      exact ⟨a,he.symm⟩
    let x := Projectivization.mk F u hu0
    let y := Projectivization.mk F w hw0
    have hxy : x≠y := by
      intro he'
      obtain ⟨d,hd⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he'
      rw [← hd,smul_smul,← add_smul] at he
      apply hp
      apply (mem_imagePoints U p).mpr
      refine ⟨w,hw,hw0,?_⟩
      rw [← p.mk_rep,eq_comm,Projectivization.mk_eq_mk_iff']
      exact ⟨a*d+b,he.symm⟩
    let H := x.submodule ⊔ y.submodule
    have hH : Module.finrank F H=2 := point_sup_dim x y hxy
    have hxH : x∈points H := (mem_points H x).mpr le_sup_left
    have hyH : y∈points H := (mem_points H y).mpr le_sup_right
    have hxU : x∈imagePoints U := (mem_imagePoints U x).mpr ⟨u,hu,hu0,rfl⟩
    have hyU : y∈imagePoints U := (mem_imagePoints U y).mpr ⟨w,hw,hw0,rfl⟩
    have h2 : 2≤(imagePoints U∩points H).card := by
      have hs : ({x,y} : Finset (Pt F)) ⊆ imagePoints U∩points H := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact Finset.mem_inter.mpr ⟨hxU,hxH⟩
        · exact Finset.mem_inter.mpr ⟨hyU,hyH⟩
      simpa [hxy] using Finset.card_le_card hs
    have hl : points H∈secants U := (mem_secants U _).mpr ⟨H,hH,h2,rfl⟩
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨points H,hl,?_⟩
    change p ∈ points H
    rw [← p.mk_rep,mk_mem_points,he]
    exact H.add_mem (H.smul_mem a ((mk_mem_points H u hu0).mp hxH))
      (H.smul_mem b ((mk_mem_points H w hw0).mp hyH))

theorem binary_lower_internal (U : Submodule K (V F))
    (hK : Fintype.card K=2) (hd : Module.finrank K F=5)
    (hs : SaturationFive.RankTwoSaturating U) : 5≤Module.finrank K U := by
  classical
  by_contra! hn
  have hFc : Nat.card F=32 := by
    rw [← Fintype.card_eq_nat_card,Module.card_eq_pow_finrank (K := K),hd,hK]
    decide
  let S := imagePoints U
  let L := secants U
  have hSc : S.card≤15 := by
    have he := imagePoints_card_le U
    rw [hK] at he
    have hpow : 2^Module.finrank K U ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
    change (imagePoints U).card ≤ 15
    omega
  have hL : ∀ l∈L, l.card=33 := by
    intro l hl
    obtain ⟨H,hH,_,rfl⟩ := (mem_secants U l).mp hl
    rw [points_card,Projectivization.card_of_finrank_two F H hH,hFc]
  have h3 : ∀ l∈L, 3≤(S∩l).card := fun l hl => secant_three U l hl
  have hi : ∀ l∈L, ∀ k∈L, l≠k → (l∩k).card=1 := by
    intro l hl k hk hne
    obtain ⟨H,hH,_,rfl⟩ := (mem_secants U l).mp hl
    obtain ⟨J,hJ,_,rfl⟩ := (mem_secants U k).mp hk
    have hne' : H≠J := fun he => hne (congrArg points he)
    rw [points_inf,points_card,Projectivization.card_of_finrank F _ (line_inf_dim H J hH hJ hne')]
    simp
  have hbound := binary_plane_obstruction S L hSc hL h3 hi
  letI : Fintype (Pt F) := Fintype.ofFinite _
  have hfull : S∪L.biUnion id = Finset.univ := by
    ext p
    simp only [Finset.mem_univ,iff_true]
    exact saturating_cover U hs p
  rw [hfull,Finset.card_univ,Fintype.card_eq_nat_card,Projectivization.card_of_finrank F _ ambient_dim,hFc] at hbound
  norm_num [Finset.sum_range_succ] at hbound

theorem binary_exact (hK : Fintype.card K=2) (hd : Module.finrank K F=5) :
    (∃ U : Submodule K (V F), Module.finrank K U=5 ∧
      SaturationFive.RankTwoSaturating U ∧ ¬ SaturationFive.RankOneSaturating U) ∧
    (∀ U : Submodule K (V F), SaturationFive.RankTwoSaturating U → 5≤Module.finrank K U) :=
  ⟨SaturationFive.saturation_dimension_five hd,fun U h => binary_lower_internal U hK hd h⟩


theorem imagePoints_projective_bound (U : Submodule K (V F)) :
    (imagePoints U).card ≤ Nat.card (ℙ K U) := by
  classical
  letI : Fintype (ℙ K U) := Fintype.ofFinite _
  let e : U →ₛₗ[algebraMap K F] V F :=
    { toFun := Subtype.val
      map_add' _ _ := rfl
      map_smul' c u := (algebraMap_smul F c (u : V F)).symm }
  have hi : Function.Injective e := Subtype.val_injective
  let f := Projectivization.map e hi
  have hsub : imagePoints U ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨u,hu,hu0,he⟩ := (mem_imagePoints U p).mp hp
    let v : U := ⟨u,hu⟩
    have hv : v≠0 := fun he => hu0 (congrArg Subtype.val he)
    refine Finset.mem_image.mpr ⟨Projectivization.mk K v hv,Finset.mem_univ _,?_⟩
    simp only [f,Projectivization.map_mk]
    exact he
  calc
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ℙ K U)).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_univ,Fintype.card_eq_nat_card]

theorem imagePoints_bound_four (U : Submodule K (V F)) (hd : Module.finrank K U≤4) :
    (imagePoints U).card ≤ Fintype.card K^3+Fintype.card K^2+Fintype.card K+1 := by
  have h := imagePoints_projective_bound U
  rw [Projectivization.card_of_finrank K _ rfl,← Fintype.card_eq_nat_card] at h
  have hh : (∑ i∈Finset.range (Module.finrank K U), Fintype.card K^i) ≤
      ∑ i∈Finset.range 4, Fintype.card K^i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) (by intros; positivity)
  refine h.trans (hh.trans_eq ?_)
  simp [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc]

theorem secant_qplus1 (U : Submodule K (V F)) (l : Finset (Pt F))
    (hl : l∈secants U) :
    Fintype.card K+1≤(imagePoints U∩l).card := by
  classical
  obtain ⟨H,hH,h2,rfl⟩ := (mem_secants U l).mp hl
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (imagePoints U∩points H).card)
  obtain ⟨u,hu,hu0,heU⟩ := (mem_imagePoints U p).mp (Finset.mem_inter.mp hp).1
  obtain ⟨v,hv,hv0,heV⟩ := (mem_imagePoints U q).mp (Finset.mem_inter.mp hq).1
  have huH := (mk_mem_points H u hu0).mp (heU ▸ (Finset.mem_inter.mp hp).2)
  have hvH := (mk_mem_points H v hv0).mp (heV ▸ (Finset.mem_inter.mp hq).2)
  have hli : LinearIndependent F ![u,v] := by
    apply (LinearIndependent.pair_iff' hu0).mpr
    intro a ha
    apply hne
    rw [← heU,← heV,eq_comm,Projectivization.mk_eq_mk_iff']
    exact ⟨a,ha⟩
  have hzero := LinearIndependent.pair_iff.mp hli
  have hnonzero (t : K) : u + (algebraMap K F t) • v ≠ 0 := by
    intro h
    have he := hzero 1 (algebraMap K F t) (by simpa using h)
    exact one_ne_zero he.1
  let f : Option K → Pt F := fun i =>
    match i with
    | none => Projectivization.mk F v hv0
    | some t => Projectivization.mk F (u+(algebraMap K F t) • v) (hnonzero t)
  have hf : Function.Injective f := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some t =>
        change Projectivization.mk F v hv0 = Projectivization.mk F _ (hnonzero t) at he
        obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he.symm
        have h : (1:F) • u + (algebraMap K F t-a) • v = 0 := by
          calc
            _ = (u+(algebraMap K F t) • v) - a • v := by module
            _ = 0 := by rw [← ha,sub_self]
        exact (one_ne_zero (hzero _ _ h).1).elim
    | some t =>
      cases j with
      | none =>
        change Projectivization.mk F _ (hnonzero t) = Projectivization.mk F v hv0 at he
        obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he
        have h : (1:F) • u + (algebraMap K F t-a) • v = 0 := by
          calc
            _ = (u+(algebraMap K F t) • v) - a • v := by module
            _ = 0 := by rw [← ha,sub_self]
        exact (one_ne_zero (hzero _ _ h).1).elim
      | some s =>
        change Projectivization.mk F _ (hnonzero t) = Projectivization.mk F _ (hnonzero s) at he
        obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he
        have h : (a-1) • u + (a*algebraMap K F s-algebraMap K F t) • v = 0 := by
          calc
            _ = a • (u+(algebraMap K F s) • v) - (u+(algebraMap K F t) • v) := by module
            _ = 0 := by rw [ha,sub_self]
        obtain ⟨ha',hs'⟩ := hzero _ _ h
        have he' : a=1 := sub_eq_zero.mp ha'
        rw [he',one_mul] at hs'
        exact congrArg some ((algebraMap K F).injective (sub_eq_zero.mp hs')).symm
  have hsub : Finset.univ.image f ⊆ imagePoints U∩points H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    cases i with
    | none =>
      change Projectivization.mk F v hv0 ∈ imagePoints U∩points H
      rw [heV]
      exact hq
    | some t =>
      have hz : u+(algebraMap K F t) • v ∈ U := by
        rw [algebraMap_smul F]
        exact U.add_mem hu (U.smul_mem t hv)
      exact Finset.mem_inter.mpr
        ⟨(mem_imagePoints U _).mpr ⟨_,hz,hnonzero t,rfl⟩,
        (mk_mem_points H _ (hnonzero t)).mpr (H.add_mem huH (H.smul_mem _ hvH))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_option] at hcard
  exact hcard

theorem polynomial_line_bound (q s l : ℕ) (hq : 3≤q)
    (hs : s≤q^3+q^2+q+1) (hl : q*(q+1)*l ≤ s*(s-1)) :
    l≤2*q^4 := by
  have hs' : s-1≤q*(q^2+q+1) := by
    have he : q*(q^2+q+1)+1=q^3+q^2+q+1 := by ring
    omega
  have hprod := Nat.mul_le_mul hs hs'
  have he : (q^3+q^2+q+1)*(q*(q^2+q+1)) =
      q*(q+1)*((q^2+1)*(q^2+q+1)) := by ring
  rw [he] at hprod
  have hlt : 0<q*(q+1) := by positivity
  have hL : l≤(q^2+1)*(q^2+q+1) := Nat.le_of_mul_le_mul_left (hl.trans hprod) hlt
  have haux : (q^2+1)*(q^2+q+1) ≤ 2*q^4 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
    ring_nf
    omega
  exact hL.trans haux

theorem nonbinary_lower_internal (U : Submodule K (V F))
    (hK : 3≤Fintype.card K) (hd : Module.finrank K F=5)
    (hs : SaturationFive.RankTwoSaturating U) : 5≤Module.finrank K U := by
  classical
  by_contra! hn
  let q := Fintype.card K
  have hFc : Nat.card F=q^5 := by
    rw [← Fintype.card_eq_nat_card,Module.card_eq_pow_finrank (K := K),hd]
  let S := imagePoints U
  let L := secants U
  have hSc : S.card≤q^3+q^2+q+1 := imagePoints_bound_four U (by omega)
  have hL : ∀ l∈L, l.card=q^5+1 := by
    intro l hl
    obtain ⟨H,hH,_,rfl⟩ := (mem_secants U l).mp hl
    rw [points_card,Projectivization.card_of_finrank_two F H hH,hFc]
  have h3 : ∀ l∈L, q+1≤(S∩l).card := fun l hl => secant_qplus1 U l hl
  have hi : ∀ l∈L, ∀ k∈L, l≠k → (l∩k).card≤1 := by
    intro l hl k hk hne
    obtain ⟨H,hH,_,rfl⟩ := (mem_secants U l).mp hl
    obtain ⟨J,hJ,_,rfl⟩ := (mem_secants U k).mp hk
    have hne' : H≠J := fun he => hne (congrArg points he)
    rw [points_inf,points_card,Projectivization.card_of_finrank F _ (line_inf_dim H J hH hJ hne')]
    simp
  have hbudget := pair_budget S L hi
  have hpair : ∀ l∈L, q*(q+1)≤(S∩l).offDiag.card := by
    intro l hl
    simpa [Nat.mul_comm] using offdiag_mono_card (S∩l) (h3 l hl)
  have hcount : q*(q+1)*L.card ≤ S.card*(S.card-1) := by
    rw [Finset.offDiag_card,← Nat.mul_sub_one] at hbudget
    calc
      _ = ∑ _l∈L, q*(q+1) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hpair
      _ ≤ _ := hbudget
  have hLc := polynomial_line_bound q S.card L.card hK hSc hcount
  have hcover : S∪L.biUnion id ⊆ S∪L.biUnion (fun l => l\S) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact Finset.mem_union_left _ hp
    · obtain ⟨l,hl,hp⟩ := Finset.mem_biUnion.mp hp
      by_cases h : p∈S
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_sdiff.mpr ⟨hp,h⟩⟩)
  have hq5 : ∀ l∈L, (l\S).card≤q^5 := by
    intro l hl
    rw [Finset.card_sdiff,hL l hl]
    have hp := h3 l hl
    omega
  have hS4 : S.card≤q^4 := by
    refine hSc.trans ?_
    have hq : 3≤q := hK
    obtain ⟨n,hqn⟩ := Nat.exists_eq_add_of_le hq
    rw [hqn]
    ring_nf
    omega
  have hbound : (S∪L.biUnion id).card ≤ q^4+2*q^4*q^5 := by
    calc
      _ ≤ (S∪L.biUnion (fun l => l\S)).card := Finset.card_le_card hcover
      _ ≤ S.card + (L.biUnion (fun l => l\S)).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add hS4 ((Finset.card_biUnion_le_card_mul L _ _ hq5).trans (Nat.mul_le_mul_right _ hLc))
  letI : Fintype (Pt F) := Fintype.ofFinite _
  have hfull : S∪L.biUnion id = Finset.univ := by
    ext p
    simp only [Finset.mem_univ,iff_true]
    exact saturating_cover U hs p
  rw [hfull,Finset.card_univ,Fintype.card_eq_nat_card,Projectivization.card_of_finrank F _ ambient_dim,hFc] at hbound
  simp [Finset.sum_range_succ] at hbound
  have hle : q^4+2*q^4*q^5 < q^10+q^5+1 := by
    have hq : 3≤q := hK
    obtain ⟨n,hqn⟩ := Nat.exists_eq_add_of_le hq
    rw [hqn]
    ring_nf
    omega
  have he : 1 + q^5 + (q^5)^2 = q^10+q^5+1 := by ring
  omega

theorem saturation_exact_internal (hd : Module.finrank K F=5) :
    (∃ U : Submodule K (V F), Module.finrank K U=5 ∧
      SaturationFive.RankTwoSaturating U ∧ ¬ SaturationFive.RankOneSaturating U) ∧
    (∀ U : Submodule K (V F), SaturationFive.RankTwoSaturating U → 5≤Module.finrank K U) := by
  refine ⟨SaturationFive.saturation_dimension_five hd,?_⟩
  intro U hU
  by_cases h : Fintype.card K=2
  · exact binary_lower_internal U h hd hU
  · have hh : 1<Fintype.card K := Fintype.one_lt_card
    exact nonbinary_lower_internal U (by omega) hd hU
section ComparedSurface

universe resultU resultV

variable {K₀ : Type resultU} {F₀ : Type resultV}
variable [baseField : Field K₀] [extensionField : Field F₀] [extensionAlgebra : Algebra K₀ F₀]
variable [baseFinite : Fintype K₀] [extensionFinite : Fintype F₀]
variable [baseDecidable : DecidableEq K₀] [extensionDecidable : DecidableEq F₀]
variable [extensionDimension : FiniteDimensional K₀ F₀]

theorem binary_lower (U : Submodule K₀ (F₀ × F₀ × F₀))
    (hK : Fintype.card K₀=2) (hd : Module.finrank K₀ F₀=5)
    (hs : (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F₀, v = a • x + b • y)) : 5≤Module.finrank K₀ U := binary_lower_internal U hK hd hs

theorem nonbinary_lower (U : Submodule K₀ (F₀ × F₀ × F₀))
    (hK : 3≤Fintype.card K₀) (hd : Module.finrank K₀ F₀=5)
    (hs : (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F₀, v = a • x + b • y)) : 5≤Module.finrank K₀ U := nonbinary_lower_internal U hK hd hs

theorem saturation_exact (hd : Module.finrank K₀ F₀=5) :
    (∃ U : Submodule K₀ (F₀ × F₀ × F₀), Module.finrank K₀ U=5 ∧
      (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F₀, v = a • x + b • y) ∧ ¬ (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ a : F₀, v = a • x)) ∧
    (∀ U : Submodule K₀ (F₀ × F₀ × F₀), (∀ v : F₀ × F₀ × F₀, ∃ x ∈ U, ∃ y ∈ U, ∃ a b : F₀, v = a • x + b • y) → 5≤Module.finrank K₀ U) := saturation_exact_internal hd

end ComparedSurface
end DiscreteGeometry.SaturationLower
