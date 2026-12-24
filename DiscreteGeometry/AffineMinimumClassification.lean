module

public import DiscreteGeometry.AffineAvoiders
public import Mathlib.LinearAlgebra.Quotient.Card

@[expose] public section

namespace DiscreteGeometry.AffineAvoiders

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem extend_to_rank {S : Finset V} {x : V} (hx : x ∈ S)
    (W : Submodule (ZMod 2) V) (havoid : ∀ y ∈ S, y-x ∈ W → y=x)
    (i : ℕ) (hsize : S.card * 2 ^ (Module.finrank (ZMod 2) W+i) ≤ Fintype.card V) :
    ∃ W' : Submodule (ZMod 2) V, W ≤ W' ∧
      Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W+i ∧
      ∀ y ∈ S, y-x ∈ W' → y=x := by
  induction i with
  | zero => exact ⟨W,le_rfl,by simp,havoid⟩
  | succ i ih =>
    have hpow : 2^(Module.finrank (ZMod 2) W+i+1) =
        2^(Module.finrank (ZMod 2) W+i)*2 := pow_succ _ _
    have hi : S.card*2^(Module.finrank (ZMod 2) W+i) < Fintype.card V := by
      rw [Nat.add_succ, hpow, ← Nat.mul_assoc] at hsize
      have hp : 0 < S.card * 2 ^ (Module.finrank (ZMod 2) W+i) := Nat.mul_pos (Finset.card_pos.mpr ⟨x,hx⟩) (by positivity)
      omega
    obtain ⟨U,hWU,hU,hUavoid⟩ := ih hi.le
    obtain ⟨U',hUU',hU',hU'avoid⟩ :=
      extend_avoiding_subspace_inclusion hx U hUavoid (by rw [hU]; exact hi)
    exact ⟨U',hWU.trans hUU',by omega,hU'avoid⟩

/-- Every quotient coset of a maximal-rank subspace isolating a point
must contain some point of the avoider. -/
theorem quotient_covered {k : ℕ} {S : Finset V} (hS : IsAvoider k S)
    {x : V} (hx : x ∈ S) (W : Submodule (ZMod 2) V)
    (hW : Module.finrank (ZMod 2) W+1=k)
    (havoid : ∀ y ∈ S, y-x ∈ W → y=x) :
    ∀ v : V, ∃ y ∈ S, y-x-v ∈ W := by
  intro v
  by_cases hv : v ∈ W
  · exact ⟨x,hx,by simpa using W.neg_mem hv⟩
  by_contra! hnone
  obtain ⟨y,hy,hyx,hyW⟩ := hS x hx (W ⊔ Submodule.span (ZMod 2) {v})
    (by rw [Submodule.finrank_sup_span_singleton hv,hW])
  obtain ⟨w,hw,z,hz,heq⟩ := Submodule.mem_sup.mp hyW
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a with rfl | rfl
  · apply hyx (havoid y hy ?_)
    simp only [zero_smul,add_zero] at heq
    rwa [←heq]
  · apply hnone y hy
    simp only [one_smul] at heq
    have H : y-x-v=w := by rw [←heq]; abel
    rwa [H]


theorem minimum_quotient_injective {k : ℕ} {S : Finset V}
    (hk : 1 ≤ k) (hkn : k ≤ Module.finrank (ZMod 2) V)
    (hS : IsAvoider k S) (hcard : S.card = 2^(Module.finrank (ZMod 2) V-k+1))
    {x : V} (hx : x ∈ S) (W : Submodule (ZMod 2) V)
    (hW : Module.finrank (ZMod 2) W+1=k)
    (havoid : ∀ y ∈ S, y-x ∈ W → y=x) :
    Set.InjOn (fun y : V => W.mkQ (y-x)) S := by
  classical
  let _ : Fintype (V ⧸ W) := Fintype.ofFinite _
  have hc : Fintype.card (V ⧸ W) = S.card := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hcard]
    have H := W.finrank_quotient_add_finrank
    congr 1
    omega
  have H : S.image (fun y => W.mkQ (y-x)) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro u
    obtain ⟨v,rfl⟩ := W.mkQ_surjective u
    obtain ⟨y,hy,hyW⟩ := quotient_covered hS hx W hW havoid v
    refine Finset.mem_image.mpr ⟨y,hy,?_⟩
    have H' : W.mkQ (y-x-v)=0 := (Submodule.Quotient.mk_eq_zero W).mpr hyW
    rw [map_sub, sub_eq_zero] at H'
    exact H'
  apply Finset.card_image_iff.mp
  rw [H,Finset.card_univ,hc]

theorem minimum_affine_closed {k : ℕ} {S : Finset V}
    (hk : 2 ≤ k) (hkn : k ≤ Module.finrank (ZMod 2) V)
    (hS : IsAvoider k S) (hcard : S.card = 2^(Module.finrank (ZMod 2) V-k+1))
    (x a b : V) (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    x+(a-b) ∈ S := by
  classical
  by_contra H
  let v := a-b
  have hv : v ≠ 0 := by
    intro hz
    apply H
    change x+v ∈ S
    simpa [hz] using hx
  let U := Submodule.span (ZMod 2) {v}
  have hU : Module.finrank (ZMod 2) U = 1 := finrank_span_singleton hv
  have hUavoid : ∀ y ∈ S, y-x ∈ U → y=x := by
    intro y hy hyU
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hyU
    rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) c with rfl | rfl
    · exact sub_eq_zero.mp (by simpa using hc.symm)
    · exfalso
      apply H
      have heq : x+v=y := by
        simp only [one_smul] at hc
        rw [hc]
        abel
      exact heq.symm ▸ hy
  have hsize : S.card * 2^(Module.finrank (ZMod 2) U+(k-2)) ≤ Fintype.card V := by
    rw [hcard,hU,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  obtain ⟨W,hUW,hW,havoid⟩ := extend_to_rank hx U hUavoid (k-2) hsize
  have hW' : Module.finrank (ZMod 2) W+1=k := by omega
  have hinj := minimum_quotient_injective (by omega) hkn hS hcard hx W hW' havoid
  have hvW : a-b ∈ W := hUW (Submodule.subset_span (Set.mem_singleton v))
  have Hmap : W.mkQ (a-b)=0 := (Submodule.Quotient.mk_eq_zero W).mpr hvW
  rw [map_sub,sub_eq_zero] at Hmap
  have hab : a=b := hinj ha hb (by simp [map_sub,Hmap])
  exact hv (sub_eq_zero.mpr hab)

/-- All minimum-size avoiders of codimension parameter at least two are affine flats. -/
theorem minimum_is_flat {k : ℕ} {S : Finset V}
    (hk : 2 ≤ k) (hkn : k ≤ Module.finrank (ZMod 2) V)
    (hS : IsAvoider k S) (hcard : S.card = 2^(Module.finrank (ZMod 2) V-k+1))
    {x : V} (hx : x ∈ S) :
    ∃ U : Submodule (ZMod 2) V, Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V-k+1 ∧
      ∀ y : V, y ∈ S ↔ y-x ∈ U := by
  classical
  let U : Submodule (ZMod 2) V :=
    { carrier := {v | x+v ∈ S}
      zero_mem' := by simpa using hx
      add_mem' := by
        intro a b ha hb
        change x+a ∈ S at ha
        change x+b ∈ S at hb
        have H := minimum_affine_closed hk hkn hS hcard (x+a) (x+b) x ha hb hx
        have He : (x+a)+((x+b)-x) = x+(a+b) := by abel
        rwa [He] at H
      smul_mem' := by
        intro c a ha
        rcases (by decide : ∀ c : ZMod 2, c=0 ∨ c=1) c with rfl | rfl
        · simpa using hx
        · simpa using ha }
  have H (y : V) : y ∈ S ↔ y-x ∈ U := by
    change y ∈ S ↔ x+(y-x) ∈ S
    have H' : x+(y-x)=y := by abel
    rw [H']
  have Hcard : (subspacePoints U).card=S.card := by
    have He : (subspacePoints U).image (fun u => x+u)=S := by
      ext y
      constructor
      · intro hy
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
        exact (mem_subspacePoints U u).mp hu
      · intro hy
        refine Finset.mem_image.mpr ⟨y-x, (mem_subspacePoints U _).mpr ((H y).mp hy),?_⟩
        abel
    rw [← He,Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
  let _ : Fintype U := Fintype.ofFinite U
  have hpts : subspacePoints U = (U : Set V).toFinset := by ext y; simp
  have hUcard : (subspacePoints U).card = 2^Module.finrank (ZMod 2) U := by
    rw [hpts,Set.toFinset_card]
    change Fintype.card U = _
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  rw [hUcard,hcard] at Hcard
  exact ⟨U, (Nat.pow_right_injective (by decide : 1 < (2:ℕ))) Hcard,H⟩


theorem minimum_is_affine_flat {k : ℕ} {S : Finset V}
    (hk : 1 ≤ k) (hkn : k ≤ Module.finrank (ZMod 2) V)
    (hS : IsAvoider k S) (hcard : S.card = 2^(Module.finrank (ZMod 2) V-k+1))
    {x : V} (hx : x ∈ S) :
    ∃ U : Submodule (ZMod 2) V, Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V-k+1 ∧
      ∀ y : V, y ∈ S ↔ y-x ∈ U := by
  by_cases h : k=1
  · subst k
    classical
    have hn : Module.finrank (ZMod 2) V-1+1=Module.finrank (ZMod 2) V := by omega
    have hc : S.card = Fintype.card V := by
      rw [hcard,hn,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    have hs : S=Finset.univ := S.eq_univ_of_card hc
    refine ⟨⊤, by rw [finrank_top,hn], ?_⟩
    intro y
    simp [hs]
  · exact minimum_is_flat (by omega) hkn hS hcard hx

end DiscreteGeometry.AffineAvoiders
