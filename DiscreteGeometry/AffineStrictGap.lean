module

public import DiscreteGeometry.AffineMinimumClassification
public import DiscreteGeometry.AffineDifferences
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace DiscreteGeometry.AffineAvoiders

universe u

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

abbrev F := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

noncomputable def fiberSet (S : Finset V) (g : V →ₗ[F] F) (c : F) : Finset V := by
  classical exact S.filter fun y => g y = c

@[simp] theorem mem_fiberSet {S : Finset V} {g : V →ₗ[F] F} {c : F} {y : V} :
    y ∈ fiberSet S g c ↔ y ∈ S ∧ g y = c := by classical simp [fiberSet]

noncomputable def subFiber (S : Finset V) (b : V) (H : Submodule F V) : Finset H := by
  classical
  letI : Fintype H := Fintype.ofFinite _
  exact Finset.univ.filter fun u : H => b+(u : V) ∈ S

@[simp] theorem mem_subFiber {S : Finset V} {b : V} {H : Submodule F V} {u : H} :
    u ∈ subFiber S b H ↔ b+(u : V) ∈ S := by classical simp [subFiber]

theorem finrank_ker_one (g : V →ₗ[F] F) (hg : g ≠ 0) :
    Module.finrank F g.ker + 1 = Module.finrank F V := by
  have htop : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    obtain ⟨v,hv⟩ : ∃ v, g v ≠ 0 := by
      by_contra! H
      exact hg (LinearMap.ext H)
    intro a
    refine ⟨(a / g v) • v,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  have hr := LinearMap.finrank_range_add_finrank_ker g
  rw [htop,finrank_top,Module.finrank_self] at hr
  omega

theorem fiber_card (S : Finset V) (b : V) (g : V →ₗ[F] F) :
    (subFiber S b g.ker).card = (fiberSet S g (g b)).card := by
  classical
  have hh : (subFiber S b g.ker).image (fun u : g.ker => b+(u : V)) = fiberSet S g (g b) := by
    ext y
    rw [Finset.mem_image,mem_fiberSet]
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨mem_subFiber.mp hu,?_⟩
      rw [map_add,LinearMap.mem_ker.mp u.property,add_zero]
    · rintro ⟨hy,hg⟩
      let u : g.ker := ⟨y-b, by rw [LinearMap.mem_ker,map_sub,hg,sub_self]⟩
      have hu : b+(u : V)=y := by change b+(y-b)=y; abel
      exact ⟨u,mem_subFiber.mpr (hu.symm ▸ hy),hu⟩
  rw [←hh,Finset.card_image_of_injective _ (fun a b h => Subtype.ext (add_left_cancel h))]

/-- Restricting an avoider to an affine subspace preserves its parameter. -/
theorem restrict_avoider {k : ℕ} {S : Finset V} (hS : IsAvoider k S) (b : V)
    (H : Submodule F V) : IsAvoider k (subFiber S b H) := by
  classical
  letI : Fintype H := Fintype.ofFinite _
  intro x hx U hU
  let W := U.map H.subtype
  have hW : Module.finrank F W = k := by
    rw [Submodule.finrank_map_subtype_eq,hU]
  obtain ⟨y,hy,hyx,hyW⟩ := hS (b+(x : V)) (mem_subFiber.mp hx) W hW
  obtain ⟨z,hz,hzy⟩ := Submodule.mem_map.mp hyW
  have hyH : y-b ∈ H := by
    have he : y-b = (z : V)+(x : V) := by rw [show (z : V)=y-(b+(x:V)) from hzy]; abel
    rw [he]
    exact H.add_mem z.property x.property
  let y' : H := ⟨y-b,hyH⟩
  refine ⟨y',mem_subFiber.mpr ?_,?_,?_⟩
  · change b+(y-b) ∈ S
    simpa [add_comm] using hy
  · intro he
    apply hyx
    have he' := congrArg Subtype.val he
    change y-b=(x:V) at he'
    rw [←he']; abel
  · have he : y'-x=z := by
      apply Subtype.ext
      change y-b-(x:V) = (z:V)
      rw [show (z:V)=y-(b+(x:V)) from hzy]
      abel
    rwa [he]

/-- In a hyperplane containing the entire avoider, reduce k by one. -/
theorem contained_avoider {k : ℕ} {S : Finset V} (hS : IsAvoider (k+1) S) (b : V)
    (g : V →ₗ[F] F) (hg : g ≠ 0) (hcontain : ∀ y ∈ S, g y = g b) :
    IsAvoider k (subFiber S b g.ker) := by
  classical
  let H := g.ker
  letI : Fintype H := Fintype.ofFinite _
  intro x hx U hU
  let W := U.map H.subtype
  obtain ⟨v,hv⟩ : ∃ v, g v ≠ 0 := by
    by_contra! hh
    apply hg
    exact LinearMap.ext hh
  have hvW : v ∉ W := by
    intro hh
    obtain ⟨z,_,rfl⟩ := Submodule.mem_map.mp hh
    exact hv (LinearMap.mem_ker.mp z.property)
  have hW : Module.finrank F W = k := by rw [Submodule.finrank_map_subtype_eq,hU]
  obtain ⟨y,hy,hyx,hyW⟩ := hS (b+(x : V)) (mem_subFiber.mp hx) (W ⊔ Submodule.span F {v})
    (by rw [Submodule.finrank_sup_span_singleton hvW,hW])
  have hyH : y-b ∈ H := by rw [LinearMap.mem_ker,map_sub,hcontain y hy,sub_self]
  have hzH : y-(b+(x:V)) ∈ H := by
    have he : y-(b+(x:V))=(y-b)-(x:V) := by abel
    rw [he]; exact H.sub_mem hyH x.property
  obtain ⟨w,hw,z,hz,heq⟩ := Submodule.mem_sup.mp hyW
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hwH : w ∈ H := by
    obtain ⟨p,_,rfl⟩ := Submodule.mem_map.mp hw
    exact p.property
  have hazero : a = 0 := by
    have hf := congrArg g heq
    rw [map_add,map_smul,LinearMap.mem_ker.mp hwH,LinearMap.mem_ker.mp hzH,zero_add,smul_eq_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_right hv
  have hyW' : y-(b+(x:V)) ∈ W := by
    rw [←heq,hazero,zero_smul,add_zero]
    exact hw
  obtain ⟨z,hz,hzy⟩ := Submodule.mem_map.mp hyW'
  let y' : H := ⟨y-b,hyH⟩
  refine ⟨y',mem_subFiber.mpr ?_,?_,?_⟩
  · change b+(y-b) ∈ S
    simpa [add_comm] using hy
  · intro he
    apply hyx
    have he' := congrArg Subtype.val he
    change y-b=(x:V) at he'
    rw [←he']; abel
  · have he : y'-x=z := by
      apply Subtype.ext
      change y-b-(x:V) = (z:V)
      rw [show (z:V)=y-(b+(x:V)) from hzy]
      abel
    rwa [he]

/-- Two complementary binary fibers partition the set. -/
theorem fiber_card_partition (S : Finset V) (g : V →ₗ[F] F) (c : F) :
    (fiberSet S g c).card + (fiberSet S g (c+1)).card = S.card := by
  classical
  have hd : Disjoint (fiberSet S g c) (fiberSet S g (c+1)) := by
    apply Finset.disjoint_left.mpr
    intro y h1 h2
    have h := ((mem_fiberSet.mp h1).2).symm.trans (mem_fiberSet.mp h2).2
    exact (by decide : ∀ c : F, c ≠ c+1) c h
  have hu : fiberSet S g c ∪ fiberSet S g (c+1) = S := by
    ext y
    simp only [Finset.mem_union,mem_fiberSet]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      rcases (by decide : ∀ a c : F, a=c ∨ a=c+1) (g y) c with he|he
      · exact Or.inl ⟨h,he⟩
      · exact Or.inr ⟨h,he⟩
  rw [←Finset.card_union_of_disjoint hd,hu]

/-- An avoider not contained in any affine hyperplane meets both fibers of
 every nonzero functional. -/
theorem nonempty_fiber_of_spanning {S : Finset V} (hS : S.Nonempty)
    (hfull : ¬ ∃ (g : V →ₗ[F] F), g ≠ 0 ∧ ∃ b ∈ S, ∀ y ∈ S, g y = g b)
    (g : V →ₗ[F] F) (hg : g ≠ 0) (c : F) : (fiberSet S g c).Nonempty := by
  obtain ⟨b,hb⟩ := hS
  by_cases hb' : g b = c
  · exact ⟨b,mem_fiberSet.mpr ⟨hb,hb'⟩⟩
  have hnot : ¬ ∀ y ∈ S, g y = g b := fun h => hfull ⟨g,hg,b,hb,h⟩
  push Not at hnot
  obtain ⟨y,hy,hgy⟩ := hnot
  have hbc : g b = c+1 := ((by decide : ∀ a c : F, a=c ∨ a=c+1) (g b) c).resolve_left hb'
  have hyc : g y = c := ((by decide : ∀ a c : F, a=c ∨ a=c+1) (g y) c).resolve_right (fun h => hgy (h.trans hbc.symm))
  exact ⟨y,mem_fiberSet.mpr ⟨hy,hyc⟩⟩

/-- Lower bound on every nonempty hyperplane fiber. -/
theorem fiber_lower_bound {k : ℕ} {S : Finset V} (hS : IsAvoider k S)
    (g : V →ₗ[F] F) (hg : g ≠ 0) (hk : k < Module.finrank F V)
    (c : F) (hc : (fiberSet S g c).Nonempty) :
    2^(Module.finrank F V-k) ≤ (fiberSet S g c).card := by
  obtain ⟨b,hb⟩ := hc
  have hb' := mem_fiberSet.mp hb
  have hH := finrank_ker_one g hg
  letI : Fintype g.ker := Fintype.ofFinite _
  have hsub : (subFiber S b g.ker).Nonempty := ⟨0, mem_subFiber.mpr (by simpa using hb'.1)⟩
  have hh := card_lower_bound (V:=g.ker) (k:=k) (by change k ≤ Module.finrank F g.ker; omega) hsub (restrict_avoider hS b g.ker)
  rw [fiber_card,hb'.2] at hh
  have he : Module.finrank F g.ker-k+1 = Module.finrank F V-k := by omega
  simpa [he] using hh

/-- Separate an external vector from a subspace by a functional. -/
theorem functional_separates (W : Submodule F V) {v : V} (hv : v ∉ W) :
    ∃ g : V →ₗ[F] F, (∀ w ∈ W, g w = 0) ∧ g v ≠ 0 := by
  by_contra! H
  apply hv
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).mp
  intro g hg
  exact H g (fun w hw => (Submodule.mem_dualAnnihilator g).mp hg w hw)

/-- The strict cardinality gap below 3·2^(n-k). The proof compares two
 complementary cuts on the complement of the smaller flat fiber. -/
theorem strict_gap_card_aux (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module F V] [Fintype V],
      Module.finrank F V = n → ∀ (k : ℕ), 1 ≤ k → k ≤ n →
      ∀ (S : Finset V), S.Nonempty → IsAvoider k S →
      S.card < 3*2^(n-k) → S.card = 2^(n-k+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn k hk hkn S hS ha hsmall
    classical
    have hlower := card_lower_bound (V:=V) (k:=k) (by rw [←hn] at hkn; exact hkn) hS ha
    change 2^(Module.finrank F V-k+1) ≤ S.card at hlower
    rw [hn] at hlower
    by_cases hk1 : k=1
    · subst k
      have hcard := Finset.card_le_univ S
      rw [Module.card_eq_pow_finrank (K:=F),ZMod.card,hn] at hcard
      have he : n-1+1=n := by omega
      rw [he] at hlower ⊢
      exact le_antisymm hcard hlower
    by_cases hkn' : k=n
    · subst k
      simp at hlower hsmall ⊢
      omega
    have hknlt : k<n := by omega
    have hnpos : 0<n := by omega
    let r := 2^(n-k)
    let r0 := 2^(n-1-k)
    have hr : r=2*r0 := by
      have he : n-k = n-1-k+1 := by omega
      change 2^(n-k)=2*2^(n-1-k)
      rw [he,pow_succ,mul_comm]
    change S.card < 3*r at hsmall
    have Hdim (g : V →ₗ[F] F) (hg : g ≠ 0) : Module.finrank F g.ker = n-1 := by
      have hh := finrank_ker_one g hg
      omega
    by_cases hcont : ∃ (g : V →ₗ[F] F), g ≠ 0 ∧ ∃ b ∈ S, ∀ y ∈ S, g y = g b
    · obtain ⟨g,hg,b,hb,hcontain⟩ := hcont
      letI : Fintype g.ker := Fintype.ofFinite _
      let T := subFiber S b g.ker
      have hT : T.Nonempty := ⟨0,mem_subFiber.mpr (by simpa using hb)⟩
      have hkred : k-1+1=k := by omega
      have hTa : IsAvoider (k-1) T := by
        apply contained_avoider (S:=S) (k:=k-1) _ b g hg hcontain
        rwa [hkred]
      have hTc : T.card = S.card := by
        change (subFiber S b g.ker).card = S.card
        rw [fiber_card]
        congr 1
        ext y
        constructor
        · exact fun h => (mem_fiberSet.mp h).1
        · exact fun h => mem_fiberSet.mpr ⟨h,hcontain y h⟩
      have he : n-1-(k-1)=n-k := by omega
      have hTs : T.card < 3*2^(n-1-(k-1)) := by
        rw [hTc,he]
        exact hsmall
      have hh := ih (n-1) (by omega) g.ker (Hdim g hg) (k-1) (by omega) (by omega) T hT hTa hTs
      rw [hTc,he] at hh
      exact hh
    · have hnon (g : V →ₗ[F] F) (hg : g ≠ 0) (c : F) : (fiberSet S g c).Nonempty :=
        nonempty_fiber_of_spanning hS hcont g hg c
      have hbound (g : V →ₗ[F] F) (hg : g ≠ 0) (c : F) : r ≤ (fiberSet S g c).card := by
        have hh := fiber_lower_bound ha g hg (by rw [hn]; exact hknlt) c (hnon g hg c)
        rw [hn] at hh
        exact hh
      have htop : (⊤ : Submodule F V) ≠ ⊥ := by
        intro h
        have he := congrArg (fun W : Submodule F V => Module.finrank F W) h
        rw [finrank_top,finrank_bot,hn] at he
        omega
      obtain ⟨v,_,hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
      obtain ⟨f,_,hfv⟩ := functional_separates (⊥ : Submodule F V) (by simpa using hv)
      have hf : f ≠ 0 := by intro h; exact hfv (by simp [h])
      let c : F := if (fiberSet S f 0).card ≤ (fiberSet S f 1).card then 0 else 1
      have hc : 2*(fiberSet S f c).card ≤ S.card := by
        have hh := fiber_card_partition S f 0
        simp only [zero_add] at hh
        dsimp [c]
        split <;> omega
      obtain ⟨b,hb⟩ := hnon f hf c
      have hb' := mem_fiberSet.mp hb
      letI : Fintype f.ker := Fintype.ofFinite _
      let T := subFiber S b f.ker
      have hT : T.Nonempty := ⟨0,mem_subFiber.mpr (by simpa using hb'.1)⟩
      have hTc : T.card = (fiberSet S f c).card := by
        change (subFiber S b f.ker).card = _
        rw [fiber_card,hb'.2]
      have hTs : T.card < 3*2^(n-1-k) := by
        rw [hTc]
        change _ < 3*r0
        omega
      have hTa := restrict_avoider ha b f.ker
      have hTmin := ih (n-1) (by omega) f.ker (Hdim f hf) k hk (by omega) T hT hTa hTs
      have he : n-1-k+1=n-k := by omega
      rw [he] at hTmin
      have hBcard : (fiberSet S f c).card = r := hTc.symm.trans hTmin
      have hTmin' : T.card = 2^(Module.finrank F f.ker-k+1) := by rw [Hdim f hf,he]; exact hTmin
      obtain ⟨U,hU,hflat⟩ := minimum_is_affine_flat (V:=f.ker) (k:=k) hk (by rw [Hdim f hf]; omega) hTa hTmin' (x:=0) (mem_subFiber.mpr (by simpa using hb'.1))
      let W := U.map f.ker.subtype
      have hW : Module.finrank F W = n-k := by
        rw [Submodule.finrank_map_subtype_eq]
        change Module.finrank F U = n-k
        rw [Hdim f hf,he] at hU
        exact hU
      have hWH : W ≤ f.ker := by
        intro x hx
        obtain ⟨z,_,rfl⟩ := Submodule.mem_map.mp hx
        exact z.property
      let B := fiberSet S f c
      let A := S \ B
      have hBsub : B ⊆ S := fun y hy => (mem_fiberSet.mp hy).1
      have hAcard : A.card = S.card-r := by
        change (S\B).card=S.card-r
        rw [Finset.card_sdiff_of_subset hBsub,hBcard]
      have hBflat (y : V) (hy : y ∈ B) : y-b ∈ W := by
        have hy' := mem_fiberSet.mp hy
        let z : f.ker := ⟨y-b, by rw [LinearMap.mem_ker,map_sub,hy'.2,hb'.2,sub_self]⟩
        have hz : z ∈ T := by
          apply mem_subFiber.mpr
          change b+(y-b)∈S
          simpa [add_comm] using hy'.1
        have hzU : z ∈ U := by simpa using (hflat z).mp hz
        exact Submodule.mem_map.mpr ⟨z,hzU,rfl⟩
      have hnot : ¬ f.ker ≤ W := by
        intro hh
        have hd := Submodule.finrank_mono hh
        rw [Hdim f hf,hW] at hd
        omega
      have hex : ∃ z : V, z∈f.ker ∧ z∉W := by
        by_contra! H
        exact hnot H
      obtain ⟨z,hzf,hzW⟩ := hex
      obtain ⟨g,hgW,hgz⟩ := functional_separates W hzW
      have hg : g ≠ 0 := by intro h; exact hgz (by simp [h])
      have hgf : g+f ≠ 0 := by
        intro h
        have he := LinearMap.congr_fun h z
        simp [LinearMap.mem_ker.mp hzf] at he
        exact hgz he
      have hcount (p : V →ₗ[F] F) (hp : p ≠ 0) (hpW : ∀ w ∈ W, p w=0) :
          r + (fiberSet A p (p b)).card + r ≤ S.card := by
        have hBc : B.card=r := hBcard
        have hd : Disjoint B (fiberSet A p (p b)) := by
          apply Finset.disjoint_left.mpr
          intro y hy hy'
          exact (Finset.mem_sdiff.mp (mem_fiberSet.mp hy').1).2 hy
        have hsub : B ∪ fiberSet A p (p b) ⊆ fiberSet S p (p b) := by
          intro y hy
          rcases Finset.mem_union.mp hy with hy|hy
          · refine mem_fiberSet.mpr ⟨hBsub hy,?_⟩
            have he := hpW (y-b) (hBflat y hy)
            rwa [map_sub,sub_eq_zero] at he
          · have hh := mem_fiberSet.mp hy
            exact mem_fiberSet.mpr ⟨(Finset.mem_sdiff.mp hh.1).1,hh.2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd,hBc] at hcard
        have hpartition := fiber_card_partition S p (p b)
        have hother := hbound p hp (p b+1)
        omega
      have hc1 := hcount g hg hgW
      have hc2 := hcount (g+f) hgf (fun w hw => by simp [hgW w hw,LinearMap.mem_ker.mp (hWH hw)])
      have hsplit : fiberSet A (g+f) ((g+f) b) = fiberSet A g (g b+1) := by
        ext y
        simp only [mem_fiberSet,LinearMap.add_apply]
        constructor <;> rintro ⟨hy,h⟩ <;> refine ⟨hy,?_⟩
        · have hyf : f y ≠ f b := by
            intro he
            have hh := Finset.mem_sdiff.mp hy
            exact hh.2 (mem_fiberSet.mpr ⟨hh.1,he.trans hb'.2⟩)
          exact ((by decide : ∀ a b c d : F, d≠c → (a+d=b+c ↔ a=b+1)) (g y) (g b) (f b) (f y) hyf).mp h
        · have hyf : f y ≠ f b := by
            intro he
            have hh := Finset.mem_sdiff.mp hy
            exact hh.2 (mem_fiberSet.mpr ⟨hh.1,he.trans hb'.2⟩)
          exact ((by decide : ∀ a b c d : F, d≠c → (a+d=b+c ↔ a=b+1)) (g y) (g b) (f b) (f y) hyf).mpr h
      rw [hsplit] at hc2
      have hsum := fiber_card_partition A g (g b)
      rw [hAcard] at hsum
      omega

/-- Every nonempty binary affine avoider below the second size is an affine flat. -/
theorem strict_gap_is_flat {k : ℕ} {S : Finset V} (hk : 1≤k) (hkn : k≤Module.finrank F V)
    (hS : S.Nonempty) (ha : IsAvoider k S)
    (hsmall : S.card < 3*2^(Module.finrank F V-k)) :
    ∃ (b : V) (W : Submodule F V), Module.finrank F W=Module.finrank F V-k+1 ∧
      ∀ y : V, y∈S ↔ y-b∈W := by
  have hcard := strict_gap_card_aux (Module.finrank F V) V rfl k hk hkn S hS ha hsmall
  obtain ⟨b,hb⟩ := hS
  obtain ⟨W,hW,hflat⟩ := minimum_is_affine_flat hk hkn ha hcard hb
  exact ⟨b,W,hW,hflat⟩

/-- The two smallest nonempty cardinalities are 2r and 3r for k≥2. -/
theorem second_avoider_size {k : ℕ} (hk : 2≤k) (hkn : k≤Module.finrank F V) :
    (∃ S : Finset V, S.Nonempty ∧ IsAvoider k S ∧ S.card=3*2^(Module.finrank F V-k)) ∧
    ∀ S : Finset V, S.Nonempty → IsAvoider k S →
      S.card≠2^(Module.finrank F V-k+1) → 3*2^(Module.finrank F V-k)≤S.card := by
  constructor
  · obtain ⟨S,hS,ha,hcard⟩ := exists_avoider_of_difference_size (V:=V) (k:=k)
      (j:=Module.finrank F V-k) hk hkn (by exact Nat.le_succ _)
    refine ⟨S,hS,ha,?_⟩
    change S.card=2^(Module.finrank F V-k+2)-2^(Module.finrank F V-k) at hcard
    rw [hcard,pow_succ,pow_succ]
    omega
  · intro S hS ha hne
    by_contra! H
    exact hne (strict_gap_card_aux _ V rfl k (by omega) hkn S hS ha H)


end DiscreteGeometry.AffineAvoiders
