module

public import DiscreteGeometry.AffineStrictGap
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace DiscreteGeometry.AffineAvoiders

universe u
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- A positive power of two, including 1. -/
def TwoPower (a : ℕ) : Prop := ∃ j : ℕ, a=2^j

theorem power_pos {a : ℕ} (ha : TwoPower a) : 0<a := by
  obtain ⟨j,rfl⟩ := ha; positivity

theorem power_spacing {a b : ℕ} (ha : TwoPower a) (hb : TwoPower b) (h : a<b) : 2*a≤b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have hij : i<j := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp h
  calc
    2*2^i = 2^(i+1) := by rw [pow_succ,mul_comm]
    _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)

/-- Arithmetic of two crossed cuts. If a global deficit is not a power of
 two, the smallest side cannot have an unequal secondary cut. -/
theorem paired_cut_balance {r A B P D x y₀ y₁ : ℕ}
    (hA : A+P=2*r) (hAB : A+B+D=4*r) (hP : TwoPower P) (hD : ¬TwoPower D) (hDpos : 0<D)
    (hx : 2*x≤A) (hxform : ∃ Q, TwoPower Q ∧ x+Q=r)
    (hy : y₀+y₁=B) (hlo₀ : A≤x+y₀) (hlo₁ : A≤x+y₁)
    (hside₀ : x+y₀<2*r → TwoPower (2*r-(x+y₀)))
    (hside₁ : x+y₁<2*r → TwoPower (2*r-(x+y₁))) : 2*x=A := by
  by_contra hne
  obtain ⟨Q,hQ,hxQ⟩ := hxform
  have hpq : P≤Q := by
    by_contra! h
    have hh := power_spacing hQ hP h
    omega
  have hin : 2*Q+D≤3*P := by omega
  have hqp : Q≤P := by
    by_contra! h
    have hh := power_spacing hP hQ h
    omega
  have hQP : Q=P := le_antisymm hqp hpq
  have hs₀ : x+y₀<2*r := by omega
  have hs₁ : x+y₁<2*r := by omega
  let a := 2*r-(x+y₀)
  let b := 2*r-(x+y₁)
  have ha : TwoPower a := hside₀ hs₀
  have hb : TwoPower b := hside₁ hs₁
  have hpa : a≤P := by dsimp [a]; omega
  have hpb : b≤P := by dsimp [b]; omega
  have hab : a+b=P+D := by dsimp [a,b]; omega
  have hgap : a=P ∨ b=P := by
    by_contra! H
    have ha' := power_spacing ha hP (lt_of_le_of_ne hpa H.1)
    have hb' := power_spacing hb hP (lt_of_le_of_ne hpb H.2)
    omega
  rcases hgap with he|he
  · have hd : b=D := by omega
    exact hD (hd ▸ hb)
  · have hd : a=D := by omega
    exact hD (hd ▸ ha)

variable {V : Type u} [AddCommGroup V] [Module F V] [Fintype V]

/-- Exactly half of binary linear functionals vanish at a fixed nonzero vector. -/
theorem dual_zero_half [Fintype (V →ₗ[F] F)] (z : V) (hz : z≠0) :
    2*((Finset.univ : Finset (V →ₗ[F] F)).filter (fun g => g z=0)).card = Fintype.card (V →ₗ[F] F) := by
  classical
  let E : (V →ₗ[F] F) →ₗ[F] F :=
    { toFun := fun g => g z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨g₀,_,hg₀⟩ := functional_separates (⊥ : Submodule F V) (by simpa using hz)
  have h1 : g₀ z=1 := ((by decide : ∀ x : F, x=0 ∨ x=1) (g₀ z)).resolve_left hg₀
  let P := fiberSet Finset.univ E 0
  let Q := fiberSet Finset.univ E 1
  have he : P.image (fun g => g₀+g) = Q := by
    ext g
    rw [Finset.mem_image]
    constructor
    · rintro ⟨h,hh,rfl⟩
      have hh0 : h z=0 := (mem_fiberSet.mp hh).2
      exact mem_fiberSet.mpr ⟨Finset.mem_univ _, by change (g₀+h) z=1; simp [h1,hh0]⟩
    · intro hg
      have hg1 : g z=1 := (mem_fiberSet.mp hg).2
      refine ⟨g-g₀,mem_fiberSet.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · change (g-g₀) z=0
        simp [hg1,h1]
      · abel
  have hpc : P.card=Q.card := by rw [← he, Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
  have hpartition := fiber_card_partition (Finset.univ : Finset (V →ₗ[F] F)) E 0
  change P.card + Q.card = (Finset.univ : Finset (V →ₗ[F] F)).card at hpartition
  rw [Finset.card_univ,←hpc] at hpartition
  change 2*P.card=Fintype.card (V →ₗ[F] F)
  omega

/-- An affine hyperplane subset which is halved by every other functional
 must be the whole affine hyperplane. Count incidences with one fixed member. -/
theorem balanced_hyperplane_card {S : Finset V} (f : V →ₗ[F] F) (hf : f≠0)
    (x : V) (hx : x∈S) (hconst : ∀ y∈S, f y=f x)
    (hbal : ∀ g : V →ₗ[F] F, g≠0 → g≠f →
      2*(fiberSet S g (g x)).card=S.card) :
    2*S.card=2^Module.finrank F V := by
  classical
  letI : Finite (V →ₗ[F] F) := Finite.of_injective (fun g : V →ₗ[F] F => (g : V → F))
    (fun g h he => LinearMap.ext (congrFun he))
  letI : Fintype (V →ₗ[F] F) := Fintype.ofFinite _
  let G := V →ₗ[F] F
  let N := Fintype.card G
  have hN : N=2^Module.finrank F V := by
    change Fintype.card (Module.Dual F V)=_
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card,Subspace.dual_finrank_eq]
  let D : Finset G := {0,f}
  have hD : D.card=2 := Finset.card_pair (Ne.symm hf)
  have hDsub : D ⊆ Finset.univ := Finset.subset_univ _
  have hd (g : G) (hg : g∈D) : (fiberSet S g (g x)).card=S.card := by
    rcases Finset.mem_insert.mp hg with rfl|hg
    · have he : fiberSet S (0 : V →ₗ[F] F) ((0 : V →ₗ[F] F) x) = S := by ext y; simp [mem_fiberSet,LinearMap.zero_apply]
      rw [he]
    · have he := Finset.mem_singleton.mp hg
      subst g
      congr 1
      ext y
      exact ⟨fun h => (mem_fiberSet.mp h).1,fun h => mem_fiberSet.mpr ⟨h,hconst y h⟩⟩
  have hsumG : ∑ g : G, 2*(fiberSet S g (g x)).card = (N+2)*S.card := by
    rw [← Finset.sum_sdiff hDsub]
    have hDsum : ∑ g ∈ D, 2*(fiberSet S g (g x)).card = D.card*(2*S.card) := by
      rw [Finset.sum_congr rfl (fun g hg => by rw [hd g hg]),Finset.sum_const,nsmul_eq_mul]
      simp
    have hOther : ∑ g ∈ (Finset.univ\D : Finset G), 2*(fiberSet S g (g x)).card = (N-2)*S.card := by
      calc
        _ = ∑ g ∈ (Finset.univ\D : Finset G), S.card := by
          apply Finset.sum_congr rfl
          intro g hg
          have hn : g∉D := (Finset.mem_sdiff.mp hg).2
          exact hbal g (fun h => hn (by simp [D,h])) (fun h => hn (by simp [D,h]))
        _ = (N-2)*S.card := by
          rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hDsub,Finset.card_univ,hD]
          simp [N]
    rw [hOther,hDsum,hD]
    have h₂ : 2≤N := by simpa [N,hD] using Finset.card_le_card hDsub
    rw [← Nat.mul_assoc,← Nat.add_mul]
    congr 1
    omega
  have hsumY : ∑ y ∈ S, 2*((Finset.univ : Finset G).filter (fun g => g y=g x)).card = (S.card+1)*N := by
    have hxsub : ({x} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hx
    rw [← Finset.sum_sdiff hxsub]
    have he : ∑ y ∈ S\{x}, 2*((Finset.univ : Finset G).filter (fun g => g y=g x)).card = (S.card-1)*N := by
      calc
        _ = ∑ y ∈ S\{x}, N := by
          apply Finset.sum_congr rfl
          intro y hy
          have hyx : y≠x := by simpa using (Finset.mem_sdiff.mp hy).2
          have hh := dual_zero_half (y-x) (sub_ne_zero.mpr hyx)
          simpa only [map_sub,sub_eq_zero] using hh
        _ = (S.card-1)*N := by
          rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hxsub,Finset.card_singleton]
          simp
    rw [he,Finset.sum_singleton]
    simp only [Finset.filter_true,Finset.card_univ]
    change (S.card-1)*N+2*N=(S.card+1)*N
    rw [← Nat.add_mul]
    congr 1
    have hh := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have hswap : (∑ g : G, 2*(fiberSet S g (g x)).card) =
      ∑ y ∈ S, 2*((Finset.univ : Finset G).filter (fun g => g y=g x)).card := by
    have ha (g : G) : (fiberSet S g (g x)).card = ∑ y ∈ S, (if g y=g x then 1 else 0 : ℕ) := by
      simpa only [fiberSet,Nat.cast_id] using (Finset.sum_boole (R:=ℕ) (fun y => g y=g x) S).symm
    have hb (y : V) : ((Finset.univ : Finset G).filter (fun g => g y=g x)).card =
        ∑ g : G, (if g y=g x then 1 else 0 : ℕ) := by
      simpa only [Nat.cast_id] using (Finset.sum_boole (R:=ℕ) (fun g : G => g y=g x) Finset.univ).symm
    simp_rw [ha,hb,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsumG,hsumY] at hswap
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm N S.card,one_mul] at hswap
  omega

/-- Over the binary field, an independent functional remains nonzero on
 the kernel of the first functional. -/
theorem independent_restriction (f g : V →ₗ[F] F) (hf : f≠0) (hg : g≠0) (hgf : g≠f) :
    g.comp f.ker.subtype ≠ 0 := by
  intro h
  obtain ⟨v,hv⟩ : ∃ v, f v≠0 := by
    by_contra! H
    exact hf (LinearMap.ext H)
  have hv1 : f v=1 := ((by decide : ∀ x : F, x=0 ∨ x=1) (f v)).resolve_left hv
  have H (x : V) : g x = f x * g v := by
    let z : f.ker := ⟨x-(f x) • v,by rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,hv1,mul_one,sub_self]⟩
    have hh := LinearMap.congr_fun h z
    change g (x-(f x) • v)=0 at hh
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
  rcases (by decide : ∀ x : F, x=0 ∨ x=1) (g v) with he|he
  · apply hg
    exact LinearMap.ext (fun x => by simp [H x,he])
  · apply hgf
    exact LinearMap.ext (fun x => by simp [H x,he])

/-- The double fiber is the nested subspace restriction, via translation
 to a member of the double fiber. -/
theorem joint_fiber_card (S : Finset V) (b : V) (f g : V →ₗ[F] F) [Fintype f.ker] :
    (subFiber (subFiber S b f.ker) (0:f.ker) (g.comp f.ker.subtype).ker).card =
      (fiberSet (fiberSet S f (f b)) g (g b)).card := by
  classical
  rw [fiber_card]
  let T := fiberSet (subFiber S b f.ker) (g.comp f.ker.subtype) 0
  have hmap : T.image (fun u : f.ker => b+(u:V)) = fiberSet (fiberSet S f (f b)) g (g b) := by
    ext y
    rw [Finset.mem_image,mem_fiberSet,mem_fiberSet]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hh := mem_fiberSet.mp hu
      refine ⟨⟨mem_subFiber.mp hh.1,?_⟩,?_⟩
      · rw [map_add,LinearMap.mem_ker.mp u.property,add_zero]
      · have he : g (u:V)=0 := hh.2
        rw [map_add,he,add_zero]
    · rintro ⟨⟨hy,hf⟩,hg⟩
      let u : f.ker := ⟨y-b,by rw [LinearMap.mem_ker,map_sub,hf,sub_self]⟩
      have he : b+(u:V)=y := by change b+(y-b)=y; abel
      refine ⟨u,mem_fiberSet.mpr ⟨mem_subFiber.mpr (he.symm ▸ hy),?_⟩,he⟩
      change g (y-b)=0
      rw [map_sub,hg,sub_self]
  rw [map_zero,←hmap,Finset.card_image_of_injective _ (fun a b h => Subtype.ext (add_left_cancel h))]

/-- A single cut of the entire set decomposes into the matching halves of
 the two sides of another functional. -/
theorem cross_card (S : Finset V) (f g : V →ₗ[F] F) (c d : F) :
    (fiberSet S g d).card = (fiberSet (fiberSet S f c) g d).card +
      (fiberSet (fiberSet S f (c+1)) g d).card := by
  classical
  have hd : Disjoint (fiberSet (fiberSet S f c) g d) (fiberSet (fiberSet S f (c+1)) g d) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have h1 := (mem_fiberSet.mp (mem_fiberSet.mp hy).1).2
    have h2 := (mem_fiberSet.mp (mem_fiberSet.mp hy').1).2
    exact (by decide : ∀ c : F, c≠c+1) c (h1.symm.trans h2)
  have hu : fiberSet S g d = fiberSet (fiberSet S f c) g d ∪ fiberSet (fiberSet S f (c+1)) g d := by
    ext y
    simp only [mem_fiberSet,Finset.mem_union]
    constructor
    · rintro ⟨hy,hg⟩
      rcases (by decide : ∀ a c : F, a=c ∨ a=c+1) (f y) c with h|h
      · exact Or.inl ⟨⟨hy,h⟩,hg⟩
      · exact Or.inr ⟨⟨hy,h⟩,hg⟩
    · rintro (⟨⟨hy,_⟩,hg⟩|⟨⟨hy,_⟩,hg⟩) <;> exact ⟨hy,hg⟩
  rw [hu,Finset.card_union_of_disjoint hd]

/-- The crossed cut `g+f` pairs the opposite half on the second f-side. -/
theorem crossed_card (S : Finset V) (f g : V →ₗ[F] F) (c d : F) :
    (fiberSet S (g+f) (d+c)).card = (fiberSet (fiberSet S f c) g d).card +
      (fiberSet (fiberSet S f (c+1)) g (d+1)).card := by
  classical
  rw [cross_card S f (g+f) c (d+c)]
  have h₀ : fiberSet (fiberSet S f c) (g+f) (d+c) = fiberSet (fiberSet S f c) g d := by
    ext y
    simp only [mem_fiberSet,LinearMap.add_apply]
    constructor <;> rintro ⟨⟨hy,hf⟩,h⟩ <;> refine ⟨⟨hy,hf⟩,?_⟩
    · rwa [hf,add_left_inj] at h
    · rw [hf,h]
  have h₁ : fiberSet (fiberSet S f (c+1)) (g+f) (d+c) = fiberSet (fiberSet S f (c+1)) g (d+1) := by
    ext y
    simp only [mem_fiberSet,LinearMap.add_apply]
    constructor <;> rintro ⟨⟨hy,hf⟩,h⟩ <;> refine ⟨⟨hy,hf⟩,?_⟩
    · rw [hf] at h
      exact (by decide : ∀ a b c : F, a+(c+1)=b+c → a=b+1) _ _ _ h
    · rw [hf]
      exact (by decide : ∀ a b c : F, a=b+1 → a+(c+1)=b+c) _ _ _ h
  rw [h₀,h₁]

/-- All nonzero avoider sizes below 4·2^(n-k) have power-of-two deficit. -/
theorem low_spectrum_aux (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module F V] [Fintype V],
      Module.finrank F V=n → ∀ (k : ℕ), 1≤k → k≤n →
      ∀ (S : Finset V), S.Nonempty → IsAvoider k S →
      S.card < 4*2^(n-k) → TwoPower (4*2^(n-k)-S.card) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn k hk hkn S hS ha hsmall
    classical
    let r := 2^(n-k)
    let D := 4*r-S.card
    change S.card<4*r at hsmall
    change TwoPower D
    by_contra hD
    have hDpos : 0<D := Nat.sub_pos_of_lt hsmall
    have hDsum : S.card+D=4*r := Nat.add_sub_of_le hsmall.le
    have hmin0 : 2*r≤S.card := by
      have hh := card_lower_bound (V:=V) (k:=k) (by rw [←hn] at hkn; exact hkn) hS ha
      change 2^(Module.finrank F V-k+1)≤S.card at hh
      rw [hn,pow_succ,mul_comm] at hh
      exact hh
    have h3 : 3*r≤S.card := by
      by_contra! H
      have hs := strict_gap_card_aux n V hn k hk hkn S hS ha H
      change S.card=2^(n-k+1) at hs
      have he : S.card=2*r := by rw [hs,pow_succ,mul_comm]
      apply hD
      refine ⟨n-k+1,?_⟩
      rw [pow_succ,mul_comm]
      change D=2*r
      omega
    have hk2 : 2≤k := by
      by_contra! H
      have h1 : k=1 := by omega
      have hcv := Finset.card_le_univ S
      rw [Module.card_eq_pow_finrank (K:=F),ZMod.card,hn] at hcv
      have he : n=n-k+1 := by omega
      rw [he,pow_succ,mul_comm] at hcv
      change S.card≤2*r at hcv
      have hr : 0<r := by dsimp [r]; positivity
      omega
    have hk2n : k+2≤n := by
      by_contra! H
      have hle : n-k≤1 := by omega
      have hr : r≤2 := by
        change 2^(n-k)≤2
        exact Nat.pow_le_pow_right (by decide) hle
      have hh : D≤2 := by omega
      have hcase : D=1 ∨ D=2 := by omega
      apply hD
      rcases hcase with he|he
      · exact ⟨0,by simpa using he⟩
      · exact ⟨1,by simpa using he⟩
    have Hdim (g : V →ₗ[F] F) (hg : g≠0) : Module.finrank F g.ker=n-1 := by
      have hh := finrank_ker_one g hg
      omega
    have hr₁ : 2*r=4*2^(n-1-k) := by
      have he : n-k=n-1-k+1 := by omega
      change 2*2^(n-k)=_
      rw [he,pow_succ]
      omega
    have hr₂ : r=4*2^(n-2-k) := by
      have he : n-k=n-2-k+2 := by omega
      change 2^(n-k)=_
      rw [he,pow_succ,pow_succ]
      omega
    by_cases hcont : ∃ (g : V →ₗ[F] F), g≠0 ∧ ∃ b∈S, ∀ y∈S, g y=g b
    · obtain ⟨g,hg,b,hb,hcontain⟩ := hcont
      letI : Fintype g.ker := Fintype.ofFinite _
      let T := subFiber S b g.ker
      have hT : T.Nonempty := ⟨0,mem_subFiber.mpr (by simpa using hb)⟩
      have hkred : k-1+1=k := by omega
      have hTa : IsAvoider (k-1) T := by
        apply contained_avoider (S:=S) (k:=k-1) _ b g hg hcontain
        rwa [hkred]
      have hTc : T.card=S.card := by
        change (subFiber S b g.ker).card=S.card
        rw [fiber_card]
        congr 1
        ext y
        exact ⟨fun h => (mem_fiberSet.mp h).1,fun h => mem_fiberSet.mpr ⟨h,hcontain y h⟩⟩
      have he : n-1-(k-1)=n-k := by omega
      have hTs : T.card<4*2^(n-1-(k-1)) := by rw [hTc,he]; exact hsmall
      have hh := ih (n-1) (by omega) g.ker (Hdim g hg) (k-1) (by omega) (by omega) T hT hTa hTs
      rw [hTc,he] at hh
      exact hD hh
    · have hnon (g : V →ₗ[F] F) (hg : g≠0) (c : F) : (fiberSet S g c).Nonempty :=
        nonempty_fiber_of_spanning hS hcont g hg c
      have low_side (g : V →ₗ[F] F) (hg : g≠0) (c : F) (hs : (fiberSet S g c).card<2*r) :
          TwoPower (2*r-(fiberSet S g c).card) := by
        obtain ⟨b,hb⟩ := hnon g hg c
        have hb' := mem_fiberSet.mp hb
        letI : Fintype g.ker := Fintype.ofFinite _
        let T := subFiber S b g.ker
        have hT : T.Nonempty := ⟨0,mem_subFiber.mpr (by simpa using hb'.1)⟩
        have hTc : T.card=(fiberSet S g c).card := by
          change (subFiber S b g.ker).card=_
          rw [fiber_card,hb'.2]
        have hTs : T.card<4*2^(n-1-k) := by rw [hTc,←hr₁]; exact hs
        have hh := ih (n-1) (by omega) g.ker (Hdim g hg) k hk (by omega) T hT (restrict_avoider ha b g.ker) hTs
        rwa [hTc,←hr₁] at hh
      have htop : (⊤ : Submodule F V)≠⊥ := by
        intro h
        have he := congrArg (fun W : Submodule F V => Module.finrank F W) h
        rw [finrank_top,finrank_bot,hn] at he
        omega
      obtain ⟨v,_,hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
      obtain ⟨p,_,hpv⟩ := functional_separates (⊥ : Submodule F V) (by simpa using hv)
      have hp : p≠0 := by intro h; exact hpv (by simp [h])
      have hex : ∃ a : ℕ, ∃ (g : V →ₗ[F] F), g≠0 ∧ ∃ c : F, (fiberSet S g c).card=a :=
        ⟨(fiberSet S p 0).card,p,hp,0,rfl⟩
      let a := Nat.find hex
      obtain ⟨f,hf,c,hac⟩ := Nat.find_spec hex
      have hmin (g : V →ₗ[F] F) (hg : g≠0) (d : F) : a≤(fiberSet S g d).card :=
        Nat.find_min' hex ⟨g,hg,d,rfl⟩
      let B := fiberSet S f c
      let C := fiberSet S f (c+1)
      let b := C.card
      have hab : a+b=S.card := by
        have hh := fiber_card_partition S f c
        change B.card+C.card=S.card at hh
        rw [hac] at hh
        exact hh
      have hleab : a≤b := hmin f hf (c+1)
      have ha2 : a<2*r := by omega
      let P := 2*r-a
      have hP : TwoPower P := by
        have hh := low_side f hf c (by rw [hac]; exact ha2)
        rw [hac] at hh
        exact hh
      have hPsum : a+P=2*r := Nat.add_sub_of_le ha2.le
      obtain ⟨w,hw⟩ := hnon f hf c
      have hw' := mem_fiberSet.mp hw
      have hbal (g : V →ₗ[F] F) (hg : g≠0) (hgf : g≠f) :
          2*(fiberSet B g (g w)).card=B.card := by
        let d : F := if (fiberSet B g 0).card≤(fiberSet B g 1).card then 0 else 1
        let x := (fiberSet B g d).card
        let y₀ := (fiberSet C g d).card
        let y₁ := (fiberSet C g (d+1)).card
        have hx : 2*x≤a := by
          have hh := fiber_card_partition B g 0
          simp only [zero_add] at hh
          change B.card=a at hac
          rw [hac] at hh
          dsimp [x,d]
          split <;> omega
        have hxx : x<r := by omega
        have hxform : ∃ Q, TwoPower Q ∧ x+Q=r := by
          by_cases hzero : x=0
          · exact ⟨r,⟨n-k,rfl⟩,by simp [hzero]⟩
          · have hnempty : (fiberSet B g d).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
            obtain ⟨z,hz⟩ := hnempty
            have hz' := mem_fiberSet.mp hz
            have hz'' := mem_fiberSet.mp hz'.1
            let H := f.ker
            letI : Fintype H := Fintype.ofFinite _
            let G := g.comp H.subtype
            let T₁ := subFiber S z H
            letI : Fintype G.ker := Fintype.ofFinite _
            let T₂ := subFiber T₁ (0:H) G.ker
            have hG : G≠0 := independent_restriction f g hf hg hgf
            have hGdim : Module.finrank F G.ker=n-2 := by
              have hh := finrank_ker_one G hG
              have hH := Hdim f hf
              change Module.finrank F G.ker+1=Module.finrank F f.ker at hh
              omega
            have hT₁ : 0∈T₁ := mem_subFiber.mpr (by simpa using hz''.1)
            have hT₂ : T₂.Nonempty := ⟨0,mem_subFiber.mpr (by simpa using hT₁)⟩
            have hT₂a : IsAvoider k T₂ := restrict_avoider (restrict_avoider ha z H) (0:H) G.ker
            have hT₂c : T₂.card=x := by
              change (subFiber (subFiber S z f.ker) (0:f.ker) (g.comp f.ker.subtype).ker).card = _
              rw [joint_fiber_card,hz''.2,hz'.2]
            have hT₂s : T₂.card<4*2^(n-2-k) := by rw [hT₂c,←hr₂]; exact hxx
            have hh := ih (n-2) (by omega) G.ker hGdim k hk (by omega) T₂ hT₂ hT₂a hT₂s
            rw [hT₂c,←hr₂] at hh
            exact ⟨r-x,hh,Nat.add_sub_of_le hxx.le⟩
        have hy : y₀+y₁=b := fiber_card_partition C g d
        have hcross₀ : (fiberSet S g d).card=x+y₀ := cross_card S f g c d
        have hcross₁ : (fiberSet S (g+f) (d+c)).card=x+y₁ := crossed_card S f g c d
        have hgf' : g+f≠0 := by
          intro hh
          apply hgf
          apply LinearMap.ext
          intro z
          have he := LinearMap.congr_fun hh z
          change g z+f z=0 at he
          exact (by decide : ∀ a b : F, a+b=0 → a=b) _ _ he
        have hlo₀ : a≤x+y₀ := by rw [←hcross₀]; exact hmin g hg d
        have hlo₁ : a≤x+y₁ := by rw [←hcross₁]; exact hmin (g+f) hgf' (d+c)
        have hs₀ (hs : x+y₀<2*r) : TwoPower (2*r-(x+y₀)) := by
          rw [←hcross₀] at hs ⊢
          exact low_side g hg d hs
        have hs₁ (hs : x+y₁<2*r) : TwoPower (2*r-(x+y₁)) := by
          rw [←hcross₁] at hs ⊢
          exact low_side (g+f) hgf' (d+c) hs
        have hxx' := paired_cut_balance hPsum (by omega : a+b+D=4*r) hP hD hDpos hx hxform hy hlo₀ hlo₁ hs₀ hs₁
        have hpart := fiber_card_partition B g d
        change x+(fiberSet B g (d+1)).card=B.card at hpart
        change B.card=a at hac
        rw [hac] at hpart ⊢
        rcases (by decide : ∀ z d : F, z=d ∨ z=d+1) (g w) d with he|he
        · rw [he]; exact hxx'
        · rw [he]; omega
      have hwhole := balanced_hyperplane_card f hf w hw (fun y hy => (mem_fiberSet.mp hy).2.trans hw'.2.symm) hbal
      change 2*B.card=2^Module.finrank F V at hwhole
      rw [hac,hn] at hwhole
      have hspace : 4*r≤2^n := by
        change 4*2^(n-k)≤2^n
        rw [show 4*2^(n-k)=2^(n-k+2) by rw [pow_succ,pow_succ]; omega]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- The complete low-size spectrum, including the necessary exponent bound
 and sufficiency from nested affine-flat differences. -/
theorem low_spectrum {k : ℕ} (hk : 2≤k) (hkn : k≤Module.finrank F V) (m : ℕ)
    (hm : 0<m) (hupper : m<2^(Module.finrank F V-k+2)) :
    (∃ S : Finset V, S.Nonempty ∧ IsAvoider k S ∧ S.card=m) ↔
      ∃ j : ℕ, j≤Module.finrank F V-k+1 ∧ m=2^(Module.finrank F V-k+2)-2^j := by
  have hpow : 2^(Module.finrank F V-k+2)=4*2^(Module.finrank F V-k) := by rw [pow_succ,pow_succ]; omega
  constructor
  · rintro ⟨S,hS,ha,rfl⟩
    rw [hpow] at hupper ⊢
    obtain ⟨j,hj⟩ := low_spectrum_aux (Module.finrank F V) V rfl k (by omega) hkn S hS ha hupper
    have hmin := card_lower_bound hkn hS ha
    change 2^(Module.finrank F V-k+1)≤S.card at hmin
    have hp : 2^j≤2^(Module.finrank F V-k+1) := by
      rw [pow_succ,mul_comm] at hmin ⊢
      omega
    have hj' : j≤Module.finrank F V-k+1 := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp hp
    exact ⟨j,hj',by omega⟩
  · rintro ⟨j,hj,hmj⟩
    obtain ⟨S,hS,ha,hcard⟩ := exists_avoider_of_difference_size hk hkn hj
    exact ⟨S,hS,ha,hcard.trans hmj.symm⟩


end DiscreteGeometry.AffineAvoiders
