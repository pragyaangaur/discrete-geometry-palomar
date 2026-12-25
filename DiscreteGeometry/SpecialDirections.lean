module

public import DiscreteGeometry.SpecialDirectionProfiles
open scoped BigOperators
@[expose] public section

namespace DiscreteGeometry.SpecialDirections
local instance primeThirteenFact : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev Point := K × K
abbrev Dir := Option K

def form (d : Dir) (p : Point) : K :=
  match d with
  | none => p.1
  | some m => p.2-m*p.1

theorem form_add (d : Dir) (p q : Point) : form d (p+q)=form d p+form d q := by
  cases d <;> simp [form]; ring

theorem form_smul (d : Dir) (a : K) (p : Point) : form d (a • p)=a*form d p := by
  cases d <;> simp [form]; ring

theorem form_surjective (d : Dir) : Function.Surjective (form d) := by
  intro b
  cases d with
  | none => exact ⟨(b,0),rfl⟩
  | some m => exact ⟨(0,b),by simp [form]⟩

def counts (S : Finset Point) (d : Dir) (b : K) : ℕ :=
  (S.filter (fun p => form d p=b)).card

def profile (S : Finset Point) (d : Dir) (b : K) : K :=
  counts S d b

def special (S : Finset Point) (n : ℕ) : Finset Dir :=
  Finset.univ.filter (fun d => ¬ ∀ b : K, counts S d b=n)

def NotParallelUnion (S : Finset Point) : Prop :=
  ∀ d : Dir, ∃ b : K, counts S d b≠0 ∧ counts S d b≠13

theorem counts_le (S : Finset Point) (d : Dir) (b : K) : counts S d b≤13 := by
  cases d with
  | none =>
    have hi : Set.InjOn Prod.snd (↑(S.filter (fun p => form none p=b)) : Set Point) := by
      intro x hx y hy he
      have h₁ : x.1=b := (Finset.mem_filter.mp hx).2
      have h₂ : y.1=b := (Finset.mem_filter.mp hy).2
      exact Prod.ext (h₁.trans h₂.symm) he
    have hc := Finset.card_image_of_injOn hi
    have hle := Finset.card_le_card (Finset.subset_univ ((S.filter (fun p => form none p=b)).image Prod.snd))
    rw [hc,Finset.card_univ,ZMod.card] at hle
    exact hle
  | some m =>
    have hi : Set.InjOn Prod.fst (↑(S.filter (fun p => form (some m) p=b)) : Set Point) := by
      intro x hx y hy he
      have h₁ : x.2-m*x.1=b := (Finset.mem_filter.mp hx).2
      have h₂ : y.2-m*y.1=b := (Finset.mem_filter.mp hy).2
      exact Prod.ext he (by rw [he] at h₁; linear_combination h₁-h₂)
    have hc := Finset.card_image_of_injOn hi
    have hle := Finset.card_le_card (Finset.subset_univ ((S.filter (fun p => form (some m) p=b)).image Prod.fst))
    rw [hc,Finset.card_univ,ZMod.card] at hle
    exact hle

theorem counts_sum (S : Finset Point) (d : Dir) : ∑ b : K, counts S d b = S.card := by
  unfold counts
  rw [← Finset.card_biUnion]
  · congr
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_filter]
    exact ⟨fun ⟨b,hx,_⟩ => hx,fun hx => ⟨form d x,hx,rfl⟩⟩
  · intro b _ b' _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

theorem equal_form_dirs (p q : Point) (h : p≠q) :
    (Finset.univ.filter (fun d : Dir => form d p=form d q)).card=1 := by
  by_cases hx : p.1=q.1
  · have hy : p.2≠q.2 := fun he => h (Prod.ext hx he)
    have he : Finset.univ.filter (fun d : Dir => form d p=form d q) = {none} := by
      ext d
      cases d with
      | none => simp [form,hx]
      | some m =>
        simp [form,hx,hy]
    rw [he,Finset.card_singleton]
  · let m := (p.2-q.2)/(p.1-q.1)
    have he : Finset.univ.filter (fun d : Dir => form d p=form d q) = {some m} := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      cases d with
      | none => simp [form,hx]
      | some k =>
        simp only [Option.some.injEq,form]
        have hz : p.1-q.1≠0 := sub_ne_zero.mpr hx
        constructor
        · intro hh
          apply (eq_div_iff hz).mpr
          linear_combination -hh
        · rintro rfl
          have hm : m*(p.1-q.1)=p.2-q.2 := div_mul_cancel₀ _ hz
          linear_combination -hm
    rw [he,Finset.card_singleton]

theorem count_as_sum (S : Finset Point) (d : Dir) (b : K) :
    counts S d b = ∑ p∈S, if form d p=b then 1 else 0 := by
  rw [counts,Finset.card_filter]

theorem reconstruction (S : Finset Point) (p : Point) :
    (∑ d : Dir, counts S d (form d p)) = S.card + 13*(if p∈S then 1 else 0) := by
  simp only [count_as_sum]
  rw [Finset.sum_comm]
  have he (q : Point) : (∑ d : Dir, if form d q=form d p then 1 else 0) =
      1+13*(if q=p then 1 else 0) := by
    by_cases hq : q=p
    · subst q; simp [Fintype.card_option,ZMod.card]
    · simp only [hq,ite_false,mul_zero,add_zero]
      rw [← Finset.card_filter,equal_form_dirs q p hq]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Finset.sum_ite_eq']
  simp

theorem special_split (S : Finset Point) (n : ℕ) (p : Point) :
    (∑ d∈special S n, counts S d (form d p)) + (14-(special S n).card)*n =
      S.card + 13*(if p∈S then 1 else 0) := by
  have h := reconstruction S p
  have hsum : (∑ d∈Finset.univ\special S n, counts S d (form d p)) =
      (14-(special S n).card)*n := by
    rw [Finset.sum_congr rfl (g := fun _ => n)]
    · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ,Fintype.card_option,ZMod.card]
      norm_num
    · intro d hd
      have hds := (Finset.mem_sdiff.mp hd).2
      have hn : ∀ b, counts S d b=n := by simpa [special] using hds
      exact hn _
  have hd : Disjoint (special S n) (Finset.univ\special S n) := Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
  rw [← hsum,← Finset.sum_union hd,
    Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  exact h

theorem special_card_ge_two (S : Finset Point) (n : ℕ) (hn : n=2∨n=3)
    (hcard : S.card=13*n) (hpar : NotParallelUnion S) :
    2≤(special S n).card := by
  by_contra! hh
  by_cases he : (special S n).card=0
  · have h := special_split S n (0:Point)
    rw [hcard,he,Finset.card_eq_zero.mp he] at h
    rcases hn with rfl|rfl <;> simp at h <;> split at h <;> omega
  · have h1 : (special S n).card=1 := by omega
    obtain ⟨d,hd⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b,hb0,hb13⟩ := hpar d
    obtain ⟨p,rfl⟩ := form_surjective d b
    have h := special_split S n p
    rw [hcard,h1,hd,Finset.sum_singleton] at h
    by_cases hp : p∈S <;> simp [hp] at h <;> omega

theorem special_profile_nonconstant (S : Finset Point) (n : ℕ) (_hn : n=2∨n=3)
    (hcard : S.card=13*n) (hpar : NotParallelUnion S) (d : Dir) (hd : d∈special S n) :
    ¬ ∃ a : K, ∀ b : K, profile S d b=a := by
  rintro ⟨a,ha⟩
  have hval (b : K) : counts S d b % 13=a.val := by
    have h := congrArg ZMod.val (ha b)
    simpa [profile,ZMod.val_natCast] using h
  by_cases hz : a=0
  · obtain ⟨b,hb0,hb13⟩ := hpar d
    have hb := counts_le S d b
    have hv := hval b
    simp [hz] at hv
    omega
  · have ha0 : a.val>0 := by
      by_contra! h
      apply hz
      exact (ZMod.val_eq_zero a).mp (by omega)
    have hcnt (b : K) : counts S d b=a.val := by
      have h := counts_le S d b
      have he := hval b
      omega
    have hs : 13*a.val=13*n := by
      simpa [hcnt,ZMod.card,hcard] using counts_sum S d
    have he : a.val=n := by omega
    exact (Finset.mem_filter.mp hd).2 (fun b => (hcnt b).trans he)

def stepVec (d e : Dir) : Point :=
  match d,e with
  | none,none => 0
  | none,some m => (1,m)
  | some _,none => (0,1)
  | some m,some t => (1/(t-m),t/(t-m))

theorem stepVec_forms {d e : Dir} (h : d≠e) :
    form d (stepVec d e)=1 ∧ form e (stepVec d e)=0 := by
  cases d <;> cases e <;> simp [stepVec,form] at *
  rename_i m t
  have hz : t-m≠0 := sub_ne_zero.mpr (Ne.symm h)
  constructor <;> field_simp <;> ring

section Delta
variable {A : Type*} [AddCommGroup A]

def delta (v : A) : (A→K) →ₗ[K] (A→K) where
  toFun f x := f (x+v)-f x
  map_add' f g := by funext x; simp; ring
  map_smul' a f := by funext x; simp; ring

def deltaList : List A → (A→K) →ₗ[K] (A→K)
  | [] => LinearMap.id
  | v::vs => (delta v).comp (deltaList vs)

theorem deltaList_zero (vs : List A) (h : 0∈vs) (f : A→K) :
    deltaList vs f=0 := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    simp only [List.mem_cons] at h
    rcases h with h|h
    · subst v; funext x; simp [deltaList,delta]
    · simp [deltaList,ih h]

theorem deltaList_const (vs : List A) (h : vs≠[]) (c : K) :
    deltaList vs (fun _ => c)=0 := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    by_cases he : vs=[]
    · subst vs; funext x; simp [deltaList,delta]
    · simp [deltaList,ih he]

end Delta

theorem deltaList_form (d : Dir) (vs : List Point) (f : K→K) :
    deltaList vs (fun p => f (form d p)) = fun p => deltaList (vs.map (form d)) f (form d p) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext p
    simp only [deltaList,List.map_cons,LinearMap.comp_apply,delta]
    change deltaList vs (fun q => f (form d q)) (p+v) -
      deltaList vs (fun q => f (form d q)) p =
      deltaList (vs.map (form d)) f (form d p+form d v) -
      deltaList (vs.map (form d)) f (form d p)
    rw [ih]
    simp only [form_add]

def deltaPow (n : ℕ) (f : K→K) : K→K :=
  deltaList (List.replicate n (1:K)) f

theorem deltaPow_succ (n : ℕ) (f : K→K) :
    deltaPow (n+1) f=delta 1 (deltaPow n f) := rfl

theorem deltaPow_extend (n m : ℕ) (h : n ≤ m) (f : K→K) (hz : deltaPow n f=0) :
    deltaPow m f=0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction t with
  | zero => simpa using hz
  | succ t ih => rw [Nat.add_succ,deltaPow_succ,ih,map_zero]

theorem profile_delta (S : Finset Point) (n : ℕ) (hcard : S.card=13*n)
    (ht : 2≤(special S n).card) (d : Dir) (hd : d∈special S n) :
    deltaPow ((special S n).card-1) (profile S d)=0 := by
  classical
  let T := special S n
  let E := T.erase d
  let vs := E.toList.map (stepVec d)
  have hvs : vs≠[] := by
    intro he
    have hlen : (T.erase d).card=0 := by
      have h := congrArg List.length he
      simpa [vs,E] using h
    rw [Finset.card_erase_of_mem hd] at hlen
    omega
  have hsum : (∑ e∈T, (fun p => profile S e (form e p))) =
      fun _ => -((14-T.card:ℕ):K)*(n:K) := by
    funext p
    have h := special_split S n p
    have hzero : ((S.card+13*(if p∈S then 1 else 0):ℕ):K)=0 := by
      rw [hcard]
      push_cast
      have he : (13:K)=0 := by decide
      simp [he]
    have hc := congrArg (fun z : ℕ => (z:K)) h
    rw [hzero] at hc
    push_cast at hc
    simp only [Finset.sum_apply,profile]
    change (∑ e∈T, (counts S e (form e p):K)) + ((14-T.card:ℕ):K)*(n:K)=0 at hc
    linear_combination hc
  have hD : (∑ e∈T, deltaList vs (fun p => profile S e (form e p)))=0 := by
    rw [← map_sum,hsum,deltaList_const vs hvs]
  have hkill (e : Dir) (he : e∈T) (hne : e≠d) :
      deltaList vs (fun p => profile S e (form e p))=0 := by
    rw [deltaList_form]
    have hz : (0:K) ∈ vs.map (form e) := by
      apply List.mem_map.mpr
      refine ⟨stepVec d e,?_ ,(stepVec_forms hne.symm).2⟩
      exact List.mem_map.mpr ⟨e,by simpa [E] using Finset.mem_erase.mpr ⟨hne,he⟩,rfl⟩
    rw [deltaList_zero _ hz]
    rfl
  rw [Finset.sum_eq_single d] at hD
  · rw [deltaList_form] at hD
    have hmap : vs.map (form d) = List.replicate (T.card-1) 1 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨?_,?_⟩
      · simp [vs,E]
        exact Finset.card_erase_of_mem (show d∈T from hd)
      · intro z hz
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
        have hne := (Finset.mem_erase.mp (show e∈E by simpa using he)).1
        exact (stepVec_forms hne.symm).1
    rw [hmap] at hD
    funext t
    obtain ⟨p,rfl⟩ := form_surjective d t
    exact congrFun hD p
  · exact hkill
  · intro hn; exact (hn hd).elim



theorem delta_four (f : K→K) (t : K) :
    deltaPow 4 f t = f (t+4)-4*f (t+3)+6*f (t+2)-4*f (t+1)+f t := by
  simp [deltaPow,deltaList,delta,add_assoc]
  ring

theorem delta_five (f : K→K) (t : K) :
    deltaPow 5 f t = f (t+5)-5*f (t+4)+10*f (t+3)-10*f (t+2)+5*f (t+1)-f t := by
  simp [deltaPow,deltaList,delta,add_assoc]
  ring

theorem delta_five_poly4 (a b c d e : K) : deltaPow 5 (poly4 a b c d e)=0 := by
  funext t
  rw [delta_five]
  simp only [poly4,Pi.zero_apply]
  ring

theorem delta_four_poly4 (a b c d e t : K) : deltaPow 4 (poly4 a b c d e) t=24*e := by
  rw [delta_four]
  simp only [poly4]
  ring

theorem delta5_next (f : K→K) (t : K) (h : deltaPow 5 f=0)
    (h0 : f t=0) (h1 : f (t+1)=0) (h2 : f (t+2)=0) (h3 : f (t+3)=0)
    (h4 : f (t+4)=0) : f (t+5)=0 := by
  have he := congrFun h t
  rw [delta_five] at he
  simpa [h0,h1,h2,h3,h4] using he

theorem delta5_zero (f : K→K) (h : deltaPow 5 f=0)
    (h0 : f 0=0) (h1 : f 1=0) (h2 : f 2=0) (h3 : f 3=0) (h4 : f 4=0) : f=0 := by
  have h5 : f 5=0 := delta5_next f 0 h h0 h1 h2 h3 h4
  have h6 : f 6=0 := delta5_next f 1 h h1 h2 h3 h4 h5
  have h7 : f 7=0 := delta5_next f 2 h h2 h3 h4 h5 h6
  have h8 : f 8=0 := delta5_next f 3 h h3 h4 h5 h6 h7
  have h9 : f 9=0 := delta5_next f 4 h h4 h5 h6 h7 h8
  have h10 : f 10=0 := delta5_next f 5 h h5 h6 h7 h8 h9
  have h11 : f 11=0 := delta5_next f 6 h h6 h7 h8 h9 h10
  have h12 : f 12=0 := delta5_next f 7 h h7 h8 h9 h10 h11
  funext t
  fin_cases t <;> assumption

def vandermonde : Matrix (Fin 5) (Fin 5) K := fun i j => (i.val:K)^j.val

def invVandermonde : Matrix (Fin 5) (Fin 5) K :=
  ![![1,0,0,0,0],![12,4,10,10,3],![2,0,8,2,1],![5,8,11,12,3],![6,2,10,2,6]]

theorem vandermonde_inverse : vandermonde*invVandermonde=1 := by decide

theorem poly4_eval_sum (a : Fin 5→K) (t : K) :
    poly4 (a 0) (a 1) (a 2) (a 3) (a 4) t = ∑ j : Fin 5, a j*t^j.val := by
  simp [poly4,Fin.sum_univ_five]

theorem delta5_poly (f : K→K) (h : deltaPow 5 f=0) :
    ∃ a b c d e : K, f=poly4 a b c d e := by
  let u : Fin 5→K := fun i => f (i.val:K)
  let a := invVandermonde.mulVec u
  let g := poly4 (a 0) (a 1) (a 2) (a 3) (a 4)
  have hV : vandermonde.mulVec a=u := by
    dsimp [a]
    rw [Matrix.mulVec_mulVec,vandermonde_inverse,Matrix.one_mulVec]
  have hinit (i : Fin 5) : f (i.val:K)=g (i.val:K) := by
    have hi := congrFun hV i
    change (∑ j : Fin 5, (i.val:K)^j.val*a j) = f (i.val:K) at hi
    rw [show g (i.val:K) = ∑ j : Fin 5,a j*(i.val:K)^j.val from poly4_eval_sum a _]
    simpa [mul_comm] using hi.symm
  have hz : deltaPow 5 (f-g)=0 := by
    change deltaList (List.replicate 5 (1:K)) (f-g)=0
    rw [map_sub]
    change deltaPow 5 f - deltaPow 5 g=0
    rw [h,delta_five_poly4,sub_zero]
  have he : f-g=0 := delta5_zero _ hz
    (sub_eq_zero.mpr (hinit 0)) (sub_eq_zero.mpr (hinit 1)) (sub_eq_zero.mpr (hinit 2))
    (sub_eq_zero.mpr (hinit 3)) (sub_eq_zero.mpr (hinit 4))
  exact ⟨a 0,a 1,a 2,a 3,a 4,sub_eq_zero.mp he⟩

theorem delta4_poly (f : K→K) (h : deltaPow 4 f=0) :
    ∃ a b c d : K, f=poly4 a b c d 0 := by
  obtain ⟨a,b,c,d,e,rfl⟩ := delta5_poly f (deltaPow_extend 4 5 (by decide) f h)
  have he := congrFun h 0
  rw [delta_four_poly4] at he
  have h24 : (24:K)≠0 := by decide
  have he' : e=0 := (mul_eq_zero.mp he).resolve_left h24
  exact ⟨a,b,c,d,by rw [he']⟩



theorem translate_sumVal (f : K→K) (h : K) :
    sumVal (fun t => f (t+h))=sumVal f :=
  Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)

theorem translate_sumSquare (f : K→K) (h : K) :
    sumSquare (fun t => f (t+h))=sumSquare f :=
  Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)


theorem center_cubic (a b c d : K) (hd : d≠0) :
    ∃ h A B : K, (fun t => poly4 a b c d 0 (t+h))=poly4 A B 0 d 0 := by
  let h := -c/(3*d)
  have h3 : (3:K)≠0 := by decide
  have hzero : c+3*d*h=0 := by
    dsimp [h]
    field_simp
    ring
  refine ⟨h,poly4 a b c d 0 h,b+2*c*h+3*d*h^2,?_⟩
  funext t
  simp only [poly4]
  linear_combination (norm := ring_nf) hzero*t^2

theorem center_quartic (a b c d e : K) (he : e≠0) :
    ∃ h A B C : K, (fun t => poly4 a b c d e (t+h))=poly4 A B C 0 e := by
  let h := -d/(4*e)
  have h4 : (4:K)≠0 := by decide
  have hzero : d+4*e*h=0 := by
    dsimp [h]
    field_simp
    ring
  refine ⟨h,poly4 a b c d e h,b+2*c*h+3*d*h^2+4*e*h^3,
    c+3*d*h+6*e*h^2,?_⟩
  funext t
  simp only [poly4]
  linear_combination (norm := ring_nf) hzero*t^3

theorem cubic_profile (f : K→K) (hdelta : deltaPow 4 f=0)
    (hnc : ¬∃ a : K, ∀ t, f t=a) (hs : sumVal f≤39) :
    sumVal f=39 ∧ sumSquare f=195 ∧
    ∃ a c b : K, a≠0 ∧ (b=3∨b=9) ∧ ∀ t, f t=a*(t-c)^3+b := by
  obtain ⟨a,b,c,d,rfl⟩ := delta4_poly f hdelta
  by_cases hd : d=0
  · subst d
    have hbc : b≠0∨c≠0 := by
      by_contra! he
      exact hnc ⟨a,by intro t; simp [poly4,he.1,he.2]⟩
    exact (not_lt_of_ge hs (small_quadratic a b c hbc)).elim
  · obtain ⟨h,A,B,hcenter⟩ := center_cubic a b c d hd
    have hv := translate_sumVal (poly4 a b c d 0) h
    have hw := translate_sumSquare (poly4 a b c d 0) h
    rw [hcenter] at hv hw
    obtain ⟨hv',hw',hB,hA⟩ := small_centered_cubic A B d hd (hv.trans_le hs)
    refine ⟨hv.symm.trans hv',hw.symm.trans hw',d,h,A,hd,hA,?_⟩
    intro t
    have he := congrFun hcenter (t-h)
    simpa [poly4,hB,add_comm] using he

theorem quartic_profile (f : K→K) (hdelta : deltaPow 5 f=0)
    (hnc : ¬∃ a : K, ∀ t, f t=a) (hs : sumVal f≤26) :
    sumVal f=26 ∧ sumSquare f=104 := by
  obtain ⟨a,b,c,d,e,rfl⟩ := delta5_poly f hdelta
  by_cases he : e=0
  · subst e
    have hh : deltaPow 4 (poly4 a b c d 0)=0 := by funext t; rw [delta_four_poly4]; simp
    have hv := (cubic_profile _ hh hnc (hs.trans (by decide))).1
    omega
  · obtain ⟨h,A,B,C,hcenter⟩ := center_quartic a b c d e he
    have hv := translate_sumVal (poly4 a b c d e) h
    have hw := translate_sumSquare (poly4 a b c d e) h
    rw [hcenter] at hv hw
    obtain ⟨hv',hw'⟩ := small_centered_quartic e A B C he (hv.trans_le hs)
    exact ⟨hv.symm.trans hv',hw.symm.trans hw'⟩

theorem sumVal_le (S : Finset Point) (d : Dir) :
    sumVal (profile S d)≤S.card := by
  rw [← counts_sum S d]
  apply Finset.sum_le_sum
  intro b _
  simp only [profile,ZMod.val_natCast]
  exact Nat.mod_le _ _

theorem counts_eq_val (S : Finset Point) (d : Dir) (h : sumVal (profile S d)=S.card) :
    ∀ b, counts S d b=(profile S d b).val := by
  intro b
  have hle (t : K) : (profile S d t).val≤counts S d t := by
    simp only [profile,ZMod.val_natCast]
    exact Nat.mod_le _ _
  by_contra hne
  have hl : (profile S d b).val<counts S d b := lt_of_le_of_ne (hle b) (Ne.symm hne)
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun t _ => hle t) ⟨b,Finset.mem_univ _,hl⟩
  change sumVal (profile S d) < ∑ t : K, counts S d t at hlt
  rw [h,counts_sum] at hlt
  exact (lt_irrefl _) hlt

theorem square_sum (S : Finset Point) (d : Dir) :
    (∑ b : K, (counts S d b)^2)=∑ p∈S, counts S d (form d p) := by
  calc
    _ = ∑ b : K, counts S d b * (∑ p∈S, if form d p=b then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← count_as_sum,pow_two]
    _ = ∑ p∈S, ∑ b : K, counts S d b*(if form d p=b then 1 else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_eq_single (form d p)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp

theorem total_squares (S : Finset Point) :
    (∑ d : Dir, ∑ b : K, (counts S d b)^2)=S.card*(S.card+13) := by
  simp only [square_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p∈S, (S.card+13) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [reconstruction]
      simp [hp]
    _ = _ := by simp

theorem special_square_total (S : Finset Point) (n : ℕ) :
    (∑ d∈special S n, ∑ b : K, (counts S d b)^2) + (14-(special S n).card)*13*n^2 =
      S.card*(S.card+13) := by
  have h := total_squares S
  have hsum : (∑ d∈Finset.univ\special S n, ∑ b : K, (counts S d b)^2) =
      (14-(special S n).card)*13*n^2 := by
    calc
      _ = ∑ _d∈Finset.univ\special S n, 13*n^2 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hn : ∀ b, counts S d b=n := by simpa [special] using (Finset.mem_sdiff.mp hd).2
        simp [hn,ZMod.card]
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ,Fintype.card_option,ZMod.card]
        change (14-(special S n).card)*(13*n^2)=(14-(special S n).card)*13*n^2
        rw [Nat.mul_assoc]
  have hd : Disjoint (special S n) (Finset.univ\special S n) :=
    Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
  rw [← hsum,← Finset.sum_union hd,Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  exact h

theorem lower26 (S : Finset Point) (hS : S.card=26) (hpar : NotParallelUnion S) :
    7≤(special S 2).card := by
  have ht := special_card_ge_two S 2 (Or.inl rfl) (by omega) hpar
  by_contra! hlt
  let T := special S 2
  have h104 (d : Dir) (hd : d∈T) : (∑ b : K,(counts S d b)^2)=104 := by
    have hD := profile_delta S 2 (by omega) ht d hd
    have h5 := deltaPow_extend _ 5 (by omega) _ hD
    have hnc := special_profile_nonconstant S 2 (Or.inl rfl) (by omega) hpar d hd
    have hval := sumVal_le S d
    rw [hS] at hval
    obtain ⟨hsv,hsq⟩ := quartic_profile _ h5 hnc hval
    rw [← hS] at hsv
    have he := counts_eq_val S d hsv
    simpa [sumSquare,he] using hsq
  have hsum := special_square_total S 2
  rw [hS,Finset.sum_congr rfl h104,Finset.sum_const,nsmul_eq_mul] at hsum
  omega

theorem form_neg (d : Dir) (p : Point) : form d (-p)= -form d p := by
  cases d <;> simp [form] <;> ring

theorem form_sub (d : Dir) (p q : Point) : form d (p-q)=form d p-form d q := by
  rw [sub_eq_add_neg,form_add,form_neg,sub_eq_add_neg]

theorem quadratic_from_cubic (T : Finset Dir) (a c b : Dir→K) (C : K)
    (h : ∀ p : Point, (∑ d∈T, (a d*(form d p-c d)^3+b d))=C)
    (x0 p : Point) :
    (∑ d∈T, a d*(c d-form d x0)*(form d p)^2)=0 := by
  have hp := h (x0+p)
  have hm := h (x0-p)
  have h0 := h x0
  have he : (∑ d∈T, (-6:K)*(a d*(c d-form d x0)*(form d p)^2)) =
      (∑ d∈T, (a d*(form d (x0+p)-c d)^3+b d)) +
      (∑ d∈T, (a d*(form d (x0-p)-c d)^3+b d)) -
      2*(∑ d∈T, (a d*(form d x0-c d)^3+b d)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [form_add,form_sub]
    ring
  rw [hp,hm,h0,← Finset.mul_sum] at he
  have h6 : (-6:K)≠0 := by decide
  apply (mul_eq_zero.mp _).resolve_left h6
  linear_combination he

theorem polarization (T : Finset Dir) (a c : Dir→K) (x0 : Point)
    (h : ∀ p : Point, (∑ d∈T, a d*(c d-form d x0)*(form d p)^2)=0)
    (u v : Point) :
    (∑ d∈T, a d*(c d-form d x0)*form d u*form d v)=0 := by
  have hu := h u
  have hv := h v
  have huv := h (u+v)
  have he : (∑ d∈T, (2:K)*(a d*(c d-form d x0)*form d u*form d v)) =
      (∑ d∈T, a d*(c d-form d x0)*(form d (u+v))^2) -
      (∑ d∈T, a d*(c d-form d x0)*(form d u)^2) -
      (∑ d∈T, a d*(c d-form d x0)*(form d v)^2) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [form_add]
    ring
  rw [hu,hv,huv,← Finset.mul_sum] at he
  have h2 : (2:K)≠0 := by decide
  apply (mul_eq_zero.mp _).resolve_left h2
  simpa using he

theorem common_center (T : Finset Dir) (hT : T.card=5) (a c b : Dir→K) (C : K)
    (ha : ∀ d∈T, a d≠0)
    (h : ∀ p : Point, (∑ d∈T, (a d*(form d p-c d)^3+b d))=C) :
    ∃ p : Point, ∀ d∈T, form d p=c d := by
  obtain ⟨d0,hd0,d1,hd1,hne⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  let x0 := c d0 • stepVec d0 d1 + c d1 • stepVec d1 d0
  have h0 : form d0 x0=c d0 := by
    dsimp [x0]
    rw [form_add,form_smul,form_smul,(stepVec_forms hne).1,(stepVec_forms hne.symm).2]
    ring
  have h1 : form d1 x0=c d1 := by
    dsimp [x0]
    rw [form_add,form_smul,form_smul,(stepVec_forms hne).2,(stepVec_forms hne.symm).1]
    ring
  refine ⟨x0,?_⟩
  intro d hd
  by_cases he0 : d=d0
  · simpa [he0] using h0
  by_cases he1 : d=d1
  · simpa [he1] using h1
  let E := ((T.erase d0).erase d1).erase d
  have hE : E.card=2 := by
    have hj : d1∈T.erase d0 := Finset.mem_erase.mpr ⟨hne.symm,hd1⟩
    have hk : d∈(T.erase d0).erase d1 := Finset.mem_erase.mpr ⟨he1,Finset.mem_erase.mpr ⟨he0,hd⟩⟩
    simp [E,Finset.card_erase_of_mem hk,Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hd0,hT]
  obtain ⟨j,k,hjk,heq⟩ := Finset.card_eq_two.mp hE
  have hjE : j∈E := by simp [heq]
  have hkE : k∈E := by simp [heq]
  have hdj : d≠j := fun he => (Finset.mem_erase.mp hjE).1 he.symm
  have hdk : d≠k := fun he => (Finset.mem_erase.mp hkE).1 he.symm
  have hQ : ∀ p : Point, (∑ e∈T, a e*(c e-form e x0)*(form e p)^2)=0 :=
    quadratic_from_cubic T a c b C h x0
  have hP := polarization T a c x0 hQ (stepVec d j) (stepVec d k)
  rw [Finset.sum_eq_single d] at hP
  · rw [(stepVec_forms hdj).1,(stepVec_forms hdk).1,mul_one,mul_one] at hP
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hP).resolve_left (ha d hd))).symm
  · intro e he hne
    by_cases he0 : e=d0
    · subst e; simp [h0]
    by_cases he1 : e=d1
    · subst e; simp [h1]
    have heE : e∈E := Finset.mem_erase.mpr ⟨hne,Finset.mem_erase.mpr ⟨he1,Finset.mem_erase.mpr ⟨he0,he⟩⟩⟩
    rw [heq,Finset.mem_insert,Finset.mem_singleton] at heE
    rcases heE with rfl|rfl
    · simp [(stepVec_forms hdj).2]
    · simp [(stepVec_forms hdk).2]
  · intro he; exact (he hd).elim

theorem no_five_constants : ∀ j : Fin 6, (15:K)+6*(j.val:K)≠12 := by decide

theorem lower39 (S : Finset Point) (hS : S.card=39) (hpar : NotParallelUnion S) :
    6≤(special S 3).card := by
  have ht := special_card_ge_two S 3 (Or.inr rfl) (by omega) hpar
  by_contra! hlt
  let T := special S 3
  have hprofile (d : Dir) (hd : d∈T) :
      sumSquare (profile S d)=195 ∧
      (∑ b : K, (counts S d b)^2)=195 ∧
      ∃ a c b : K, a≠0 ∧ (b=3∨b=9) ∧ ∀ t, profile S d t=a*(t-c)^3+b := by
    have hD := profile_delta S 3 (by omega) ht d hd
    have h4 := deltaPow_extend _ 4 (by omega) _ hD
    have hnc := special_profile_nonconstant S 3 (Or.inr rfl) (by omega) hpar d hd
    have hval := sumVal_le S d
    rw [hS] at hval
    obtain ⟨hsv,hsq,hex⟩ := cubic_profile _ h4 hnc hval
    rw [← hS] at hsv
    have he := counts_eq_val S d hsv
    exact ⟨hsq,by simpa [sumSquare,he] using hsq,hex⟩
  have hT : T.card=5 := by
    have hsum := special_square_total S 3
    rw [hS,Finset.sum_congr rfl (fun d hd => (hprofile d hd).2.1),Finset.sum_const,nsmul_eq_mul] at hsum
    change (special S 3).card=5
    norm_num at hsum
    omega
  have hex : ∀ d : Dir, ∃ r : K × K × K, d∈T →
      r.1≠0 ∧ (r.2.2=3∨r.2.2=9) ∧ ∀ t, profile S d t=r.1*(t-r.2.1)^3+r.2.2 := by
    intro d
    by_cases hd : d∈T
    · obtain ⟨a,c,b,ha,hb,hf⟩ := (hprofile d hd).2.2
      exact ⟨(a,c,b),fun _ => ⟨ha,hb,hf⟩⟩
    · exact ⟨(0,0,0),fun h => (hd h).elim⟩
  choose r hr using hex
  let a : Dir→K := fun d => (r d).1
  let c : Dir→K := fun d => (r d).2.1
  let b : Dir→K := fun d => (r d).2.2
  have hconst (p : Point) : (∑ d∈T, (a d*(form d p-c d)^3+b d))=12 := by
    have he := special_split S 3 p
    have hc := congrArg (fun n : ℕ => (n:K)) he
    have hzero : ((S.card+13*(if p∈S then 1 else 0):ℕ):K)=0 := by
      rw [hS]
      by_cases hp : p∈S <;> simp [hp] <;> decide
    rw [hzero] at hc
    push_cast at hc
    change (∑ d∈T, profile S d (form d p))+((14-T.card:ℕ):K)*(3:K)=0 at hc
    rw [hT] at hc
    have h9 : ((14-5:ℕ):K)*(3:K)= -12 := by decide
    rw [h9] at hc
    have hs : (∑ d∈T, (a d*(form d p-c d)^3+b d)) =
        ∑ d∈T, profile S d (form d p) := Finset.sum_congr rfl (fun d hd => ((hr d hd).2.2 _).symm)
    rw [hs]
    linear_combination hc
  obtain ⟨x0,hx0⟩ := common_center T hT a c b 12 (fun d hd => (hr d hd).1) hconst
  have hb : (∑ d∈T,b d)=12 := by
    rw [← hconst x0]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hx0 d hd,sub_self]
    simp
  let N := (T.filter (fun d => b d=9)).card
  have hN : N≤5 := by
    change (T.filter _).card≤5
    rw [← hT]
    exact Finset.card_filter_le _ _
  have he : (∑ d∈T,b d)=(15:K)+6*(N:K) := by
    have hval (d : Dir) (hd : d∈T) : b d=3+(if b d=9 then 6 else 0) := by
      have hb' : b d=3∨b d=9 := (hr d hd).2.1
      rcases hb' with h|h <;> rw [h] <;> decide
    rw [Finset.sum_congr rfl hval,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hT]
    have hh : (∑ d∈T, if b d=9 then (6:K) else 0)=6*(N:K) := by
      rw [← Finset.sum_filter]
      simp [N,mul_comm]
    rw [hh]
    ring
  rw [he] at hb
  exact no_five_constants ⟨N,by omega⟩ hb


def fiber (d : Dir) (b : K) : Finset Point :=
  Finset.univ.filter (fun p => form d p=b)

theorem fiber_card (d : Dir) (b : K) : (fiber d b).card=13 := by
  let f : K→Point := match d with
    | none => fun t => (b,t)
    | some m => fun t => (t,m*t+b)
  have hf : Function.Injective f := by
    intro x y he
    cases d with
    | none => exact congrArg Prod.snd he
    | some m => exact congrArg Prod.fst he
  have he : fiber d b=Finset.univ.image f := by
    ext p
    rw [fiber,Finset.mem_filter,Finset.mem_image]
    simp only [Finset.mem_univ,true_and]
    cases d with
    | none =>
      change p.1=b ↔ ∃ t : K, (b,t)=p
      constructor
      · intro hp
        exact ⟨p.2,Prod.ext hp.symm rfl⟩
      · rintro ⟨t,rfl⟩
        rfl
    | some m =>
      change p.2-m*p.1=b ↔ ∃ t : K, (t,m*t+b)=p
      constructor
      · intro hp
        exact ⟨p.1,Prod.ext rfl (by linear_combination -hp)⟩
      · rintro ⟨t,rfl⟩
        ring
  rw [he,Finset.card_image_of_injective _ hf,Finset.card_univ,ZMod.card]

def ParallelUnion (S : Finset Point) : Prop :=
  ∃ d : Dir, ∃ B : Finset K, S=Finset.univ.filter (fun p => form d p∈B)

theorem parallel_iff_counts (S : Finset Point) :
    ParallelUnion S ↔ ∃ d : Dir, ∀ b : K, counts S d b=0∨counts S d b=13 := by
  constructor
  · rintro ⟨d,B,rfl⟩
    refine ⟨d,?_⟩
    intro b
    by_cases hb : b∈B
    · right
      have he : (Finset.univ.filter (fun p => form d p∈B)).filter (fun p => form d p=b)=fiber d b := by
        ext p
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,fiber]
        exact ⟨And.right,fun h => ⟨h.symm ▸ hb,h⟩⟩
      rw [counts,he,fiber_card]
    · left
      have he : (Finset.univ.filter (fun p => form d p∈B)).filter (fun p => form d p=b)=∅ := by
        ext p
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        rintro ⟨hp,h⟩
        exact hb (h ▸ hp)
      rw [counts,he,Finset.card_empty]
  · rintro ⟨d,hd⟩
    let B := Finset.univ.filter (fun b => counts S d b=13)
    refine ⟨d,B,?_⟩
    ext p
    constructor
    · intro hp
      have hh : p∈S.filter (fun q => form d q=form d p) := Finset.mem_filter.mpr ⟨hp,rfl⟩
      have hpos : 0<counts S d (form d p) := Finset.card_pos.mpr ⟨p,hh⟩
      rcases hd (form d p) with h|h
      · omega
      · simp [B,h]
    · intro hp
      have hc : counts S d (form d p)=13 := by simpa [B] using hp
      have hsub : S.filter (fun q => form d q=form d p) ⊆ fiber d (form d p) := by
        intro q hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
      have he : S.filter (fun q => form d q=form d p)=fiber d (form d p) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [fiber_card,← counts,hc])
      have hp' : p∈S.filter (fun q => form d q=form d p) := by
        rw [he]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      exact (Finset.mem_filter.mp hp').1

theorem not_parallel_iff (S : Finset Point) :
    NotParallelUnion S ↔ ¬ ParallelUnion S := by
  rw [parallel_iff_counts]
  constructor
  · intro h
    rintro ⟨d,hd⟩
    obtain ⟨b,h0,h13⟩ := h d
    rcases hd b with h|h <;> contradiction
  · intro h d
    by_contra! he
    exact h ⟨d,fun b => by by_cases hb : counts S d b=0; exact Or.inl hb; exact Or.inr (he b hb)⟩


def pointOf (n : ℕ) : Point := ((n/13:ℕ),(n%13:ℕ))

def witness26 : Finset Point :=
  ({1,3,13,14,15,20,27,29,31,37,41,43,52,55,69,79,83,85,86,107,111,113,124,125,134,141}:Finset ℕ).image pointOf

def witness39 : Finset Point :=
  ({0,3,10,13,15,23,26,29,38,41,42,51,52,55,57,67,70,74,80,85,89,93,97,102,108,112,115,117,125,127,131,140,141,143,144,153,156,159,167}:Finset ℕ).image pointOf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness26_property : witness26.card=26 ∧ NotParallelUnion witness26 ∧
    (special witness26 2).card=7 := by
  change witness26.card=26 ∧ (∀ d, ∃ b, counts witness26 d b≠0 ∧ counts witness26 d b≠13) ∧ _
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness39_property : witness39.card=39 ∧ NotParallelUnion witness39 ∧
    (special witness39 3).card=6 := by
  change witness39.card=39 ∧ (∀ d, ∃ b, counts witness39 d b≠0 ∧ counts witness39 d b≠13) ∧ _
  decide

theorem exact26 :
    (∃ S : Finset Point, S.card=26 ∧ NotParallelUnion S ∧ (special S 2).card=7) ∧
    ∀ S : Finset Point, S.card=26 → NotParallelUnion S → 7≤(special S 2).card :=
  ⟨⟨witness26,witness26_property⟩,lower26⟩

theorem exact39 :
    (∃ S : Finset Point, S.card=39 ∧ NotParallelUnion S ∧ (special S 3).card=6) ∧
    ∀ S : Finset Point, S.card=39 → NotParallelUnion S → 6≤(special S 3).card :=
  ⟨⟨witness39,witness39_property⟩,lower39⟩
theorem exact26_no_parallel :
    (∃ S : Finset Point, S.card=26 ∧ ¬ParallelUnion S ∧ (special S 2).card=7) ∧
    ∀ S : Finset Point, S.card=26 → ¬ParallelUnion S → 7≤(special S 2).card := by
  simpa only [not_parallel_iff] using exact26

theorem exact39_no_parallel :
    (∃ S : Finset Point, S.card=39 ∧ ¬ParallelUnion S ∧ (special S 3).card=6) ∧
    ∀ S : Finset Point, S.card=39 → ¬ParallelUnion S → 6≤(special S 3).card := by
  simpa only [not_parallel_iff] using exact39

end DiscreteGeometry.SpecialDirections
