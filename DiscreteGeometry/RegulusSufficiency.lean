module

public import DiscreteGeometry.RegulusCompletion
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace DiscreteGeometry.RegulusCompletion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def dot (x y : Vec K) : K := x.1*y.1+x.2*y.2

def outerVec (u v : Vec K) : Mat K := (u.1 • v,u.2 • v)

def rowEval (f : Mat K →ₗ[K] K) : Vec K →ₗ[K] Vec K where
  toFun u := (f (outerVec u (1,0)),f (outerVec u (0,1)))
  map_add' u v := by
    have h (w : Vec K) : outerVec (u+v) w=outerVec u w+outerVec v w := by
      apply Prod.ext <;> apply Prod.ext <;> simp [outerVec,Prod.smul_mk,smul_eq_mul] <;> ring
    apply Prod.ext <;> simp [h]
  map_smul' a u := by
    have h (w : Vec K) : outerVec (a • u) w=a • outerVec u w := by
      apply Prod.ext <;> apply Prod.ext <;> simp [outerVec,Prod.smul_mk,smul_eq_mul] <;> ring
    apply Prod.ext <;> simp [h,smul_eq_mul]

theorem eval_outerVec (f : Mat K →ₗ[K] K) (u v : Vec K) : f (outerVec u v)=dot (rowEval f u) v := by
  have he : outerVec u v=v.1 • outerVec u (1,0)+v.2 • outerVec u (0,1) := by
    apply Prod.ext <;> apply Prod.ext <;> simp [outerVec,Prod.smul_mk,smul_eq_mul] <;> ring
  rw [he,map_add,map_smul,map_smul]
  change v.1 * f (outerVec u (1,0)) + v.2 * f (outerVec u (0,1)) = _
  change _ = f (outerVec u (1,0))*v.1+f (outerVec u (0,1))*v.2
  ring

theorem eval_outer (f : Mat K →ₗ[K] K) (u v : Index K) : f (outer u v)=dot (rowEval f (rep u)) (rep v) := eval_outerVec f _ _

theorem eval_rows (f : Mat K →ₗ[K] K) (M : Mat K) :
    f M=dot (rowEval f (1,0)) M.1+dot (rowEval f (0,1)) M.2 := by
  have he : M=outerVec (1,0) M.1+outerVec (0,1) M.2 := by simp [outerVec]
  conv_lhs => rw [he,map_add,eval_outerVec,eval_outerVec]

theorem dot_rep_kernel_cross (a b : Vec K)
    (h : ∀ v : Index K, dot a (rep v)=0 → dot b (rep v)=0) : cross a b=0 := by
  by_cases ha : a.2=0
  · have hb : b.2=0 := by simpa [dot,rep] using h none (by simp [dot,rep,ha])
    simp [cross,ha,hb]
  · have h1 : dot a (rep (some (-a.1/a.2)))=0 := by
      simp [dot,rep]
      field_simp
      ring
    have h2 := h _ h1
    simp [dot,rep] at h2
    unfold cross
    field_simp at h2
    linear_combination -h2

theorem cross_zero_scalar {a b : Vec K} (ha : a≠0) (h : cross a b=0) : ∃ c : K, b=c • a := by
  by_cases ha1 : a.1=0
  · have ha2 : a.2≠0 := fun he => ha (Prod.ext ha1 he)
    have hb1 : b.1=0 := by
      simp [cross,ha1] at h
      exact h.resolve_left ha2
    refine ⟨b.2/a.2,Prod.ext ?_ ?_⟩
    · simp [ha1,hb1]
    · simp [smul_eq_mul,div_mul_cancel₀ _ ha2]
  · refine ⟨b.1/a.1,Prod.ext ?_ ?_⟩
    · simp [smul_eq_mul,div_mul_cancel₀ _ ha1]
    · change b.2=b.1/a.1*a.2
      unfold cross at h
      field_simp
      linear_combination h

theorem basis_decomp {a b : Vec K} (hab : cross a b≠0) (x : Vec K) :
    x=(cross x b/cross a b) • a+(cross a x/cross a b) • b := by
  apply Prod.ext
  · change x.1=(cross x b/cross a b)*a.1+(cross a x/cross a b)*b.1
    field_simp [hab]
    unfold cross
    ring
  · change x.2=(cross x b/cross a b)*a.2+(cross a x/cross a b)*b.2
    field_simp [hab]
    unfold cross
    ring

theorem cross_linear_pair (f g : Vec K →ₗ[K] Vec K) (a b : Vec K) (s t : K) :
    cross (f (s • a+t • b)) (g (s • a+t • b)) =
      s*s*cross (f a) (g a)+s*t*(cross (f a) (g b)+cross (f b) (g a))+t*t*cross (f b) (g b) := by
  simp [map_add,map_smul,cross,Prod.smul_mk,smul_eq_mul]
  ring

theorem three_cross_all (f g : Vec K →ₗ[K] Vec K) (R : Finset (Index K)) (hR : 3≤R.card)
    (h : ∀ u∈R, cross (f (rep u)) (g (rep u))=0) : ∀ x : Vec K, cross (f x) (g x)=0 := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<R.card by omega)
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne (show 1<R.card by omega) a
  obtain ⟨c,hc,hcb⟩ := Finset.exists_mem_ne (s:=R.erase a) (by rw [Finset.card_erase_of_mem ha]; omega) b
  have hca := (Finset.mem_erase.mp hc).1
  have hc' := Finset.mem_of_mem_erase hc
  have hd := cross_rep_ne (Ne.symm hba)
  let s := cross (rep c) (rep b)/cross (rep a) (rep b)
  let t := cross (rep a) (rep c)/cross (rep a) (rep b)
  have hs : s≠0 := div_ne_zero (cross_rep_ne hcb) hd
  have ht : t≠0 := div_ne_zero (cross_rep_ne hca.symm) hd
  have he : rep c=s • rep a+t • rep b := basis_decomp hd _
  have hh := h c hc'
  rw [he,cross_linear_pair,h a ha,h b hb] at hh
  have hm : cross (f (rep a)) (g (rep b))+cross (f (rep b)) (g (rep a))=0 := by
    simp only [mul_zero,zero_add,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hs ht)
  intro x
  let sx := cross x (rep b)/cross (rep a) (rep b)
  let tx := cross (rep a) x/cross (rep a) (rep b)
  have hx : x=sx • rep a+tx • rep b := basis_decomp hd x
  rw [hx,cross_linear_pair,h a ha,h b hb,hm]
  ring


theorem standard_decomp (x : Vec K) : x=x.1 • ((1,0):Vec K)+x.2 • ((0,1):Vec K) := by
  apply Prod.ext <;> simp [smul_eq_mul]

theorem cross_zero_self (x : Vec K) : cross x x=0 := by unfold cross; ring

theorem cross_smul_left (c : K) (a b : Vec K) : cross (c • a) b=c*cross a b := by
  simp [cross,smul_eq_mul]
  ring

theorem cross_smul_right (c : K) (a b : Vec K) : cross a (c • b)=c*cross a b := by
  simp [cross,smul_eq_mul]
  ring

theorem dot_smul_left (c : K) (a b : Vec K) : dot (c • a) b=c*dot a b := by
  simp [dot,smul_eq_mul]
  ring

theorem common_span_of_cross (f g : Vec K →ₗ[K] Vec K) (hf : f≠0) (hne : ∀ c : K, g≠c • f)
    (h : ∀ x : Vec K, cross (f x) (g x)=0) :
    ∃ a : Vec K, a≠0 ∧ ∀ x : Vec K, ∃ c d : K, f x=c • a ∧ g x=d • a := by
  let e : Vec K := (1,0)
  let t : Vec K := (0,1)
  let A := f e
  let B := f t
  let C := g e
  let D := g t
  have hAC : cross A C=0 := h e
  have hBD : cross B D=0 := h t
  have hm : cross A D+cross B C=0 := by
    have hh := h ((1:K) • e+(1:K) • t)
    rw [cross_linear_pair] at hh
    simp [A,B,C,D,h e,h t] at hh
    exact hh
  have hab : cross A B=0 := by
    by_contra hn
    have hA : A≠0 := fun he => hn (by simp [he,cross])
    have hB : B≠0 := fun he => hn (by simp [he,cross])
    obtain ⟨c,hc⟩ := cross_zero_scalar hA hAC
    obtain ⟨d,hd⟩ := cross_zero_scalar hB hBD
    rw [hc,hd,cross_smul_right,cross_smul_right] at hm
    have hh : (d-c)*cross A B=0 := by unfold cross at *; linear_combination hm
    have he : d=c := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)
    apply hne c
    apply LinearMap.ext
    intro x
    change g x=c • f x
    have hx : x=x.1 • e+x.2 • t := standard_decomp x
    conv_lhs => rw [hx,map_add,map_smul,map_smul]
    conv_rhs => rw [hx,map_add,map_smul,map_smul,smul_add,smul_comm c x.1,smul_comm c x.2]
    change x.1 • C+x.2 • D=x.1 • c • A+x.2 • c • B
    rw [hc,hd,he]
  have lift (a : Vec K) (ha : a≠0) (hA : A∈Submodule.span K {a}) (hB : B∈Submodule.span K {a})
      (hC : C∈Submodule.span K {a}) (hD : D∈Submodule.span K {a}) :
      ∃ a : Vec K, a≠0 ∧ ∀ x : Vec K, ∃ c d : K, f x=c • a ∧ g x=d • a := by
    refine ⟨a,ha,fun x => ?_⟩
    let W := Submodule.span K {a}
    have hx : x=x.1 • e+x.2 • t := standard_decomp x
    have hfW : f x∈W := by
      have he := congrArg f hx
      rw [map_add,map_smul,map_smul] at he
      rw [he]
      exact W.add_mem (W.smul_mem _ hA) (W.smul_mem _ hB)
    have hgW : g x∈W := by
      have he := congrArg g hx
      rw [map_add,map_smul,map_smul] at he
      rw [he]
      exact W.add_mem (W.smul_mem _ hC) (W.smul_mem _ hD)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hfW
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hgW
    exact ⟨c,d,hc.symm,hd.symm⟩
  by_cases hA : A=0
  · have hB : B≠0 := by
      intro he
      apply hf
      apply LinearMap.ext
      intro x
      change f x=0
      have hx : x=x.1 • e+x.2 • t := standard_decomp x
      rw [hx,map_add,map_smul,map_smul]
      change x.1 • A+x.2 • B=0
      simp [hA,he]
    have hBC : cross B C=0 := by simpa [hA,cross] using hm
    obtain ⟨c,hc⟩ := cross_zero_scalar hB hBC
    obtain ⟨d,hd⟩ := cross_zero_scalar hB hBD
    apply lift B hB
    · simp [hA]
    · exact Submodule.subset_span (by simp)
    · rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hd]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · obtain ⟨b,hb⟩ := cross_zero_scalar hA hab
    obtain ⟨c,hc⟩ := cross_zero_scalar hA hAC
    have hAD : cross A D=0 := by simpa [hb,hc,cross_smul_left,cross_smul_right,cross_zero_self] using hm
    obtain ⟨d,hd⟩ := cross_zero_scalar hA hAD
    apply lift A hA
    · exact Submodule.subset_span (by simp)
    · rw [hb]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hd]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))


theorem rowEval_nonzero {f : Mat K →ₗ[K] K} (hf : f≠0) : rowEval f≠0 := by
  intro h
  apply hf
  apply LinearMap.ext
  intro M
  rw [eval_rows,h]
  simp [dot]

theorem rowEval_not_multiple {f g : Mat K →ₗ[K] K} (hne : ∀ c : K, g≠c • f) :
    ∀ c : K, rowEval g≠c • rowEval f := by
  intro c h
  apply hne c
  apply LinearMap.ext
  intro M
  rw [eval_rows g,h]
  simp only [LinearMap.smul_apply,dot_smul_left]
  rw [eval_rows f]
  ring

theorem exists_dot_rep_zero (a : Vec K) : ∃ v : Index K, dot a (rep v)=0 := by
  by_cases h : a.2=0
  · exact ⟨none,by simp [dot,rep,h]⟩
  · refine ⟨some (-a.1/a.2),?_⟩
    simp [dot,rep]
    field_simp
    ring

theorem dot_cross_factor (a : Vec K) (v : Index K) (h : dot a (rep v)=0) :
    ∃ c : K, ∀ x : Vec K, dot a x=c*cross x (rep v) := by
  cases v with
  | none =>
    refine ⟨a.1,fun x => ?_⟩
    have h2 : a.2=0 := by simpa [dot,rep] using h
    simp [dot,cross,rep,h2]
  | some z =>
    refine ⟨-a.2,fun x => ?_⟩
    simp [dot,rep] at h
    simp [dot,cross,rep]
    linear_combination x.1*h

theorem factor_right (f : Mat K →ₗ[K] K) (v : Index K)
    (h : ∀ u : Vec K, dot (rowEval f u) (rep v)=0) :
    ∃ c : Vec K, ∀ M : Mat K, f M=dot c (right v M) := by
  obtain ⟨a,ha⟩ := dot_cross_factor (rowEval f (1,0)) v (h (1,0))
  obtain ⟨b,hb⟩ := dot_cross_factor (rowEval f (0,1)) v (h (0,1))
  refine ⟨(a,b),fun M => ?_⟩
  rw [eval_rows,ha,hb]
  rfl

theorem three_ruling_factor (f g : Mat K →ₗ[K] K) (hf : f≠0) (hne : ∀ c : K, g≠c • f)
    (R : Finset (Index K)) (hR : 3≤R.card)
    (h : ∀ u∈R, ∀ v : Index K, f (outer u v)=0 → g (outer u v)=0) :
    ∃ v : Index K, ∃ a b : Vec K, (∀ M, f M=dot a (right v M)) ∧ (∀ M, g M=dot b (right v M)) := by
  have hcross (u : Index K) (hu : u∈R) : cross (rowEval f (rep u)) (rowEval g (rep u))=0 := by
    apply dot_rep_kernel_cross
    intro v hv
    rw [←eval_outer] at hv ⊢
    exact h u hu v hv
  obtain ⟨a,ha,hm⟩ := common_span_of_cross (rowEval f) (rowEval g) (rowEval_nonzero hf) (rowEval_not_multiple hne)
    (three_cross_all (rowEval f) (rowEval g) R hR hcross)
  obtain ⟨v,hv⟩ := exists_dot_rep_zero a
  have hfzero (u : Vec K) : dot (rowEval f u) (rep v)=0 := by
    obtain ⟨c,d,hc,hd⟩ := hm u
    rw [hc,dot_smul_left,hv,mul_zero]
  have hgzero (u : Vec K) : dot (rowEval g u) (rep v)=0 := by
    obtain ⟨c,d,hc,hd⟩ := hm u
    rw [hd,dot_smul_left,hv,mul_zero]
  obtain ⟨a,ha⟩ := factor_right f v hfzero
  obtain ⟨b,hb⟩ := factor_right g v hgzero
  exact ⟨v,a,b,ha,hb⟩

theorem factor_plane (f : Mat K →ₗ[K] K) (hf : f≠0) (v : Index K) (a : Vec K)
    (h : ∀ M, f M=dot a (right v M)) :
    ∃ u : Index K, ∃ c : K, c≠0 ∧ ∀ M, f M=c*plane u v M := by
  have hne : a≠0 := by
    intro ha
    apply hf
    apply LinearMap.ext
    intro M
    simp [h,ha,dot]
  by_cases h2 : a.2=0
  · have h1 : a.1≠0 := fun e => hne (Prod.ext e h2)
    refine ⟨none,-a.1,neg_ne_zero.mpr h1,fun M => ?_⟩
    rw [h]
    change dot a (right v M)= -a.1*cross (left none M) (rep v)
    simp [dot,right,left,rep,cross,h2,Prod.smul_mk,smul_eq_mul]
    ring
  · refine ⟨some (-a.1/a.2),a.2,h2,fun M => ?_⟩
    rw [h]
    change dot a (right v M)=a.2*cross (left (some (-a.1/a.2)) M) (rep v)
    simp [dot,right,left,rep,cross,Prod.smul_mk,smul_eq_mul]
    field_simp
    ring

theorem simultaneous_factor_zero (f g : Mat K →ₗ[K] K) (hf : f≠0) (hne : ∀ c : K, g≠c • f)
    (v : Index K) (a b : Vec K) (ha : ∀ M, f M=dot a (right v M))
    (hb : ∀ M, g M=dot b (right v M)) {M : Mat K} (h1 : f M=0) (h2 : g M=0) : right v M=0 := by
  have hna : a≠0 := by
    intro he
    apply hf
    apply LinearMap.ext
    intro M
    simp [ha,he,dot]
  have hab : cross a b≠0 := by
    intro he
    obtain ⟨c,hc⟩ := cross_zero_scalar hna he
    apply hne c
    apply LinearMap.ext
    intro M
    rw [hb,hc,dot_smul_left]
    change c*dot a (right v M)=c*f M
    rw [ha]
  rw [ha] at h1
  rw [hb] at h2
  have hx : cross a b*(right v M).1=0 := by unfold dot at h1 h2; unfold cross; linear_combination b.2*h1-a.2*h2
  have hy : cross a b*(right v M).2=0 := by unfold dot at h1 h2; unfold cross; linear_combination a.1*h2-b.1*h1
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hab) ((mul_eq_zero.mp hy).resolve_left hab)

theorem functional_separates_mat (W : Submodule K (Mat K)) {x : Mat K} (hx : x∉W) :
    ∃ f : Mat K →ₗ[K] K, (∀ w∈W, f w=0) ∧ f x≠0 := by
  by_contra! H
  apply hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W x).mp
  intro f hf
  exact H f (fun w hw => (Submodule.mem_dualAnnihilator f).mp hf w hw)

theorem nonzero_ker_rank (f : Mat K →ₗ[K] K) (hf : f≠0) : Module.finrank K f.ker=3 := by
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr (f.surjective hf),finrank_top,Module.finrank_self] at hr
  have hd : Module.finrank K (Mat K)=4 := by norm_num [Mat,Vec,Module.finrank_prod,Module.finrank_self]
  rw [hd] at hr
  omega

/-- With at least three complete ruling lines, the special quadric plane/line
 flags are already sufficient for the cutting property. -/
theorem cutting_of_flags (B : Finset (Mat K)) (R : Finset (Index K)) (hR : 3≤R.card)
    (hsub : wholeLines R⊆B)
    (hflag : ∀ u v : Index K, ∃ M∈B, plane u v M=0 ∧ right v M≠0) : Cutting B := by
  classical
  intro H hH
  let W := Submodule.span K {M : Mat K | M∈B ∧ M∈H}
  have hW : W≤H := by
    apply Submodule.span_le.mpr
    exact fun x hx => hx.2
  by_contra hneq
  have hproper : H≠⊤ := by
    intro he
    rw [he,finrank_top] at hH
    have hd : Module.finrank K (Mat K)=4 := by norm_num [Mat,Vec,Module.finrank_prod,Module.finrank_self]
    rw [hd] at hH
    omega
  obtain ⟨y,hy⟩ : ∃ y : Mat K, y∉H := by
    by_contra! h
    exact hproper (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨f,hf,hfy⟩ := functional_separates_mat H hy
  have hf0 : f≠0 := fun he => hfy (by simp [he])
  have hker : H=f.ker := by
    apply Submodule.eq_of_le_of_finrank_eq (fun x hx => LinearMap.mem_ker.mpr (hf x hx))
    rw [hH,nonzero_ker_rank f hf0]
  obtain ⟨x,hxH,hxW⟩ : ∃ x : Mat K, x∈H ∧ x∉W := by
    by_contra! h
    exact hneq (le_antisymm hW h)
  obtain ⟨g,hg,hgx⟩ := functional_separates_mat W hxW
  have hne : ∀ c : K, g≠c • f := by
    intro c he
    apply hgx
    rw [he,LinearMap.smul_apply,hf x hxH,smul_zero]
  have hrow (u : Index K) (hu : u∈R) (v : Index K) (he : f (outer u v)=0) : g (outer u v)=0 := by
    have hmem : outer u v∈B := hsub (Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩,rfl⟩)
    have hH' : outer u v∈H := hker.symm ▸ LinearMap.mem_ker.mpr he
    exact hg _ (Submodule.subset_span ⟨hmem,hH'⟩)
  obtain ⟨v,a,b,ha,hb⟩ := three_ruling_factor f g hf0 hne R hR hrow
  obtain ⟨u,c,hc,hplane⟩ := factor_plane f hf0 v a ha
  obtain ⟨M,hMB,hMplane,hMright⟩ := hflag u v
  have hMf : f M=0 := by rw [hplane,hMplane,mul_zero]
  have hMg : g M=0 := hg M (Submodule.subset_span ⟨hMB,hker.symm ▸ LinearMap.mem_ker.mpr hMf⟩)
  exact hMright (simultaneous_factor_zero f g hf0 hne v a b ha hb hMf hMg)


theorem right_zero_has_left {M : Mat K} {v : Index K} (h : right v M=0) : ∃ u : Index K, left u M=0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases v with
  | none =>
    have ha : M.1.1=0 := by simpa [right,cross,rep] using h1
    have hb : M.2.1=0 := by simpa [right,cross,rep] using h2
    obtain ⟨u,hu⟩ := exists_cross_zero (M.1.2,M.2.2)
    refine ⟨u,Prod.ext ?_ ?_⟩
    · simp [left,ha,hb,smul_eq_mul]
    · change -(rep u).2*M.1.2+(rep u).1*M.2.2=0
      unfold cross at *
      simp only [Prod.fst,Prod.snd] at hu ⊢
      linear_combination -hu
  | some a =>
    have he1 : M.1.2=M.1.1*a := by simpa [right,cross,rep,sub_eq_zero,eq_comm] using h1
    have he2 : M.2.2=M.2.1*a := by simpa [right,cross,rep,sub_eq_zero,eq_comm] using h2
    obtain ⟨u,hu⟩ := exists_cross_zero (M.1.1,M.2.1)
    refine ⟨u,Prod.ext ?_ ?_⟩
    · change -(rep u).2*M.1.1+(rep u).1*M.2.1=0
      unfold cross at *
      simp only [Prod.fst,Prod.snd] at hu ⊢
      linear_combination -hu
    · change -(rep u).2*M.1.2+(rep u).1*M.2.2=0
      rw [he1,he2]
      unfold cross at hu
      simp only [Prod.fst,Prod.snd] at hu
      linear_combination -a*hu

/-- Given an exterior projective point, take its unique opposite ruling
 intersection for every missing prescribed line. This realizes the lower bound. -/
theorem exterior_completion (R : Finset (Index K)) (hR : 3≤R.card) (hq : R.card≤Fintype.card K)
    (X₀ : Mat K) (hX : ∀ u : Index K, left u X₀≠0) (hn : Normalized X₀) :
    ∃ B : Finset (Mat K), Cutting B ∧ wholeLines R⊆B ∧ (∀ M∈B, Normalized M) ∧
      B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1 ∧ X₀∈extraPoints B R := by
  classical
  let missing := missingLines R
  have hplanes (u : missing) : ∃ v : Index K, plane (u:Index K) v X₀=0 := by
    obtain ⟨w,hw⟩ := exists_cross_zero (left (u:Index K) X₀)
    exact ⟨w,hw⟩
  choose v hv using hplanes
  let f (u : missing) := outer (u:Index K) (v u)
  let Y := missing.attach.image f
  let B := insert X₀ (wholeLines R ∪ Y)
  have hfi : Function.Injective f := by
    intro a b h
    have he : ((a:Index K),v a)=((b:Index K),v b) := outer_injective (show outer (a:Index K) (v a)=outer (b:Index K) (v b) from h)
    exact Subtype.ext (congrArg Prod.fst he)
  have hdis : Disjoint (wholeLines R) Y := by
    apply Finset.disjoint_left.mpr
    intro M hM hY
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨u,_,he⟩ := Finset.mem_image.mp hY
    have ha : a∈R := (Finset.mem_product.mp hab).1
    have hne : (u:Index K)≠a := fun e => (Finset.mem_sdiff.mp u.property).2 (e.symm ▸ ha)
    have he' : ((u:Index K),v u)=(a,b) := outer_injective (show outer (u:Index K) (v u)=outer a b from he)
    exact hne (congrArg Prod.fst he')
  have hXnew : X₀∉wholeLines R ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨⟨a,b⟩,_,he⟩ := Finset.mem_image.mp h
      exact hX a (he ▸ left_outer_self a b)
    · obtain ⟨u,_,he⟩ := Finset.mem_image.mp h
      exact hX u (he ▸ left_outer_self u (v u))
  have hsub : wholeLines R⊆B := by
    intro M hM; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hM)
  have hcard : B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1 := by
    change (insert X₀ (wholeLines R ∪ Y)).card=_
    rw [Finset.card_insert_of_notMem hXnew,Finset.card_union_of_disjoint hdis,wholeLines_card]
    have hY : Y.card=missing.card := by simp [Y,Finset.card_image_of_injective _ hfi]
    have hm : missing.card=Fintype.card K+1-R.card := by
      change ((Finset.univ : Finset (Index K))\R).card=_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ R),Finset.card_univ,Fintype.card_option]
    rw [hY,hm]
  have hnorm : ∀ M∈B, Normalized M := by
    intro M hM
    rcases Finset.mem_insert.mp hM with rfl|hM
    · exact hn
    rcases Finset.mem_union.mp hM with hM|hM
    · obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hM
      exact outer_normalized a b
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hM
      exact outer_normalized u (v u)
  have hflag (u w : Index K) : ∃ M∈B, plane u w M=0 ∧ right w M≠0 := by
    by_cases hu : u∈R
    · obtain ⟨a,ha⟩ := exists_other w
      have hM : outer u a∈wholeLines R := Finset.mem_image.mpr ⟨(u,a),Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩,rfl⟩
      refine ⟨outer u a,hsub hM,?_,right_outer_other u w a ha⟩
      change cross (left u (outer u a)) (rep w)=0
      rw [left_outer_self]; simp [cross]
    · let u' : missing := ⟨u,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩⟩
      by_cases he : v u'=w
      · have hplane : plane u w X₀=0 := by simpa [he,u'] using hv u'
        have hr : right w X₀≠0 := by
          intro h
          obtain ⟨a,ha⟩ := right_zero_has_left h
          exact hX a ha
        exact ⟨X₀,Finset.mem_insert_self _ _,hplane,hr⟩
      · have hM : f u'∈Y := Finset.mem_image_of_mem _ (Finset.mem_attach _ u')
        refine ⟨f u',Finset.mem_insert_of_mem (Finset.mem_union_right _ hM),?_,right_outer_other u w (v u') he⟩
        change cross (left u (outer u (v u'))) (rep w)=0
        rw [left_outer_self]; simp [cross]
  exact ⟨B,cutting_of_flags B R hR hsub hflag,hsub,hnorm,hcard,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,fun h => hXnew (Finset.mem_union_left _ h)⟩⟩

theorem identity_exterior : ∃ X₀ : Mat K, Normalized X₀ ∧ ∀ u : Index K, left u X₀≠0 := by
  refine ⟨((1,0),(0,1)),by simp [Normalized],fun u => ?_⟩
  cases u <;> simp [left,rep,Prod.ext_iff,smul_eq_mul]

/-- Exact minimum cardinality for every family of at least three but not
 all generator lines of a fixed ruling. -/
theorem ruling_minimum (R : Finset (Index K)) (hR : 3≤R.card) (hq : R.card≤Fintype.card K) :
    (∀ B : Finset (Mat K), Cutting B → wholeLines R⊆B → R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1≤B.card) ∧
    (∃ B : Finset (Mat K), Cutting B ∧ wholeLines R⊆B ∧ (∀ M∈B, Normalized M) ∧
      B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1) := by
  obtain ⟨X₀,hX,hout⟩ := identity_exterior (K:=K)
  obtain ⟨B,hB,hsub,hn,hcard,hmem⟩ := exterior_completion R hR hq X₀ hout hX
  exact ⟨fun B hB hsub => ruling_lower B R (by omega) hq hB hsub,⟨B,hB,hsub,hn,hcard⟩⟩


def Exterior (M : Mat K) : Prop := ∀ u : Index K, left u M≠0

noncomputable def exteriorPoints : Finset (Mat K) := by
  classical exact Finset.univ.filter fun M => Normalized M ∧ Exterior M

def firstExterior (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (Mat K) :=
  ((Finset.univ : Finset K) ×ˢ ((Finset.univ : Finset K) ×ˢ ((Finset.univ : Finset K).erase 0))).image
    fun t => ((1,t.1),(t.2.1,t.1*t.2.1+t.2.2))

def secondExterior (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (Mat K) :=
  (((Finset.univ : Finset K).erase 0) ×ˢ (Finset.univ : Finset K)).image fun t => ((0,1),(t.1,t.2))

theorem first_exterior_injective : Function.Injective (fun t : K×K×K => (((1:K),t.1),(t.2.1,t.1*t.2.1+t.2.2))) := by
  rintro ⟨b,c,d⟩ ⟨b',c',d'⟩ h
  simp only [Prod.mk.injEq,true_and] at h ⊢
  obtain ⟨rfl,rfl,he⟩ := h
  exact ⟨rfl,rfl,add_left_cancel he⟩

theorem second_exterior_injective : Function.Injective (fun t : K×K => (((0:K),(1:K)),(t.1,t.2))) := by
  intro a b h
  exact Prod.mk.inj h |>.2

theorem exterior_points_partition : exteriorPoints (K:=K)=firstExterior K ∪ secondExterior K := by
  classical
  ext M
  rw [exteriorPoints,Finset.mem_filter,Finset.mem_union]
  simp only [Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hn,he⟩
    rcases hn with h11|⟨h11,h12⟩|⟨h11,h12,h21⟩|⟨h11,h12,h21,h22⟩
    · left
      let z := M.2.2-M.1.2*M.2.1
      have hz : z≠0 := by
        intro h
        apply he (some M.2.1)
        apply Prod.ext <;> simp [left,rep,h11,smul_eq_mul]
        have hz' : M.2.2=M.1.2*M.2.1 := sub_eq_zero.mp h
        rw [hz']
        ring
      refine Finset.mem_image.mpr ⟨(M.1.2,M.2.1,z),?_,?_⟩
      · simp [hz]
      · apply Prod.ext <;> apply Prod.ext <;> simp [h11,z]
    · right
      have hc : M.2.1≠0 := by
        intro hz
        apply he (some M.2.2)
        apply Prod.ext <;> simp [left,rep,h11,h12,hz,smul_eq_mul]
      exact Finset.mem_image.mpr ⟨(M.2.1,M.2.2),by simp [hc],Prod.ext (Prod.ext h11.symm h12.symm) rfl⟩
    · exact (he none (by apply Prod.ext <;> simp [left,rep,h11,h12,smul_eq_mul])).elim
    · exact (he none (by apply Prod.ext <;> simp [left,rep,h11,h12,smul_eq_mul])).elim
  · rintro (h|h)
    · obtain ⟨⟨b,c,z⟩,hz,rfl⟩ := Finset.mem_image.mp h
      have hzne : z≠0 := by simpa using hz
      refine ⟨by simp [Normalized],?_⟩
      intro u h
      cases u with
      | none => simp [left,rep,Prod.ext_iff] at h
      | some a =>
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp [left,rep,smul_eq_mul] at h1 h2
        apply hzne
        linear_combination h2-b*h1
    · obtain ⟨⟨c,d⟩,hc,rfl⟩ := Finset.mem_image.mp h
      have hcne : c≠0 := by simpa using hc
      refine ⟨by simp [Normalized],?_⟩
      intro u h
      cases u with
      | none => simp [left,rep,Prod.ext_iff] at h
      | some a => exact hcne (by simpa [left,rep,smul_eq_mul] using congrArg Prod.fst h)

theorem exterior_points_card : (exteriorPoints (K:=K)).card=Fintype.card K*(Fintype.card K+1)*(Fintype.card K-1) := by
  have hd : Disjoint (firstExterior K) (secondExterior K) := by
    apply Finset.disjoint_left.mpr
    intro M h1 h2
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp h2
    exact one_ne_zero (congrArg (fun M : Mat K => M.1.1) he.symm)
  rw [exterior_points_partition,Finset.card_union_of_disjoint hd]
  unfold firstExterior secondExterior
  rw [Finset.card_image_of_injective _ first_exterior_injective,Finset.card_image_of_injective _ second_exterior_injective]
  simp [Finset.card_product]
  ring


noncomputable def optimalCompletions (R : Finset (Index K)) : Finset (Finset (Mat K)) := by
  classical
  exact Finset.univ.filter fun B => Cutting B ∧ wholeLines R⊆B ∧ (∀ M∈B, Normalized M) ∧
    B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1

theorem unique_exterior_of_optimal (R : Finset (Index K)) (hR : 2≤R.card)
    (hq : R.card+1≤Fintype.card K) {B : Finset (Mat K)} (hB : B∈optimalCompletions R) :
    ∃ X₀ : Mat K, X₀∈exteriorPoints ∧ X₀∈extraPoints B R ∧
      (∀ Y∈extraPoints B R, Exterior Y → Y=X₀) := by
  classical
  have hc : Cutting B ∧ wholeLines R⊆B ∧ (∀ M∈B, Normalized M) ∧
      B.card=R.card*(Fintype.card K+1)+(Fintype.card K+1-R.card)+1 := (Finset.mem_filter.mp hB).2
  obtain ⟨X₀,v,hX,hout,hv,he⟩ := ruling_equality_normalized B R hR hq hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have hn : Normalized X₀ := hc.2.2.1 _ (Finset.mem_sdiff.mp hX).1
  refine ⟨X₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,hout⟩,hX,?_⟩
  intro Y hY hYe
  rw [he] at hY
  rcases Finset.mem_insert.mp hY with rfl|hY
  · rfl
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hY
  exact (hYe u (left_outer_self _ _)).elim

theorem optimal_determined_by_exterior (R : Finset (Index K)) (hR : 2≤R.card) (hq : R.card+1≤Fintype.card K)
    {B C : Finset (Mat K)} (hB : B∈optimalCompletions R) (hC : C∈optimalCompletions R)
    {X : Mat K} (hX : Exterior X) (hXB : X∈extraPoints B R) (hXC : X∈extraPoints C R) : B=C := by
  classical
  have hb := (Finset.mem_filter.mp hB).2
  have hc := (Finset.mem_filter.mp hC).2
  obtain ⟨Y,v,hY,hout,hv,heB⟩ := ruling_equality_normalized B R hR hq hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  obtain ⟨Z,w,hZ,hout',hw,heC⟩ := ruling_equality_normalized C R hR hq hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have hXY : X=Y := by
    rw [heB] at hXB
    rcases Finset.mem_insert.mp hXB with h|h
    · exact h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact (hX u (left_outer_self _ _)).elim
  have hXZ : X=Z := by
    rw [heC] at hXC
    rcases Finset.mem_insert.mp hXC with h|h
    · exact h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact (hX u (left_outer_self _ _)).elim
  subst Y
  subst Z
  have he : v=w := by
    funext u
    exact (hv u).2 _ (hw u).1 |>.symm
  subst w
  have hex : extraPoints B R=extraPoints C R := heB.trans heC.symm
  have hBunion : B=wholeLines R∪extraPoints B R := by
    exact (Finset.union_sdiff_of_subset hb.2.1).symm
  have hCunion : C=wholeLines R∪extraPoints C R := by
    exact (Finset.union_sdiff_of_subset hc.2.1).symm
  rw [hBunion,hCunion,hex]

/-- With at least three prescribed and at least two missing lines, the
 minimum completions are in bijection with exterior projective points. -/
theorem optimal_completion_count (R : Finset (Index K)) (hR : 3≤R.card) (hq : R.card+1≤Fintype.card K) :
    (optimalCompletions R).card=Fintype.card K*(Fintype.card K+1)*(Fintype.card K-1) := by
  classical
  have hex (X : exteriorPoints (K:=K)) : ∃ B : optimalCompletions R, (X:Mat K)∈extraPoints B R := by
    have hx := (Finset.mem_filter.mp X.property).2
    obtain ⟨B,hB,hsub,hn,hcard,hmem⟩ := exterior_completion R hR (by omega) X hx.2 hx.1
    exact ⟨⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB,hsub,hn,hcard⟩⟩,hmem⟩
  choose f hf using hex
  have hfi : Function.Injective f := by
    intro X Y h
    obtain ⟨Z,hZ,hZX,huniq⟩ := unique_exterior_of_optimal R (by omega) hq (f X).property
    have hx := (Finset.mem_filter.mp X.property).2.2
    have hy := (Finset.mem_filter.mp Y.property).2.2
    exact Subtype.ext ((huniq X (hf X) hx).trans (huniq Y (h.symm ▸ hf Y) hy).symm)
  have hfs : Function.Surjective f := by
    intro B
    obtain ⟨X,hX,hXB,huniq⟩ := unique_exterior_of_optimal R (by omega) hq B.property
    let x : exteriorPoints (K:=K) := ⟨X,hX⟩
    refine ⟨x,Subtype.ext ?_⟩
    exact optimal_determined_by_exterior R (by omega) hq (f x).property B.property
      (Finset.mem_filter.mp hX).2.2 (hf x) hXB
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hfi,hfs⟩)
  simpa [Fintype.card_coe,exterior_points_card] using he.symm

end DiscreteGeometry.RegulusCompletion
