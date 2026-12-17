module

public import DiscreteGeometry.DimGori
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DiscreteGeometry.Sine
open Finset Real
variable {ι : Type*} [Fintype ι]

def Q (x : ι → ℝ) (D : ι → ι → ℝ) := ∑ i, ∑ j, x i * x j * D i j

lemma line (x : ι → ℝ) (hx : ∑ i, x i = 0) (s : Finset ℝ)
    (f : ι → ℝ) (hf : ∀ i, f i ∈ s) :
    Q x (fun i j => |f i - f j|) ≤ 0 := by
  classical
  induction s using Finset.induction_on_max generalizing f with
  | empty =>
    have : IsEmpty ι := ⟨fun i => by simpa using hf i⟩
    simp [Q]
  | @insert a s h ih =>
    by_cases hs : s.Nonempty
    · let b := s.max' hs
      have hba : b ≤ a := (h b (s.max'_mem hs)).le
      let g := fun i => min (f i) b
      let u := fun i => if f i = a then (1:ℝ) else 0
      have alt (i : ι) : f i = a ∨ f i ≤ b := (mem_insert.mp (hf i)).imp_right (fun hi => le_max' s _ hi)
      have hg (i : ι) : g i ∈ s := by
        rcases mem_insert.mp (hf i) with hi|hi
        · simp [g,hi,min_eq_right hba,b,s.max'_mem hs]
        · simpa only [g,min_eq_left (show f i ≤ b from le_max' s _ hi)] using hi
      have splitD (i j : ι) : |f i - f j| = |g i - g j| +
          (a-b)*(u i + u j - 2*u i*u j) := by
        unfold g u
        split_ifs with hi hj hj
        · norm_num [hi,hj]
        · have hj' := (alt j).resolve_left hj
          rw [hi,min_eq_right hba,min_eq_left hj',abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
          ring
        · have hi' := (alt i).resolve_left hi
          rw [hj,min_eq_right hba,min_eq_left hi',abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
          ring
        · simp [min_eq_left ((alt i).resolve_left hi),min_eq_left ((alt j).resolve_left hj)]
      have eq : Q x (fun i j => |f i - f j|) = Q x (fun i j => |g i - g j|) -
          2*(a-b)*(∑ i, x i*u i)^2 := by
        unfold Q
        simp_rw [splitD, mul_add, sum_add_distrib]
        have aux (i : ι) : ∑ j, x i*x j*((a-b)*(u i+u j-2*u i*u j)) =
            x i*u i*(a-b)*(∑ j, x j) + (a-b)*x i*(∑ j,x j*u j) -
            2*(a-b)*(x i*u i)*(∑ j,x j*u j) := by
          simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
        simp_rw [aux,hx,mul_zero,zero_add,sum_sub_distrib,← sum_mul,← mul_sum]
        rw [hx]; ring
      rw [eq]
      exact sub_nonpos.mpr ((ih g hg).trans (by have := sub_nonneg.mpr hba; positivity))
    · rw [not_nonempty_iff_eq_empty.mp hs] at hf
      simp at hf
      simp [Q,hf]
variable {k : ℕ}
def S (t : ℝ) (i j : Fin k) := |sin ((i.val:ℝ)*t - j.val*t)|

lemma shift (t : ℝ) (ht : (k:ℝ)*t = π) (z : ℝ) :
    ∑ r ∈ range k, |sin (((r:ℝ)+1)*t+z)| = ∑ r ∈ range k, |sin ((r:ℝ)*t+z)| := by
  let f (r : ℕ) := |sin ((r:ℝ)*t+z)|
  have h := sum_range_succ' f k
  rw [sum_range_succ] at h
  have he : f k = f 0 := by simp [f,ht,add_comm π z]
  rw [he] at h
  simpa [f] using (add_right_cancel h).symm

lemma row (hk : 2 ≤ k) (t : ℝ) (ht : (k:ℝ)*t = π) (ht0 : 0 < t)
    (m : ℕ) : ∑ r ∈ range k, |sin ((r:ℝ)*t - m*t)| = cot (t/2) := by
  induction m with
  | zero =>
    have ht1 : t < π := by nlinarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
    have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith) (by linarith)
    simp only [Nat.cast_zero,zero_mul,sub_zero,cot_eq_cos_div_sin]
    apply (eq_div_iff hp.ne').mpr
    let f (r : ℕ) := cos ((r:ℝ)*t-t/2)
    have h : 2*((∑ r ∈ range k, |sin ((r:ℝ)*t)|)*sin (t/2)) =
        ∑ r ∈ range k, (f r - f (r+1)) := by
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro i hi
      have hi' : (i:ℝ) < k := by exact_mod_cast mem_range.mp hi
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))]
      unfold f
      push_cast
      rw [show ((i:ℝ)+1)*t-t/2 = i*t+t/2 by ring,cos_sub,cos_add]
      ring
    rw [sum_range_sub',show f 0 = cos (t/2) by simp [f],
      show f k = -cos (t/2) by simp [f,ht]] at h
    linarith
  | succ m ih =>
    have h := shift t ht (-(((m:ℝ)+1)*t))
    simp only [Nat.cast_succ,sub_eq_add_neg] at ih ⊢
    simp_rw [show ∀ r : ℕ, ((r:ℝ)+1)*t + -(((m:ℝ)+1)*t) = r*t + -(m*t) by intro r; ring] at h
    exact h.symm.trans ih

def proj (t : ℝ) (r : ℕ) (i : Fin k) := cos (2*i.val*t-r*t)

lemma decomp (hk : 2 ≤ k) (t : ℝ) (ht : (k:ℝ)*t = π) (ht0 : 0 < t)
    (i j : Fin k) :
    ∑ r ∈ range k, |proj t r i - proj t r j| = 2*cot (t/2)*S t i j := by
  rw [← row hk t ht ht0 (i.val+j.val),mul_sum,sum_mul]
  apply sum_congr rfl
  intro r _
  unfold proj S
  rw [cos_sub_cos,show (2*(i.val:ℝ)*t-r*t + (2*j.val*t-r*t))/2 =
      -(r*t-((i.val+j.val:ℕ):ℝ)*t) by push_cast; ring,
    show (2*(i.val:ℝ)*t-r*t - (2*j.val*t-r*t))/2 = i.val*t-j.val*t by ring,
    sin_neg,abs_mul,abs_mul,abs_neg,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem negative (hk : 2 ≤ k) (t : ℝ) (ht : (k:ℝ)*t = π) (ht0 : 0 < t)
    (x : Fin k → ℝ) (hx : ∑ i, x i = 0) : Q x (S t) ≤ 0 := by
  have ht1 : t < π := by nlinarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have hp : 0 < 2*cot (t/2) := by
    rw [cot_eq_cos_div_sin]
    exact mul_pos (by norm_num) (div_pos (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
  apply nonpos_of_mul_nonpos_right _ hp
  have he : 2*cot (t/2)*Q x (S t) =
      ∑ r ∈ range k, Q x (fun i j => |proj t r i - proj t r j|) := by
    unfold Q
    rw [mul_sum,sum_comm (s := range k)]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,sum_comm (s := range k)]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,decomp hk t ht ht0]
    ring
  rw [he]
  exact sum_nonpos fun r _ => line x hx (univ.image (proj t r)) _ fun i => mem_image_of_mem _ (mem_univ i)

theorem bound (hk : 2 ≤ k) (x : Fin k → ℝ) :
    Q x (S (π/k)) ≤ cot (π/(2*k)) / k * (∑ i, x i)^2 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let t := π/(k:ℝ)
  have ht : (k:ℝ)*t = π := by unfold t; field_simp
  have ht0 : 0 < t := by unfold t; positivity
  let c := cot (t/2)
  have col (j : Fin k) : ∑ i : Fin k, S t i j = c := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun i => |sin ((i:ℝ)*t-j.val*t)|)]
    exact row hk t ht ht0 j.val
  have rows (i : Fin k) : ∑ j : Fin k, S t i j = c := by
    rw [← col i]
    apply sum_congr rfl
    intro j _
    unfold S
    rw [← neg_sub, sin_neg,abs_neg]
  let a := (∑ i, x i)/(k:ℝ)
  have ha : (k:ℝ)*a = ∑ i, x i := by unfold a; field_simp
  have h := negative hk t ht ht0 (fun i => x i - a) (by simp [sum_sub_distrib,ha])
  have mixed : ∑ i, ∑ j, x j * S t i j = (∑ j, x j)*c := by
    rw [sum_comm]
    simp_rw [← mul_sum,col,sum_mul]
  have he : Q (fun i => x i - a) (S t) =
      Q x (S t) - a*((∑ i, x i)*c) - a*((∑ j,x j)*c) + a^2*((k:ℝ)*c) := by
    unfold Q
    have term (i j : Fin k) : (x i-a)*(x j-a)*S t i j =
        x i*x j*S t i j - a*(x i*S t i j) - a*(x j*S t i j) + a^2*S t i j := by ring
    simp_rw [term,sum_add_distrib,sum_sub_distrib,← mul_sum,rows]
    rw [mixed,← sum_mul]
    simp
  rw [he] at h
  rw [show π/(2*(k:ℝ)) = t/2 by unfold t; ring]
  change Q x (S t) ≤ c / (k:ℝ) * (∑ i, x i)^2
  rw [← ha] at h ⊢
  rw [show c / (k:ℝ) * ((k:ℝ)*a)^2 = a^2*(k*c) by field_simp]
  linarith


/-- The largest chord between two of the k available outward normals. -/
theorem chord (odd : Odd k) (i j : Fin k) :
    |sin ((i.val:ℝ)*(π/k)-j.val*(π/k))| ≤ cos (π/(2*k)) := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  let t := π/(k:ℝ)
  have ht : (k:ℝ)*t = π := by unfold t; field_simp
  have ht0 : 0 < t := by unfold t; positivity
  let d := i.val - j.val + (j.val - i.val)
  have hd : d < k := by unfold d; omega
  have he : |(i.val:ℝ)*t-j.val*t| = d*t := by
    unfold d
    rcases le_total i.val j.val with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by gcongr))]
      ring
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by gcongr))]
      ring
  change |sin ((i.val:ℝ)*t-j.val*t)| ≤ _
  have hdt : (d:ℝ)*t ≤ π := by exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd.le) ht0.le).trans_eq ht
  rw [abs_sin_eq_sin_abs_of_abs_le_pi (he.trans_le hdt),he,← cos_pi_div_two_sub,
    ← cos_abs,show π/(2*(k:ℝ)) = t/2 by unfold t; ring]
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · have := pi_pos
    exact abs_le.mpr ⟨by linarith,by linarith [show (0:ℝ) ≤ d*t by positivity]⟩
  obtain ⟨m,hm⟩ := odd
  rcases show 2*d+1 ≤ k ∨ k+1 ≤ 2*d by omega with h|h
  · have ha : 2*(d:ℝ)+1 ≤ k := by exact_mod_cast h
    nlinarith [le_abs_self (π/2-d*t)]
  · have ha : (k:ℝ)+1 ≤ 2*d := by exact_mod_cast h
    nlinarith [neg_le_abs (π/2-d*t)]

def normal (t : ℝ) (i : Fin k) : ℝ × ℝ := (cos (2*i.val*t),sin (2*i.val*t))
def axis (t : ℝ) (p : Fin k) : ℝ × ℝ := (-sin (p.val*t),cos (p.val*t))

theorem paired (odd : Odd k) (i j : Fin k) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ p : Fin k, ∃ a : ℝ, |a| ≤ 4*ρ*cos (π/(2*k)) ∧
      (2*ρ) • (normal (π/k) i - normal (π/k) j) = a • axis (π/k) p := by
  let t := π/(k:ℝ)
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have ht : (k:ℝ)*t = π := by unfold t; field_simp
  let b := 4*ρ*sin ((i.val:ℝ)*t-j.val*t)
  have hb : |b| ≤ 4*ρ*cos (π/(2*k)) := by
    unfold b
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*ρ)]
    exact mul_le_mul_of_nonneg_left (chord odd i j) (by positivity)
  let u := (i.val:ℝ)*t+j.val*t
  have he : (2*ρ) • (normal t i - normal t j) = b • (-sin u,cos u) := by
    ext <;> simp only [normal,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
      smul_eq_mul,cos_sub_cos,sin_sub_sin,b,u] <;>
      rw [show (2*(i.val:ℝ)*t+2*j.val*t)/2 = i.val*t+j.val*t by ring,
          show (2*(i.val:ℝ)*t-2*j.val*t)/2 = i.val*t-j.val*t by ring] <;> ring
  by_cases h : i.val+j.val < k
  · refine ⟨⟨_,h⟩,b,hb,?_⟩
    simpa [axis,u,Nat.cast_add,add_mul,t] using he
  · let p : Fin k := ⟨i.val+j.val-k,by omega⟩
    refine ⟨p,-b,by simpa using hb,?_⟩
    have hu : u = (p.val:ℝ)*t+π := by
      simp only [p,u,Nat.cast_sub (le_of_not_gt h),Nat.cast_add]
      linarith
    rw [hu,sin_add_pi,cos_add_pi] at he
    change (2*ρ) • (normal t i - normal t j) = -b • axis t p
    rw [he]
    ext <;> simp [axis]


def det (u v : ℝ × ℝ) := u.1*v.2-u.2*v.1

lemma group_sum (p : ι → Fin k) (f : Fin k → ℝ) :
    ∑ i, f (p i) = ∑ j, (∑ i, if p i = j then (1:ℝ) else 0)*f j := by
  simp_rw [sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i => (if p i = j then (1:ℝ) else 0)*f j)]
  simp

/-- The full ordered determinant sum for any finite family of two-step displacements. -/
theorem determinant_bound (hk : 5 ≤ k) (odd : Odd k) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (v : ι → ℝ × ℝ) (hv : ∀ e, ∃ i j : Fin k,
      v e = (2*ρ) • (normal (π/k) i - normal (π/k) j)) :
    (∑ e, ∑ f, |det (v e) (v f)|) ≤
      (4*ρ*cos (π/(2*k)))^2 * (cot (π/(2*k))/k*(Fintype.card ι:ℝ)^2) := by
  let t := π/(k:ℝ)
  let L := 4*ρ*cos (π/(2*k))
  have pairs (e : ι) : ∃ p : Fin k, ∃ a : ℝ, |a| ≤ L ∧ v e = a • axis t p := by
    obtain ⟨i,j,h⟩ := hv e
    rw [h]
    exact paired odd i j ρ hρ
  choose p a ha he using pairs
  have one (e f : ι) : |det (v e) (v f)| ≤ L^2 * S t (p e) (p f) := by
    rw [he e,he f]
    have hdet : det (a e • axis t (p e)) (a f • axis t (p f)) =
        -(a e*a f)*sin ((p e).val*t-(p f).val*t) := by
      simp only [det,axis,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,sin_sub]
      ring
    rw [hdet,abs_mul,abs_neg,abs_mul,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (ha e) (ha f) (abs_nonneg _) ((abs_nonneg _).trans (ha e))) (abs_nonneg _)
  let N (j : Fin k) := ∑ i, if p i = j then (1:ℝ) else 0
  have total : ∑ j, N j = (Fintype.card ι:ℝ) := by
    simpa [N] using (group_sum p (fun _ => 1)).symm
  have group : ∑ e, ∑ f, S t (p e) (p f) = Q N (S t) := by
    rw [group_sum p (fun i => ∑ f, S t i (p f))]
    apply sum_congr rfl
    intro i _
    rw [group_sum p (S t i),mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc (N i) (N j) _).symm
  have h := bound (by omega : 2 ≤ k) N
  rw [total] at h
  refine le_trans (sum_le_sum fun e _ => sum_le_sum fun f _ => one e f) ?_
  simp_rw [← mul_sum]
  rw [group]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg L)


open MeasureTheory
theorem centre_bound [Nonempty ι] [DecidableEq ι]
    (hk : 5 ≤ k) (odd : Odd k) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (q v : ι → Fin 2 → ℝ)
    (hc : IsPreconnected (⋃ e, segment ℝ (q e) (q e + v e)))
    (hv : ∀ e, ∃ i j : Fin k, (v e 0,v e 1) =
      (2*ρ) • (normal (π/k) i - normal (π/k) j)) :
    volume (convexHull ℝ (⋃ e, segment ℝ (q e) (q e + v e))) ≤
      ENNReal.ofReal (4*ρ^2*cos (π/(2*k))^2 *
        (cot (π/(2*k))/k*(Fintype.card ι:ℝ)^2)) := by
  let w (e : ι) := (v e 0,v e 1)
  have hg : Dim.gsum v univ = ∑ e, ∑ f, |det (w e) (w f)| := by
    have hs : Fintype.piFinset (fun _ : Fin 2 => (univ : Finset ι)) = univ := by
      ext; simp
    rw [Dim.gsum,hs,← Fintype.sum_prod_type' (fun e f => |det (w e) (w f)|)]
    apply Fintype.sum_equiv (finTwoArrowEquiv ι)
    intro σ
    change |Dim.detF v σ| = |det (w (σ 0)) (w (σ 1))|
    simp [Dim.detF,Matrix.det_fin_two,det,w,mul_comm]
  refine (Dim.gori q v hc).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hg,show Nat.factorial 2 = 2 by decide]
  push_cast
  linarith [determinant_bound hk odd ρ hρ w hv]

end DiscreteGeometry.Sine
