module

public import DiscreteGeometry.Item15Fan
public import DiscreteGeometry.Item15Zigzag

@[expose] public section
noncomputable section
namespace DiscreteGeometry.Fan
open Real MeasureTheory Zigzag

def tang (t : ℝ) (i : ℕ) : ℝ × ℝ := (-sin (i*t),cos (i*t))

set_option maxHeartbeats 800000 in
lemma pair_indices {k l j : ℕ} (hj : j < k) (hl : 0 < l) (m : ℕ) (hm : m < l) (t : ℝ) :
    tang t (dir k l (2*l*j+2*m)) + tang t (dir k l (2*l*j+2*m+1)) =
    tang t j + tang t (j+1) := by
  have h (a : ℕ) (ha : a ≤ 1) : (2*l*j+2*m+a)/(2*l) = j := by
    have hp : 0 < 2*l := by omega
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul hp]
      nlinarith
    · rw [Nat.le_div_iff_mul_le hp]; nlinarith
  have h0 := h 0 (by omega)
  rw [Nat.add_zero] at h0
  simp only [dir,h0,h 1 (by omega),min_eq_left (show j ≤ k-1 by omega)]
  rw [show (2*l*j+2*m)%2 = 0 by rw [mul_assoc]; omega,
      show (2*l*j+2*m+1)%2 = 1 by rw [mul_assoc]; omega]
  rcases show j%2=0 ∨ j%2=1 by omega with he|he <;> simp [he,add_comm]

lemma chord (t ρ : ℝ) (l j : ℕ) (hs : 0 < sin (t/2)) :
    let r := (4*ρ*l*cos (t/2))/(2*sin (t/2))
    ray r t (j+1) - ray r t j =
      ((l:ℝ)*(2*ρ)) • (tang t j + tang t (j+1)) := by
  dsimp only
  have h1 : (((j+1:ℕ):ℝ)*t-j*t)/2 = t/2 := by push_cast; ring
  have h2 : ((j:ℝ)*t-((j+1:ℕ):ℝ)*t)/2 = -(t/2) := by push_cast; ring
  have h3 : ((j:ℝ)*t+((j+1:ℕ):ℝ)*t)/2 = (((j+1:ℕ):ℝ)*t+j*t)/2 := by ring
  ext
  · simp only [ray,tang,Prod.fst_sub,Prod.smul_fst,Prod.fst_add,smul_eq_mul]
    rw [← mul_sub,cos_sub_cos,← neg_add, sin_add_sin,h1,h2,h3,cos_neg]
    field_simp
    <;> ring
  · simp only [ray,tang,Prod.snd_sub,Prod.smul_snd,Prod.snd_add,smul_eq_mul]
    rw [← mul_sub,sin_sub_sin,cos_add_cos,h1,h2,h3,cos_neg]
    field_simp
    <;> ring

lemma endpoint {k l : ℕ} (hl : 0 < l) (t ρ : ℝ) (hs : 0 < sin (t/2))
    (c : ℕ → ℝ × ℝ)
    (start : c 0 = ray ((4*ρ*l*cos (t/2))/(2*sin (t/2))) t 0)
    (step : ∀ i, c (i+1) = c i + (2*ρ) • tang t (dir k l i))
    (j : ℕ) (hj : j ≤ k) :
    c (2*l*j) = ray ((4*ρ*l*cos (t/2))/(2*sin (t/2))) t j := by
  induction j with
  | zero => simpa using start
  | succ j ih =>
    have run (m : ℕ) (hm : m ≤ l) :
        c (2*l*j+2*m) = c (2*l*j) + ((m:ℝ)*(2*ρ)) • (tang t j + tang t (j+1)) := by
      induction m with
      | zero => simp
      | succ m h =>
        rw [show 2*l*j+2*(m+1) = 2*l*j+2*m+1+1 by omega,step,step (2*l*j+2*m),
          add_assoc,← smul_add,pair_indices hj hl m hm t,h (by omega)]
        push_cast
        rw [add_mul,one_mul,add_smul,add_assoc]
    rw [Nat.mul_succ,run l le_rfl,ih (by omega)]
    have he := chord t ρ l j hs
    dsimp only at he
    rw [← he,add_sub_cancel]
def centres (k l : ℕ) (ρ : ℝ) : ℕ → ℝ × ℝ
  | 0 => ray ((4*ρ*l*cos (π/(2*k)))/(2*sin (π/(2*k)))) (π/k) 0
  | i+1 => centres k l ρ i + (2*ρ) • tang (π/k) (dir k l i)

set_option maxHeartbeats 1000000 in
theorem zigzag_lower (k n : ℕ) (hk : 5 ≤ k) (hn : 2*k+1 ≤ n)
    (ρ : ℝ) (hρ : 0 < ρ) (P : Set (ℝ × ℝ))
    (hP : ∀ i < n, centres k ((n-1)/(2*k)) ρ i ∈ P) :
    ENNReal.ofReal (ρ^2*cos (π/(2*k))^2 * (cot (π/(2*k))/k)*((n:ℝ)-2*k)^2) ≤
      volume (convexHull ℝ P) := by
  let l := (n-1)/(2*k)
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hp : 0 < 2*k := by omega
  have hl : 0 < l := (Nat.div_pos (by omega) hp)
  have hhi : 2*k*l ≤ n-1 := Nat.mul_div_le _ _
  have hlo : n-1 < 2*k*(l+1) := by
    have := Nat.mod_lt (n-1) hp
    have he : 2*k*l+(n-1)%(2*k) = n-1 := Nat.div_add_mod _ _
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have ht : π/(2*k) < π/2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have ht0 : 0 < π/(2*k) := by positivity
  have hc := cos_pos_of_mem_Ioo (show π/(2*k) ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht⟩)
  have hs := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hcot : 0 < cot (π/(2*k)) := by rw [cot_eq_cos_div_sin]; exact div_pos hc hs
  let b := 4*ρ*l*cos (π/(2*k))
  have ends (j : ℕ) (hj : j ≤ k) : ray (b/(2*sin (π/(2*k)))) (π/k) j ∈ P := by
    have he : π/(2*(k:ℝ)) = π/k/2 := by ring
    have h := endpoint (k := k) hl (π/(k:ℝ)) ρ (show 0 < sin (π/(k:ℝ)/2) from he ▸ hs) (centres k l ρ)
      (by rw [← he,centres]) (fun i => centres.eq_2 k l ρ i) j hj
    rw [← he] at h
    unfold b
    rw [← h]
    apply hP
    have hh : 2*l*j ≤ 2*k*l := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hj)
    omega
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (lower hk (b := b) (by unfold b; positivity) P ends)
  have hlo' : (n:ℝ) ≤ 2*k*l+2*(k:ℝ) := by
    exact_mod_cast (show n ≤ 2*k*l+2*k by rw [Nat.mul_add,Nat.mul_one] at hlo; omega)
  have hn' : 2*(k:ℝ) ≤ n := by exact_mod_cast (show 2*k ≤ n by omega)
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hn') (show (n:ℝ)-2*k ≤ 2*k*l by linarith) 2
  refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ρ^2*cos (π/(2*k))^2 * (cot (π/(2*k))/k))).trans_eq ?_
  unfold b
  field_simp
  <;> ring

end DiscreteGeometry.Fan
