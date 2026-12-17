module

public import DiscreteGeometry.Item15Sine

@[expose] public section
namespace DiscreteGeometry.Zigzag
open Finset Real
variable {k n : ℕ}

lemma crosses (f : ℕ → ℕ) (adj : ∀ i, i+1 < n →
    f i+1 = f (i+1) ∨ f (i+1)+1 = f i)
    {a b m : ℕ} (ha : a < n) (hb : b < n) (lo : f a ≤ m) (hi : m ≤ f b) :
    ∃ i < n, f i = m := by
  by_contra! h
  have same (i : ℕ) (h' : i < n) : f i < m ↔ f 0 < m := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have := ih (by omega)
      have h1 := h i (by omega)
      have h2 := h (i+1) h'
      have h3 := adj i h'
      omega
  have := same a ha
  have := same b hb
  have ha' := h a ha
  omega

lemma middle (f : ℕ → ℕ) (hn : 2 ≤ n) (adj : ∀ i, i+1 < n →
    f i+1 = f (i+1) ∨ f (i+1)+1 = f i) (lim : ∀ i < n, f i ≤ k) :
    ∃ m i j : ℕ, i < n ∧ j < n ∧ i ≠ j ∧
      (∀ r < n, 2*f r ≤ m+k ∧ m ≤ 2*f r+k) ∧
      2*f i ≤ m+2 ∧ m ≤ 2*f i+2 ∧ 2*f j ≤ m+2 ∧ m ≤ 2*f j+2 := by
  have hs : (range n).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨a,ha,hlo⟩ := exists_min_image _ f hs
  obtain ⟨b,hb,hhi⟩ := exists_max_image _ f hs
  have h1 := adj 0 (by omega)
  norm_num at h1
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have l0 := hlo 0 (mem_range.mpr (by omega))
  have l1 := hlo 1 (mem_range.mpr (by omega))
  have u0 := hhi 0 (mem_range.mpr (by omega))
  have u1 := hhi 1 (mem_range.mpr (by omega))
  have u := lim b hb'
  let m := f a + f b
  obtain ⟨i,hi,ei⟩ := crosses f adj ha' hb' (m := m/2) (by unfold m; omega) (by unfold m; omega)
  obtain ⟨j,hj,ej⟩ := crosses f adj ha' hb' (m := m/2+1) (by unfold m; omega) (by unfold m; omega)
  refine ⟨m,i,j,hi,hj,by intro h; subst j; omega,?_,by omega,by omega,by omega,by omega⟩
  intro r hr
  have := hlo r (mem_range.mpr hr)
  have := hhi r (mem_range.mpr hr)
  unfold m
  omega


theorem projected (hk : 5 ≤ k) (f : ℕ → ℕ) (hn : 2 ≤ n)
    (adj : ∀ i, i+1 < n → f i+1 = f (i+1) ∨ f (i+1)+1 = f i)
    (lim : ∀ i < n, f i ≤ k) :
    ∃ θ : ℝ, 2*cos (π/k) ≤ ∑ i ∈ range n, cos (f i*(π/k)-θ) := by
  obtain ⟨m,i,j,hi,hj,hne,all',hi1,hi2,hj1,hj2⟩ := middle f hn adj lim
  let t := π/(k:ℝ)
  have hk0 : 0 < k := by omega
  have ht : 0 < t := by unfold t; positivity
  have hkt : (k:ℝ)*t = π := by unfold t; field_simp
  let θ := (m:ℝ)*t/2
  refine ⟨θ,?_⟩
  have width (r b : ℕ) (h1 : 2*f r ≤ m+b) (h2 : m ≤ 2*f r+b) :
      |f r*t-θ| ≤ b*t/2 := by
    have l : 2*(f r:ℝ) ≤ m+(b:ℝ) := by exact_mod_cast h1
    have u : (m:ℝ) ≤ 2*(f r:ℝ)+b := by exact_mod_cast h2
    unfold θ
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have pos (r : ℕ) (hr : r < n) : 0 ≤ cos (f r*t-θ) := by
    have h := width r k (all' r hr).1 (all' r hr).2
    rw [hkt] at h
    exact cos_nonneg_of_mem_Icc (abs_le.mp h)
  have large (r : ℕ) (h1 : 2*f r ≤ m+2) (h2 : m ≤ 2*f r+2) :
      cos t ≤ cos (f r*t-θ) := by
    have h := width r 2 h1 h2
    norm_num at h
    rw [← cos_abs (f r*t-θ)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [show (1:ℝ) ≤ k by exact_mod_cast hk0]) (by linarith)
  have hs : ({i,j} : Finset ℕ) ⊆ range n := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    exact mem_range.mpr (by omega)
  calc
    _ ≤ ∑ r ∈ ({i,j} : Finset ℕ), cos (f r*t-θ) := by
      rw [sum_pair hne,two_mul]
      exact add_le_add (large i hi1 hi2) (large j hj1 hj2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun r hr _ => pos r (mem_range.mp hr)


noncomputable def proj (θ : ℝ) (x : Fin 2 → ℝ) := x 0*cos θ + x 1*sin θ

theorem disjoint (hk : 5 ≤ k) (f : ℕ → ℕ) (hn : 2 ≤ n)
    (adj : ∀ i, i+1 < n → f i+1 = f (i+1) ∨ f (i+1)+1 = f i)
    (lim : ∀ i < n, f i ≤ k)
    (R : ℝ) (hR : 0 < R) (c : ℕ → Fin 2 → ℝ)
    (step : ∀ i < n, ∀ θ, proj θ (c (i+1)) - proj θ (c i) =
      2*R*cos (π/k)*cos (f i*(π/k)-θ))
    (A B : Set (Fin 2 → ℝ))
    (ha : ∀ x ∈ A, ∀ θ, proj θ x - proj θ (c 0) ≤ R)
    (hb : ∀ x ∈ B, ∀ θ, proj θ (c n) - proj θ x ≤ R) : Disjoint A B := by
  obtain ⟨θ,hθ⟩ := projected hk f hn adj lim
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hlt : π/k < π/4 := by
    rw [div_lt_iff₀ hk0]; nlinarith [pi_pos]
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/(k:ℝ)) (by linarith [pi_pos] : π/4 ≤ π) hlt
  rw [cos_pi_div_four] at hc
  have hp : 0 < cos (π/k) := lt_trans (by positivity) hc
  have hsq : 1 < 2*cos (π/k)^2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  have hh : 2*R < proj θ (c n)-proj θ (c 0) := by
    calc
      2*R < 2*R*cos (π/k)*(2*cos (π/k)) := by nlinarith [mul_lt_mul_of_pos_left hsq hR]
      _ ≤ 2*R*cos (π/k)*∑ i ∈ range n, cos (f i*(π/k)-θ) :=
        mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = _ := by
        rw [mul_sum,← sum_range_sub (fun i => proj θ (c i)) n]
        exact sum_congr rfl fun i hi => (step i (mem_range.mp hi) θ).symm
  exact Set.disjoint_left.mpr fun x hx hy => by linarith [ha x hx θ,hb x hy θ]

/-- Continue alternating on the last side to accommodate leftover cells. -/
def dir (k l i : ℕ) :=
  let s := min (i/(2*l)) (k-1)
  if i%2 = s%2 then s else s+1

lemma dir_bound (hk : 5 ≤ k) (l i : ℕ) : dir k l i ≤ k := by
  unfold dir
  dsimp
  split <;> omega

lemma dir_step (k l i : ℕ) (hl : 0 < l) :
    dir k l i+1 = dir k l (i+1) ∨ dir k l (i+1)+1 = dir k l i := by
  have h : (i+1)/(2*l) ≤ i/(2*l)+1 := by
    have hp : 0 < 2*l := by omega
    have he := Nat.div_add_mod i (2*l)
    have hm := Nat.mod_lt i hp
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hp]
    nlinarith
  have mono : i/(2*l) ≤ (i+1)/(2*l) := Nat.div_le_div_right (Nat.le_succ i)
  have jump : i/(2*l) ≠ (i+1)/(2*l) → i%2 = 1 := by
    intro hd
    have hp : 0 < 2*l := by omega
    have he := Nat.div_add_mod i (2*l)
    have hm := Nat.mod_lt i hp
    have hb := (Nat.le_div_iff_mul_le hp).mp
      (show i/(2*l)+1 ≤ (i+1)/(2*l) by omega)
    have heq : i+1 = 2*(l*(i/(2*l)+1)) := by nlinarith
    omega
  simp only [dir]
  split_ifs <;> omega

theorem chain_disjoint (hk : 5 ≤ k) (l : ℕ) (hl : 0 < l)
    (R : ℝ) (hR : 0 < R) (c : ℕ → Fin 2 → ℝ)
    (step : ∀ i θ, proj θ (c (i+1)) - proj θ (c i) =
      2*R*cos (π/k)*cos (dir k l i*(π/k)-θ))
    (P : ℕ → Set (Fin 2 → ℝ))
    (cover : ∀ i, ∀ x ∈ P i, ∀ θ, |proj θ x - proj θ (c i)| ≤ R)
    (a b : ℕ) (hab : a+2 ≤ b) : Disjoint (P a) (P b) := by
  have he : a+(b-a) = b := by omega
  apply disjoint hk (fun i => dir k l (a+i)) (n := b-a) (by omega)
    (by intro i _; simpa [Nat.add_assoc] using dir_step k l (a+i) hl)
    (fun i _ => dir_bound hk l (a+i)) R hR (fun i => c (a+i))
    (by intro i _ θ; simpa [Nat.add_assoc] using step (a+i) θ)
  · intro x hx θ
    exact (abs_le.mp (cover a x hx θ)).2
  · intro x hx θ
    rw [he]
    linarith [(abs_le.mp (cover b x hx θ)).1]
end DiscreteGeometry.Zigzag
