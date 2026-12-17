module

public import DiscreteGeometry.Item15Runs
public import DiscreteGeometry.Item15Upper
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section
noncomputable section
namespace DiscreteGeometry.Regular
open Real MeasureTheory SimpleGraph Sine Zigzag Fan
variable {k n : ℕ}

def center (k l : ℕ) (ρ : ℝ) (i : ℕ) : Plane :=
  ![-(centres k l ρ i).2,(centres k l ρ i).1]

lemma diff (k l : ℕ) (ρ : ℝ) (i : ℕ) :
    (center k l ρ (i+1) 0-center k l ρ i 0,center k l ρ (i+1) 1-center k l ρ i 1) =
    (2*ρ) • (-cos (dir k l i*(π/k)),-sin (dir k l i*(π/k))) := by
  ext <;> simp [center,centres,tang] <;> ring

lemma parity (k l i : ℕ) : dir k l i % 2 = i % 2 := by
  simp only [dir]
  split <;> omega

def part (n : ℕ) : Set (Fin n) := {i | i.val%2 = 1}

lemma small (n : ℕ) : 2*Nat.card (part n) ≤ n := by
  let f : (part n) → Fin (n/2) := fun i => ⟨i.val.val/2,by
    have hi : i.val.val%2 = 1 := i.property
    omega⟩
  have inj : Function.Injective f := by
    intro i j h
    have hi : i.val.val%2 = 1 := i.property
    have hj : j.val.val%2 = 1 := j.property
    have he : i.val.val/2 = j.val.val/2 := congrArg Fin.val h
    apply Subtype.ext
    apply Fin.ext
    omega
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at h
  omega

lemma forward (hk : 5 ≤ k) (odd : Odd k) (l : ℕ) (ρ : ℝ) (i : ℕ) :
    ∃ j : Fin k, (center k l ρ (i+1) 0-center k l ρ i 0,center k l ρ (i+1) 1-center k l ρ i 1) =
    (if i%2=1 then (2*ρ) else -(2*ρ)) • normal (π/k) j := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ht : (k:ℝ)*(π/k) = π := by field_simp
  have hp := parity k l i
  have hb := dir_bound hk l i
  obtain ⟨m,hm⟩ := odd
  rw [diff]
  split_ifs with h
  · by_cases he : dir k l i = k
    · refine ⟨⟨0,by omega⟩,?_⟩
      simp [normal,he,ht]
    · let a : Fin k := ⟨(dir k l i+k)/2,by omega⟩
      have heq : 2*(a.val:ℝ) = (dir k l i:ℝ)+k := by
        exact_mod_cast (show 2*a.val = dir k l i+k by unfold a; simp only; omega)
      refine ⟨a,?_⟩
      rw [normal,heq,add_mul,ht,cos_add_pi,sin_add_pi]
  · let a : Fin k := ⟨dir k l i/2,by omega⟩
    have heq : 2*(a.val:ℝ) = dir k l i := by
      exact_mod_cast (show 2*a.val = dir k l i by unfold a; simp only; omega)
    refine ⟨a,?_⟩
    rw [normal,heq]
    ext <;> simp

lemma directed (hk : 5 ≤ k) (odd : Odd k) (l : ℕ) (ρ : ℝ)
    (x : Fin n) (hx : x ∈ part n) (y : Fin n) (h : (pathGraph n).Adj x y) :
    ∃ i : Fin k,
      (center k l ρ y 0-center k l ρ x 0,center k l ρ y 1-center k l ρ x 1) =
      (2*ρ) • normal (π/k) i := by
  change x.val%2=1 at hx
  rcases pathGraph_adj.mp h with h|h
  · obtain ⟨i,hi⟩ := forward hk odd l ρ x
    exact ⟨i,by simpa [h,hx] using hi⟩
  · obtain ⟨i,hi⟩ := forward hk odd l ρ y
    rw [if_neg (by omega),neg_smul] at hi
    refine ⟨i,?_⟩
    rw [← neg_inj,← hi]
    ext <;> simp [h] <;> ring

def cap (R : ℝ) (z p : Plane) := ∀ θ : ℝ, |Zigzag.proj θ p-Zigzag.proj θ z| ≤ R
def faces (k : ℕ) (a : Prop) (z p : Plane) (j : Fin k) : ℝ := by
  classical
  let θ := 2*j.val*(π/k)
  exact if a then Zigzag.proj θ p - Zigzag.proj θ z else Zigzag.proj θ z - Zigzag.proj θ p

def cell (k : ℕ) (ρ R : ℝ) (a : Prop) (z : Plane) : Set Plane :=
  {p | cap R z p ∧ ∀ j : Fin k, faces k a z p j ≤ ρ}
def strictCell (k : ℕ) (ρ R : ℝ) (a : Prop) (z : Plane) : Set Plane :=
  {p | cap R z p ∧ ∀ j : Fin k, faces k a z p j < ρ}

lemma separate_adj {a b : Prop} (ha : a) (hb : ¬b) (z w : Plane) (ρ R : ℝ)
    (hs : ∃ j : Fin k, (w 0-z 0,w 1-z 1) = (2*ρ) • normal (π/k) j) :
    Disjoint (strictCell k ρ R a z) (strictCell k ρ R b w) := by
  obtain ⟨j,hj⟩ := hs
  have h0 := congrArg Prod.fst hj
  have h1 := congrArg Prod.snd hj
  simp only [normal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h0 h1
  apply Set.disjoint_left.mpr
  intro p hp hq
  have u := hp.2 j
  have v := hq.2 j
  simp only [faces,ite_eq_left ha,ite_eq_right hb,Zigzag.proj] at u v
  let θ := 2*j.val*(π/k)
  have he : (w 0-z 0)*cos θ+(w 1-z 1)*sin θ = 2*ρ := by
    rw [h0,h1]
    change 2*ρ*cos θ*cos θ+2*ρ*sin θ*sin θ = _
    linear_combination 2*ρ * cos_sq_add_sin_sq θ
  unfold θ at he
  linarith

lemma far (hk : 5 ≤ k) (l : ℕ) (hl : 0 < l)
    (R : ℝ) (hR : 0 < R) (a b : ℕ) (hab : a+2 ≤ b) :
    let c := center k l (R*cos (π/k))
    Disjoint {p | cap R (c a) p} {p | cap R (c b) p} := by
  let c := center k l (R*cos (π/k))
  let d := fun i => -c i
  have step (i : ℕ) (θ : ℝ) : Zigzag.proj θ (d (i+1))-Zigzag.proj θ (d i) =
      2*R*cos (π/k)*cos (dir k l i*(π/k)-θ) := by
    have h := diff k l (R*cos (π/k)) i
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h0 h1
    simp only [Zigzag.proj,d,c,Pi.neg_apply,cos_sub]
    linear_combination -cos θ * h0 - sin θ * h1
  have dis := chain_disjoint hk l hl R hR d step (fun i => {p | cap R (d i) p})
    (fun _ _ h => h) a b hab
  have neg (i : ℕ) (p : Plane) (hp : cap R (c i) p) : cap R (d i) (-p) := by
    intro θ
    rw [show Zigzag.proj θ (-p)-Zigzag.proj θ (d i) =
      -(Zigzag.proj θ p-Zigzag.proj θ (c i)) by simp [Zigzag.proj,d]; ring,abs_neg]
    exact hp θ
  exact Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp dis (neg a p hp) (neg b p hq)

structure Layout (k n : ℕ) (ρ R : ℝ) where
  G : SimpleGraph (Fin n)
  A : Set (Fin n)
  c : Fin n → Plane
  conn : G.Connected
  alt : TwoStep.Alternates G A
  nonempty : A.Nonempty
  smaller : 2*Nat.card A ≤ n
  step : ∀ x ∈ A, ∀ y, G.Adj x y → ∃ j : Fin k,
    (c y 0-c x 0,c y 1-c x 1) = (2*ρ) • normal (π/k) j
  packing : ∀ x y : Fin n, x ≠ y → Disjoint (strictCell k ρ R (x ∈ A) (c x))
    (strictCell k ρ R (y ∈ A) (c y))

def region {ρ R : ℝ} (L : Layout k n ρ R) := ⋃ x, cell k ρ R (x ∈ L.A) (L.c x)

def zig (hk : 5 ≤ k) (odd : Odd k) (hn : 2*k+1 ≤ n) (R : ℝ) (hR : 0 < R) :
    Layout k n (R*cos (π/k)) R where
  G := pathGraph n
  A := part n
  c := fun x => center k ((n-1)/(2*k)) (R*cos (π/k)) x
  conn := connected_pathGraph.mpr (by omega)
  alt := by
    intro x y h
    rw [pathGraph_adj] at h
    change x.val%2=1 ↔ ¬ y.val%2=1
    omega
  nonempty := ⟨⟨1,by omega⟩,rfl⟩
  smaller := small n
  step := directed hk odd _ _
  packing := by
    intro x y h
    let l := (n-1)/(2*k)
    have hl : 0 < l := Nat.div_pos (by omega) (by omega)
    by_cases had : (pathGraph n).Adj x y
    · by_cases hx : x ∈ part n
      · have hy : y ∉ part n := by
          rw [pathGraph_adj] at had
          change x.val%2=1 at hx
          change ¬ y.val%2=1
          omega
        exact separate_adj hx hy _ _ _ _ (directed hk odd l _ x hx y had)
      · have hy : y ∈ part n := by
          rw [pathGraph_adj] at had
          change ¬ x.val%2=1 at hx
          change y.val%2=1
          omega
        exact (separate_adj hy hx _ _ _ _ (directed hk odd l _ y hy x had.symm)).symm
    · rw [pathGraph_adj] at had
      rcases show x.val+2 ≤ y.val ∨ y.val+2 ≤ x.val by omega with he|he
      · exact (far hk l hl R hR x y he).mono (fun _ ha => ha.1) (fun _ hb => hb.1)
      · exact (far hk l hl R hR y x he).symm.mono (fun _ ha => ha.1) (fun _ hb => hb.1)

def coeff (k : ℕ) (ρ : ℝ) := ρ^2*cos (π/(2*k))^2 * (cot (π/(2*k))/k)

lemma coeff_pos (hk : 5 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) : 0 < coeff k ρ := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have ht : π/(2*k) < π/2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have ht0 : 0 < π/(2*k) := by positivity
  have hc := cos_pos_of_mem_Ioo (show π/(2*k) ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht⟩)
  have hs := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  unfold coeff
  rw [cot_eq_cos_div_sin]
  positivity

theorem layout_upper (hk : 5 ≤ k) (odd : Odd k) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (L : Layout k n ρ R) :
    volume (convexHull ℝ (region L)) ≤ ENNReal.ofReal
      (coeff k ρ*(n:ℝ)^2 + 16*ρ*(R+2*ρ)*n+4*(R+2*ρ)^2) := by
  have cover (p : Plane) (hp : p ∈ region L) : ∃ x, ∀ i, |p i-L.c x i| ≤ R := by
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hp
    refine ⟨x,fun i => ?_⟩
    fin_cases i
    · simpa [Zigzag.proj] using hx.1 0
    · simpa [Zigzag.proj] using hx.1 (π/2)
  rcases subsingleton_or_nontrivial L.A with h|h
  · have hc := coeff_pos hk hρ
    refine (singleton_upper L.G L.A L.conn L.alt L.nonempty L.c ρ R hρ hR.le L.step _ cover).trans ?_
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
  · simpa [coeff] using smaller_upper L.G L.A L.conn L.alt (by simpa using L.smaller)
      L.c hk odd ρ R hρ hR.le L.step _ cover

def best (k n : ℕ) (ρ R : ℝ) := ⨆ L : Layout k n ρ R, volume (convexHull ℝ (region L))

theorem bounds (hk : 5 ≤ k) (odd : Odd k) (hn : 2*k+1 ≤ n) (R : ℝ) (hR : 0 < R) :
    let ρ := R*cos (π/k)
    ENNReal.ofReal (coeff k ρ*((n:ℝ)-2*k)^2) ≤ best k n ρ R ∧
    best k n ρ R ≤ ENNReal.ofReal (coeff k ρ*(n:ℝ)^2 + 16*ρ*(R+2*ρ)*n+4*(R+2*ρ)^2) := by
  let ρ := R*cos (π/k)
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hρ : 0 < ρ := by
    apply mul_pos hR
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [pi_pos,show 0 < π/(k:ℝ) by positivity]
    · rw [div_lt_iff₀ hk0]; nlinarith [pi_pos]
  let L := zig hk odd hn R hR
  refine ⟨le_trans ?_ (le_iSup (fun M : Layout k n ρ R => volume (convexHull ℝ (region M))) L),
    iSup_le fun M => layout_upper hk odd hρ hR M⟩
  let F := xy '' region L
  let u : ℝ × ℝ := (0,1)
  have hu : u ≠ 0 := by simp [u,Prod.ext_iff]
  have mem (i : ℕ) (hi : i < n) : centres k ((n-1)/(2*k)) ρ i ∈ HullPlane.align u '' F := by
    let x : Fin n := ⟨i,hi⟩
    have hz : L.c x ∈ region L := by
      apply Set.mem_iUnion.mpr
      refine ⟨x,?_,?_⟩
      · intro θ; simpa using hR.le
      · intro j
        unfold faces
        split <;> simp [show 0 ≤ R*cos (π/k) from hρ.le]
    refine ⟨xy (L.c x),⟨L.c x,hz,rfl⟩,?_⟩
    change HullPlane.align u (xy (center k ((n-1)/(2*k)) ρ i)) = _
    ext <;> simp [HullPlane.align,u,xy,center]
  have h := zigzag_lower k n hk hn ρ hρ _ mem
  rw [← LinearMap.image_convexHull,HullPlane.volume_image_align hu] at h
  rw [← xy_area (region L)]
  exact h

theorem linear_error (hk : 5 ≤ k) (odd : Odd k) (R : ℝ) (hR : 0 < R) :
    let ρ := R*cos (π/k)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2*k+1 ≤ n →
      |(best k n ρ R).toReal - coeff k ρ*(n:ℝ)^2| ≤ C*n := by
  let ρ := R*cos (π/k)
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hρ : 0 < ρ := by
    apply mul_pos hR
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [pi_pos,show 0 < π/(k:ℝ) by positivity]
    · rw [div_lt_iff₀ hk0]; nlinarith [pi_pos]
  have hc := coeff_pos hk hρ
  let D := R+2*ρ
  have hd : 0 < D := by unfold D; positivity
  refine ⟨4*k*coeff k ρ + 16*ρ*D + 4*D^2,by positivity,?_⟩
  intro n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h := bounds hk odd hn R hR
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2
  have lo := ENNReal.toReal_mono hf h.1
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2
  change ENNReal.toReal (ENNReal.ofReal (coeff k ρ*((n:ℝ)-2*k)^2)) ≤ (best k n ρ R).toReal at lo
  change (best k n ρ R).toReal ≤ ENNReal.toReal (ENNReal.ofReal (coeff k ρ*(n:ℝ)^2+16*ρ*D*n+4*D^2)) at hi
  rw [ENNReal.toReal_ofReal (by positivity)] at lo hi
  change |(best k n ρ R).toReal-coeff k ρ*(n:ℝ)^2| ≤ _
  apply abs_le.mpr
  constructor
  · linarith [show 0 ≤ 4*(k:ℝ)^2*coeff k ρ by positivity,
      show 0 ≤ 16*ρ*D*n by positivity,show 0 ≤ 4*D^2*n by positivity]
  · linarith [show 0 ≤ 4*(k:ℝ)*coeff k ρ*n by positivity,
      mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]

/-- Unit side length, measured in units of one regular cell. -/
def M (k n : ℕ) : ℝ :=
  let R := 1/(2*sin (π/k))
  (best k n (R*cos (π/k)) R).toReal / ((k:ℝ)/4*cot (π/k))

theorem odd_polygon (hk : 5 ≤ k) (odd : Odd k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2*k+1 ≤ n →
      |M k n - cos (π/(2*k))^2 * (cot (π/k)*cot (π/(2*k))/(k:ℝ)^2) * (n:ℝ)^2| ≤ C*n := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have ht : π/k < π/2 := by rw [div_lt_iff₀ hk0]; nlinarith [pi_pos]
  have ht0 : 0 < π/k := by positivity
  have hs := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo (show π/k ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht⟩)
  let R := 1/(2*sin (π/k))
  let A := (k:ℝ)/4*cot (π/k)
  have hR : 0 < R := by unfold R; positivity
  have hA : 0 < A := by unfold A; rw [cot_eq_cos_div_sin]; positivity
  obtain ⟨C,hC,h⟩ := linear_error hk odd R hR
  refine ⟨C/A,div_pos hC hA,?_⟩
  intro n hn
  have he : cos (π/(2*k))^2 * (cot (π/k)*cot (π/(2*k))/(k:ℝ)^2) =
      coeff k (R*cos (π/k))/A := by
    unfold coeff R A
    rw [cot_eq_cos_div_sin (π/k)]
    field_simp
    <;> ring
  rw [he,div_mul_eq_mul_div _ A ((n:ℝ)^2),div_mul_eq_mul_div C A (n:ℝ)]
  change |(best k n (R*cos (π/k)) R).toReal/A - _/A| ≤ _
  rw [← sub_div,abs_div,abs_of_pos hA]
  exact div_le_div_of_nonneg_right (h n hn) hA.le
end DiscreteGeometry.Regular
