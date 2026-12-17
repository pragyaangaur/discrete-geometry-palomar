module

public import DiscreteGeometry.Polyhex.ExactArea
public import DiscreteGeometry.Item23

@[expose] public section

/-! The three-arm family of asymptotically optimal polyhexes. -/
namespace DiscreteGeometry.HexArms
open MeasureTheory Set Finset

def pt (t j : ℕ) : Polyhex.Cell :=
  if j ≤ t then (j,0)
  else if j ≤ 2*t then (0,-((j : ℤ)-t))
  else (-((j : ℤ)-2*t),(j : ℤ)-2*t)

def cells (t : ℕ) : Finset Polyhex.Cell := (range (3*t+1)).image (pt t)

def parent (t j : ℕ) : ℕ := if j=t+1 ∨ j=2*t+1 then 0 else j-1

lemma pt_inj (t : ℕ) {i j : ℕ} (h : pt t i = pt t j) : i=j := by
  unfold pt at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

set_option maxHeartbeats 1000000 in
lemma pt_step (t j : ℕ) (hj : 1 ≤ j) :
    pt t j - pt t (parent t j) ∈ Polyhex.units := by
  unfold parent pt
  split_ifs <;> simp_all [Polyhex.units,Prod.ext_iff] <;> omega

def growth (t : ℕ) : Polyhex.Growth (cells t) where
  s := 3*t
  pt := pt t
  par := parent t
  par_lt := by intro j hj _; simp only [parent]; split_ifs <;> omega
  step := by intro j hj _; exact pt_step t j hj
  image_eq := rfl
  injOn := by intro i _ j _ h; exact pt_inj t h

theorem card_cells (t : ℕ) : (cells t).card = 3*t+1 := (growth t).card_eq.symm

/-- A growth order supplies edge connectivity, as well as an enumeration of the cells. -/
lemma polyhex_of_growth {S : Finset Polyhex.Cell} (g : Polyhex.Growth S) : Polyhex.IsPolyhex S := by
  refine ⟨⟨g.pt 0,g.pt_mem (by omega)⟩,?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let root : ↥(S : Set Polyhex.Cell) := ⟨g.pt 0,g.pt_mem (by omega)⟩
  have reach : ∀ j (hj : j ≤ g.s),
      (Polyhex.hexGraph.induce (S : Set Polyhex.Cell)).Reachable root ⟨g.pt j,g.pt_mem hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      by_cases h0 : j=0
      · subst j; rfl
      · have hj1 : 1 ≤ j := by omega
        have hp := g.par_lt j hj1 hj
        have hadj : (Polyhex.hexGraph.induce (S : Set Polyhex.Cell)).Adj
            ⟨g.pt (g.par j),g.pt_mem (by omega)⟩ ⟨g.pt j,g.pt_mem hj⟩ := g.step j hj1 hj
        exact (ih _ hp (by omega)).trans hadj.reachable
  refine ⟨root,?_⟩
  intro v
  obtain ⟨j,hj,he⟩ := g.mem_iff.mp v.property
  have hv : (⟨g.pt j,g.pt_mem hj⟩ : ↥(S : Set Polyhex.Cell)) = v := Subtype.ext he
  rw [← hv]
  exact reach j hj

theorem cells_polyhex (t : ℕ) : Polyhex.IsPolyhex (cells t) := polyhex_of_growth (growth t)

lemma pt_bounds (t j : ℕ) (hj : j ≤ 3*t) :
    (pt t j).1+2*(pt t j).2 ≤ t ∧ (pt t j).1-(pt t j).2 ≤ t ∧
      -2*(pt t j).1-(pt t j).2 ≤ t := by
  unfold pt
  split_ifs <;> simp only [Prod.fst,Prod.snd] <;> omega

lemma in_triangle (t : ℕ) (ht : 0 < t) (x y : ℝ)
    (h1 : x+2*y ≤ t) (h2 : x-y ≤ t) (h3 : -2*x-y ≤ t) :
    (x,y) ∈ HullPlane.tri ((t : ℝ),0) (0,-(t : ℝ)) (-(t : ℝ),t) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hp : (0 : ℝ) < 3*t := by positivity
  refine ⟨(((t : ℝ)-x-2*y)/(3*t),((t : ℝ)-x+y)/(3*t)),⟨?_,?_,?_⟩,?_⟩
  · exact div_nonneg (by linarith) hp.le
  · exact div_nonneg (by linarith) hp.le
  · simp only [Prod.fst,Prod.snd]
    rw [← add_div,div_le_iff₀ hp]
    linarith
  · ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    all_goals field_simp
    all_goals ring

lemma tip0 (t : ℕ) : Polyhex.toPlane (pt t t) = ((t : ℝ),0) := by simp [pt,Polyhex.toPlane]
lemma tip1 (t : ℕ) : Polyhex.toPlane (pt t (2*t)) = (0,-(t : ℝ)) := by
  by_cases ht : t=0
  · subst t; simp [pt,Polyhex.toPlane]
  · simp [pt,show ¬2*t ≤ t by omega,Polyhex.toPlane]
    ring
lemma tip2 (t : ℕ) : Polyhex.toPlane (pt t (3*t)) = (-(t : ℝ),(t : ℝ)) := by
  by_cases ht : t=0
  · subst t; simp [pt,Polyhex.toPlane]
  · simp [pt,show ¬3*t ≤ t by omega,show ¬3*t ≤ 2*t by omega,Polyhex.toPlane]
    constructor <;> ring

/-- The centre hull of the three-arm polyhex is the triangle joining its three tips. -/
theorem centre_hull (t : ℕ) (ht : 0 < t) :
    convexHull ℝ (Polyhex.toPlane '' (cells t : Set Polyhex.Cell)) =
      HullPlane.tri ((t : ℝ),0) (0,-(t : ℝ)) (-(t : ℝ),t) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (HullPlane.convex_tri _ _ _)
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨j,hj,rfl⟩ := (growth t).mem_iff.mp hc
    change j ≤ 3*t at hj
    obtain ⟨h1,h2,h3⟩ := pt_bounds t j hj
    apply in_triangle t ht
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact_mod_cast h3
  · apply HullPlane.tri_subset (convex_convexHull ℝ _)
    · rw [← tip0 t]
      exact subset_convexHull ℝ _ ⟨_,(growth t).pt_mem (by change t ≤ 3*t; omega),rfl⟩
    · rw [← tip1 t]
      exact subset_convexHull ℝ _ ⟨_,(growth t).pt_mem (by change 2*t ≤ 3*t; omega),rfl⟩
    · rw [← tip2 t]
      exact subset_convexHull ℝ _ ⟨_,(growth t).pt_mem (by change 3*t ≤ 3*t; omega),rfl⟩

theorem centre_area (t : ℕ) (ht : 0 < t) :
    volume (convexHull ℝ (Polyhex.toPlane '' (cells t : Set Polyhex.Cell))) =
      ENNReal.ofReal (3*(t : ℝ)^2/2) := by
  rw [centre_hull t ht,HullPlane.volume_tri]
  have he : HullPlane.det2 ((0,-(t : ℝ))-((t : ℝ),0))
      ((-(t : ℝ),(t : ℝ))-((t : ℝ),0)) = -3*(t : ℝ)^2 := by
    simp [HullPlane.det2];ring
  rw [he,abs_of_nonpos (by nlinarith [sq_nonneg (t : ℝ)])]
  congr 1
  ring

lemma form_bounds (t j : ℕ) (hj : j ≤ 3*t) :
    -2*(t : ℤ) ≤ Polyhex.form 0 (pt t j) ∧ Polyhex.form 0 (pt t j) ≤ t ∧
    -2*(t : ℤ) ≤ Polyhex.form 1 (pt t j) ∧ Polyhex.form 1 (pt t j) ≤ t ∧
    -(t : ℤ) ≤ Polyhex.form 2 (pt t j) ∧ Polyhex.form 2 (pt t j) ≤ 2*t := by
  unfold pt
  split_ifs <;> simp only [Polyhex.form,Prod.fst,Prod.snd] <;> omega

/-- All three axial widths are exactly `3*t`. -/
theorem widths (t : ℕ) (ht : 0 < t) : Polyhex.Wsum (cells t) = 9*(t : ℤ) := by
  have p0 : pt t t = ((t : ℤ),0) := by simp [pt]
  have p1 : pt t (2*t) = (0,-(t : ℤ)) := by
    simp [pt,show ¬2*t ≤ t by omega]
    ring
  have p2 : pt t (3*t) = (-(t : ℤ),(t : ℤ)) := by
    simp [pt,show ¬3*t ≤ t by omega,show ¬3*t ≤ 2*t by omega]
    constructor <;> ring
  have mem0 := (growth t).pt_mem (show t ≤ 3*t by omega)
  have mem1 := (growth t).pt_mem (show 2*t ≤ 3*t by omega)
  have mem2 := (growth t).pt_mem (show 3*t ≤ 3*t by omega)
  have bounds : ∀ c ∈ cells t,
      -2*(t : ℤ) ≤ Polyhex.form 0 c ∧ Polyhex.form 0 c ≤ t ∧
      -2*(t : ℤ) ≤ Polyhex.form 1 c ∧ Polyhex.form 1 c ≤ t ∧
      -(t : ℤ) ≤ Polyhex.form 2 c ∧ Polyhex.form 2 c ≤ 2*t := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := (growth t).mem_iff.mp hc
    exact form_bounds t j hj
  have hi0 : Polyhex.hiF 0 (cells t) = t := by
    have he := Polyhex.hiF_eq (k := 0) mem0 (fun c hc => by simpa [growth,p0,Polyhex.form] using (bounds c hc).2.1)
    simpa only [growth,p0,Polyhex.form,add_zero,mul_zero] using he
  have hi1 : Polyhex.hiF 1 (cells t) = t := by
    have he := Polyhex.hiF_eq (k := 1) mem0 (fun c hc => by simpa [growth,p0,Polyhex.form] using (bounds c hc).2.2.2.1)
    simpa only [growth,p0,Polyhex.form,sub_zero] using he
  have hi2 : Polyhex.hiF 2 (cells t) = 2*t := by
    have he := Polyhex.hiF_eq (k := 2) mem0 (fun c hc => by simpa [growth,p0,Polyhex.form] using (bounds c hc).2.2.2.2.2)
    simpa only [growth,p0,Polyhex.form,add_zero] using he
  have lo0 : Polyhex.loF 0 (cells t) = -2*t := by
    have he := Polyhex.loF_eq (k := 0) mem1 (fun c hc => by simpa [growth,p1,Polyhex.form] using (bounds c hc).1)
    simpa [growth,p1,Polyhex.form] using he
  have lo1 : Polyhex.loF 1 (cells t) = -2*t := by
    have he := Polyhex.loF_eq (k := 1) mem2 (fun c hc => by
      have hb := (bounds c hc).2.2.1
      simpa [growth,p2,Polyhex.form,show -(t : ℤ)-(t : ℤ) = -2*t by ring] using hb)
    simpa [growth,p2,Polyhex.form,show -(t : ℤ)-(t : ℤ) = -2*t by ring] using he
  have lo2 : Polyhex.loF 2 (cells t) = -(t : ℤ) := by
    have he := Polyhex.loF_eq (k := 2) mem1 (fun c hc => by simpa [growth,p1,Polyhex.form] using (bounds c hc).2.2.2.2.1)
    simpa [growth,p1,Polyhex.form] using he
  simp [Polyhex.Wsum,Polyhex.wd,Fin.sum_univ_three,hi0,hi1,hi2,lo0,lo1,lo2]
  ring

/-- Exact cell-hull area of the connected three-arm construction. -/
theorem hull_area (t : ℕ) (ht : 0 < t) :
    volume (convexHull ℝ (Polyhex.region (cells t))) =
      ENNReal.ofReal (3*(t : ℝ)^2/2+3*t+1) := by
  rw [Polyhex.volume_hull_eq_widths (growth t),centre_area t ht,widths t ht]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast
  ring

open scoped Pointwise Topology
open Filter

/-- The fixed triangular limit in axial coordinates. -/
def limitTriangle : Set (ℝ × ℝ) := HullPlane.tri (1,0) (0,-1) (-1,1)

lemma tri_scale (t : ℝ) :
    HullPlane.tri (t,0) (0,-t) (-t,t) = t • limitTriangle := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨_,⟨p,hp,rfl⟩,?_⟩
    ext <;> simp [limitTriangle,HullPlane.tri,smul_eq_mul] <;> ring
  · rintro ⟨x,⟨p,hp,rfl⟩,rfl⟩
    refine ⟨p,hp,?_⟩
    ext <;> simp [smul_eq_mul] <;> ring

/-- Normalize the actual cell hull by the arm length. -/
noncomputable def normalizedHull (t : ℕ) : Set (ℝ × ℝ) :=
  (1/(t : ℝ)) • convexHull ℝ (Polyhex.region (cells t))

theorem normalized_hull_eq (t : ℕ) (ht : 0 < t) :
    normalizedHull t = limitTriangle + (1/(t : ℝ)) • Polyhex.hexagon := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  rw [normalizedHull,Polyhex.convexHull_region,centre_hull t ht,tri_scale,
    smul_add,smul_smul,one_div_mul_cancel ht0,one_smul]

lemma hexagon_norm_le {p : ℝ × ℝ} (hp : p ∈ Polyhex.hexagon) : ‖p‖ ≤ 1 := by
  have hsub : Polyhex.hexagon ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    apply convexHull_min ?_ (convex_closedBall (0 : ℝ × ℝ) 1)
    intro x hx
    simp only [Polyhex.hexVertices,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  simpa only [Metric.mem_closedBall,dist_zero_right] using hsub hp

/-- A quantitative Hausdorff bound for the actual normalized cell hull. -/
theorem hausdorff_bound (t : ℕ) (ht : 0 < t) :
    Metric.hausdorffDist (normalizedHull t) limitTriangle ≤ 1/(t : ℝ) := by
  rw [normalized_hull_eq t ht]
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x,hx,y,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    rw [dist_eq_norm]
    simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/t)]
    calc (1/(t : ℝ))*‖z‖ ≤ (1/(t : ℝ))*1 := mul_le_mul_of_nonneg_left (hexagon_norm_le hz) (by positivity)
      _ = _ := mul_one _
  · intro x hx
    refine ⟨x,⟨x,hx,0,?_,by simp⟩,?_⟩
    · exact ⟨0,Polyhex.zero_mem_hexagon,by simp⟩
    · simp

/-- The normalized geometric hulls converge to the fixed triangle. -/
theorem normalized_hull_tendsto :
    Tendsto (fun t : ℕ => Metric.hausdorffDist (normalizedHull t) limitTriangle) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun t => Metric.hausdorffDist_nonneg)) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact hausdorff_bound t (by omega)

/-- Their area divided by the square of the cell count converges to the optimal coefficient. -/
theorem normalized_area_tendsto :
    Tendsto (fun t : ℕ => (volume (convexHull ℝ (Polyhex.region (cells t)))).toReal /
      ((cells t).card : ℝ)^2) atTop (𝓝 (1/6 : ℝ)) := by
  have hi : Tendsto (fun t : ℕ => 1/(t : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim := (((tendsto_const_nhds (x := (3/2 : ℝ))).add (hi.const_mul 3)).add (hi.pow 2)).div
    (((tendsto_const_nhds (x := (3 : ℝ))).add hi).pow 2) (by norm_num)
  have he : (fun t : ℕ => (volume (convexHull ℝ (Polyhex.region (cells t)))).toReal /
      ((cells t).card : ℝ)^2) =ᶠ[atTop]
      (fun t : ℕ => (3/2+3*(1/(t : ℝ))+(1/(t : ℝ))^2)/(3+1/(t : ℝ))^2) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [hull_area t (by omega),ENNReal.toReal_ofReal (by positivity),card_cells]
    push_cast
    have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    field_simp
    <;> ring
  apply Tendsto.congr' he.symm
  convert hlim using 1 <;> norm_num

/-- The quadrilateral centre-hull limit of the three-run construction. -/
def halfHexagon : Set (ℝ × ℝ) := convexHull ℝ {(0,0),(0,1),(1,1),(2,0)}

private lemma hull_halfplane (a b c : ℝ) (F : Set (ℝ × ℝ))
    (h : ∀ p ∈ F, a*p.1+b*p.2 ≤ c) :
    ∀ p ∈ convexHull ℝ F, a*p.1+b*p.2 ≤ c := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℝ := a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ
  have hsub : F ⊆ {p | a*p.1+b*p.2 ≤ c} := h
  have hconv : Convex ℝ {p : ℝ × ℝ | a*p.1+b*p.2 ≤ c} := convex_halfSpace_le f.isLinear c
  exact convexHull_min hsub hconv

private lemma quad_bounds {p : ℝ × ℝ} (hp : p ∈ halfHexagon) :
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1+p.2 ≤ 2 := by
  have bound (a b c : ℝ) (h : ∀ q ∈ ({(0,0),(0,1),(1,1),(2,0)} : Set (ℝ × ℝ)),
      a*q.1+b*q.2 ≤ c) : a*p.1+b*p.2 ≤ c := hull_halfplane a b c _ h p hp
  have h1 := bound (-1) 0 0 (by intro q hq; simp only [mem_insert_iff,mem_singleton_iff] at hq; rcases hq with rfl|rfl|rfl|rfl <;> norm_num)
  have h2 := bound 0 (-1) 0 (by intro q hq; simp only [mem_insert_iff,mem_singleton_iff] at hq; rcases hq with rfl|rfl|rfl|rfl <;> norm_num)
  have h3 := bound 0 1 1 (by intro q hq; simp only [mem_insert_iff,mem_singleton_iff] at hq; rcases hq with rfl|rfl|rfl|rfl <;> norm_num)
  have h4 := bound 1 1 2 (by intro q hq; simp only [mem_insert_iff,mem_singleton_iff] at hq; rcases hq with rfl|rfl|rfl|rfl <;> norm_num)
  constructor; linarith
  constructor; linarith
  constructor <;> linarith

private lemma weighted_boundary (a b x y c : ℝ) (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (hx : x≤c) (hy : y≤c) (he : a*x+b*y=c) : x=c := by
  by_contra hne
  have hpos := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hx hne))
  have hnonneg := mul_nonneg hb.le (sub_nonneg.mpr hy)
  have hzero : a*(c-x)+b*(c-y)=0 := by
    calc a*(c-x)+b*(c-y) = (a+b)*c-(a*x+b*y) := by ring
      _ = 0 := by rw [hab,he];ring
  linarith

private lemma quad_vertices_extreme {p : ℝ × ℝ}
    (hp : p ∈ ({(0,0),(0,1),(1,1),(2,0)} : Set (ℝ × ℝ))) :
    p ∈ halfHexagon.extremePoints ℝ := by
  refine ⟨subset_convexHull ℝ _ hp,?_⟩
  intro x hx y hy hseg
  obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h1 h2
  obtain ⟨hx0,hx1,hx2,hx3⟩ := quad_bounds hx
  obtain ⟨hy0,hy1,hy2,hy3⟩ := quad_bounds hy
  simp only [mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · have ex := weighted_boundary a b (-x.1) (-y.1) 0 ha hb hab (by linarith) (by linarith) (by linear_combination -h1)
    have ey := weighted_boundary a b (-x.2) (-y.2) 0 ha hb hab (by linarith) (by linarith) (by linear_combination -h2)
    ext <;> simp only [Prod.fst,Prod.snd] <;> linarith
  · have ex := weighted_boundary a b (-x.1) (-y.1) 0 ha hb hab (by linarith) (by linarith) (by linear_combination -h1)
    have ey := weighted_boundary a b x.2 y.2 1 ha hb hab hx2 hy2 h2
    ext <;> simp only [Prod.fst,Prod.snd] <;> linarith
  · have ey := weighted_boundary a b x.2 y.2 1 ha hb hab hx2 hy2 h2
    have es := weighted_boundary a b (x.1+x.2) (y.1+y.2) 2 ha hb hab hx3 hy3 (by linear_combination h1+h2)
    ext <;> simp only [Prod.fst,Prod.snd] <;> linarith
  · have ey := weighted_boundary a b (-x.2) (-y.2) 0 ha hb hab (by linarith) (by linarith) (by linear_combination -h2)
    have es := weighted_boundary a b (x.1+x.2) (y.1+y.2) 2 ha hb hab hx3 hy3 (by linear_combination h1+h2)
    ext <;> simp only [Prod.fst,Prod.snd] <;> linarith

/-- The reference quadrilateral cannot be the convex hull of any three points. -/
theorem halfHexagon_not_triangle (a b c : ℝ × ℝ) :
    convexHull ℝ ({a,b,c} : Set (ℝ × ℝ)) ≠ halfHexagon := by
  classical
  intro he
  have hs : ({(0,0),(0,1),(1,1),(2,0)} : Finset (ℝ × ℝ)) ⊆ {a,b,c} := by
    intro p hp
    have hp' : p ∈ ({(0,0),(0,1),(1,1),(2,0)} : Set (ℝ × ℝ)) := by simpa using hp
    have hx := quad_vertices_extreme hp'
    rw [← he] at hx
    have := extremePoints_convexHull_subset hx
    simpa using this
  have hcard := Finset.card_le_card hs
  have h3 : ({a,b,c} : Finset (ℝ × ℝ)).card ≤ 3 := by
    have h1 := Finset.card_insert_le a ({b,c} : Finset (ℝ × ℝ))
    have h2 := Finset.card_insert_le b ({c} : Finset (ℝ × ℝ))
    simp only [Finset.card_singleton] at h2
    omega
  norm_num at hcard
  omega

lemma limitTriangle_eq_hull : limitTriangle = convexHull ℝ ({(1,0),(0,-1),(-1,1)} : Set (ℝ × ℝ)) := by
  apply Set.Subset.antisymm
  · exact HullPlane.tri_subset (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
  · apply convexHull_min ?_ (HullPlane.convex_tri _ _ _)
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨(0,0),by norm_num [HullPlane.T0],by ext <;> norm_num⟩
    · exact ⟨(1,0),by norm_num [HullPlane.T0],by ext <;> norm_num⟩
    · exact ⟨(0,1),by norm_num [HullPlane.T0],by ext <;> norm_num⟩

/-- Even an arbitrary affine map cannot turn the triangular limit into the three-run quadrilateral. -/
theorem affine_limit_ne_halfHexagon (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) :
    f '' limitTriangle ≠ halfHexagon := by
  rw [limitTriangle_eq_hull,AffineMap.image_convexHull]
  simp only [image_insert_eq,image_singleton]
  exact halfHexagon_not_triangle _ _ _

/-- The exact maximum for this residue class exceeds the three-arm area by `t/3`. -/
theorem area_deficit (t : ℕ) (ht : 0 < t) :
    (⌈((cells t).card : ℝ)^2 + 14/3*((cells t).card : ℝ)⌉ : ℝ)/6 -
      (volume (convexHull ℝ (Polyhex.region (cells t)))).toReal = (t : ℝ)/3 := by
  rw [card_cells,hull_area t ht,ENNReal.toReal_ofReal (by positivity)]
  have hceil : ⌈((3*t+1 : ℕ) : ℝ)^2+14/3*((3*t+1 : ℕ) : ℝ)⌉ =
      9*(t : ℤ)^2+20*t+6 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> nlinarith
  rw [hceil]
  push_cast
  ring

end DiscreteGeometry.HexArms
