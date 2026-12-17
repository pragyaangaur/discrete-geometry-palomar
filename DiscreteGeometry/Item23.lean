module

public import DiscreteGeometry.Plane.Potential
public import DiscreteGeometry.Plane.Corner
public import DiscreteGeometry.Plane.TreeArea

@[expose] public section

/-!
# Item 23: the polyiamond maximum `⌊(n² + 10n + 4)/12⌋`

Source, Part II, Section II.8: the convex hull of a polyiamond with `n` cells has area at most
`⌊(n² + 10n + 4)/12⌋` cells. We formalise the potential proof ("A potential function for
polyiamonds"): for every spanning tree `T`, `area conv S ≤ Ψ(S, T)`, and `Ψ(S, T) ≤ F(n)` by
Proposition P1 (item 35).

The geometric input is the sharp corner lemma (`Plane/Corner.lean`), which gives Lemma P3 here
(`area_step`), and the bookkeeping of Lemma I (`step_of_grow`). The combinatorial input is the
tree file `Plane/IamondTree.lean` (leaf removal and Lemma V), and the arithmetic of Lemmas P2,
II and IV is in `Plane/Potential.lean`.

Areas: we work in lattice coordinates, where a cell has Lebesgue measure `1/2`, so the area in
cells is twice the measure (see `Plane/Iamond.lean`).
-/

namespace HullPlane

open MeasureTheory

/-! ### Corners, support numbers and hulls -/

/-- The corners of a cell, as lattice points. -/
def corners (v : TCell) : Finset (ℤ × ℤ) :=
  if v.2.2 = 0 then {(v.1, v.2.1), (v.1 + 1, v.2.1), (v.1, v.2.1 + 1)}
  else {(v.1 + 1, v.2.1), (v.1, v.2.1 + 1), (v.1 + 1, v.2.1 + 1)}

/-- The lattice points that are corners of cells of `S`. -/
def verts (S : Finset TCell) : Finset (ℤ × ℤ) := S.biUnion corners

lemma corners_nonempty (v : TCell) : (corners v).Nonempty := by
  unfold corners; split_ifs <;> simp

lemma verts_nonempty {S : Finset TCell} (h : S.Nonempty) : (verts S).Nonempty := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨z, hz⟩ := corners_nonempty v
  exact ⟨z, Finset.mem_biUnion.mpr ⟨v, hv, hz⟩⟩

lemma verts_insert (p : TCell) (S : Finset TCell) : verts (insert p S) = corners p ∪ verts S :=
  Finset.biUnion_insert

lemma corners_subset_verts {S : Finset TCell} {v : TCell} (hv : v ∈ S) : corners v ⊆ verts S :=
  fun _ hz => Finset.mem_biUnion.mpr ⟨v, hv, hz⟩

/-- The six functionals: `φ_{0,k}` is `y`, `x`, `-σ` for `k = 0, 1, 2`, and `φ_{1,k} = -φ_{0,k}`. -/
def phi (c : Fin 2) (k : Fin 3) (z : ℤ × ℤ) : ℤ :=
  (if c = 0 then 1 else -1) * (![z.2, z.1, -(z.1 + z.2)] : Fin 3 → ℤ) k

/-- The maximum of `f` over a finite set of lattice points (`0` for the empty set). -/
def Msup (V : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) : ℤ := if h : V.Nonempty then V.sup' h f else 0

lemma le_Msup {V : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∈ V) : f z ≤ Msup V f := by
  rw [Msup, dif_pos ⟨z, hz⟩]; exact Finset.le_sup' f hz

lemma Msup_le {V : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℤ} {t : ℤ} (hV : V.Nonempty)
    (h : ∀ z ∈ V, f z ≤ t) : Msup V f ≤ t := by
  rw [Msup, dif_pos hV]; exact Finset.sup'_le hV f h

lemma exists_Msup {V : Finset (ℤ × ℤ)} (hV : V.Nonempty) (f : ℤ × ℤ → ℤ) :
    ∃ z ∈ V, f z = Msup V f := by
  rw [Msup, dif_pos hV]
  obtain ⟨z, hz, h⟩ := Finset.exists_mem_eq_sup' hV f
  exact ⟨z, hz, h.symm⟩

lemma Msup_mono {V W : Finset (ℤ × ℤ)} (hVW : V ⊆ W) (hV : V.Nonempty) (f : ℤ × ℤ → ℤ) :
    Msup V f ≤ Msup W f := by
  obtain ⟨z, hz, h⟩ := exists_Msup hV f
  rw [← h]; exact le_Msup (hVW hz)

/-- The convex hull of the corners of `S`, in lattice coordinates. -/
noncomputable def hullI (S : Finset TCell) : Set (ℝ × ℝ) := convexHull ℝ ↑((verts S).image toR)

/-- The hull area in cells. -/
noncomputable def areaI (S : Finset TCell) : ℝ := 2 * (volume (hullI S)).toReal

/-- The numbers attached to a pair `(S, E)`. -/
noncomputable def stOf (S : Finset TCell) (E : Finset TEdge) : St where
  nn c := ((S.filter (fun v => v.2.2 = c)).card : ℤ)
  a k := ((E.filter (fun e => e.2.2 = k)).card : ℤ)
  M c k := Msup (verts S) (phi c k)
  ar := areaI S

/-! ### Lemma P3 from the sharp corner lemma -/

lemma toR_sub (a b : ℤ × ℤ) : toR (a - b) = toR a - toR b := by
  ext <;> simp [toR]

lemma sup'_toR {V : Finset (ℤ × ℤ)} (hV : V.Nonempty) (f : ℤ × ℤ → ℤ) (fR : ℝ × ℝ → ℝ)
    (hf : ∀ z, fR (toR z) = f z) : (V.image toR).sup' (hV.image toR) fR = (Msup V f : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    rw [hf]; exact_mod_cast le_Msup hz
  · obtain ⟨z, hz, h⟩ := exists_Msup hV f
    rw [← h, ← hf]
    exact Finset.le_sup' fR (Finset.mem_image_of_mem toR hz)

lemma hull_insert_hull (a : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    convexHull ℝ (insert a s) = convexHull ℝ (insert a (convexHull ℝ s)) := by
  apply le_antisymm
  · exact convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ s))
  · apply convexHull_min _ (convex_convexHull ℝ _)
    apply Set.insert_subset (subset_convexHull ℝ _ (Set.mem_insert a s))
    exact convexHull_mono (Set.subset_insert a s)

/-- **Lemma P3** in lattice form: adding a point `q` with `q - g, q - g'` already present raises
the hull area (in cells) by at most `M_φ' + M_φ - M_{φ+φ'}`. -/
lemma area_step {V : Finset (ℤ × ℤ)} (hV : V.Nonempty) {q g g' : ℤ × ℤ} (hg : idet g g' = 1)
    (ha : q - g ∈ V) (hb : q - g' ∈ V) :
    2 * (volume (convexHull ℝ (((insert q V).image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))).toReal ≤
      2 * (volume (convexHull ℝ ((V.image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))).toReal +
        (Msup V (fun z => idet z g') + Msup V (fun z => idet g z) -
          Msup V (fun z => idet z g' + idet g z)) := by
  obtain ⟨F, hFdef⟩ : ∃ F : Finset (ℝ × ℝ), F = V.image toR := ⟨_, rfl⟩
  have hF : F.Nonempty := hFdef ▸ hV.image toR
  have hgg : det2 (toR g) (toR g') = 1 := by rw [det2_toR, hg]; simp
  have hmem : ∀ z ∈ V, toR z ∈ convexHull ℝ (F : Set (ℝ × ℝ)) := fun z hz =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (hFdef ▸ Finset.mem_image_of_mem toR hz))
  have hsc := sharp_corner F hF (toR q) (toR g) (toR g') hgg
    (by rw [← toR_sub]; exact hmem _ ha) (by rw [← toR_sub]; exact hmem _ hb)
  subst hFdef
  have e1 := sup'_toR hV (fun z => idet z g') (fun w => det2 w (toR g'))
    (fun z => by rw [det2_toR])
  have e2 := sup'_toR hV (fun z => idet g z) (fun w => det2 (toR g) w)
    (fun z => by rw [det2_toR])
  have e3 := sup'_toR hV (fun z => idet z g' + idet g z)
    (fun w => det2 w (toR g') + det2 (toR g) w) (fun z => by rw [det2_toR, det2_toR]; push_cast; ring)
  rw [e1, e2, e3] at hsc
  have hins : ((insert q V).image toR : Set (ℝ × ℝ)) = insert (toR q) ((V.image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    rw [Finset.image_insert, Finset.coe_insert]
  rw [hins, hull_insert_hull]
  have ht : 0 ≤ Msup V (fun z => idet z g') + Msup V (fun z => idet g z) -
      Msup V (fun z => idet z g' + idet g z) := by
    have := Msup_le (f := fun z => idet z g' + idet g z)
      (t := Msup V (fun z => idet z g') + Msup V (fun z => idet g z)) hV
      (fun z hz => add_le_add (le_Msup (f := fun z => idet z g') hz)
        (le_Msup (f := fun z => idet g z) hz))
    omega
  have hfin : volume (convexHull ℝ ((V.image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) ≠ ⊤ :=
    ((V.image toR).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  set t : ℤ := Msup V (fun z => idet z g') + Msup V (fun z => idet g z) -
      Msup V (fun z => idet z g' + idet g z) with htdef
  have htR : (0 : ℝ) ≤ (t : ℝ) / 2 := by
    have : (0 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hsc
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top] at h2
  have e : (((Msup V fun z => idet z g') : ℝ) + ((Msup V fun z => idet g z) : ℝ) -
      ((Msup V fun z => idet z g' + idet g z) : ℝ)) / 2 = (t : ℝ) / 2 := by
    rw [htdef]; push_cast; ring
  rw [e, ENNReal.toReal_ofReal htR] at h2
  linarith

/-! ### The six leaf types -/

/-- The data of a leaf `endp e c` attached to `endp e (c + 1)`: its apex `q` and the vectors
`g, g'` from the ends of the common edge to the apex (Source's table in the proof of Lemma P3). -/
lemma leaf_data (e : TEdge) (c : Fin 2) : ∃ q g g' : ℤ × ℤ,
    q ∈ corners (endp e c) ∧
    (∀ z ∈ corners (endp e c), z = q ∨ z = q - g ∨ z = q - g') ∧
    q - g ∈ corners (endp e (c + 1)) ∧ q - g' ∈ corners (endp e (c + 1)) ∧ idet g g' = 1 ∧
    (∀ c' k', (c' ≠ c ∨ k' ≠ e.2.2) →
      phi c' k' q ≤ phi c' k' (q - g) ∨ phi c' k' q ≤ phi c' k' (q - g')) ∧
    phi c e.2.2 q ≤ phi c e.2.2 (q - g) + 1 ∧
    (∀ z, idet z g' = phi (c + 1) (e.2.2 + 2) z ∧ idet g z = phi (c + 1) (e.2.2 + 1) z ∧
      phi c e.2.2 z = phi (c + 1) (e.2.2 + 1) z + phi (c + 1) (e.2.2 + 2) z) := by
  obtain ⟨b1, b2, k⟩ := e
  fin_cases c <;> fin_cases k
  · refine ⟨(b1, b2 + 1), (0, 1), (-1, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro c' k' h; fin_cases c' <;> fin_cases k' <;> simp [phi] at h ⊢ <;> omega)
      | (intro z; refine ⟨?_, ?_, ?_⟩ <;> simp [idet, phi] <;> ring)
      | (intro z hz; simp [corners, endp, off] at hz ⊢; omega)
      | (simp [corners, endp, off, idet, phi]; try omega)
  · refine ⟨(b1 + 1, b2), (1, -1), (1, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro c' k' h; fin_cases c' <;> fin_cases k' <;> simp [phi] at h ⊢ <;> omega)
      | (intro z; refine ⟨?_, ?_, ?_⟩ <;> simp [idet, phi] <;> ring)
      | (intro z hz; simp [corners, endp, off] at hz ⊢; omega)
      | (simp [corners, endp, off, idet, phi]; try omega)
  · refine ⟨(b1, b2), (-1, 0), (0, -1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro c' k' h; fin_cases c' <;> fin_cases k' <;> simp [phi] at h ⊢ <;> omega)
      | (intro z; refine ⟨?_, ?_, ?_⟩ <;> simp [idet, phi] <;> ring)
      | (intro z hz; simp [corners, endp, off] at hz ⊢; omega)
      | (simp [corners, endp, off, idet, phi]; try omega)
  · refine ⟨(b1 + 1, b2 - 1), (0, -1), (1, -1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro c' k' h; fin_cases c' <;> fin_cases k' <;> simp [phi] at h ⊢ <;> omega)
      | (intro z; refine ⟨?_, ?_, ?_⟩ <;> simp [idet, phi] <;> ring)
      | (intro z hz; simp [corners, endp, off] at hz ⊢; omega)
      | (simp [corners, endp, off, idet, phi]; try omega)
  · refine ⟨(b1 - 1, b2 + 1), (-1, 1), (-1, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro c' k' h; fin_cases c' <;> fin_cases k' <;> simp [phi] at h ⊢ <;> omega)
      | (intro z; refine ⟨?_, ?_, ?_⟩ <;> simp [idet, phi] <;> ring)
      | (intro z hz; simp [corners, endp, off] at hz ⊢; omega)
      | (simp [corners, endp, off, idet, phi]; try omega)
  · refine ⟨(b1 + 1, b2 + 1), (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro c' k' h; fin_cases c' <;> fin_cases k' <;> simp [phi] at h ⊢ <;> omega)
      | (intro z; refine ⟨?_, ?_, ?_⟩ <;> simp [idet, phi] <;> ring)
      | (intro z hz; simp [corners, endp, off] at hz ⊢; omega)
      | (simp [corners, endp, off, idet, phi]; try omega)

/-! ### Lemma I: adding a leaf -/

lemma card_filter_insert {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α} {x : α}
    (hx : x ∉ s) (f : α → β) (b : β) :
    (((insert x s).filter (fun y => f y = b)).card : ℤ) =
      ((s.filter (fun y => f y = b)).card : ℤ) + if b = f x then 1 else 0 := by
  rw [Finset.filter_insert]
  by_cases h : f x = b
  · rw [if_pos h, if_pos h.symm,
      Finset.card_insert_of_notMem (fun h' => hx (Finset.mem_filter.mp h').1)]
    push_cast; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

/-- The support numbers grow by at most `t` when the new corners are `q` and old points. -/
lemma Msup_union_le {V W : Finset (ℤ × ℤ)} (hV : V.Nonempty) {q : ℤ × ℤ}
    (hW : ∀ z ∈ W, z = q ∨ z ∈ V) (f : ℤ × ℤ → ℤ) {t : ℤ} (ht : 0 ≤ t)
    (hq : f q ≤ Msup V f + t) : Msup (W ∪ V) f ≤ Msup V f + t := by
  apply Msup_le (hV.mono Finset.subset_union_right)
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · rcases hW z hz with rfl | hz
    · exact hq
    · linarith [le_Msup (f := f) hz]
  · linarith [le_Msup (f := f) hz]

/-- **Lemma I and Lemma P3**: adding a leaf of colour `c` and class `k` is a `Step`. -/
theorem step_of_grow {S1 : Finset TCell} {E1 : Finset TEdge} (h : IsTreeOn S1 E1) (e : TEdge)
    (c : Fin 2) (hx : endp e (c + 1) ∈ S1) (hp : endp e c ∉ S1) :
    Step (stOf S1 E1) (stOf (insert (endp e c) S1) (insert e E1)) c e.2.2 := by
  obtain ⟨q, g, g', hq, hcorn, hqg, hqg', hdet, hoth, hown, hlin⟩ := leaf_data e c
  have hV : (verts S1).Nonempty := verts_nonempty h.nonempty
  have hxV : corners (endp e (c + 1)) ⊆ verts S1 := corners_subset_verts hx
  have hW : ∀ z ∈ corners (endp e c), z = q ∨ z ∈ verts S1 := by
    intro z hz
    rcases hcorn z hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hxV hqg)
    · exact Or.inr (hxV hqg')
  have hM_eq : ∀ c' k', (c' ≠ c ∨ k' ≠ e.2.2) →
      Msup (verts (insert (endp e c) S1)) (phi c' k') = Msup (verts S1) (phi c' k') := by
    intro c' k' hck
    rw [verts_insert]
    apply le_antisymm
    · have := Msup_union_le hV hW (phi c' k') le_rfl (by
        rcases hoth c' k' hck with h1 | h1
        · linarith [le_Msup (f := phi c' k') (hxV hqg)]
        · linarith [le_Msup (f := phi c' k') (hxV hqg')])
      simpa using this
    · exact Msup_mono Finset.subset_union_right hV _
  have hM_le : Msup (verts (insert (endp e c) S1)) (phi c e.2.2) ≤
      Msup (verts S1) (phi c e.2.2) + 1 := by
    rw [verts_insert]
    exact Msup_union_le hV hW _ zero_le_one
      (by linarith [le_Msup (f := phi c e.2.2) (hxV hqg)])
  have hM_ge : Msup (verts S1) (phi c e.2.2) ≤
      Msup (verts (insert (endp e c) S1)) (phi c e.2.2) := by
    rw [verts_insert]; exact Msup_mono Finset.subset_union_right hV _
  refine ⟨fun c' => ?_, fun k' => ?_, ?_, ?_⟩
  · simp only [stOf]
    rw [card_filter_insert hp (fun v : TCell => v.2.2) c', endp_colour]
  · simp only [stOf]
    rw [card_filter_insert (h.notMem_edge hp) (fun f : TEdge => f.2.2) k']
  · refine ⟨Msup (verts (insert (endp e c) S1)) (phi c e.2.2) - Msup (verts S1) (phi c e.2.2),
      by linarith, by linarith, fun c' k' => ?_⟩
    simp only [stOf]
    by_cases hck : c' = c ∧ k' = e.2.2
    · obtain ⟨rfl, rfl⟩ := hck
      rw [if_pos ⟨rfl, rfl⟩]; ring
    · rw [if_neg hck, add_zero]
      exact hM_eq c' k' (by tauto)
  · have hins : verts (insert (endp e c) S1) = insert q (verts S1) := by
      rw [verts_insert]
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (hz | hz)
        · exact hW z hz
        · exact Or.inr hz
      · rintro (rfl | hz)
        · exact Or.inl hq
        · exact Or.inr hz
    have hs := area_step hV hdet (hxV hqg) (hxV hqg')
    have f1 : (fun z => idet z g') = phi (c + 1) (e.2.2 + 2) := funext fun z => (hlin z).1
    have f2 : (fun z => idet g z) = phi (c + 1) (e.2.2 + 1) := funext fun z => (hlin z).2.1
    have f3 : (fun z => idet z g' + idet g z) = phi c e.2.2 :=
      funext fun z => by rw [(hlin z).2.2, (hlin z).1, (hlin z).2.1]; ring
    rw [f1, f2, f3] at hs
    simp only [stOf, areaI, hullI, St.mu]
    rw [hins]
    push_cast at hs ⊢
    linarith

/-! ### One cell -/

lemma convex_tri (a b c : ℝ × ℝ) : Convex ℝ (tri a b c) := by
  rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩ _ ⟨p', ⟨h1', h2', h3'⟩, rfl⟩ θ η hθ hη hθη
  refine ⟨θ • p + η • p', ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  · have hη' : η = 1 - θ := by linarith
    subst hη'
    ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub] <;> ring

lemma Msup_three (a b c : ℤ × ℤ) (f : ℤ × ℤ → ℤ) :
    Msup {a, b, c} f = max (f a) (max (f b) (f c)) := by
  rw [Msup, dif_pos (by simp)]
  simp [Finset.sup'_insert]

lemma verts_single (v : TCell) : verts {v} = corners v := Finset.singleton_biUnion

lemma areaI_single (v : TCell) : areaI {v} ≤ 1 := by
  have key : ∀ A B C : ℝ × ℝ, |det2 (B - A) (C - A)| = 1 →
      (volume (convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)))).toReal ≤ 1 / 2 := by
    intro A B C hd
    have hsub : convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) ⊆ tri A B C := by
      apply convexHull_min _ (convex_tri A B C)
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact tri_mem_a _ _ _
      · exact tri_mem_b _ _ _
      · exact tri_mem_c _ _ _
    have := (measure_mono (μ := volume) hsub).trans (volume_tri A B C).le
    rw [hd] at this
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) this
  obtain ⟨x, y, col⟩ := v
  unfold areaI hullI
  rw [verts_single]
  fin_cases col
  · have := key (toR (x, y)) (toR (x + 1, y)) (toR (x, y + 1)) (by simp [det2, toR])
    simp only [corners, Fin.zero_eta, if_true, Finset.image_insert, Finset.image_singleton,
      Finset.coe_insert, Finset.coe_singleton]
    linarith
  · have := key (toR (x + 1, y)) (toR (x, y + 1)) (toR (x + 1, y + 1)) (by simp [det2, toR])
    simp only [corners, Fin.mk_one, Fin.isValue, one_ne_zero, if_false, Finset.image_insert,
      Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton]
    linarith

lemma single_facts (v : TCell) : (stOf {v} ∅).Inv ∧ (stOf {v} ∅).Good ∧
    (∀ k, (stOf {v} ∅).b k = 0) ∧ (∀ c, (stOf {v} ∅).d c = 0) := by
  obtain ⟨x, y, col⟩ := v
  have har := areaI_single (x, y, col)
  refine ⟨?_, ?_, fun k => ?_, fun c => ?_⟩
  · simp [St.Inv, St.n, stOf, Finset.filter_singleton]
    fin_cases col <;> simp
  · simp only [St.Good, St.psi4, St.n, stOf, DiscreteGeometry.fourPsi, Finset.filter_singleton,
      Finset.filter_empty, Finset.card_empty]
    fin_cases col <;> simp at har ⊢ <;> norm_num <;> linarith
  · simp only [St.b, stOf, Finset.filter_empty, Finset.card_empty, verts_single]
    fin_cases col <;> fin_cases k <;> simp [corners, Msup_three, phi] <;> omega
  · simp only [St.d, stOf, verts_single, Finset.filter_singleton]
    fin_cases col <;> fin_cases c <;> simp [corners, Msup_three, phi] <;> omega

/-! ### The induction -/

theorem tree_facts {S : Finset TCell} {E : Finset TEdge} (h : IsTreeOn S E) :
    (stOf S E).Inv ∧ (stOf S E).Nonneg := by
  induction h with
  | single v =>
    obtain ⟨h1, -, h3, h4⟩ := single_facts v
    exact ⟨h1, fun k => (h3 k).ge, fun c => (h4 c).ge⟩
  | @grow S0 E0 h0 e c hx hp ih =>
    have st := step_of_grow h0 e c hx hp
    exact ⟨st.inv ih.1, st.nonneg ih.2⟩

lemma endp_of_inc {f : TEdge} {v : TCell} (h : Inc f v) : endp f v.2.2 = v := by
  obtain ⟨c, rfl⟩ := inc_iff.mp h
  rw [endp_colour]

lemma step_of_leaf {S : Finset TCell} {E : Finset TEdge} (h : IsTreeOn S E) {e : TEdge}
    (he : e ∈ E) {c : Fin 2} (hdeg : deg E (endp e c) = 1) :
    IsTreeOn (S.erase (endp e c)) (E.erase e) ∧
      Step (stOf (S.erase (endp e c)) (E.erase e)) (stOf S E) c e.2.2 := by
  have h1 := h.remove_leaf he (inc_endp e c) hdeg
  refine ⟨h1, ?_⟩
  have hpS := h.ends_mem e he c
  have hxS : endp e (c + 1) ∈ S.erase (endp e c) :=
    Finset.mem_erase.mpr ⟨(endp_ne e c).symm, h.ends_mem e he _⟩
  have := step_of_grow h1 e c hxS (Finset.notMem_erase _ _)
  rwa [Finset.insert_erase hpS, Finset.insert_erase he] at this

/-- **The potential bound** `area conv S ≤ Ψ(S, T)` for every spanning tree. -/
theorem good_of_tree (n : ℕ) : ∀ (S : Finset TCell) (E : Finset TEdge), IsTreeOn S E →
    S.card = n → (stOf S E).Good := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S E h hn
  have hpos := Finset.card_pos.mpr h.nonempty
  have hcard := h.card_eq
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h1 | h2 | h3
  · have hE : E = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hn.trans h1)
    subst hE
    exact (single_facts v).2.1
  · obtain ⟨e, rfl⟩ : ∃ e, E = {e} := Finset.card_eq_one.mp (by omega)
    have hdeg : deg {e} (endp e 0) = 1 := by
      simp [deg, Finset.filter_singleton, inc_endp]
    obtain ⟨T1, st⟩ := step_of_leaf h (Finset.mem_singleton_self e) hdeg
    rw [Finset.erase_singleton] at T1 st
    have hc1 : (S.erase (endp e 0)).card = 1 := by
      have := T1.card_eq; simpa using this.symm
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
    rw [hw] at st
    obtain ⟨hinv, hgood, hb, hd⟩ := single_facts w
    exact good_of_leaf st hinv (by rw [hb, hd]) hgood
  · rcases h.domino_or_cherry (by omega) with hD | hC
    · obtain ⟨e, he, f, hf, c, hef, hp1, hx2, hfx⟩ := hD
      obtain ⟨T1, st1⟩ := step_of_leaf h he hp1
      have hxc : (endp e (c + 1)).2.2 = c + 1 := endp_colour _ _
      have hfx' : endp f (c + 1) = endp e (c + 1) := by
        have := endp_of_inc hfx; rwa [hxc] at this
      have hf1 : f ∈ E.erase e := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
      have hdeg2 : deg (E.erase e) (endp f (c + 1)) = 1 := by
        have := deg_erase he (endp e (c + 1))
        rw [if_pos (inc_endp e _)] at this
        rw [hfx']; omega
      obtain ⟨T2, st2⟩ := step_of_leaf T1 hf1 hdeg2
      have hjk : f.2.2 ≠ e.2.2 := fun h' => hef (inc_inj (inc_endp e (c + 1)) hfx h'.symm)
      obtain ⟨hinv, hnn⟩ := tree_facts T2
      have hlt : ((S.erase (endp e c)).erase (endp f (c + 1))).card < n := by
        have := Finset.card_erase_le (s := S.erase (endp e c)) (a := endp f (c + 1))
        have := Finset.card_erase_lt_of_mem (h.ends_mem e he c)
        omega
      exact good_of_domino st1 st2 hjk hinv hnn (ih _ hlt _ _ T2 rfl)
    · obtain ⟨e, he, e', he', f, hf, c, hee', hfe, hfe', hxx, hp1, hq1, hx3, hfx⟩ := hC
      obtain ⟨T1, st1⟩ := step_of_leaf h he hp1
      have hxc : (endp e (c + 1)).2.2 = c + 1 := endp_colour _ _
      have hnotq : ¬ Inc e (endp e' c) := by
        intro hi
        obtain ⟨c', hc'⟩ := inc_iff.mp hi
        rcases fin2_cases c c' with hcc | hcc
        · rw [hcc] at hc'
          exact hee' (eq_of_deg_one hp1 he he' (inc_endp e _) (hc' ▸ inc_endp e' c))
        · rw [hcc] at hc'
          have := congrArg (fun v : TCell => v.2.2) hc'
          simp only [endp_colour] at this
          exact fin2_add_ne c this
      have he'1 : e' ∈ E.erase e := Finset.mem_erase.mpr ⟨hee'.symm, he'⟩
      have hq1' : deg (E.erase e) (endp e' c) = 1 := by
        have := deg_erase he (endp e' c)
        rw [if_neg hnotq] at this; omega
      obtain ⟨T2, st2⟩ := step_of_leaf T1 he'1 hq1'
      have hfx' : endp f (c + 1) = endp e (c + 1) := by
        have := endp_of_inc hfx; rwa [hxc] at this
      have hf2 : f ∈ (E.erase e).erase e' :=
        Finset.mem_erase.mpr ⟨hfe', Finset.mem_erase.mpr ⟨hfe, hf⟩⟩
      have hdeg3 : deg ((E.erase e).erase e') (endp f (c + 1)) = 1 := by
        have d1 := deg_erase he (endp e (c + 1))
        have d2 := deg_erase he'1 (endp e (c + 1))
        have hi : Inc e' (endp e (c + 1)) := hxx ▸ inc_endp e' (c + 1)
        simp only [inc_endp, hi, ite_true] at d1 d2
        rw [hfx']; omega
      obtain ⟨T3, st3⟩ := step_of_leaf T2 hf2 hdeg3
      have hkl : e.2.2 ≠ e'.2.2 := fun h' =>
        hee' (inc_inj (inc_endp e (c + 1)) (hxx ▸ inc_endp e' (c + 1)) h')
      have hik : f.2.2 ≠ e.2.2 := fun h' => hfe (inc_inj hfx (inc_endp e (c + 1)) h')
      have hil : f.2.2 ≠ e'.2.2 := fun h' =>
        hfe' (inc_inj hfx (hxx ▸ inc_endp e' (c + 1)) h')
      obtain ⟨hinv, hnn⟩ := tree_facts T3
      have hlt : (((S.erase (endp e c)).erase (endp e' c)).erase (endp f (c + 1))).card < n := by
        have := Finset.card_erase_le (s := (S.erase (endp e c)).erase (endp e' c))
          (a := endp f (c + 1))
        have := Finset.card_erase_le (s := S.erase (endp e c)) (a := endp e' c)
        have := Finset.card_erase_lt_of_mem (h.ends_mem e he c)
        omega
      exact good_of_cherry st1 st2 st3 hkl hik hil hinv hnn (ih _ hlt _ _ T3 rfl)

/-! ### The hull of the cells is the hull of the corners -/

lemma corner_mem_hullI {S : Finset TCell} {v : TCell} (hv : v ∈ S) {z : ℤ × ℤ}
    (hz : z ∈ corners v) : toR z ∈ hullI S :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr
    (Finset.mem_image_of_mem toR (corners_subset_verts hv hz)))

lemma tcell_subset_hullI {S : Finset TCell} {v : TCell} (hv : v ∈ S) : tcell v ⊆ hullI S := by
  obtain ⟨x, y, col⟩ := v
  have hc := convex_convexHull ℝ (((verts S).image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
  fin_cases col
  · have h1 := corner_mem_hullI hv (z := (x, y)) (by simp [corners])
    have h2 := corner_mem_hullI hv (z := (x + 1, y)) (by simp [corners])
    have h3 := corner_mem_hullI hv (z := (x, y + 1)) (by simp [corners])
    simp only [toR, Int.cast_add, Int.cast_one] at h1 h2 h3
    simp only [tcell, Fin.zero_eta, Fin.isValue, ite_true]
    exact tri_subset hc h1 h2 h3
  · have h1 := corner_mem_hullI hv (z := (x + 1, y)) (by simp [corners])
    have h2 := corner_mem_hullI hv (z := (x, y + 1)) (by simp [corners])
    have h3 := corner_mem_hullI hv (z := (x + 1, y + 1)) (by simp [corners])
    simp only [toR, Int.cast_add, Int.cast_one] at h1 h2 h3
    simp only [tcell, Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    exact tri_subset hc h1 h2 h3

lemma corner_mem_tregion {S : Finset TCell} {v : TCell} (hv : v ∈ S) {z : ℤ × ℤ}
    (hz : z ∈ corners v) : toR z ∈ tregion S := by
  obtain ⟨x, y, col⟩ := v
  fin_cases col
  · obtain ⟨h1, h2, h3⟩ := up_corners hv
    simp only [corners, Fin.zero_eta, Fin.isValue, ite_true, Finset.mem_insert,
      Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa [toR] using ‹_›
  · obtain ⟨h1, h2, h3⟩ := down_corners hv
    simp only [corners, Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, Finset.mem_insert,
      Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa [toR] using ‹_›

lemma hull_tregion (S : Finset TCell) : convexHull ℝ (tregion S) = hullI S := by
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro w hw
    simp only [tregion, Set.mem_iUnion] at hw
    obtain ⟨v, hv, hw⟩ := hw
    exact tcell_subset_hullI hv hw
  · apply convexHull_mono
    intro w hw
    rw [Finset.coe_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
    exact corner_mem_tregion hv hzv

/-! ### The theorem -/

/-- **Item 23 (Source, Part II, Section II.8).** The convex hull of a polyiamond with `n` cells has
area at most `⌊(n² + 10n + 4)/12⌋` cells. In lattice coordinates a cell has measure `1/2`, so the
area in cells is twice the Lebesgue measure. -/
theorem polyiamond_hull_le (S : Finset TCell) (hS : IsPolyiamond S) :
    2 * (volume (convexHull ℝ (tregion S))).toReal ≤
      (((S.card : ℤ) ^ 2 + 10 * S.card + 4) / 12 : ℤ) := by
  obtain ⟨E, hE⟩ := exists_tree hS
  have hg := good_of_tree _ S E hE rfl
  obtain ⟨hinv, -⟩ := tree_facts hE
  have hn : (stOf S E).n = S.card := by
    simp only [St.n, stOf]
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : TCell => v.2.2 = 0)
    have h1 : S.filter (fun v : TCell => v.2.2 = 1) = S.filter (fun v => ¬ v.2.2 = 0) := by
      ext v
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor
      · intro h h'; rw [h] at h'; exact absurd h' (by decide)
      · intro h; exact (fin2_cases 0 v.2.2).resolve_left h
    rw [h1]; exact_mod_cast this
  have hpos := Finset.card_pos.mpr hS.1
  obtain ⟨-, ⟨m, hm⟩, hle, -⟩ := DiscreteGeometry.propP1 (stOf S E).n ((stOf S E).a 0) ((stOf S E).a 1)
    ((stOf S E).a 2) ((stOf S E).nn 0 - (stOf S E).nn 1) (by rw [hn]; exact_mod_cast hpos)
    (by simp [stOf]) (by simp [stOf]) (by simp [stOf]) hinv (by simp only [St.n]; omega)
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0), hn] at hle
  unfold St.Good St.psi4 at hg
  rw [hm] at hg
  rw [hull_tregion]
  have : areaI S ≤ (m : ℝ) := by push_cast at hg; simp only [stOf] at hg; linarith
  have hle' : (m : ℝ) ≤ ((((S.card : ℤ) ^ 2 + 10 * S.card + 4) / 12 : ℤ) : ℝ) := by
    exact_mod_cast hle
  unfold areaI at this
  linarith

end HullPlane
