module

public import DiscreteGeometry.Plane.Iamond

@[expose] public section

/-!
# Spanning trees of polyiamonds

An edge of the cell graph joins an up cell and a down cell. We name it by the base point `b` of
its up cell and its class `k : Fin 3` (Source's classes 1, 2, 3 are `0, 1, 2` here): the edge
`(b, k)` joins the up cell `(b, 0)` with the down cell `(b - off k, 1)`. The common cell edge is
parallel to `u₁`, `u₂` or `u₃ = u₂ - u₁` for `k = 0, 1, 2`.

`IsTreeOn S E` says that the edges `E` form a spanning tree of the cells `S`; it is defined by
growth, one leaf at a time. We prove the facts used by Source's potential argument (Part II,
Section II.8): degrees are at most 3, a leaf can be removed, every tree with at least 3 cells has
a pendant domino or a pendant cherry (Lemma V, by the handshake count), and every polyiamond has
a spanning tree.
-/

namespace HullPlane

open Finset

lemma fin2_cases (c c' : Fin 2) : c' = c ∨ c' = c + 1 := by
  fin_cases c <;> fin_cases c' <;> decide

lemma fin2_add_ne (c : Fin 2) : c + 1 ≠ c := by fin_cases c <;> decide

@[simp] lemma fin2_zero_add_one : (0 : Fin 2) + 1 = 1 := rfl
@[simp] lemma fin2_one_add_one : (1 : Fin 2) + 1 = 0 := rfl

/-- The offset from the base point of an up cell to the base point of its down neighbour
across the edge of class `k`. -/
def off (k : Fin 3) : ℤ × ℤ := ![(0, 1), (1, 0), (0, 0)] k

/-- An edge of the cell graph: the base point of its up cell and its class. -/
abbrev TEdge := ℤ × ℤ × Fin 3

/-- The endpoint of colour `c` (`0` up, `1` down) of an edge. -/
def endp (e : TEdge) (c : Fin 2) : TCell :=
  if c = 0 then (e.1, e.2.1, 0) else (e.1 - (off e.2.2).1, e.2.1 - (off e.2.2).2, 1)

lemma endp_colour (e : TEdge) (c : Fin 2) : (endp e c).2.2 = c := by
  fin_cases c <;> simp [endp]

lemma endp_ne (e : TEdge) (c : Fin 2) : endp e c ≠ endp e (c + 1) := by
  intro h
  have := congrArg (fun v : TCell => v.2.2) h
  simp only [endp_colour] at this
  exact fin2_add_ne c this.symm

lemma endp_ne01 (e : TEdge) : endp e 0 ≠ endp e 1 := endp_ne e 0

/-- The edge `e` is incident with the cell `v`. -/
def Inc (e : TEdge) (v : TCell) : Prop := endp e 0 = v ∨ endp e 1 = v

instance (e : TEdge) (v : TCell) : Decidable (Inc e v) := by unfold Inc; infer_instance

lemma inc_iff {e : TEdge} {v : TCell} : Inc e v ↔ ∃ c, endp e c = v := by
  simp [Inc, Fin.exists_fin_two]

lemma inc_endp (e : TEdge) (c : Fin 2) : Inc e (endp e c) := inc_iff.mpr ⟨c, rfl⟩

/-- Two edges at one cell with the same class are equal. -/
lemma inc_inj {e f : TEdge} {v : TCell} (he : Inc e v) (hf : Inc f v) (h : e.2.2 = f.2.2) :
    e = f := by
  obtain ⟨c, rfl⟩ := inc_iff.mp he
  obtain ⟨c', hc'⟩ := inc_iff.mp hf
  have hcc : c' = c := by
    have := congrArg (fun v : TCell => v.2.2) hc'; simpa [endp_colour] using this
  rw [hcc] at hc'
  obtain ⟨e1, e2, ek⟩ := e
  obtain ⟨f1, f2, fk⟩ := f
  simp only at h
  subst h
  fin_cases c <;> simp [endp, Prod.ext_iff] at hc' ⊢ <;> omega

/-- The degree of a cell in a set of edges. -/
def deg (E : Finset TEdge) (v : TCell) : ℕ := (E.filter (fun e => Inc e v)).card

lemma deg_le_three (E : Finset TEdge) (v : TCell) : deg E v ≤ 3 := by
  have := card_le_card_of_injOn (fun e : TEdge => e.2.2) (s := E.filter (fun e => Inc e v))
    (t := (univ : Finset (Fin 3)))
    (fun _ _ => mem_coe.mpr (mem_univ _)) (by
      intro e he f hf h
      exact inc_inj (mem_filter.mp he).2 (mem_filter.mp hf).2 h)
  simp only [card_univ, Fintype.card_fin] at this
  exact this

lemma deg_mono {E E' : Finset TEdge} (h : E ⊆ E') (v : TCell) : deg E v ≤ deg E' v :=
  card_le_card (filter_subset_filter _ h)

lemma deg_insert {E : Finset TEdge} {e : TEdge} (he : e ∉ E) (v : TCell) :
    deg (insert e E) v = deg E v + if Inc e v then 1 else 0 := by
  unfold deg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => he (mem_filter.mp h').1)]
  · rfl

lemma deg_erase {E : Finset TEdge} {e : TEdge} (he : e ∈ E) (v : TCell) :
    deg (E.erase e) v + (if Inc e v then 1 else 0) = deg E v := by
  rw [← deg_insert (notMem_erase e E), insert_erase he]

lemma deg_pos {E : Finset TEdge} {e : TEdge} {v : TCell} (he : e ∈ E) (hv : Inc e v) :
    1 ≤ deg E v :=
  card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩

lemma eq_of_deg_one {E : Finset TEdge} {e f : TEdge} {v : TCell} (h : deg E v = 1) (he : e ∈ E)
    (hf : f ∈ E) (hev : Inc e v) (hfv : Inc f v) : e = f :=
  card_le_one.mp h.le e (mem_filter.mpr ⟨he, hev⟩) f (mem_filter.mpr ⟨hf, hfv⟩)

/-- An edge at `v` other than `e`, when `v` has degree at least 2. -/
lemma exists_other {E : Finset TEdge} {e : TEdge} {v : TCell} (h : 2 ≤ deg E v) :
    ∃ f ∈ E, f ≠ e ∧ Inc f v := by
  have : 1 ≤ ((E.filter (fun e => Inc e v)).erase e).card := by
    have := pred_card_le_card_erase (s := E.filter (fun e => Inc e v)) (a := e)
    unfold deg at h; omega
  obtain ⟨f, hf⟩ := card_pos.mp this
  rw [mem_erase, mem_filter] at hf
  exact ⟨f, hf.2.1, hf.1, hf.2.2⟩

/-- A third edge at `v`, when `v` has degree 3. -/
lemma exists_third {E : Finset TEdge} {e e' : TEdge} {v : TCell} (h : deg E v = 3) :
    ∃ f ∈ E, f ≠ e ∧ f ≠ e' ∧ Inc f v := by
  have : 1 ≤ (((E.filter (fun e => Inc e v)).erase e).erase e').card := by
    have h1 := pred_card_le_card_erase (s := E.filter (fun e => Inc e v)) (a := e)
    have h2 := pred_card_le_card_erase (s := (E.filter (fun e => Inc e v)).erase e) (a := e')
    unfold deg at h; omega
  obtain ⟨f, hf⟩ := card_pos.mp this
  rw [mem_erase, mem_erase, mem_filter] at hf
  exact ⟨f, hf.2.2.1, hf.2.1, hf.1, hf.2.2.2⟩

/-- `IsTreeOn S E`: the edges `E` form a spanning tree on the cells `S`, built one leaf at a
time. -/
inductive IsTreeOn : Finset TCell → Finset TEdge → Prop
  | single (v : TCell) : IsTreeOn {v} ∅
  | grow {S : Finset TCell} {E : Finset TEdge} (h : IsTreeOn S E) (e : TEdge) (c : Fin 2)
      (hx : endp e (c + 1) ∈ S) (hp : endp e c ∉ S) : IsTreeOn (insert (endp e c) S) (insert e E)

namespace IsTreeOn

variable {S : Finset TCell} {E : Finset TEdge}

lemma ends_mem (h : IsTreeOn S E) : ∀ e ∈ E, ∀ c, endp e c ∈ S := by
  induction h with
  | single v => simp
  | @grow S0 E0 h0 e c hx hp ih =>
    intro f hf c'
    rcases mem_insert.mp hf with rfl | hf
    · rcases fin2_cases c c' with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem hx
    · exact mem_insert_of_mem (ih f hf c')

lemma notMem_edge {S0 : Finset TCell} {E0 : Finset TEdge} (h0 : IsTreeOn S0 E0) {e : TEdge}
    {c : Fin 2} (hp : endp e c ∉ S0) : e ∉ E0 :=
  fun he => hp (h0.ends_mem e he c)

lemma card_eq (h : IsTreeOn S E) : E.card + 1 = S.card := by
  induction h with
  | single v => simp
  | @grow S0 E0 h0 e c hx hp ih =>
    rw [card_insert_of_notMem hp, card_insert_of_notMem (h0.notMem_edge hp), ih]

lemma nonempty (h : IsTreeOn S E) : S.Nonempty := by
  have := h.card_eq; exact card_pos.mp (by omega)

lemma exists_inc (h : IsTreeOn S E) : 2 ≤ S.card → ∀ v ∈ S, ∃ e ∈ E, Inc e v := by
  induction h with
  | single v => intro h; simp at h
  | @grow S0 E0 h0 e c hx hp ih =>
    intro hc v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨e, mem_insert_self _ _, inc_endp e c⟩
    · by_cases h2 : 2 ≤ S0.card
      · obtain ⟨f, hf, hfv⟩ := ih h2 v hv
        exact ⟨f, mem_insert_of_mem hf, hfv⟩
      · have h1 : S0.card = 1 := by have := card_pos.mpr ⟨v, hv⟩; omega
        obtain ⟨a, ha⟩ := card_eq_one.mp h1
        rw [ha, mem_singleton] at hv hx
        exact ⟨e, mem_insert_self _ _, by rw [hv, ← hx]; exact inc_endp e _⟩

/-- The handshake lemma. -/
lemma sum_deg (h : IsTreeOn S E) : ∑ v ∈ S, deg E v = 2 * E.card := by
  have hends := h.ends_mem
  unfold deg
  calc ∑ v ∈ S, (E.filter (fun e => Inc e v)).card
      = ∑ v ∈ S, ∑ e ∈ E, if Inc e v then 1 else 0 := by simp only [card_filter]
    _ = ∑ e ∈ E, ∑ v ∈ S, if Inc e v then 1 else 0 := sum_comm
    _ = ∑ e ∈ E, 2 := by
        refine sum_congr rfl fun e he => ?_
        rw [← card_filter]
        have : S.filter (fun v => Inc e v) = {endp e 0, endp e 1} := by
          ext v
          rw [mem_filter, mem_insert, mem_singleton]
          simp only [Inc]
          constructor
          · rintro ⟨-, h | h⟩
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          · rintro (rfl | rfl)
            · exact ⟨hends e he 0, Or.inl rfl⟩
            · exact ⟨hends e he 1, Or.inr rfl⟩
        rw [this, card_pair (endp_ne01 e)]
    _ = 2 * E.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Removing a leaf.** -/
lemma remove_leaf (h : IsTreeOn S E) {p : TCell} {e : TEdge} (he : e ∈ E) (hpe : Inc e p)
    (hdeg : deg E p = 1) : IsTreeOn (S.erase p) (E.erase e) := by
  induction h generalizing p e with
  | single v => simp at he
  | @grow S0 E0 h0 e0 c hx hp ih =>
    have hT := IsTreeOn.grow h0 e0 c hx hp
    have he0 : e0 ∉ E0 := h0.notMem_edge hp
    by_cases hpp : p = endp e0 c
    · have hee : e = e0 := eq_of_deg_one hdeg he (mem_insert_self _ _) hpe (hpp ▸ inc_endp e0 c)
      subst hee hpp
      rw [erase_insert hp, erase_insert he0]
      exact h0
    · have hpS : p ∈ S0 := by
        obtain ⟨c', hc'⟩ := inc_iff.mp hpe
        have := hT.ends_mem e he c'
        rw [hc'] at this
        exact (mem_insert.mp this).resolve_left hpp
      by_cases hee : e = e0
      · subst hee
        have hpx : p = endp e (c + 1) := by
          obtain ⟨c', hc'⟩ := inc_iff.mp hpe
          rcases fin2_cases c c' with rfl | rfl
          · exact absurd hc'.symm hpp
          · exact hc'.symm
        have h0deg : deg E0 p = 0 := by
          have := deg_insert he0 p
          rw [if_pos hpe] at this; omega
        have hc1 : S0.card = 1 := by
          by_contra hc
          have h2 : 2 ≤ S0.card := by have := card_pos.mpr ⟨p, hpS⟩; omega
          obtain ⟨f, hf, hfp⟩ := h0.exists_inc h2 p hpS
          have := deg_pos hf hfp; omega
        obtain ⟨a, ha⟩ := card_eq_one.mp hc1
        have hpa : p = a := by rw [ha] at hpS; exact mem_singleton.mp hpS
        have hE0 : E0 = ∅ := by
          have := h0.card_eq; rw [hc1] at this; exact card_eq_zero.mp (by omega)
        subst hE0 hpa ha
        rw [erase_insert_of_ne (Ne.symm hpp), erase_singleton, insert_empty, erase_insert he0]
        exact IsTreeOn.single _
      · have heE0 : e ∈ E0 := (mem_insert.mp he).resolve_left hee
        have hnot : ¬ Inc e0 p := by
          intro hi
          have := eq_of_deg_one hdeg he (mem_insert_self _ _) hpe hi
          exact hee this
        have hdeg0 : deg E0 p = 1 := by
          have := deg_insert he0 p
          rw [if_neg hnot] at this; omega
        have ih' := ih heE0 hpe hdeg0
        have hxp : endp e0 (c + 1) ≠ p := fun hx' => hnot (hx' ▸ inc_endp e0 _)
        have := IsTreeOn.grow ih' e0 c (mem_erase.mpr ⟨hxp, hx⟩)
          (fun h' => hp (mem_of_mem_erase h'))
        rw [erase_insert_of_ne (Ne.symm hpp), erase_insert_of_ne (Ne.symm hee)]
        exact this

/-- Two adjacent leaves form the whole tree. -/
lemma card_two_of_leaves (h : IsTreeOn S E) {e : TEdge} (he : e ∈ E) (c : Fin 2)
    (h0 : deg E (endp e c) = 1) (h1 : deg E (endp e (c + 1)) = 1) : S.card = 2 := by
  have h' := h.remove_leaf he (inc_endp e c) h0
  have hx : endp e (c + 1) ∈ S.erase (endp e c) :=
    mem_erase.mpr ⟨(endp_ne e c).symm, h.ends_mem e he _⟩
  have hd : deg (E.erase e) (endp e (c + 1)) = 0 := by
    have := deg_erase he (endp e (c + 1))
    rw [if_pos (inc_endp e _)] at this; omega
  have hle : (S.erase (endp e c)).card ≤ 1 := by
    by_contra hc
    obtain ⟨f, hf, hfx⟩ := h'.exists_inc (by omega) _ hx
    have := deg_pos hf hfx; omega
  have := card_erase_of_mem (h.ends_mem e he c)
  have := card_pos.mpr ⟨_, hx⟩
  have := card_pos.mpr ⟨_, h.ends_mem e he c⟩
  omega

end IsTreeOn

/-- A pendant domino: a leaf `endp e c` whose neighbour `endp e (c+1)` has degree 2, the other
edge at the neighbour being `f`. -/
def Domino (E : Finset TEdge) : Prop :=
  ∃ e ∈ E, ∃ f ∈ E, ∃ c : Fin 2, e ≠ f ∧ deg E (endp e c) = 1 ∧ deg E (endp e (c + 1)) = 2 ∧
    Inc f (endp e (c + 1))

/-- A pendant cherry: a cell `endp e (c+1)` of degree 3 with two leaf neighbours `endp e c` and
`endp e' c`, the third edge at it being `f`. -/
def Cherry (E : Finset TEdge) : Prop :=
  ∃ e ∈ E, ∃ e' ∈ E, ∃ f ∈ E, ∃ c : Fin 2, e ≠ e' ∧ f ≠ e ∧ f ≠ e' ∧
    endp e' (c + 1) = endp e (c + 1) ∧ deg E (endp e c) = 1 ∧ deg E (endp e' c) = 1 ∧
    deg E (endp e (c + 1)) = 3 ∧ Inc f (endp e (c + 1))

/-- **Lemma V** for spanning trees of polyiamonds: a tree with at least 3 cells has a pendant
domino or a pendant cherry. The proof is the handshake count: there are exactly two more
leaves than cells of degree 3. -/
theorem IsTreeOn.domino_or_cherry {S : Finset TCell} {E : Finset TEdge} (h : IsTreeOn S E)
    (h3 : 3 ≤ S.card) : Domino E ∨ Cherry E := by
  by_contra hno
  obtain ⟨hD, hC⟩ := not_or.mp hno
  have hends := h.ends_mem
  have hdeg1 : ∀ v ∈ S, 1 ≤ deg E v := fun v hv => by
    obtain ⟨e, he, hev⟩ := h.exists_inc (by omega) v hv
    exact deg_pos he hev
  have hsum := h.sum_deg
  have hcard := h.card_eq
  set L := S.filter (fun v => deg E v = 1) with hL
  set T := S.filter (fun v => deg E v = 3) with hT
  have hLT : L.card = T.card + 2 := by
    have key : ∀ v ∈ S, (deg E v : ℤ) =
        2 + ((if deg E v = 3 then 1 else 0 : ℤ) - (if deg E v = 1 then 1 else 0)) := by
      intro v hv
      have := hdeg1 v hv; have := deg_le_three E v
      split_ifs <;> omega
    have hs : (∑ v ∈ S, (deg E v : ℤ)) = 2 * S.card + ((T.card : ℤ) - L.card) := by
      rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib, sum_boole, sum_boole, sum_const,
        nsmul_eq_mul]
      ring
    have : (∑ v ∈ S, (deg E v : ℤ)) = 2 * E.card := by exact_mod_cast hsum
    omega
  have hnb : ∀ p ∈ L, ∃ e : TEdge, e ∈ E ∧ ∃ c, endp e c = p := by
    intro p hp
    rw [hL, mem_filter] at hp
    obtain ⟨e, he, hep⟩ := h.exists_inc (by omega) p hp.1
    exact ⟨e, he, inc_iff.mp hep⟩
  choose! ee hee cc hcc using hnb
  have hmaps : Set.MapsTo (fun p => endp (ee p) (cc p + 1)) (L : Set TCell) (T : Set TCell) := by
    intro p hp
    have hp' := hp
    rw [coe_filter] at hp'
    simp only [Set.mem_setOf_eq] at hp'
    have he := hee p hp
    have hpc := hcc p hp
    rw [mem_coe, hT, mem_filter]
    refine ⟨hends _ he _, ?_⟩
    have h1 : deg E (endp (ee p) (cc p + 1)) ≠ 1 := by
      intro h1
      have := h.card_two_of_leaves he (cc p) (by rw [hpc]; exact hp'.2) h1
      omega
    have h2 : deg E (endp (ee p) (cc p + 1)) ≠ 2 := by
      intro h2
      obtain ⟨f, hf, hfe, hfx⟩ := exists_other (e := ee p) h2.ge
      exact hD ⟨ee p, he, f, hf, cc p, hfe.symm, by rw [hpc]; exact hp'.2, h2, hfx⟩
    have := hdeg1 _ (hends _ he (cc p + 1))
    have := deg_le_three E (endp (ee p) (cc p + 1))
    show deg E (endp (ee p) (cc p + 1)) = 3
    omega
  have hinj : Set.InjOn (fun p => endp (ee p) (cc p + 1)) (L : Set TCell) := by
    intro p hp q hq hpq
    simp only at hpq
    by_contra hne
    have hp' := hp; have hq' := hq
    rw [coe_filter] at hp' hq'
    simp only [Set.mem_setOf_eq] at hp' hq'
    have hpc := hcc p hp
    have hqc := hcc q hq
    have hcol : cc q = cc p := by
      have := congrArg (fun v : TCell => v.2.2) hpq
      simp only [endp_colour] at this
      exact (add_right_cancel this).symm
    have hee' : ee p ≠ ee q := by
      intro h'
      apply hne
      rw [← hpc, ← hqc, h', hcol]
    have h3' := hmaps hp
    rw [mem_coe, hT, mem_filter] at h3'
    obtain ⟨f, hf, hf1, hf2, hfx⟩ := exists_third (e := ee p) (e' := ee q) h3'.2
    apply hC
    refine ⟨ee p, hee p hp, ee q, hee q hq, f, hf, cc p, hee', hf1, hf2, ?_, ?_, ?_, h3'.2, hfx⟩
    · rw [hcol] at hpq; exact hpq.symm
    · rw [hpc]; exact hp'.2
    · rw [← hcol, hqc]; exact hq'.2
  have := card_le_card_of_injOn _ hmaps hinj
  omega

/-- Adjacent cells are the two ends of an edge. -/
lemma adj_edge {u v : TCell} (h : iamondGraph.Adj u v) :
    ∃ (e : TEdge) (c : Fin 2), endp e c = v ∧ endp e (c + 1) = u := by
  rcases h with ⟨-, h | h⟩
  · obtain ⟨hu, hv, h⟩ := h
    obtain ⟨u1, u2, uc⟩ := u
    obtain ⟨v1, v2, vc⟩ := v
    simp only at hu hv h
    subst hu hv
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(u1, u2, 2), 1, by simp [endp, off, h1, h2], by simp [endp]⟩
    · exact ⟨(u1, u2, 1), 1, by simp [endp, off, h1, h2], by simp [endp]⟩
    · exact ⟨(u1, u2, 0), 1, by simp [endp, off, h1, h2], by simp [endp]⟩
  · obtain ⟨hv, hu, h⟩ := h
    obtain ⟨u1, u2, uc⟩ := u
    obtain ⟨v1, v2, vc⟩ := v
    simp only at hu hv h
    subst hu hv
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(v1, v2, 2), 0, by simp [endp], by simp [endp, off, h1, h2]⟩
    · exact ⟨(v1, v2, 1), 0, by simp [endp], by simp [endp, off, h1, h2]⟩
    · exact ⟨(v1, v2, 0), 0, by simp [endp], by simp [endp, off, h1, h2]⟩

/-- Every polyiamond has a spanning tree. -/
theorem exists_tree {S : Finset TCell} (hS : IsPolyiamond S) : ∃ E, IsTreeOn S E := by
  obtain ⟨⟨x0, hx0⟩, hconn⟩ := hS
  have claim : ∀ k, k < S.card → ∃ T ⊆ S, T.card = k + 1 ∧ x0 ∈ T ∧ ∃ E, IsTreeOn T E := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨{x0}, by simpa using hx0, by simp, mem_singleton_self _, ∅, IsTreeOn.single _⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hTS, hTc, hxT, E, hE⟩ := ih (by omega)
      obtain ⟨w, hwS, hwT⟩ : ∃ w ∈ S, w ∉ T := by
        by_contra h
        simp only [not_exists, not_and, not_not] at h
        have := card_le_card (show S ⊆ T from h)
        omega
      obtain ⟨p⟩ := hconn.preconnected ⟨x0, hx0⟩ ⟨w, hwS⟩
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | v.1 ∈ T} hxT hwT
      simp only [Set.mem_ofPred_eq] at hd1 hd2
      have hadj : iamondGraph.Adj d.fst.1 d.snd.1 := d.adj
      obtain ⟨e, c, hec, hec'⟩ := adj_edge hadj
      refine ⟨insert d.snd.1 T, insert_subset_iff.mpr ⟨d.snd.2, hTS⟩,
        by rw [card_insert_of_notMem hd2, hTc], mem_insert_of_mem hxT, insert e E, ?_⟩
      rw [← hec]
      exact IsTreeOn.grow hE e c (hec' ▸ hd1) (hec ▸ hd2)
  obtain ⟨T, hTS, hTc, -, E, hE⟩ := claim (S.card - 1) (by have := card_pos.mpr ⟨x0, hx0⟩; omega)
  have : T = S := eq_of_subset_of_card_le hTS (by have := card_pos.mpr ⟨x0, hx0⟩; omega)
  exact ⟨E, this ▸ hE⟩

end HullPlane
