module

public import DiscreteGeometry.DimTrees
public import DiscreteGeometry.Item07

@[expose] public section

/-!
# Item 7: the maximisers with `d + 2` cells up to lattice symmetry

`dplus2_iff` (in `Item07.lean`) shows that a polycube with `d + 2` cells is maximal exactly when
it has a growth order with two steps along one axis `i₀`, one step along every other axis, and two
cells that differ by `2` in coordinate `i₀`. Call such a polycube a `Shape7` with doubled axis
`i₀`. This file shows:

* `isTree_of_shape7`: the adjacency graph of such a polycube is a tree. Its two edges along `i₀`
  are the marked pair.
* `sym_iff_marked`: two such polycubes are images of each other under a lattice symmetry exactly
  when there is an isomorphism of their adjacency trees that maps the marked pair to the marked
  pair.
* `marked_pair`: such a polycube has exactly two adjacent pairs along `i₀`.
* `exists_of_marked`: every tree on `d + 2` vertices with two distinct marked edges is the
  adjacency tree of such a polycube, with the marked edges along the doubled axis.
* `isMax_iff_shape7`: the maximisers with `d + 2` cells are exactly these polycubes.

So the maximisers up to lattice symmetry correspond one to one to the trees on `d + 2` vertices
with an unordered pair of distinct edges, up to isomorphism.

The tree property comes from `OnePair i₀ S`: at most one adjacent pair along each axis other than
`i₀`, and along `i₀` at most one adjacent pair between any two consecutive levels.
-/

open SimpleGraph

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-! ### Spread of the coordinates -/

/-- A coordinate varies by at most the number of steps along its axis. -/
lemma spread {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) (i : Fin d)
    {c c' : Fin d → ℤ} (hc : c ∈ S) (hc' : c' ∈ S) : c i - c' i ≤ a i := by
  induction h generalizing c c' with
  | single c₀ =>
    rw [Finset.mem_singleton] at hc hc'; subst hc; subst hc'; simp
  | @step S a h q hq j s hs hnew ih =>
    have hai : ((a + Pi.single j 1 : Fin d → ℕ) i : ℤ) = a i + (if i = j then 1 else 0) := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_apply, hij]
    have hpi : (q + s • Pi.single j 1 : Fin d → ℤ) i = q i + (if i = j then s else 0) := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_apply, hij]
    rw [hai]
    rcases Finset.mem_insert.mp hc with rfl | hc <;> rcases Finset.mem_insert.mp hc' with rfl | hc'
    · simp only [sub_self]; positivity
    · have := ih hq hc'
      rw [hpi]; split_ifs <;> rcases hs with rfl | rfl <;> omega
    · have := ih hc hq
      rw [hpi]; split_ifs <;> rcases hs with rfl | rfl <;> omega
    · have := ih hc hc'
      split_ifs <;> omega

/-! ### One pair per axis and level -/

/-- At most one adjacent pair along each axis other than `i₀`, and at most one adjacent pair along
`i₀` between any two consecutive levels. -/
def OnePair (i0 : Fin d) (S : Finset (Fin d → ℤ)) : Prop :=
  ∀ j c c', c ∈ S → c + ev j ∈ S → c' ∈ S → c' + ev j ∈ S → (j ≠ i0 ∨ c j = c' j) → c = c'

lemma ev_eq_smul {k j : Fin d} {s : ℤ} (h : ev k = s • ev j) : k = j ∧ s = 1 := by
  have hk := congrFun h k
  by_cases hkj : k = j
  · subst hkj; simp at hk; exact ⟨rfl, hk.symm⟩
  · simp [Pi.single_apply, hkj] at hk

lemma ev_add_smul {k j : Fin d} {s : ℤ} (h : s • ev j + ev k = 0) : k = j ∧ s = -1 := by
  have hk := congrFun h k
  by_cases hkj : k = j
  · subst hkj; simp at hk; exact ⟨rfl, by omega⟩
  · simp [Pi.single_apply, hkj] at hk

/-- A pair in `insert p S` is a pair of `S` or the new pair `q, p`. -/
lemma pair_of_insert {S : Finset (Fin d → ℤ)} {p q : Fin d → ℤ} (hp : p ∉ S)
    (hleaf : ∀ c ∈ S, (cellGraph d).Adj p c → c = q) {j : Fin d} {c : Fin d → ℤ}
    (hc : c ∈ insert p S) (hc1 : c + ev j ∈ insert p S) :
    (c ∈ S ∧ c + ev j ∈ S) ∨ (c = q ∧ p = q + ev j) ∨ (c = p ∧ q = p + ev j) := by
  rcases Finset.mem_insert.mp hc with rfl | hcS
  · rcases Finset.mem_insert.mp hc1 with e | e
    · exact absurd (by simpa using e) (ev_ne_zero j)
    · have hadj : (cellGraph d).Adj c (c + ev j) := by
        have h' := cellGraph_adj_of (c := c) j (s := 1) (Or.inl rfl)
        rwa [one_smul] at h'
      exact Or.inr (Or.inr ⟨rfl, (hleaf _ e hadj).symm⟩)
  · rcases Finset.mem_insert.mp hc1 with e | e
    · have hadj : (cellGraph d).Adj p c := by
        have h' := cellGraph_adj_of (c := c) j (s := 1) (Or.inl rfl)
        rw [one_smul, e] at h'; exact h'.symm
      have hcq := hleaf c hcS hadj
      exact Or.inr (Or.inl ⟨hcq, by rw [← e, hcq]⟩)
    · exact Or.inl ⟨hcS, e⟩

/-- **Adding a leaf keeps one pair per axis and level**, if the new pair is fresh. -/
lemma onePair_insert {i0 : Fin d} {S : Finset (Fin d → ℤ)} (h : OnePair i0 S) {p q : Fin d → ℤ}
    (hp : p ∉ S) (hleaf : ∀ c ∈ S, (cellGraph d).Adj p c → c = q) {j : Fin d} {s : ℤ}
    (hpq : p = q + s • ev j)
    (hfresh : ∀ c, c ∈ S → c + ev j ∈ S → (j ≠ i0 ∨ c j = (if s = 1 then q else p) j) → False) :
    OnePair i0 (insert p S) := by
  -- a new pair has axis `j` and lower cell `L`
  have newp : ∀ k c, ((c = q ∧ p = q + ev k) ∨ (c = p ∧ q = p + ev k)) →
      k = j ∧ c = (if s = 1 then q else p) := by
    intro k c hcase
    rcases hcase with ⟨hcq, e⟩ | ⟨hcp, e⟩
    · rw [hpq] at e
      obtain ⟨rfl, rfl⟩ := ev_eq_smul (add_left_cancel e).symm
      simp [hcq]
    · rw [hpq] at e
      have e' : s • ev j + ev k = 0 := by
        ext m
        have := congrFun e m
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        linarith
      obtain ⟨rfl, rfl⟩ := ev_add_smul e'
      simp [hcp]
  intro k c c' hc hc1 hc' hc1' hcond
  rcases pair_of_insert hp hleaf hc hc1 with hold | hnew <;>
    rcases pair_of_insert hp hleaf hc' hc1' with hold' | hnew'
  · exact h k c c' hold.1 hold.2 hold'.1 hold'.2 hcond
  · obtain ⟨rfl, rfl⟩ := newp k c' hnew'
    exact (hfresh c hold.1 hold.2 (by rcases hcond with h1 | h1; exact Or.inl h1; exact Or.inr h1)).elim
  · obtain ⟨rfl, rfl⟩ := newp k c hnew
    exact (hfresh c' hold'.1 hold'.2
      (by rcases hcond with h1 | h1; exact Or.inl h1; exact Or.inr h1.symm)).elim
  · obtain ⟨-, e1⟩ := newp k c hnew
    obtain ⟨-, e2⟩ := newp k c' hnew'
    rw [e1, e2]

/-- The lower cell of an adjacent pair. -/
lemma lower_of_adj {x y : Fin d → ℤ} (h : (cellGraph d).Adj x y) :
    ∃ k L, (x = L ∧ y = L + ev k) ∨ (x = L + ev k ∧ y = L) := by
  obtain ⟨k, t, ht, rfl⟩ := cellGraph_adj h
  rcases ht with rfl | rfl
  · exact ⟨k, x, Or.inl ⟨rfl, by simp⟩⟩
  · exact ⟨k, x + (-1 : ℤ) • ev k, Or.inr ⟨by simp, rfl⟩⟩

/-- **One pair per axis and level gives a tree.** -/
theorem isTree_of_onePair {i0 : Fin d} {S : Finset (Fin d → ℤ)} (hS : IsPolycube S)
    (h : OnePair i0 S) : (adjG S).IsTree := by
  refine ⟨hS, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
  rw [isBridge_iff]
  intro hr
  have hvw' : (cellGraph d).Adj v w := hvw
  obtain ⟨i, L, hL⟩ := lower_of_adj hvw'
  have hLS : L ∈ S ∧ L + ev i ∈ S := by
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hv, hw⟩
    · exact ⟨hw, hv⟩
  let f : ↥(S : Set (Fin d → ℤ)) → Bool := fun x => decide (L i < (x : Fin d → ℤ) i)
  have hconst : ∀ x y, ((adjG S).deleteEdges {s(⟨v, hv⟩, ⟨w, hw⟩)}).Adj x y → f x = f y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rw [deleteEdges_adj] at hxy
    obtain ⟨hxy, hne⟩ := hxy
    have hxy' : (cellGraph d).Adj x y := hxy
    obtain ⟨k, L', hL'⟩ := lower_of_adj hxy'
    have hL'S : L' ∈ S ∧ L' + ev k ∈ S := by
      rcases hL' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    by_cases hki : k = i
    · subst hki
      by_cases hsame : L' = L
      · exfalso
        apply hne
        rw [Set.mem_singleton_iff]
        subst hsame
        rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hL' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, rfl⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
        · exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, rfl⟩)
      · have hlev : L' k ≠ L k := by
          intro e
          exact hsame (h k L' L hL'S.1 hL'S.2 hLS.1 hLS.2 (Or.inr e))
        have e1 : (L' + ev k) k = L' k + 1 := by simp
        simp only [f]
        rcases hL' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [e1, decide_eq_decide]; omega
        · simp only [e1, decide_eq_decide]; omega
    · have : x i = y i := by
        rcases hL' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Pi.single_apply, Ne.symm hki]
      simp only [f, this]
  have := reach_const f hconst hr
  simp only [f] at this
  rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at this

/-! ### The maximisers with `d + 2` cells -/

/-- The growth shape of a maximiser with `d + 2` cells, with doubled axis `i₀`. -/
def Shape7 (S : Finset (Fin d → ℤ)) (i0 : Fin d) : Prop :=
  ∃ a, GrownZ S a ∧ a i0 = 2 ∧ (∀ j, j ≠ i0 → a j = 1) ∧ ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2

/-- The growth shape gives one pair per axis and level. -/
lemma onePair_of_grown {i0 : Fin d} {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a)
    (h1 : ∀ j, j ≠ i0 → a j ≤ 1) (h2 : a i0 ≤ 2)
    (hext : a i0 = 2 → ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2) : OnePair i0 S := by
  induction h with
  | single c₀ =>
    intro j c c' hc hc1 _ _ _
    rw [Finset.mem_singleton] at hc hc1
    rw [hc] at hc1
    exact absurd (by simpa using hc1) (ev_ne_zero j)
  | @step S a h q hq i s hs hnew ih =>
    have hai : ∀ k, (a + Pi.single i 1 : Fin d → ℕ) k = a k + if k = i then 1 else 0 := by
      intro k; by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_apply, hk]
    have h1' : ∀ j, j ≠ i0 → a j ≤ 1 := fun j hj => by
      have := h1 j hj; rw [hai] at this; split_ifs at this <;> omega
    have h2' : a i0 ≤ 2 := by
      have := hai i0; split_ifs at this <;> omega
    have hext' : a i0 = 2 → ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2 := by
      intro ha2
      have hii : i ≠ i0 := by
        rintro rfl; have := hai i; rw [if_pos rfl] at this; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hext (by rw [hai]; simp [Ne.symm hii, ha2])
      have hpq : (q + s • Pi.single i 1 : Fin d → ℤ) i0 = q i0 := by simp [Pi.single_apply, Ne.symm hii]
      have sub : ∀ z ∈ insert (q + s • Pi.single i 1) S, ∃ z' ∈ S, z' i0 = z i0 := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨q, hq, hpq.symm⟩
        · exact ⟨z, hz, rfl⟩
      obtain ⟨x', hx', ex⟩ := sub x hx
      obtain ⟨y', hy', ey⟩ := sub y hy
      exact ⟨x', hx', y', hy', by rw [ex, ey, hxy]⟩
    have IH := ih h1' h2' hext'
    set p := q + s • Pi.single i 1 with hp
    by_cases hai0 : a i = 0
    · -- a new axis
      have hleaf : ∀ c ∈ S, (cellGraph d).Adj p c → c = q := fun c hc hadj =>
        only_nbr h hai0 hq hs hc hadj
      refine onePair_insert IH hnew hleaf (j := i) (s := s) rfl ?_
      intro c hc hc1 _
      have := const_coord h hai0 hc hc1
      simp at this
    · -- the second step along `i₀`
      have hii : i = i0 := by
        by_contra hii
        have := h1 i hii; rw [hai, if_pos rfl] at this; omega
      subst hii
      have ha1 : a i = 1 := by
        have e1 := hai i
        rw [if_pos rfl] at e1
        have e2 : a i + 1 ≤ 2 := e1 ▸ h2
        exact le_antisymm (Nat.le_of_succ_le_succ e2) (Nat.pos_of_ne_zero hai0)
      obtain ⟨x, hx, y, hy, hxy⟩ := hext (by rw [hai]; simp [ha1])
      have sp : ∀ z ∈ S, ∀ z' ∈ S, z i - z' i ≤ 1 := fun z hz z' hz' => by
        have := spread h i hz hz'; rw [ha1] at this; exact_mod_cast this
      have hpi : p i = q i + s := by simp [hp]
      -- the level of `p` is new
      have hlev : ∀ c ∈ S, c i ≠ p i := by
        intro c hc hcp
        have hc1 := sp c hc q hq; have hc2 := sp q hq c hc
        have bound : ∀ z ∈ insert p S, (s = 1 → q i ≤ z i ∧ z i ≤ q i + 1) ∧
            (s = -1 → q i - 1 ≤ z i ∧ z i ≤ q i) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · rw [hpi]; omega
          · have := sp z hz q hq; have := sp q hq z hz; have := sp z hz c hc
            have := sp c hc z hz
            omega
        have bx := bound x hx; have bY := bound y hy
        rcases hs with rfl | rfl
        · have := bx.1 rfl; have := bY.1 rfl; omega
        · have := bx.2 rfl; have := bY.2 rfl; omega
      have hleaf : ∀ c ∈ S, (cellGraph d).Adj p c → c = q := by
        intro c hc hadj
        obtain ⟨k, t, ht, hcp⟩ := cellGraph_adj hadj
        by_cases hki : k = i
        · subst hki
          have hci : c k = q k + s + t := by rw [hcp]; simp [hpi]
          have h1 := sp c hc q hq; have h2 := sp q hq c hc
          have hts : t = -s := by rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
          rw [hcp, hp, hts]; ext m; simp
        · exfalso
          apply hlev c hc
          rw [hcp]; simp [Pi.single_apply, Ne.symm hki]
      refine onePair_insert IH hnew hleaf (j := i) (s := s) rfl ?_
      intro c hc hc1 hcond
      have hcond' : c i = (if s = 1 then q else p) i := by
        rcases hcond with h' | h'
        · exact absurd rfl h'
        · exact h'
      rcases hs with rfl | rfl
      · simp at hcond'
        apply hlev _ hc1
        rw [hpi]; simp [hcond']
      · simp at hcond'
        exact hlev c hc hcond'

lemma shape7_onePair {S : Finset (Fin d → ℤ)} {i0 : Fin d} (h : Shape7 S i0) : OnePair i0 S := by
  obtain ⟨a, ha, h2, h1, hext⟩ := h
  exact onePair_of_grown ha (fun j hj => (h1 j hj).le) h2.le (fun _ => hext)

/-- **The adjacency graph of a maximiser with `d + 2` cells is a tree.** -/
theorem isTree_of_shape7 {S : Finset (Fin d → ℤ)} {i0 : Fin d} (h : Shape7 S i0) :
    (adjG S).IsTree := by
  have hp := shape7_onePair h
  obtain ⟨a, ha, _⟩ := h
  exact isTree_of_onePair (Item27.GrownZ.isPolycube ha) hp

/-- The maximisers with `d + 2` cells are exactly the `Shape7` polycubes. -/
lemma max_iff_shape7 (hd : 0 < d) {S : Finset (Fin d → ℤ)} (hS : IsPolycube S) (hn : S.card = d + 2) :
    MeasureTheory.volume (convexHull ℝ (Cubes.cregion S))
        = ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)) ↔ ∃ i0, Shape7 S i0 := by
  rw [dplus2_iff hd hS hn]
  constructor
  · rintro ⟨a, i0, ha, h2, h1, hext⟩; exact ⟨i0, a, ha, h2, h1, hext⟩
  · rintro ⟨i0, a, ha, h2, h1, hext⟩; exact ⟨a, i0, ha, h2, h1, hext⟩

/-- The maximisers with `d + 2` cells are the `Shape7` sets with `d + 2` cells. -/
theorem isMax_iff_shape7 (hd : 0 < d) (S : Finset (Fin d → ℤ)) :
    IsMax S (d + 2) ↔ S.card = d + 2 ∧ ∃ i0, Shape7 S i0 := by
  constructor
  · rintro ⟨hS, hc, hv⟩
    refine ⟨hc, (max_iff_shape7 hd hS hc).mp ?_⟩
    rw [hc]; exact hv
  · rintro ⟨hc, i0, hsh⟩
    have hS : IsPolycube S := Item27.GrownZ.isPolycube hsh.choose_spec.1
    refine ⟨hS, hc, ?_⟩
    have := (max_iff_shape7 hd hS hc).mpr ⟨i0, hsh⟩
    rw [hc] at this; exact this

/-! ### Lattice symmetries and marked isomorphisms -/

lemma shape7_spread {S : Finset (Fin d → ℤ)} {i0 : Fin d} (h : Shape7 S i0) (j : Fin d)
    {c c' : Fin d → ℤ} (hc : c ∈ S) (hc' : c' ∈ S) : c j - c' j ≤ if j = i0 then 2 else 1 := by
  obtain ⟨a, ha, h2, h1, -⟩ := h
  have := spread ha j hc hc'
  split_ifs with hj
  · subst hj; rw [h2] at this; exact_mod_cast this
  · rw [h1 j hj] at this; exact_mod_cast this

lemma shape7_used {S : Finset (Fin d → ℤ)} {i0 : Fin d} (h : Shape7 S i0) (i : Fin d) :
    Used S i := by
  obtain ⟨a, ha, h2, h1, -⟩ := h
  rw [used_iff ha]
  by_cases hi : i = i0
  · subst hi; omega
  · rw [h1 i hi]; omega

/-- **The marked pair.** A maximiser with `d + 2` cells has exactly two adjacent pairs along its
doubled axis. -/
theorem marked_pair {S : Finset (Fin d → ℤ)} {i0 : Fin d} (h : Shape7 S i0) :
    ∃ c1 ∈ S, ∃ c2 ∈ S, c1 + ev i0 ∈ S ∧ c2 + ev i0 ∈ S ∧ c1 ≠ c2 ∧
      ∀ c ∈ S, c + ev i0 ∈ S → c = c1 ∨ c = c2 := by
  have hP := shape7_onePair h
  have sp := fun {c c' : Fin d → ℤ} (hc : c ∈ S) (hc' : c' ∈ S) => shape7_spread h i0 hc hc'
  have hSc : IsPolycube S := Item27.GrownZ.isPolycube h.choose_spec.1
  obtain ⟨-, -, -, -, x, hx, y, hy, hxy⟩ := h
  have hev : ∀ c : Fin d → ℤ, (c + ev i0) i0 = c i0 + 1 := fun c => by simp
  -- a pair at every level between `x` and `y`
  have level : ∀ t, x i0 ≤ t → t < y i0 → ∃ c ∈ S, c + ev i0 ∈ S ∧ c i0 = t := by
    intro t h1 h2
    by_contra hno
    push Not at hno
    let f : ↥(S : Set (Fin d → ℤ)) → Bool := fun z => decide (t < (z : Fin d → ℤ) i0)
    have hconst : ∀ z z', (adjG S).Adj z z' → f z = f z' := by
      rintro ⟨z, hz⟩ ⟨z', hz'⟩ hzz
      have hzz' : (cellGraph d).Adj z z' := hzz
      obtain ⟨k, L, hL⟩ := lower_of_adj hzz'
      simp only [f]
      by_cases hk : k = i0
      · subst hk
        have hLS : L ∈ S ∧ L + ev k ∈ S := by
          rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hz, hz'⟩
          · exact ⟨hz', hz⟩
        have hLt := hno L hLS.1 hLS.2
        rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hev, decide_eq_decide] <;> omega
      · rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Pi.single_apply, Ne.symm hk]
    have := reach_const f hconst (hSc.preconnected ⟨x, hx⟩ ⟨y, hy⟩)
    simp only [f, decide_eq_decide] at this
    omega
  obtain ⟨c1, hc1, hc11, e1⟩ := level (x i0) le_rfl (by omega)
  obtain ⟨c2, hc2, hc21, e2⟩ := level (x i0 + 1) (by omega) (by omega)
  refine ⟨c1, hc1, c2, hc2, hc11, hc21, fun e => by rw [e] at e1; omega, fun c hc hcu => ?_⟩
  have s1 := sp hy hc
  have s2 := sp hcu hx
  rw [hev] at s2
  rcases (by omega : c i0 = c1 i0 ∨ c i0 = c2 i0) with e | e
  · exact Or.inl (hP i0 c c1 hc hcu hc1 hc11 (Or.inr e))
  · exact Or.inr (hP i0 c c2 hc hcu hc2 hc21 (Or.inr e))

/-- A lattice symmetry gives an isomorphism that acts as the symmetry on the cells. -/
lemma iso_of_sym' {g : (Fin d → ℤ) → (Fin d → ℤ)} (hg : IsSym g) (S : Finset (Fin d → ℤ)) :
    ∃ φ : adjG S ≃g adjG (S.image g), ∀ x, (φ x : Fin d → ℤ) = g x := by
  have hinj := hg.injective
  let f : ↥(S : Set (Fin d → ℤ)) → ↥((S.image g : Finset _) : Set (Fin d → ℤ)) := fun x =>
    ⟨g x, by simp only [Finset.coe_image]; exact Set.mem_image_of_mem g x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      simp only [Finset.coe_image, Set.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f hf
           map_rel_iff' := fun {x y} => hg.adj_iff x.1 y.1 }, fun x => rfl⟩

/-- The isomorphism `φ` maps the marked pair (the edges along the doubled axis `i₀`) to the
marked pair (the edges along `k₀`). -/
def Marked {S T : Finset (Fin d → ℤ)} (i0 k0 : Fin d) (φ : adjG S ≃g adjG T) : Prop :=
  ∀ x y, (adjG S).Adj x y →
    ((x : Fin d → ℤ) i0 ≠ (y : Fin d → ℤ) i0 ↔ (φ x : Fin d → ℤ) k0 ≠ (φ y : Fin d → ℤ) k0)

/-- **All edges along the doubled axis keep their direction.** -/
lemma same_sign {S T : Finset (Fin d → ℤ)} {i0 k0 : Fin d} (hS : Shape7 S i0) (hT : Shape7 T k0)
    (φ : adjG S ≃g adjG T) (hm : Marked i0 k0 φ) {c1 c2 : Fin d → ℤ} {e1 e2 : ℤ}
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (hc1 : c1 ∈ S) (hc11 : c1 + ev i0 ∈ S) (hc2 : c2 ∈ S) (hc21 : c2 + ev i0 ∈ S)
    (hφ1 : (φ ⟨c1 + ev i0, hc11⟩ : Fin d → ℤ) = (φ ⟨c1, hc1⟩ : Fin d → ℤ) + e1 • ev k0)
    (hφ2 : (φ ⟨c2 + ev i0, hc21⟩ : Fin d → ℤ) = (φ ⟨c2, hc2⟩ : Fin d → ℤ) + e2 • ev k0) :
    e1 = e2 := by
  by_contra hne
  have hop : e2 = -e1 := by rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp_all
  have hP := shape7_onePair hS
  set g1 := c1 i0
  set g2 := c2 i0
  have hg : g1 ≠ g2 := by
    intro e
    have := hP i0 c1 c2 hc1 hc11 hc2 hc21 (Or.inr e)
    subst this
    rw [hφ1] at hφ2
    have := congrFun (add_left_cancel hφ2) k0
    simp at this
    exact hne this
  let Ψ : ↥(S : Set (Fin d → ℤ)) → ℤ := fun x =>
    (φ x : Fin d → ℤ) k0 - e1 * (if g1 < (x : Fin d → ℤ) i0 then 1 else 0)
      - e2 * (if g2 < (x : Fin d → ℤ) i0 then 1 else 0)
  have sp := fun j {c c' : Fin d → ℤ} (hc : c ∈ S) (hc' : c' ∈ S) => shape7_spread hS j hc hc'
  have hconst : ∀ x y, (adjG S).Adj x y → Ψ x = Ψ y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : (cellGraph d).Adj x y := hxy
    have hmk := hm ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨k, L, hL⟩ := lower_of_adj hxy'
    by_cases hk : k = i0
    · subst hk
      have hLS : L ∈ S ∧ L + ev k ∈ S := by
        rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx, hy⟩
        · exact ⟨hy, hx⟩
      -- the pair is one of the two
      have hLg : L k = g1 ∨ L k = g2 := by
        by_contra hno
        push Not at hno
        have s1 := sp k hLS.2 hc1; have s2 := sp k hc11 hLS.1
        have s3 := sp k hLS.2 hc2; have s4 := sp k hc21 hLS.1
        have s5 := sp k hc21 hc1; have s6 := sp k hc11 hc2
        simp only [g1, g2] at hno hg
        simp only [if_pos rfl, Pi.add_apply, Pi.single_eq_same] at s1 s2 s3 s4 s5 s6
        omega
      have key : ∀ e : ℤ, (φ ⟨L + ev k, hLS.2⟩ : Fin d → ℤ) k0 = (φ ⟨L, hLS.1⟩ : Fin d → ℤ) k0 + e →
          Ψ ⟨L, hLS.1⟩ - Ψ ⟨L + ev k, hLS.2⟩ =
            -e + e1 * (if g1 = L k then 1 else 0) + e2 * (if g2 = L k then 1 else 0) := by
        intro e hφ
        simp only [Ψ, Pi.add_apply, Pi.single_eq_same]
        rw [hφ]
        split_ifs <;> omega
      have hdiff : Ψ ⟨L, hLS.1⟩ = Ψ ⟨L + ev k, hLS.2⟩ := by
        rcases hLg with hL1 | hL2
        · have hLc := hP k L c1 hLS.1 hLS.2 hc1 hc11 (Or.inr hL1)
          subst hLc
          have := key e1 (by
            have := congrFun hφ1 k0
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at this
            exact this)
          simp only [g1, g2, if_pos rfl, if_neg (Ne.symm hg), if_true] at this
          linarith
        · have hLc := hP k L c2 hLS.1 hLS.2 hc2 hc21 (Or.inr hL2)
          subst hLc
          have := key e2 (by
            have := congrFun hφ2 k0
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at this
            exact this)
          simp only [g1, g2, if_pos rfl, if_neg hg, if_true] at this
          linarith
      rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdiff
      · exact hdiff.symm
    · have hxi : x i0 = y i0 := by
        rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Pi.single_apply, Ne.symm hk]
      have hφk : (φ ⟨x, hx⟩ : Fin d → ℤ) k0 = (φ ⟨y, hy⟩ : Fin d → ℤ) k0 := by
        by_contra hne'; exact (hmk.mpr hne') hxi
      simp only [Ψ, hφk, hxi]
  have hconn := (Item27.GrownZ.isPolycube (hS.choose_spec.1)).preconnected
  obtain ⟨x0, hx0⟩ := hc1, hc1
  -- the values of `φ` in coordinate `k₀`
  have hval : ∀ x : ↥(S : Set (Fin d → ℤ)), (φ x : Fin d → ℤ) k0 =
      Ψ ⟨c1, hc1⟩ + e1 * (if g1 < (x : Fin d → ℤ) i0 then 1 else 0)
        + e2 * (if g2 < (x : Fin d → ℤ) i0 then 1 else 0) := by
    intro x
    have := reach_const Ψ hconst (hconn ⟨c1, hc1⟩ x)
    rw [this]; simp only [Ψ]; ring
  obtain ⟨-, -, -, -, X, hX, Y, hY, hXY⟩ := hT
  obtain ⟨⟨x, hx⟩, hxX⟩ := φ.surjective ⟨X, hX⟩
  obtain ⟨⟨y, hy⟩, hyY⟩ := φ.surjective ⟨Y, hY⟩
  have vx := hval ⟨x, hx⟩
  have vy := hval ⟨y, hy⟩
  rw [hxX] at vx; rw [hyY] at vy
  simp only at vx vy
  rw [hop] at vx vy
  rcases he1 with rfl | rfl <;> split_ifs at vx vy <;> omega

/-- **Lattice symmetries and marked isomorphisms.** Two maximisers with `d + 2` cells are images
of each other under a lattice symmetry exactly when an isomorphism of their adjacency trees maps
the marked pair to the marked pair. -/
theorem sym_iff_marked (hd : 0 < d) {S T : Finset (Fin d → ℤ)} {i0 k0 : Fin d}
    (hS : Shape7 S i0) (hT : Shape7 T k0) :
    (∃ g, IsSym g ∧ S.image g = T) ↔ ∃ φ : adjG S ≃g adjG T, Marked i0 k0 φ := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨φ, hφ⟩ := iso_of_sym' hg S
    refine ⟨φ, ?_⟩
    obtain ⟨π, σ, t, hσ, hgf⟩ := hg
    -- the doubled axes correspond
    have hπ : π k0 = i0 := by
      by_contra hne
      obtain ⟨-, -, -, -, X, hX, Y, hY, hXY⟩ := hT
      rw [Finset.mem_image] at hX hY
      obtain ⟨x, hx, rfl⟩ := hX
      obtain ⟨y, hy, rfl⟩ := hY
      rw [hgf, hgf] at hXY
      have s1 := shape7_spread hS (π k0) hx hy
      have s2 := shape7_spread hS (π k0) hy hx
      rw [if_neg hne] at s1 s2
      rcases hσ k0 with h | h <;> rw [h] at hXY <;> omega
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : (cellGraph d).Adj x y := hxy
    obtain ⟨i, s, hs, rfl⟩ := cellGraph_adj hxy'
    rw [hφ, hφ]
    simp only
    rw [hgf, hgf, hπ]
    simp only [Pi.add_apply, smul_ev_apply]
    by_cases hi : i0 = i
    · simp only [if_pos hi]
      rcases hs with rfl | rfl <;> rcases hσ k0 with h | h <;> simp [h]
    · simp [if_neg hi]
  · rintro ⟨φ, hm⟩
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hPS := shape7_onePair hS
    have hPT := shape7_onePair hT
    have hSc : IsPolycube S := Item27.GrownZ.isPolycube hS.choose_spec.1
    let φv : ∀ c, c ∈ S → Fin d → ℤ := fun c hc => (φ ⟨c, hc⟩ : Fin d → ℤ)
    have φv_mem : ∀ c hc, φv c hc ∈ T := fun c hc => (φ ⟨c, hc⟩).2
    have φv_inj : ∀ c hc c' hc', φv c hc = φv c' hc' → c = c' := by
      intro c hc c' hc' e
      have := φ.injective (Subtype.ext e)
      exact congrArg Subtype.val this
    -- the image of a pair
    have img : ∀ i c (hc : c ∈ S) (hc1 : c + ev i ∈ S), ∃ k e, (e = 1 ∨ e = -1) ∧
        (k = k0 ↔ i = i0) ∧ φv (c + ev i) hc1 = φv c hc + e • ev k := by
      intro i c hc hc1
      have hadj : (adjG S).Adj ⟨c, hc⟩ ⟨c + ev i, hc1⟩ := by
        have h' := cellGraph_adj_of (c := c) i (s := 1) (Or.inl rfl)
        rwa [one_smul] at h'
      have hadj' : (cellGraph d).Adj (φv c hc) (φv (c + ev i) hc1) := φ.map_rel_iff.mpr hadj
      obtain ⟨k, e, he, heq⟩ := cellGraph_adj hadj'
      refine ⟨k, e, he, ?_, heq⟩
      have hmk := hm _ _ hadj
      change c i0 ≠ (c + ev i) i0 ↔ φv c hc k0 ≠ φv (c + ev i) hc1 k0 at hmk
      rw [heq] at hmk
      simp only [Pi.add_apply, smul_ev_apply] at hmk
      constructor
      · rintro rfl
        by_contra hii
        have := hmk.mpr (by simp; rcases he with rfl | rfl <;> simp)
        exact this (by simp [Pi.single_apply, Ne.symm hii])
      · rintro rfl
        by_contra hkk
        have := hmk.mp (by simp)
        exact this (by simp [Ne.symm hkk])
    -- a sign for the doubled axis
    obtain ⟨c0, hc0, hc01⟩ := shape7_used hS i0
    obtain ⟨k', ε0, hε0, hk', h0⟩ := img i0 c0 hc0 hc01
    have hk'0 : k' = k0 := hk'.mpr rfl
    subst hk'0
    have key : ∀ i, Used S i → ∃ k : Fin d, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (k = k' ↔ i = i0) ∧
        ∀ c (hc : c ∈ S) (hc1 : c + ev i ∈ S), φv (c + ev i) hc1 = φv c hc + e • ev k := by
      rintro i ⟨c₀, hc₀, hc₀1⟩
      by_cases hi : i = i0
      · subst hi
        refine ⟨k', ε0, hε0, by simp, fun c hc hc1 => ?_⟩
        obtain ⟨k, e, he, hk, heq⟩ := img i c hc hc1
        have hkk : k = k' := hk.mpr rfl
        subst hkk
        have := same_sign hS hT φ hm hε0 he hc0 hc01 hc hc1 h0 heq
        rw [this]; exact heq
      · obtain ⟨k, e, he, hk, heq⟩ := img i c₀ hc₀ hc₀1
        refine ⟨k, e, he, hk, fun c hc hc1 => ?_⟩
        have := hPS i c c₀ hc hc1 hc₀ hc₀1 (Or.inl hi)
        subst this
        exact heq
    choose! κ ε hκ using key
    have hε : ∀ i, Used S i → ε i = 1 ∨ ε i = -1 := fun i hi => (hκ i hi).1
    have hκk : ∀ i, Used S i → (κ i = k' ↔ i = i0) := fun i hi => (hκ i hi).2.1
    have hκe : ∀ i (hi : Used S i) c (hc : c ∈ S) (hc1 : c + ev i ∈ S),
        φv (c + ev i) hc1 = φv c hc + ε i • ev (κ i) := fun i hi => (hκ i hi).2.2
    have hκinj : ∀ i i', Used S i → Used S i' → κ i = κ i' → i = i' := by
      intro i i' hi hi' hk
      by_cases h0i : i = i0
      · by_contra hii
        have := (hκk i' hi').not.mpr (fun e => hii (h0i.trans e.symm))
        exact this (hk ▸ (hκk i hi).mpr h0i)
      have hkk : κ i ≠ k' := fun e => h0i ((hκk i hi).mp e)
      obtain ⟨c, hc, hc1⟩ := hi
      obtain ⟨c', hc', hc1'⟩ := hi'
      have e := hκe i ⟨c, hc, hc1⟩ c hc hc1
      have e' := hκe i' ⟨c', hc', hc1'⟩ c' hc' hc1'
      have lowT : ∀ (x y : Fin d → ℤ) (r : ℤ) (k : Fin d), (r = 1 ∨ r = -1) → x ∈ T → y ∈ T →
          y = x + r • ev k → ∃ m, m ∈ T ∧ m + ev k ∈ T ∧
            ((x = m ∧ y = m + ev k) ∨ (x = m + ev k ∧ y = m)) := by
        intro x y r k hr hx hy hxy
        rcases hr with rfl | rfl
        · exact ⟨x, hx, by simpa [hxy] using hy, Or.inl ⟨rfl, by simp [hxy]⟩⟩
        · refine ⟨y, hy, ?_, Or.inr ⟨?_, rfl⟩⟩
          · rw [hxy]; simpa using hx
          · rw [hxy]; simp
      obtain ⟨m, hm', hm1, hcase⟩ := lowT _ _ _ _ (hε i ⟨c, hc, hc1⟩) (φv_mem c hc) (φv_mem _ hc1) e
      obtain ⟨m', hm'', hm1', hcase'⟩ := lowT _ _ _ _ (hε i' ⟨c', hc', hc1'⟩) (φv_mem c' hc')
        (φv_mem _ hc1') e'
      rw [← hk] at hm1' hcase'
      have hmm := hPT (κ i) m m' hm' hm1 hm'' hm1' (Or.inl hkk)
      subst hmm
      have hev : ev i = ev i' → i = i' := by
        intro h
        by_contra hii
        have := congrFun h i
        simp [Pi.single_apply, hii] at this
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hcase' with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · have := φv_inj c hc c' hc' (e1.trans e3.symm)
        subst this
        apply hev
        have := φv_inj _ hc1 _ hc1' (e2.trans e4.symm)
        simpa using this
      · have h1 := φv_inj c hc _ hc1' (e1.trans e4.symm)
        have h2 := φv_inj _ hc1 c' hc' (e2.trans e3.symm)
        exact (no_two c' i i' (by rw [h1] at h2; exact h2)).elim
      · have h1 := φv_inj c hc _ hc1' (e1.trans e4.symm)
        have h2 := φv_inj _ hc1 c' hc' (e2.trans e3.symm)
        exact (no_two c' i i' (by rw [h1] at h2; exact h2)).elim
      · have h2 := φv_inj c hc c' hc' (e1.trans e3.symm)
        subst h2
        apply hev
        have := φv_inj _ hc1 _ hc1' (e2.trans e4.symm)
        simpa using this
    have hcard : (Finset.univ.filter fun i => Used S i).card =
        (Finset.univ.filter fun k => Used T k).card := by
      rw [Finset.filter_true_of_mem (fun i _ => shape7_used hS i),
        Finset.filter_true_of_mem (fun i _ => shape7_used hT i)]
    exact sym_of_data hSc φ κ ε hε hκe (fun i _ => shape7_used hT (κ i)) hκinj hcard

/-! ### Every tree with two marked edges occurs -/

/-- Extending an isomorphism by a leaf `v` whose only neighbour is `u`. -/
lemma extend_iso {V : Type} [Fintype V] {G : SimpleGraph V} {v u : V} (hvu : G.Adj v u)
    (huniq : ∀ w, G.Adj v w → w = u) (huv : u ≠ v) {S' : Finset (Fin d → ℤ)}
    (ψ : G.induce ({v}ᶜ : Set V) ≃g adjG S') {p : Fin d → ℤ} (hpS : p ∉ S')
    (adj_p' : ∀ c ∈ S', (cellGraph d).Adj p c ↔ c = (ψ ⟨u, huv⟩ : Fin d → ℤ)) :
    ∃ Ψ : G ≃g adjG (insert p S'), (Ψ v : Fin d → ℤ) = p ∧
      ∀ w (h : w ≠ v), (Ψ w : Fin d → ℤ) = ψ ⟨w, h⟩ := by
  have hcS' : S'.card = Fintype.card ({v}ᶜ : Set V) := by
    rw [← card_adjG, ← Fintype.card_congr ψ.toEquiv]
  have hV : Fintype.card V = Fintype.card ({v}ᶜ : Set V) + 1 := by
    rw [Fintype.card_compl_set]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    simp only [Fintype.card_ofFinset, Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ,
      if_true, Finset.card_singleton, Set.toFinset_singleton, Fintype.card_unique] at *
    omega
  have memS : ∀ x ∈ S', x ∈ ((insert p S' : Finset _) : Set (Fin d → ℤ)) := fun x hx => by
    simp [hx]
  let f : V → ((insert p S' : Finset _) : Set (Fin d → ℤ)) := fun w =>
    if h : w = v then ⟨p, by simp⟩ else ⟨(ψ ⟨w, h⟩ : Fin d → ℤ), memS _ (ψ ⟨w, h⟩).2⟩
  have fv : f v = ⟨p, by simp⟩ := by simp [f]
  have fw : ∀ w (h : w ≠ v), f w = ⟨(ψ ⟨w, h⟩ : Fin d → ℤ), memS _ (ψ ⟨w, h⟩).2⟩ := by
    intro w h; simp [f, h]
  have hψS : ∀ w (h : w ≠ v), (ψ ⟨w, h⟩ : Fin d → ℤ) ≠ p := fun w h e =>
    hpS (e ▸ (ψ ⟨w, h⟩).2)
  have finj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · rw [hx, hy]
    · rw [hx, fv, fw y hy] at hxy
      exact absurd (congrArg Subtype.val hxy).symm (hψS y hy)
    · rw [hy, fv, fw x hx] at hxy
      exact absurd (congrArg Subtype.val hxy) (hψS x hx)
    · rw [fw x hx, fw y hy] at hxy
      have h1 : (ψ ⟨x, hx⟩ : Fin d → ℤ) = ψ ⟨y, hy⟩ := by
        have := congrArg Subtype.val hxy; exact this
      have := ψ.injective (Subtype.ext h1)
      exact congrArg Subtype.val this
  have fbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨finj, ?_⟩
    rw [card_adjG, Finset.card_insert_of_notMem hpS, hcS', hV]
  have adj_p : ∀ w (h : w ≠ v), (cellGraph d).Adj p (ψ ⟨w, h⟩ : Fin d → ℤ) ↔ w = u := by
    intro w h
    rw [adj_p' _ (ψ ⟨w, h⟩).2]
    constructor
    · intro e
      have := ψ.injective (Subtype.ext e)
      exact congrArg Subtype.val this
    · rintro rfl; rfl
  have hGv : ∀ w, G.Adj v w ↔ w = u := fun w => ⟨fun h => huniq w h, fun h => h ▸ hvu⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f fbij, map_rel_iff' := fun {x y} => ?_ }, ?_, ?_⟩
  · simp only [Equiv.ofBijective_apply]
    show (cellGraph d).Adj (f x : Fin d → ℤ) (f y : Fin d → ℤ) ↔ G.Adj x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx; subst hy
      simp only [SimpleGraph.irrefl]
    · subst hx
      rw [fv, fw y hy, hGv y]
      exact adj_p y hy
    · subst hy
      rw [fv, fw x hx, G.adj_comm, hGv x, (cellGraph d).adj_comm]
      exact adj_p x hx
    · rw [fw x hx, fw y hy]
      exact ψ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
  · show (f v : Fin d → ℤ) = p
    rw [fv]
  · intro w h
    show (f w : Fin d → ℤ) = _
    rw [fw w h]

/-- `m` marked edges, for `m ≤ 2`. -/
def Marks {V : Type} (G : SimpleGraph V) (mk : V → V → Prop) : ℕ → Prop
  | 0 => ∀ x y, ¬ mk x y
  | 1 => ∃ a b, G.Adj a b ∧ ∀ x y, mk x y ↔ s(x, y) = s(a, b)
  | 2 => ∃ a b a' b', G.Adj a b ∧ G.Adj a' b' ∧ s(a, b) ≠ s(a', b') ∧
      ∀ x y, mk x y ↔ (s(x, y) = s(a, b) ∨ s(x, y) = s(a', b'))
  | _ => False

lemma Marks.le_two {V : Type} {G : SimpleGraph V} {mk : V → V → Prop} {m : ℕ}
    (h : Marks G mk m) : m ≤ 2 := by
  match m, h with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => omega

lemma Marks.symm {V : Type} {G : SimpleGraph V} {mk : V → V → Prop} {m : ℕ}
    (h : Marks G mk m) (x y : V) : mk x y ↔ mk y x := by
  match m, h with
  | 0, h => exact ⟨fun e => (h x y e).elim, fun e => (h y x e).elim⟩
  | 1, ⟨a, b, _, h⟩ => rw [h, h, Sym2.eq_swap]
  | 2, ⟨a, b, a', b', _, _, _, h⟩ => rw [h, h, Sym2.eq_swap (a := x)]

/-- An edge at the leaf `v` is the edge `s(v, u)`. -/
lemma leaf_edge {V : Type} {G : SimpleGraph V} {v u : V} (huniq : ∀ w, G.Adj v w → w = u)
    {a b : V} (hab : G.Adj a b) (h : a = v ∨ b = v) : s(a, b) = s(v, u) := by
  rcases h with rfl | rfl
  · rw [huniq b hab]
  · rw [huniq a hab.symm, Sym2.eq_swap]

lemma sub_sym {V : Type} {v : V} (x y : ({v}ᶜ : Set V)) (a b : V) (ha : a ≠ v) (hb : b ≠ v) :
    s((x : V), (y : V)) = s(a, b) ↔ s(x, y) = s((⟨a, ha⟩ : ({v}ᶜ : Set V)), ⟨b, hb⟩) := by
  simp only [Sym2.eq_iff, Subtype.ext_iff]

lemma sub_ne {V : Type} {v u : V} (x y : ({v}ᶜ : Set V)) : s((x : V), (y : V)) ≠ s(v, u) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact x.2 h1
  · exact y.2 h2

/-- Removing a leaf whose edge is not marked keeps the marks. -/
lemma Marks.keep {V : Type} {G : SimpleGraph V} {mk : V → V → Prop} {m : ℕ} {v u : V}
    (huniq : ∀ w, G.Adj v w → w = u) (h : Marks G mk m) (hvu : ¬ mk v u) :
    Marks (G.induce ({v}ᶜ : Set V)) (fun x y => mk x y) m := by
  have away : ∀ a b, G.Adj a b → mk a b → a ≠ v ∧ b ≠ v := by
    intro a b hab hmk
    constructor
    · rintro rfl; exact hvu (huniq b hab ▸ hmk)
    · rintro rfl; rw [huniq a hab.symm] at hmk; exact hvu ((h.symm _ _).mp hmk)
  match m, h with
  | 0, h => exact fun x y => h x y
  | 1, ⟨a, b, hab, hm⟩ =>
    obtain ⟨ha, hb⟩ := away a b hab ((hm a b).mpr rfl)
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, fun x y => by
      show mk x y ↔ _
      rw [hm, sub_sym x y a b ha hb]⟩
  | 2, ⟨a, b, a', b', hab, hab', hne, hm⟩ =>
    obtain ⟨ha, hb⟩ := away a b hab ((hm a b).mpr (Or.inl rfl))
    obtain ⟨ha', hb'⟩ := away a' b' hab' ((hm a' b').mpr (Or.inr rfl))
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨a', ha'⟩, ⟨b', hb'⟩, hab, hab', ?_, fun x y => ?_⟩
    · intro e
      exact hne ((sub_sym ⟨a, ha⟩ ⟨b, hb⟩ a' b' ha' hb').mpr e)
    · show mk x y ↔ _
      rw [hm, sub_sym x y a b ha hb, sub_sym x y a' b' ha' hb']

/-- Removing a leaf whose edge is marked drops one mark. -/
lemma Marks.drop {V : Type} {G : SimpleGraph V} {mk : V → V → Prop} {m : ℕ} {v u : V}
    (huniq : ∀ w, G.Adj v w → w = u) (h : Marks G mk m) (hvu : mk v u) :
    1 ≤ m ∧ Marks (G.induce ({v}ᶜ : Set V)) (fun x y => mk x y) (m - 1) := by
  match m, h with
  | 0, h => exact (h v u hvu).elim
  | 1, ⟨a, b, hab, hm⟩ =>
    refine ⟨le_refl _, fun x y hxy => ?_⟩
    have hxy' : mk x y := hxy
    rw [hm, ← (hm v u).mp hvu] at hxy'
    exact sub_ne x y hxy'
  | 2, ⟨a, b, a', b', hab, hab', hne, hm⟩ =>
    refine ⟨by omega, ?_⟩
    have hvu' := (hm v u).mp hvu
    -- the other edge avoids `v`
    have other : ∀ a b a' b', G.Adj a' b' → s(a, b) ≠ s(a', b') → s(v, u) = s(a, b) →
        a' ≠ v ∧ b' ≠ v := by
      intro a b a' b' hab' hne e
      constructor
      · intro h1; exact hne (e ▸ (leaf_edge huniq hab' (Or.inl h1)).symm)
      · intro h1; exact hne (e ▸ (leaf_edge huniq hab' (Or.inr h1)).symm)
    rcases hvu' with e | e
    · obtain ⟨ha', hb'⟩ := other a b a' b' hab' hne e
      refine ⟨⟨a', ha'⟩, ⟨b', hb'⟩, hab', fun x y => ?_⟩
      show mk x y ↔ _
      rw [hm, ← sub_sym x y a' b' ha' hb', ← e]
      simp only [sub_ne x y, false_or]
    · obtain ⟨ha, hb⟩ := other a' b' a b hab (Ne.symm hne) e
      refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, fun x y => ?_⟩
      show mk x y ↔ _
      rw [hm, ← sub_sym x y a b ha hb, ← e]
      simp only [sub_ne x y, or_false]

/-- The axes other than `i₀` carry at least `d - 1` steps when none is free. -/
lemma sum_ge {a : Fin d → ℕ} (i0 : Fin d) (h : ∀ j, j ≠ i0 → a j ≠ 0) :
    a i0 + (d - 1) ≤ ∑ k, a k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have : ∑ k ∈ Finset.univ.erase i0, 1 ≤ ∑ k ∈ Finset.univ.erase i0, a k :=
    Finset.sum_le_sum fun k hk => Nat.one_le_iff_ne_zero.mpr (h k (Finset.ne_of_mem_erase hk))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at this
  omega

/-- With one free axis other than `i₀` the steps are at most `a i₀ + d - 2`. -/
lemma sum_le {a : Fin d → ℕ} (i0 j : Fin d) (hj : j ≠ i0) (h0 : a j = 0)
    (h1 : ∀ k, k ≠ i0 → a k ≤ 1) : ∑ k, a k + 2 ≤ a i0 + d := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩), h0]
  have : ∑ k ∈ (Finset.univ.erase i0).erase j, a k ≤ ∑ k ∈ (Finset.univ.erase i0).erase j, 1 :=
    Finset.sum_le_sum fun k hk => h1 k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have hd : 2 ≤ d := by
    have := i0.isLt; have := j.isLt
    by_contra hlt
    apply hj; ext; omega
  omega

/-- **Realising a tree with at most two marked edges.** The marked edges go along `i₀`. -/
theorem exists_marked (i0 : Fin d) : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V)
    (mk : V → V → Prop) (m : ℕ), G.IsTree → Fintype.card V = n → Marks G mk m → n ≤ d + m →
    ∃ S : Finset (Fin d → ℤ), ∃ a, GrownZ S a ∧ a i0 = m ∧ (∀ j, j ≠ i0 → a j ≤ 1) ∧
      (m = 2 → ∃ x ∈ S, ∃ y ∈ S, y i0 = x i0 + 2) ∧
      ∃ ψ : G ≃g adjG S, ∀ x y, G.Adj x y →
        (mk x y ↔ (ψ x : Fin d → ℤ) i0 ≠ (ψ y : Fin d → ℤ) i0) := by
  intro n
  induction n with
  | zero =>
    intro V _ G mk m hG hV _ _
    obtain ⟨v⟩ := hG.connected.nonempty
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ n ih =>
    intro V _ G mk m hG hV hM hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · -- one vertex
      have hsub : ∀ x y : V, x = y := fun x y => Fintype.card_le_one_iff.mp (by omega) x y
      have hm0 : m = 0 := by
        match m, hM with
        | 0, _ => rfl
        | 1, ⟨a, b, hab, _⟩ => exact absurd (hsub a b) hab.ne
        | 2, ⟨a, b, _, _, hab, _⟩ => exact absurd (hsub a b) hab.ne
      subst hm0
      refine ⟨{0}, 0, GrownZ.single 0, rfl, fun _ _ => Nat.zero_le _, by omega, ?_⟩
      have hc : Fintype.card V = Fintype.card (({0} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
        rw [card_adjG, hV]; rfl
      let e := Fintype.equivOfCardEq hc
      refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} => ?_ }, fun x y hxy => ?_⟩
      · have hxy := hsub x y
        subst hxy
        simp only [SimpleGraph.irrefl]
      · exact absurd (hsub x y) hxy.ne
    · -- remove a leaf
      haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hvu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      have huv : u ≠ v := fun e => G.loopless.irrefl v (e ▸ hvu)
      set G' := G.induce ({v}ᶜ : Set V)
      have hG' : G'.IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce _⟩
      have hV' : Fintype.card ({v}ᶜ : Set V) = n := by
        rw [Fintype.card_compl_set, hV]
        simp
      have hm2 := hM.le_two
      -- transfer of the marks through the new leaf
      have marks_new : ∀ (S' : Finset (Fin d → ℤ)) (ψ : G' ≃g adjG S') (p : Fin d → ℤ)
          (Ψ : G ≃g adjG (insert p S')), (Ψ v : Fin d → ℤ) = p →
          (∀ w (h : w ≠ v), (Ψ w : Fin d → ℤ) = ψ ⟨w, h⟩) →
          (∀ x y : ({v}ᶜ : Set V), G'.Adj x y →
            (mk x y ↔ (ψ x : Fin d → ℤ) i0 ≠ (ψ y : Fin d → ℤ) i0)) →
          (mk v u ↔ p i0 ≠ (ψ ⟨u, huv⟩ : Fin d → ℤ) i0) →
          ∀ x y, G.Adj x y → (mk x y ↔ (Ψ x : Fin d → ℤ) i0 ≠ (Ψ y : Fin d → ℤ) i0) := by
        intro S' ψ p Ψ hΨv hΨw hold hnew x y hxy
        by_cases hx : x = v
        · subst hx
          have := huniq y hxy; subst this
          rw [hΨv, hΨw y huv]; exact hnew
        by_cases hy : y = v
        · subst hy
          have := huniq x hxy.symm; subst this
          rw [hM.symm, hΨv, hΨw x huv, ne_comm]; exact hnew
        rw [hΨw x hx, hΨw y hy]
        exact hold ⟨x, hx⟩ ⟨y, hy⟩ hxy
      by_cases hmk : mk v u
      · -- the leaf edge is marked: put the leaf on a new level along `i₀`
        obtain ⟨hm1, hM'⟩ := hM.drop huniq hmk
        obtain ⟨S', a, hSa, hai, ha1, -, ψ, hψ⟩ :=
          ih ({v}ᶜ : Set V) G' (fun x y => mk x y) (m - 1) hG' hV' hM' (by omega)
        set q : Fin d → ℤ := (ψ ⟨u, huv⟩ : Fin d → ℤ) with hq
        have hqS : q ∈ S' := (ψ ⟨u, huv⟩).2
        have sp : ∀ z ∈ S', ∀ z' ∈ S', z i0 - z' i0 ≤ 1 := fun z hz z' hz' => by
          have := spread hSa i0 hz hz'; rw [hai] at this; omega
        obtain ⟨s, hs, hside⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
            ∀ c ∈ S', (s = 1 → c i0 ≤ q i0) ∧ (s = -1 → q i0 ≤ c i0) := by
          by_cases hex : ∃ c ∈ S', c i0 < q i0
          · obtain ⟨c0, hc0, hlt⟩ := hex
            refine ⟨1, Or.inl rfl, fun c hc => ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩⟩
            have := sp c hc c0 hc0
            omega
          · push Not at hex
            exact ⟨-1, Or.inr rfl, fun c hc => ⟨fun h => absurd h (by norm_num), fun _ => hex c hc⟩⟩
        set p : Fin d → ℤ := q + s • ev i0 with hp
        have hpi : p i0 = q i0 + s := by simp [hp]
        have hlev : ∀ c ∈ S', c i0 ≠ p i0 := by
          intro c hc e
          have := hside c hc
          rw [hpi] at e
          rcases hs with h | h
          · have := this.1 h; omega
          · have := this.2 h; omega
        have hpS : p ∉ S' := fun hp' => hlev p hp' rfl
        have adj_p : ∀ c ∈ S', (cellGraph d).Adj p c ↔ c = q := by
          intro c hc
          constructor
          · intro hadj
            obtain ⟨k, t, ht, hcp⟩ := cellGraph_adj hadj
            by_cases hk : k = i0
            · subst hk
              have hci : c k = q k + s + t := by rw [hcp]; simp [hpi]
              have := hside c hc
              have hts : t = -s := by
                rcases hs with h | h <;> rcases ht with h' | h'
                · have := this.1 h; omega
                · omega
                · omega
                · have := this.2 h; omega
              rw [hcp, hp, hts]; ext m; simp
            · exfalso
              apply hlev c hc
              rw [hcp]; simp [Pi.single_apply, Ne.symm hk]
          · intro hcq
            rw [hcq]
            exact (cellGraph_adj_of (c := q) i0 hs).symm
        obtain ⟨Ψ, hΨv, hΨw⟩ := extend_iso hvu huniq huv ψ hpS adj_p
        have hgrow : GrownZ (insert p S') (a + Pi.single i0 1) :=
          GrownZ.step hSa hqS i0 s hs hpS
        refine ⟨insert p S', _, hgrow, ?_, fun j hj => ?_, fun hm => ?_,
          Ψ, marks_new S' ψ p Ψ hΨv hΨw hψ ?_⟩
        · simp [hai]; omega
        · simp [Pi.single_apply, hj, ha1 j hj]
        · -- the extent along `i₀`
          have hused : Used S' i0 := (used_iff hSa i0).mpr (by omega)
          obtain ⟨c, hc, hc1⟩ : ∃ c ∈ S', c + ev i0 ∈ S' := hused
          have hc1i : (c + ev i0) i0 = c i0 + 1 := by simp
          rcases hs with h | h
          · have h1 := (hside _ hc1).1 h
            refine ⟨c, Finset.mem_insert_of_mem hc, p, Finset.mem_insert_self _ _, ?_⟩
            have := sp q hqS c hc
            rw [hpi, h]; omega
          · have h1 := (hside _ hc).2 h
            refine ⟨p, Finset.mem_insert_self _ _, _, Finset.mem_insert_of_mem hc1, ?_⟩
            have := sp _ hc1 q hqS
            rw [hpi, h, hc1i]; omega
        · rw [← hq, hpi]
          simp only [hmk, true_iff]
          rcases hs with h | h <;> rw [h] <;> omega
      · -- the leaf edge is not marked: use a free axis
        obtain ⟨S', a, hSa, hai, ha1, hext, ψ, hψ⟩ :=
          ih ({v}ᶜ : Set V) G' (fun x y => mk x y) m hG' hV' (hM.keep huniq hmk) (by omega)
        have hcS' : S'.card = n := by
          rw [← card_adjG, ← Fintype.card_congr ψ.toEquiv, hV']
        obtain ⟨j, hj, hj0⟩ : ∃ j, j ≠ i0 ∧ a j = 0 := by
          by_contra hall
          push Not at hall
          have := sum_ge i0 hall
          have h2 := hSa.card
          omega
        set q : Fin d → ℤ := (ψ ⟨u, huv⟩ : Fin d → ℤ) with hq
        have hqS : q ∈ S' := (ψ ⟨u, huv⟩).2
        set p : Fin d → ℤ := q + (1 : ℤ) • ev j with hp
        have hpS : p ∉ S' := new_notMem hSa hj0 hqS (Or.inl rfl)
        have adj_p : ∀ c ∈ S', (cellGraph d).Adj p c ↔ c = q := by
          intro c hc
          constructor
          · exact only_nbr hSa hj0 hqS (Or.inl rfl) hc
          · rintro rfl
            exact (cellGraph_adj_of j (Or.inl rfl)).symm
        obtain ⟨Ψ, hΨv, hΨw⟩ := extend_iso hvu huniq huv ψ hpS adj_p
        have hgrow : GrownZ (insert p S') (a + Pi.single j 1) :=
          GrownZ.step hSa hqS j 1 (Or.inl rfl) hpS
        refine ⟨insert p S', _, hgrow, ?_, fun k hk => ?_, fun hm => ?_,
          Ψ, marks_new S' ψ p Ψ hΨv hΨw hψ ?_⟩
        · simp [Pi.single_apply, Ne.symm hj, hai]
        · by_cases hkj : k = j
          · subst hkj; simp [hj0]
          · simp [Pi.single_apply, hkj, ha1 k hk]
        · obtain ⟨x, hx, y, hy, hxy⟩ := hext hm
          exact ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hxy⟩
        · rw [← hq]
          simp only [hmk, false_iff, not_not, hp]
          simp [Pi.single_apply, Ne.symm hj]

/-- **Every tree on `d + 2` vertices with two distinct marked edges is the adjacency tree of a
maximiser, with the marked edges along the doubled axis.** -/
theorem exists_of_marked (hd : 0 < d) (V : Type) [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (hV : Fintype.card V = d + 2) (a b a' b' : V) (hab : G.Adj a b) (hab' : G.Adj a' b')
    (hne : s(a, b) ≠ s(a', b')) :
    ∃ S : Finset (Fin d → ℤ), ∃ i0, Shape7 S i0 ∧ ∃ ψ : G ≃g adjG S, ∀ x y, G.Adj x y →
      ((s(x, y) = s(a, b) ∨ s(x, y) = s(a', b')) ↔
        (ψ x : Fin d → ℤ) i0 ≠ (ψ y : Fin d → ℤ) i0) := by
  set i0 : Fin d := ⟨0, hd⟩
  have hM : Marks G (fun x y => s(x, y) = s(a, b) ∨ s(x, y) = s(a', b')) 2 :=
    ⟨a, b, a', b', hab, hab', hne, fun _ _ => Iff.rfl⟩
  obtain ⟨S, c, hSc, hci, hc1, hext, ψ, hψ⟩ := exists_marked i0 (d + 2) V G _ 2 hG hV hM le_rfl
  refine ⟨S, i0, ⟨c, hSc, hci, fun j hj => ?_, hext rfl⟩, ψ, hψ⟩
  have hcard : S.card = d + 2 := by rw [← card_adjG, ← Fintype.card_congr ψ.toEquiv, hV]
  have h1 := hc1 j hj
  by_contra hne1
  have h2 := sum_le i0 j hj (by omega) hc1
  have h3 := hSc.card
  omega

end DiscreteGeometry.Dim
