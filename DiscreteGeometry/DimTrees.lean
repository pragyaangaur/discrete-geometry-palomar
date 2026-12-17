module

public import DiscreteGeometry.Item27

@[expose] public section

/-!
# Item 36: the maximisers with `n ≤ d + 1` cells correspond to trees

Source (Part II, II.5, Proposition (small n)) states that for `n ≤ d + 1` the maximal polycubes
with `n` cells, counted up to lattice symmetry, are in bijection with the trees on `n` vertices.
`maximal_iff_distinct` (in `DimDistinct.lean`) shows that a polycube with `n ≤ d + 1` cells is
maximal exactly when it is grown along pairwise distinct axes. This file proves the bijection.

* `isTree_of_distinct`: the adjacency graph of the cells of such a polycube is a tree.
* `sym_iff_iso`: two such polycubes are images of each other under a lattice symmetry (a signed
  permutation of the axes followed by a translation, `IsSym`) exactly when their adjacency trees
  are isomorphic.
* `exists_of_tree`: every tree on `n ≤ d + 1` vertices is the adjacency tree of such a polycube.
* `maximisers_trees`: the three statements for the maximal polycubes, which together say that
  `S ↦ (adjacency tree of S)` is a bijection from the maximal polycubes with `n` cells up to
  lattice symmetry to the trees on `n` vertices up to isomorphism.

The key fact is that in a set grown along distinct axes the coordinate `i` is constant on the
cells before the step along `i` (`const_coord`), so a new cell has exactly one neighbour
(`only_nbr`), and there is at most one adjacent pair along each axis (`unique_edge`).
-/

open SimpleGraph

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- The unit vector along axis `i`. -/
abbrev ev (i : Fin d) : Fin d → ℤ := Pi.single i 1

/-- The adjacency graph of the cells of `S`. -/
abbrev adjG (S : Finset (Fin d → ℤ)) : SimpleGraph (S : Set (Fin d → ℤ)) :=
  (cellGraph d).induce (S : Set (Fin d → ℤ))

/-- `S` is grown with one step along each of some pairwise distinct axes. -/
def Distinct (S : Finset (Fin d → ℤ)) : Prop := ∃ a, GrownZ S a ∧ ∀ i, a i ≤ 1

lemma ev_ne_zero (i : Fin d) : ev i ≠ 0 := by
  intro h; have := congrFun h i; simp at this

lemma cellGraph_adj_of {c : Fin d → ℤ} (i : Fin d) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (cellGraph d).Adj c (c + s • ev i) := by
  refine ⟨?_, ?_⟩
  · intro he
    have := congrFun he i
    rcases hs with rfl | rfl <;> simp at this
  · rcases hs with rfl | rfl
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨i, by simp⟩

lemma cellGraph_adj_iff {c c' : Fin d → ℤ} :
    (cellGraph d).Adj c c' ↔ ∃ i, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ c' = c + s • ev i := by
  constructor
  · exact cellGraph_adj
  · rintro ⟨i, s, hs, rfl⟩; exact cellGraph_adj_of i hs

lemma smul_ev_apply (s : ℤ) (i j : Fin d) : (s • ev i) j = if j = i then s else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h, Pi.single_apply]

/-! ### Sets grown along distinct axes -/

/-- An axis not yet used keeps its coordinate constant. -/
lemma const_coord {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) {j : Fin d}
    (hj : a j = 0) {c c' : Fin d → ℤ} (hc : c ∈ S) (hc' : c' ∈ S) : c j = c' j := by
  induction h generalizing c c' with
  | single c₀ =>
    rw [Finset.mem_singleton] at hc hc'; rw [hc, hc']
  | @step S a h q hq i s hs hnew ih =>
    have hij : i ≠ j := by
      rintro rfl; simp at hj
    have haj : a j = 0 := by
      have : (a + Pi.single i 1 : Fin d → ℕ) j = a j := by
        simp [Pi.add_apply, Pi.single_apply, Ne.symm hij]
      omega
    have key : ∀ x ∈ insert (q + s • Pi.single i 1) S, x j = q j := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [Pi.single_apply, Ne.symm hij]
      · exact ih haj hx hq
    rw [key c hc, key c' hc']

/-- The only neighbour of a new cell is the cell it grows from. -/
lemma only_nbr {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) {i : Fin d}
    (hi : a i = 0) {q : Fin d → ℤ} (hq : q ∈ S) {s : ℤ} (hs : s = 1 ∨ s = -1) {c : Fin d → ℤ}
    (hc : c ∈ S) (hadj : (cellGraph d).Adj (q + s • ev i) c) : c = q := by
  obtain ⟨j, t, ht, rfl⟩ := cellGraph_adj hadj
  have hci := const_coord h hi hc hq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
  by_cases hji : j = i
  · subst hji
    simp at hci
    have hts : t = -s := by omega
    subst hts
    ext k
    simp
  · simp [Pi.single_apply, Ne.symm hji] at hci
    rcases hs with rfl | rfl <;> omega

/-- The new cell of a step does not lie in the earlier set when the axis is new. -/
lemma new_notMem {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) {i : Fin d}
    (hi : a i = 0) {q : Fin d → ℤ} (hq : q ∈ S) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    q + s • ev i ∉ S := by
  intro hp
  have := const_coord h hi hp hq
  simp at this
  rcases hs with rfl | rfl <;> simp at this

/-- In a set grown along distinct axes there is at most one adjacent pair along each axis. -/
lemma unique_edge {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) (ha : ∀ i, a i ≤ 1)
    {i : Fin d} {c c' : Fin d → ℤ} (hc : c ∈ S) (hc1 : c + ev i ∈ S) (hc' : c' ∈ S)
    (hc1' : c' + ev i ∈ S) : c = c' := by
  induction h generalizing c c' with
  | single c₀ =>
    rw [Finset.mem_singleton] at hc hc1
    rw [hc] at hc1
    exact absurd (by simpa using hc1) (ev_ne_zero i)
  | @step S a h q hq j s hs hnew ih =>
    have haj : a j = 0 := by have := ha j; simp at this; omega
    have ha' : ∀ k, a k ≤ 1 := fun k => by
      have := ha k; simp only [Pi.add_apply] at this; omega
    set p := q + s • Pi.single j 1 with hp
    -- a pair along `i` meeting the new cell is the pair `q, p`
    have bad : ∀ x, x ∈ insert p S → x + ev i ∈ insert p S → ¬ (x ∈ S ∧ x + ev i ∈ S) →
        i = j ∧ ((x = q ∧ p = q + ev i) ∨ (x = p ∧ q = p + ev i)) := by
      intro x hx hx1 hnot
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · have hx1S : p + ev i ∈ S := by
          rcases Finset.mem_insert.mp hx1 with e | e
          · exact absurd (by simpa using e) (ev_ne_zero i)
          · exact e
        have hadj : (cellGraph d).Adj p (p + ev i) := by
          have h' := cellGraph_adj_of (c := p) i (s := 1) (Or.inl rfl)
          rw [one_smul] at h'; exact h'
        have hq' := only_nbr h haj hq hs hx1S hadj
        have hij : i = j := by
          by_contra hij
          have := congrFun hq' i
          simp [hp, Pi.single_apply, hij] at this
        subst hij
        exact ⟨rfl, Or.inr ⟨rfl, hq'.symm⟩⟩
      · have hx1p : x + ev i = p := by
          rcases Finset.mem_insert.mp hx1 with e | e
          · exact e
          · exact absurd ⟨hxS, e⟩ hnot
        have hadj : (cellGraph d).Adj p x := by
          have h' := cellGraph_adj_of (c := x) i (s := 1) (Or.inl rfl)
          rw [one_smul, hx1p] at h'; exact h'.symm
        have hxq := only_nbr h haj hq hs hxS hadj
        subst hxq
        have hij : i = j := by
          by_contra hij
          have := congrFun hx1p i
          simp [hp, Pi.single_apply, hij] at this
        subst hij
        exact ⟨rfl, Or.inl ⟨rfl, hx1p.symm⟩⟩
    -- no pair of `S` lies along the axis `j`
    have noS : ∀ x, x ∈ S → x + ev j ∈ S → False := by
      intro x hx hx1
      have := const_coord h haj hx hx1
      simp at this
    by_cases h1 : c ∈ S ∧ c + ev i ∈ S
    · by_cases h2 : c' ∈ S ∧ c' + ev i ∈ S
      · exact ih ha' h1.1 h1.2 h2.1 h2.2
      · obtain ⟨rfl, -⟩ := bad c' hc' hc1' h2
        exact (noS c h1.1 h1.2).elim
    · obtain ⟨rfl, hcq⟩ := bad c hc hc1 h1
      by_cases h2 : c' ∈ S ∧ c' + ev i ∈ S
      · exact (noS c' h2.1 h2.2).elim
      · obtain ⟨-, hcq'⟩ := bad c' hc' hc1' h2
        rcases hcq with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;> rcases hcq' with ⟨rfl, e2⟩ | ⟨rfl, e2⟩
        · rfl
        · exfalso
          have h1 := congrFun e1 i; have h2 := congrFun e2 i
          simp only [Pi.add_apply, Pi.single_eq_same] at h1 h2; omega
        · exfalso
          have h1 := congrFun e1 i; have h2 := congrFun e2 i
          simp only [Pi.add_apply, Pi.single_eq_same] at h1 h2; omega
        · rfl

lemma no_two (x : Fin d → ℤ) (i i' : Fin d) : x + ev i' + ev i ≠ x := by
  intro e
  have := congrFun e i
  simp only [Pi.add_apply] at this
  by_cases h : i = i'
  · subst h; simp only [Pi.single_eq_same] at this; omega
  · simp only [ev, Pi.single_eq_same, Pi.single_eq_of_ne h] at this; omega

/-- A walk along which every step keeps `f` constant keeps `f` constant. -/
lemma reach_const {V : Type*} {G : SimpleGraph V} {β : Type*} (f : V → β)
    (hf : ∀ x y, G.Adj x y → f x = f y) {x y : V} (h : G.Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hxy _ ih => exact (hf _ _ hxy).trans ih

/-- **The adjacency graph is a tree.** -/
theorem isTree_of_distinct {S : Finset (Fin d → ℤ)} (hS : Distinct S) : (adjG S).IsTree := by
  obtain ⟨a, h, ha⟩ := hS
  refine ⟨Item27.GrownZ.isPolycube h, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
  rw [isBridge_iff]
  intro hr
  have hvw' : (cellGraph d).Adj v w := hvw
  obtain ⟨i, s, hs, rfl⟩ := cellGraph_adj hvw'
  -- the coordinate `i` is constant along the other edges
  have hconst : ∀ x y, ((adjG S).deleteEdges {s(⟨v, hv⟩, ⟨v + s • ev i, hw⟩)}).Adj x y →
      (x : Fin d → ℤ) i = (y : Fin d → ℤ) i := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rw [deleteEdges_adj] at hxy
    obtain ⟨hxy, hne⟩ := hxy
    have hxy' : (cellGraph d).Adj x y := hxy
    obtain ⟨j, t, ht, rfl⟩ := cellGraph_adj hxy'
    by_cases hji : j = i
    · subst hji
      exfalso
      apply hne
      -- both pairs along `j` are the same pair
      have low : ∀ (u : Fin d → ℤ) (r : ℤ), (r = 1 ∨ r = -1) → u ∈ S → u + r • ev j ∈ S →
          ∃ m, m ∈ S ∧ m + ev j ∈ S ∧ ((u = m ∧ u + r • ev j = m + ev j) ∨
            (u = m + ev j ∧ u + r • ev j = m)) := by
        intro u r hr hu hur
        rcases hr with rfl | rfl
        · exact ⟨u, hu, by simpa using hur, Or.inl ⟨rfl, by simp⟩⟩
        · refine ⟨u - ev j, by simpa [sub_eq_add_neg] using hur, by simpa using hu, Or.inr ⟨by simp, ?_⟩⟩
          simp [sub_eq_add_neg]
      obtain ⟨m, hm, hm1, hcase⟩ := low v s hs hv hw
      obtain ⟨m', hm', hm1', hcase'⟩ := low x t ht hx hy
      have hmm := unique_edge h ha hm hm1 hm' hm1'
      subst hmm
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hcase' with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · rw [Set.mem_singleton_iff]
        exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (e3.trans e1.symm),
          Subtype.ext (e4.trans e2.symm)⟩)
      · rw [Set.mem_singleton_iff]
        exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (e3.trans e2.symm),
          Subtype.ext (e4.trans e1.symm)⟩)
      · rw [Set.mem_singleton_iff]
        exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (e3.trans e2.symm),
          Subtype.ext (e4.trans e1.symm)⟩)
      · rw [Set.mem_singleton_iff]
        exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (e3.trans e1.symm),
          Subtype.ext (e4.trans e2.symm)⟩)
    · simp [Pi.single_apply, Ne.symm hji]
  have := reach_const (fun x : (S : Set (Fin d → ℤ)) => (x : Fin d → ℤ) i) hconst hr
  simp at this
  rcases hs with rfl | rfl <;> simp at this

/-! ### Lattice symmetries -/

/-- A lattice symmetry: a signed permutation of the axes followed by a translation. -/
def IsSym (g : (Fin d → ℤ) → (Fin d → ℤ)) : Prop :=
  ∃ (π : Equiv.Perm (Fin d)) (σ : Fin d → ℤ) (t : Fin d → ℤ), (∀ j, σ j = 1 ∨ σ j = -1) ∧
    ∀ x j, g x j = σ j * x (π j) + t j

lemma IsSym.injective {g : (Fin d → ℤ) → (Fin d → ℤ)} (hg : IsSym g) : Function.Injective g := by
  obtain ⟨π, σ, t, hσ, hg⟩ := hg
  intro x y hxy
  ext k
  have := congrFun hxy (π.symm k)
  rw [hg, hg] at this
  simp only [Equiv.apply_symm_apply] at this
  rcases hσ (π.symm k) with h | h <;> rw [h] at this <;> linarith

lemma IsSym.step {g : (Fin d → ℤ) → (Fin d → ℤ)} {π : Equiv.Perm (Fin d)} {σ t : Fin d → ℤ}
    (hg : ∀ x j, g x j = σ j * x (π j) + t j) (x : Fin d → ℤ) (s : ℤ) (i : Fin d) :
    g (x + s • ev i) = g x + (s * σ (π.symm i)) • ev (π.symm i) := by
  ext j
  simp only [hg, Pi.add_apply, smul_ev_apply]
  by_cases h : j = π.symm i
  · subst h; simp; ring
  · have : π j ≠ i := fun e => h (by rw [← e]; simp)
    simp [h, this]

lemma IsSym.adj_iff {g : (Fin d → ℤ) → (Fin d → ℤ)} (hg : IsSym g) (x y : Fin d → ℤ) :
    (cellGraph d).Adj (g x) (g y) ↔ (cellGraph d).Adj x y := by
  have hinj := hg.injective
  obtain ⟨π, σ, t, hσ, hg'⟩ := hg
  have hstep := IsSym.step hg'
  rw [cellGraph_adj_iff, cellGraph_adj_iff]
  constructor
  · rintro ⟨k, r, hr, he⟩
    refine ⟨π k, r * σ k, ?_, ?_⟩
    · rcases hr with rfl | rfl <;> rcases hσ k with h | h <;> simp [h]
    · apply hinj
      rw [hstep, he]
      simp only [Equiv.symm_apply_apply]
      congr 2
      rcases hσ k with h | h <;> rw [h] <;> ring
  · rintro ⟨i, s, hs, rfl⟩
    refine ⟨π.symm i, s * σ (π.symm i), ?_, hstep x s i⟩
    rcases hs with rfl | rfl <;> rcases hσ (π.symm i) with h | h <;> simp [h]

/-- A lattice symmetry gives an isomorphism of adjacency graphs. -/
theorem iso_of_sym {g : (Fin d → ℤ) → (Fin d → ℤ)} (hg : IsSym g) (S : Finset (Fin d → ℤ)) :
    Nonempty (adjG S ≃g adjG (S.image g)) := by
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
           map_rel_iff' := fun {x y} => hg.adj_iff x.1 y.1 }⟩

/-! ### Isomorphic trees come from a lattice symmetry -/

/-- The axes along which `S` has an adjacent pair. -/
def Used (S : Finset (Fin d → ℤ)) (i : Fin d) : Prop := ∃ c ∈ S, c + ev i ∈ S

lemma used_iff {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) (i : Fin d) :
    Used S i ↔ a i ≠ 0 := by
  constructor
  · rintro ⟨c, hc, hc1⟩ hai
    have := const_coord h hai hc hc1
    simp at this
  · intro hai
    induction h with
    | single c₀ => simp at hai
    | @step S a h q hq j s hs hnew ih =>
      by_cases hij : i = j
      · subst hij
        rcases hs with rfl | rfl
        · exact ⟨q, Finset.mem_insert_of_mem hq, by simp⟩
        · refine ⟨q + (-1 : ℤ) • Pi.single i 1, Finset.mem_insert_self _ _, ?_⟩
          simp [Finset.mem_insert_of_mem hq]
      · have : a i ≠ 0 := by simpa [Pi.single_apply, hij] using hai
        obtain ⟨c, hc, hc1⟩ := ih this
        exact ⟨c, Finset.mem_insert_of_mem hc, Finset.mem_insert_of_mem hc1⟩

lemma card_used {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) (ha : ∀ i, a i ≤ 1) :
    (Finset.univ.filter fun i => Used S i).card + 1 = S.card := by
  rw [h.card]
  have : ∀ i, a i = if Used S i then 1 else 0 := by
    intro i
    by_cases hu : Used S i
    · have := (used_iff h i).mp hu; have := ha i; simp [hu]; omega
    · have := (used_iff h i).not.mp hu; simp [hu]; omega
  simp_rw [this]
  rw [Finset.sum_boole]
  simp

/-- **A lattice symmetry from matching data.** If an isomorphism `φ` of adjacency graphs sends
the pairs along each used axis `i` of `S` to pairs along the axis `κ i` with the sign `ε i`, and
`κ` matches the used axes of `S` with those of `T`, then a lattice symmetry maps `S` onto `T`. -/
theorem sym_of_data {S T : Finset (Fin d → ℤ)} (hSc : IsPolycube S) (φ : adjG S ≃g adjG T)
    (κ : Fin d → Fin d) (ε : Fin d → ℤ) (hε : ∀ i, Used S i → ε i = 1 ∨ ε i = -1)
    (hκe : ∀ i (_ : Used S i) c (hc : c ∈ S) (hc1 : c + ev i ∈ S),
      (φ ⟨c + ev i, hc1⟩ : Fin d → ℤ) = (φ ⟨c, hc⟩ : Fin d → ℤ) + ε i • ev (κ i))
    (hκT : ∀ i, Used S i → Used T (κ i))
    (hκinj : ∀ i i', Used S i → Used S i' → κ i = κ i' → i = i')
    (hcard : (Finset.univ.filter fun i => Used S i).card =
      (Finset.univ.filter fun k => Used T k).card) :
    ∃ g, IsSym g ∧ S.image g = T := by
  let φv : ∀ c, c ∈ S → Fin d → ℤ := fun c hc => (φ ⟨c, hc⟩ : Fin d → ℤ)
  have φv_mem : ∀ c hc, φv c hc ∈ T := fun c hc => (φ ⟨c, hc⟩).2
  let e0 : {i // Used S i} → {k // Used T k} := fun i => ⟨κ i, hκT i i.2⟩
  have he0 : Function.Bijective e0 := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy => Subtype.ext (hκinj _ _ x.2 y.2 (congrArg Subtype.val hxy)), ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hcard
  set π' : Equiv.Perm (Fin d) := (Equiv.ofBijective e0 he0).extendSubtype with hπ'def
  have hπ' : ∀ i, Used S i → π' i = κ i := fun i hi => by
    rw [hπ'def, Equiv.extendSubtype_apply_of_mem _ i hi]
    rfl
  -- the signs and the translation
  set σ : Fin d → ℤ := fun j => if Used S (π'.symm j) then ε (π'.symm j) else 1 with hσdef
  have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := by
    intro j
    simp only [hσdef]
    split_ifs with h
    · exact hε _ h
    · exact Or.inl rfl
  obtain ⟨⟨r, hr⟩⟩ := hSc.nonempty
  set t : Fin d → ℤ := fun j => φv r hr j - σ j * r (π'.symm j) with htdef
  set g : (Fin d → ℤ) → (Fin d → ℤ) := fun x j => σ j * x (π'.symm j) + t j with hgdef
  have hg : ∀ x j, g x j = σ j * x (π'.symm j) + t j := fun _ _ => rfl
  have hgs : IsSym g := ⟨π'.symm, σ, t, hσ, hg⟩
  have hstep : ∀ x (s : ℤ) i, Used S i → g (x + s • ev i) = g x + (s * ε i) • ev (κ i) := by
    intro x s i hi
    have := IsSym.step hg x s i
    simp only [Equiv.symm_symm] at this
    have hσi : σ (π' i) = ε i := by simp [hσdef, hi]
    rw [this, hσi, hπ' i hi]
  -- `g` agrees with `φ` on the cells
  have hgr : g r = φv r hr := by
    ext j; simp [hgdef, htdef]
  have agree : ∀ x y : (S : Set (Fin d → ℤ)), (adjG S).Reachable x y →
      g x = (φ x : Fin d → ℤ) → g y = (φ y : Fin d → ℤ) := by
    intro x y hxy
    obtain ⟨p⟩ := hxy
    induction p with
    | nil => exact id
    | @cons x z y hxz _ ih =>
      intro hx
      apply ih
      obtain ⟨x, hxS⟩ := x
      obtain ⟨z, hzS⟩ := z
      have hxz' : (cellGraph d).Adj x z := hxz
      obtain ⟨i, s, hs, hzx⟩ := cellGraph_adj hxz'
      subst hzx
      rcases hs with rfl | rfl
      · have hz1 : x + ev i ∈ S := by simpa using hzS
        have hi : Used S i := ⟨x, hxS, hz1⟩
        have e : φv (x + ev i) hz1 = φv x hxS + ε i • ev (κ i) := hκe i hi x hxS hz1
        show g (x + (1 : ℤ) • ev i) = φv (x + (1 : ℤ) • ev i) hzS
        rw [hstep x 1 i hi, hx]
        have e' : φv (x + (1 : ℤ) • ev i) hzS = φv (x + ev i) hz1 := by congr 1; simp
        change φv x hxS + (1 * ε i) • ev (κ i) = φv (x + (1 : ℤ) • ev i) hzS
        rw [e', e, one_mul]
      · have hz1 : (x + (-1 : ℤ) • ev i) + ev i ∈ S := by simpa using hxS
        have hi : Used S i := ⟨_, hzS, hz1⟩
        have e : φv (x + (-1 : ℤ) • ev i + ev i) hz1 = φv (x + (-1 : ℤ) • ev i) hzS + ε i • ev (κ i) :=
          hκe i hi _ hzS hz1
        have ex : φv (x + (-1 : ℤ) • ev i + ev i) hz1 = φv x hxS := by
          congr 1; simp
        show g (x + (-1 : ℤ) • ev i) = φv (x + (-1 : ℤ) • ev i) hzS
        rw [hstep x (-1) i hi, hx]
        change φv x hxS + ((-1) * ε i) • ev (κ i) = _
        rw [← ex, e]
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hall : ∀ c (hc : c ∈ S), g c = φv c hc := by
    intro c hc
    exact agree ⟨r, hr⟩ ⟨c, hc⟩ (hSc.preconnected _ _) hgr
  refine ⟨g, hgs, ?_⟩
  ext z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [hall c hc]; exact φv_mem c hc
  · intro hz
    obtain ⟨c, hc⟩ := φ.symm ⟨z, hz⟩
    refine ⟨(φ.symm ⟨z, hz⟩ : Fin d → ℤ), (φ.symm ⟨z, hz⟩).2, ?_⟩
    rw [hall _ (φ.symm ⟨z, hz⟩).2]
    show ((φ ⟨_, _⟩ : (T : Set (Fin d → ℤ))) : Fin d → ℤ) = z
    simp

/-- **Isomorphic adjacency trees come from a lattice symmetry.** -/
theorem sym_of_iso (hd : 0 < d) {S T : Finset (Fin d → ℤ)} (hS : Distinct S) (hT : Distinct T)
    (φ : adjG S ≃g adjG T) : ∃ g, IsSym g ∧ S.image g = T := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨a, hSa, ha⟩ := hS
  obtain ⟨b, hTb, hb⟩ := hT
  -- the image of a cell
  let φv : ∀ c, c ∈ S → Fin d → ℤ := fun c hc => (φ ⟨c, hc⟩ : Fin d → ℤ)
  have φv_mem : ∀ c hc, φv c hc ∈ T := fun c hc => (φ ⟨c, hc⟩).2
  have φv_adj : ∀ c hc c' hc', (cellGraph d).Adj (φv c hc) (φv c' hc') ↔ (cellGraph d).Adj c c' :=
    fun c hc c' hc' => φ.map_rel_iff (a := ⟨c, hc⟩) (b := ⟨c', hc'⟩)
  have φv_inj : ∀ c hc c' hc', φv c hc = φv c' hc' → c = c' := by
    intro c hc c' hc' e
    have := φ.injective (Subtype.ext e)
    exact congrArg Subtype.val this
  -- the axis and sign of the image of the pair along a used axis
  have key : ∀ i, Used S i → ∃ k : Fin d, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ c (hc : c ∈ S) (hc1 : c + ev i ∈ S), φv (c + ev i) hc1 = φv c hc + e • ev k := by
    rintro i ⟨c₀, hc₀, hc₀1⟩
    have hadj := (φv_adj c₀ hc₀ (c₀ + ev i) hc₀1).mpr (cellGraph_adj_of (s := 1) i (Or.inl rfl) |>
      fun h => by simpa using h)
    obtain ⟨k, e, he, heq⟩ := cellGraph_adj hadj
    refine ⟨k, e, he, fun c hc hc1 => ?_⟩
    have := unique_edge hSa ha hc hc1 hc₀ hc₀1
    subst this
    exact heq
  choose! κ ε hκ using key
  have hε : ∀ i, Used S i → ε i = 1 ∨ ε i = -1 := fun i hi => (hκ i hi).1
  have hκe : ∀ i (hi : Used S i) c (hc : c ∈ S) (hc1 : c + ev i ∈ S),
      φv (c + ev i) hc1 = φv c hc + ε i • ev (κ i) := fun i hi => (hκ i hi).2
  -- the image axis is used in `T`
  have hκT : ∀ i, Used S i → Used T (κ i) := by
    rintro i hi
    obtain ⟨c, hc, hc1⟩ := hi
    have e := hκe i ⟨c, hc, hc1⟩ c hc hc1
    rcases hε i ⟨c, hc, hc1⟩ with h1 | h1 <;> rw [h1] at e
    · exact ⟨φv c hc, φv_mem c hc, by rw [← one_smul ℤ (ev (κ i)), ← e]; exact φv_mem _ _⟩
    · refine ⟨φv (c + ev i) hc1, φv_mem _ _, ?_⟩
      rw [e]; simp; exact φv_mem c hc
  -- the lower cell of the pair along a used axis
  have hκinj : ∀ i i', Used S i → Used S i' → κ i = κ i' → i = i' := by
    intro i i' hi hi' hk
    obtain ⟨c, hc, hc1⟩ := hi
    obtain ⟨c', hc', hc1'⟩ := hi'
    have e := hκe i ⟨c, hc, hc1⟩ c hc hc1
    have e' := hκe i' ⟨c', hc', hc1'⟩ c' hc' hc1'
    -- the lower cells in `T`
    have lowT : ∀ (x y : Fin d → ℤ) (r : ℤ) (k : Fin d), (r = 1 ∨ r = -1) → x ∈ T → y ∈ T →
        y = x + r • ev k → ∃ m, m ∈ T ∧ m + ev k ∈ T ∧ ((x = m ∧ y = m + ev k) ∨ (x = m + ev k ∧ y = m)) := by
      intro x y r k hr hx hy hxy
      rcases hr with rfl | rfl
      · exact ⟨x, hx, by simpa [hxy] using hy, Or.inl ⟨rfl, by simp [hxy]⟩⟩
      · refine ⟨y, hy, ?_, Or.inr ⟨?_, rfl⟩⟩
        · rw [hxy]; simpa using hx
        · rw [hxy]; simp
    obtain ⟨m, hm, hm1, hcase⟩ := lowT _ _ _ _ (hε i ⟨c, hc, hc1⟩) (φv_mem c hc) (φv_mem _ hc1) e
    obtain ⟨m', hm', hm1', hcase'⟩ := lowT _ _ _ _ (hε i' ⟨c', hc', hc1'⟩) (φv_mem c' hc')
      (φv_mem _ hc1') e'
    rw [← hk] at hm1' hcase'
    have hmm := unique_edge hTb hb hm hm1 hm' hm1'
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
  -- the permutation of the axes
  have hcard : (Finset.univ.filter fun i => Used S i).card =
      (Finset.univ.filter fun k => Used T k).card := by
    have h1 := card_used hSa ha
    have h2 := card_used hTb hb
    have h3 : S.card = T.card := by
      have := Fintype.card_congr φ.toEquiv
      simpa only [Finset.coe_sort_coe, Fintype.card_coe] using this
    omega
  exact sym_of_data (Item27.GrownZ.isPolycube hSa) φ κ ε hε hκe hκT hκinj hcard

/-- **Lattice symmetry and isomorphic trees.** -/
theorem sym_iff_iso (hd : 0 < d) {S T : Finset (Fin d → ℤ)} (hS : Distinct S) (hT : Distinct T) :
    (∃ g, IsSym g ∧ S.image g = T) ↔ Nonempty (adjG S ≃g adjG T) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact iso_of_sym hg S
  · rintro ⟨φ⟩
    exact sym_of_iso hd hS hT φ

/-! ### Every tree occurs -/

lemma card_adjG (S : Finset (Fin d → ℤ)) : Fintype.card (S : Set (Fin d → ℤ)) = S.card := by
  simp only [Finset.coe_sort_coe, Fintype.card_coe]

/-- **Every tree on at most `d + 1` vertices is the adjacency tree of a set grown along distinct
axes.** -/
theorem exists_of_tree : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    Fintype.card V = n → n ≤ d + 1 → ∃ S : Finset (Fin d → ℤ), Distinct S ∧ Nonempty (G ≃g adjG S) := by
  intro n
  induction n with
  | zero =>
    intro V _ G hG hV _
    obtain ⟨v⟩ := hG.connected.nonempty
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ n ih =>
    intro V _ G hG hV hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · -- one vertex
      refine ⟨{0}, ⟨0, GrownZ.single 0, fun _ => Nat.zero_le _⟩, ?_⟩
      have hc : Fintype.card V = Fintype.card (({0} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
        rw [card_adjG, hV]; rfl
      let e := Fintype.equivOfCardEq hc
      refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} => ?_ }⟩
      have hxy : x = y := by
        have : Fintype.card V ≤ 1 := by omega
        exact Fintype.card_le_one_iff.mp this x y
      subst hxy
      simp only [SimpleGraph.irrefl]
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
      obtain ⟨S', ⟨a, hSa, ha⟩, ⟨ψ⟩⟩ := ih ({v}ᶜ : Set V) G' hG' hV' (by omega)
      have hcS' : S'.card = n := by
        rw [← card_adjG, ← Fintype.card_congr ψ.toEquiv, hV']
      -- a free axis
      obtain ⟨i, hi⟩ : ∃ i, a i = 0 := by
        by_contra hall
        push Not at hall
        have h1 : ∑ k : Fin d, 1 ≤ ∑ k, a k := Finset.sum_le_sum fun k _ => Nat.one_le_iff_ne_zero.mpr (hall k)
        have h2 := hSa.card
        simp at h1
        omega
      set q : Fin d → ℤ := (ψ ⟨u, huv⟩ : Fin d → ℤ) with hq
      have hqS : q ∈ S' := (ψ ⟨u, huv⟩).2
      set p : Fin d → ℤ := q + (1 : ℤ) • ev i with hp
      have hpS : p ∉ S' := new_notMem hSa hi hqS (Or.inl rfl)
      have hgrow : GrownZ (insert p S') (a + Pi.single i 1) := GrownZ.step hSa hqS i 1 (Or.inl rfl) hpS
      refine ⟨insert p S', ⟨_, hgrow, fun k => ?_⟩, ?_⟩
      · by_cases hk : k = i
        · subst hk; simp [hi]
        · simp [Pi.single_apply, hk, ha k]
      -- the isomorphism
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
      -- adjacency to the new cell
      have adj_p : ∀ w (h : w ≠ v), (cellGraph d).Adj p (ψ ⟨w, h⟩ : Fin d → ℤ) ↔ w = u := by
        intro w h
        constructor
        · intro hadj
          have := only_nbr hSa hi hqS (Or.inl rfl) (ψ ⟨w, h⟩).2 hadj
          have := ψ.injective (Subtype.ext this)
          exact congrArg Subtype.val this
        · rintro rfl
          exact (cellGraph_adj_of i (Or.inl rfl)).symm
      have hGv : ∀ w, G.Adj v w ↔ w = u := fun w => ⟨fun h => huniq w h, fun h => h ▸ hvu⟩
      refine ⟨{ toEquiv := Equiv.ofBijective f fbij, map_rel_iff' := fun {x y} => ?_ }⟩
      simp only [Equiv.ofBijective_apply]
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

/-! ### The theorem -/

/-- The maximal polycubes with `n` cells. -/
def IsMax (S : Finset (Fin d → ℤ)) (n : ℕ) : Prop :=
  IsPolycube S ∧ S.card = n ∧
    MeasureTheory.volume (convexHull ℝ (Cubes.cregion S))
      = ENNReal.ofReal (F fun i => (bal d (n - 1) i : ℝ))

lemma distinct_of_max (hd : 0 < d) {S : Finset (Fin d → ℤ)} {n : ℕ} (hn : n ≤ d + 1)
    (h : IsMax S n) : Distinct S := by
  obtain ⟨hS, hc, hv⟩ := h
  subst hc
  exact (maximal_iff_distinct hd hS hn).mp hv

lemma max_of_distinct (hd : 0 < d) {S : Finset (Fin d → ℤ)} (hn : S.card ≤ d + 1)
    (h : Distinct S) : IsMax S S.card := by
  obtain ⟨a, ha, ha1⟩ := h
  have hS := Item27.GrownZ.isPolycube ha
  exact ⟨hS, rfl, (maximal_iff_distinct hd hS hn).mpr ⟨a, ha, ha1⟩⟩

/-- **Item 36 (Source, Proposition (small n)).** Let `1 ≤ n ≤ d + 1`. The adjacency graph of every
maximal polycube with `n` cells is a tree, two maximal polycubes are images of each other under a
lattice symmetry exactly when their trees are isomorphic, and every tree on `n` vertices occurs.
So the maximal polycubes with `n` cells up to lattice symmetry correspond one to one to the trees
on `n` vertices up to isomorphism. -/
theorem maximisers_trees (hd : 0 < d) (n : ℕ) (hn : n ≤ d + 1) :
    (∀ S : Finset (Fin d → ℤ), IsMax S n → (adjG S).IsTree) ∧
    (∀ S T : Finset (Fin d → ℤ), IsMax S n → IsMax T n →
      ((∃ g, IsSym g ∧ S.image g = T) ↔ Nonempty (adjG S ≃g adjG T))) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree → Fintype.card V = n →
      ∃ S : Finset (Fin d → ℤ), IsMax S n ∧ Nonempty (G ≃g adjG S)) := by
  refine ⟨fun S hS => isTree_of_distinct (distinct_of_max hd hn hS),
    fun S T hS hT => sym_iff_iso hd (distinct_of_max hd hn hS) (distinct_of_max hd hn hT), ?_⟩
  intro V _ G hG hV
  obtain ⟨S, hS, ⟨φ⟩⟩ := exists_of_tree n V G hG hV hn
  have hc : S.card = n := by rw [← card_adjG, ← Fintype.card_congr φ.toEquiv, hV]
  refine ⟨S, ?_, ⟨φ⟩⟩
  have := max_of_distinct hd (hc ▸ hn) hS
  rwa [hc] at this

end DiscreteGeometry.Dim
