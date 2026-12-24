module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

/-! Contribution 08: a cardinality lower bound for binary affine avoiders.
A greedy construction of a subspace avoiding all other points gives a direct
proof of the lower bound in Theorem 08.1(a). -/

@[expose] public section

namespace DiscreteGeometry.AffineAvoiders

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- No affine translate of a `k`-dimensional subspace meets `S` in exactly
one point. It suffices to consider translates through a point of `S`. -/
def IsAvoider (k : ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ W : Submodule (ZMod 2) V, Module.finrank (ZMod 2) W = k →
    ∃ y ∈ S, y ≠ x ∧ y - x ∈ W

/-- Points of `S` in the affine translate `center + W`. -/
noncomputable def slice (S : Finset V) (center : V) (W : Submodule (ZMod 2) V) : Finset V := by
  classical
  exact S.filter fun y => y - center ∈ W

omit [Fintype V] in
@[simp] theorem mem_slice (S : Finset V) (center : V) (W : Submodule (ZMod 2) V) (y : V) :
    y ∈ slice S center W ↔ y ∈ S ∧ y - center ∈ W := by
  classical
  simp [slice]

/-- The point-based definition agrees with the literal affine-flat
intersection definition. -/
theorem isAvoider_iff_slice_card_ne_one (k : ℕ) (S : Finset V) :
    IsAvoider k S ↔ ∀ center : V, ∀ W : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) W = k → (slice S center W).card ≠ 1 := by
  classical
  constructor
  · intro h center W hW hcard
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hxm : x ∈ slice S center W := by simp [hx]
    obtain ⟨hxS, hxW⟩ := (mem_slice S center W x).mp hxm
    obtain ⟨y, hyS, hyx, hyW⟩ := h x hxS W hW
    have hdiff : y - center ∈ W := by
      have heq : y - center = (y - x) + (x - center) := by abel
      rw [heq]
      exact W.add_mem hyW hxW
    have hym : y ∈ slice S center W := (mem_slice S center W y).mpr ⟨hyS, hdiff⟩
    apply hyx
    simpa [hx] using hym
  · intro h x hx W hW
    by_contra! hn
    have heq : slice S x W = {x} := by
      ext y
      simp only [mem_slice, Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hne
        exact hn y hy.1 hne hy.2
      · rintro rfl
        exact ⟨hx, by simp⟩
    exact h x W hW (by simp [heq])

/-- If a subspace of dimension `i` meets `S-x` only at zero and the product
of their cardinalities is smaller than the ambient space, enlarge it by one
dimension while preserving the same intersection property. -/
theorem extend_avoiding_subspace_inclusion {S : Finset V} {x : V} (hx : x ∈ S)
    (W : Submodule (ZMod 2) V)
    (havoid : ∀ y ∈ S, y - x ∈ W → y = x)
    (hsize : S.card * 2 ^ Module.finrank (ZMod 2) W < Fintype.card V) :
    ∃ W' : Submodule (ZMod 2) V, W ≤ W' ∧
      Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1 ∧
      ∀ y ∈ S, y - x ∈ W' → y = x := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let bad : Finset V := (S ×ˢ (Finset.univ : Finset W)).image
    (fun p => p.1 - x - (p.2 : V))
  have hWcard : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hbad : bad.card < (Finset.univ : Finset V).card := by
    calc
      bad.card ≤ (S ×ˢ (Finset.univ : Finset W)).card := Finset.card_image_le
      _ = S.card * 2 ^ Module.finrank (ZMod 2) W := by
        rw [Finset.card_product, Finset.card_univ, hWcard]
      _ < _ := by simpa using hsize
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have hvW : v ∉ W := by
    intro h
    apply hv
    apply Finset.mem_image.mpr
    refine ⟨(x, ⟨-v, W.neg_mem h⟩), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, ?_⟩
    simp
  refine ⟨W ⊔ Submodule.span (ZMod 2) {v}, le_sup_left, Submodule.finrank_sup_span_singleton hvW, ?_⟩
  intro y hy hyW
  obtain ⟨w, hw, z, hz, heq⟩ := Submodule.mem_sup.mp hyW
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have ha : a = 0 ∨ a = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  rcases ha with rfl | rfl
  · apply havoid y hy
    simp only [zero_smul, add_zero] at heq
    rwa [← heq]
  · exfalso
    apply hv
    apply Finset.mem_image.mpr
    refine ⟨(y, ⟨w, hw⟩), Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, ?_⟩
    simp only [one_smul] at heq
    change y - x - w = v
    rw [← heq]
    abel

theorem extend_avoiding_subspace {S : Finset V} {x : V} (hx : x ∈ S)
    (W : Submodule (ZMod 2) V)
    (havoid : ∀ y ∈ S, y - x ∈ W → y = x)
    (hsize : S.card * 2 ^ Module.finrank (ZMod 2) W < Fintype.card V) :
    ∃ W' : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1 ∧
      ∀ y ∈ S, y - x ∈ W' → y = x := by
  obtain ⟨W', _, hW', havoid'⟩ := extend_avoiding_subspace_inclusion hx W havoid hsize
  exact ⟨W', hW', havoid'⟩

/-- A nonempty binary affine avoider has at least `2^(n-k+1)` points. -/
theorem card_lower_bound {k : ℕ} {S : Finset V} (hk : k ≤ Module.finrank (ZMod 2) V)
    (hS : S.Nonempty) (havoid : IsAvoider k S) :
    2 ^ (Module.finrank (ZMod 2) V - k + 1) ≤ S.card := by
  classical
  obtain ⟨x, hx⟩ := hS
  by_contra! hsmall
  let n := Module.finrank (ZMod 2) V
  have hVcard : Fintype.card V = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hconstruct : ∀ i ≤ k, ∃ W : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) W = i ∧ ∀ y ∈ S, y - x ∈ W → y = x := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨⊥, by simp, ?_⟩
      intro y _ hy
      exact sub_eq_zero.mp (Submodule.mem_bot _ |>.mp hy)
    | succ i ih =>
      intro hi
      obtain ⟨W, hdim, hW⟩ := ih (by omega)
      have hprod : S.card * 2 ^ Module.finrank (ZMod 2) W < Fintype.card V := by
        rw [hdim, hVcard]
        calc
          S.card * 2 ^ i < 2 ^ (n - k + 1) * 2 ^ i :=
            Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
          _ = 2 ^ (n - k + 1 + i) := (Nat.pow_add ..).symm
          _ ≤ 2 ^ n := by
            apply Nat.pow_le_pow_right (by decide)
            change k ≤ n at hk
            omega
      obtain ⟨W', hdim', hW'⟩ := extend_avoiding_subspace hx W hW hprod
      exact ⟨W', by rw [hdim', hdim], hW'⟩
  obtain ⟨W, hdim, hW⟩ := hconstruct k le_rfl
  obtain ⟨y, hy, hne, hyW⟩ := havoid x hx W hdim
  exact hne (hW y hy hyW)

/-- Every dimension up to the ambient dimension is realized by a subspace. -/
theorem exists_subspace_rank (d : ℕ) (hd : d ≤ Module.finrank (ZMod 2) V) :
    ∃ W : Submodule (ZMod 2) V, Module.finrank (ZMod 2) W = d := by
  induction d with
  | zero => exact ⟨⊥, by simp⟩
  | succ d ih =>
    obtain ⟨W, hW⟩ := ih (by omega)
    have hlt : Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) V := by omega
    obtain ⟨v, hv⟩ := W.exists_of_finrank_lt hlt
    have hv' : v ∉ W := by simpa using hv (1 : ZMod 2) one_ne_zero
    exact ⟨W ⊔ Submodule.span (ZMod 2) {v}, by rw [Submodule.finrank_sup_span_singleton hv', hW]⟩

/-- The finite set of points of a subspace. -/
noncomputable def subspacePoints (U : Submodule (ZMod 2) V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => x ∈ U

@[simp] theorem mem_subspacePoints (U : Submodule (ZMod 2) V) (x : V) :
    x ∈ subspacePoints U ↔ x ∈ U := by
  classical
  simp [subspacePoints]

/-- All subspaces of dimension greater than `n-k` are affine avoiders. -/
theorem subspace_avoider {k : ℕ} (U : Submodule (ZMod 2) V)
    (hdim : Module.finrank (ZMod 2) V < Module.finrank (ZMod 2) U + k) :
    IsAvoider k (subspacePoints U) := by
  classical
  intro x hx W hW
  have hxU : x ∈ U := by simpa using hx
  have hne : U ⊓ W ≠ ⊥ := by
    intro hbot
    have hdisjoint : Disjoint U W := disjoint_iff.mpr hbot
    have hrank := Submodule.finrank_add_finrank_le_of_disjoint hdisjoint
    rw [hW] at hrank
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hvU : v ∈ U := hv.1
  have hvW : v ∈ W := hv.2
  refine ⟨x + v, by simpa using U.add_mem hxU hvU, ?_, ?_⟩
  · intro heq
    exact hv0 (by simpa using heq)
  · convert hvW using 1
    abel

/-- The lower bound is attained in every finite binary vector space as long
as `1 ≤ k ≤ dim V`. -/
theorem exists_min_card_avoider {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank (ZMod 2) V) :
    ∃ S : Finset V, S.Nonempty ∧ IsAvoider k S ∧
      S.card = 2 ^ (Module.finrank (ZMod 2) V - k + 1) := by
  classical
  let n := Module.finrank (ZMod 2) V
  obtain ⟨U, hU⟩ := exists_subspace_rank (V := V) (n - k + 1) (by omega)
  have hdim : Module.finrank (ZMod 2) V < Module.finrank (ZMod 2) U + k := by
    change k ≤ n at hkn
    change n < Module.finrank (ZMod 2) U + k
    omega
  refine ⟨subspacePoints U, ⟨0, by simp⟩, subspace_avoider U hdim, ?_⟩
  let _ : Fintype U := Fintype.ofFinite U
  have hpts : subspacePoints U = (U : Set V).toFinset := by
    ext x
    simp
  rw [hpts, Set.toFinset_card]
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  change 2 ^ Module.finrank (ZMod 2) U = 2 ^ (n - k + 1)
  rw [hU]

end DiscreteGeometry.AffineAvoiders
