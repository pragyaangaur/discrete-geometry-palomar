module

public import DiscreteGeometry.DimPropC

@[expose] public section

/-!
# The polycube bound in every dimension

A `d`-dimensional polycube is a finite set `S` of cells `c : Fin d → ℤ` whose face adjacency
graph (cells differing by `±eᵢ`) is connected.

* `polycube_grown`: every polycube is grown one neighbour at a time (`GrownZ`), which is a
  spanning tree read leaf by leaf.
* `polycube_bound`: a polycube with `n ≥ 1` cells in `ℝ^d`, `d ≥ 1`, has hull volume at most
  `∑_I (1 / |I|!) ∏_{i ∈ I} ⌊(n − 2 + i) / d⌋` (Source, Part I Theorem 1, the bound conjectured
  by Bezdek, Braß and Harborth), obtained here through Proposition C.
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- Face adjacency of cells. -/
def cellGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) :=
  SimpleGraph.fromRel fun c c' => ∃ i, c' = c + Pi.single i 1

/-- A polycube: a finite set of cells with connected face adjacency graph. -/
def IsPolycube (S : Finset (Fin d → ℤ)) : Prop :=
  ((cellGraph d).induce (S : Set (Fin d → ℤ))).Connected

lemma cellGraph_adj {c c' : Fin d → ℤ} (h : (cellGraph d).Adj c c') :
    ∃ i, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ c' = c + s • Pi.single i 1 := by
  rcases h with ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
  · exact ⟨i, 1, Or.inl rfl, by simp⟩
  · exact ⟨i, -1, Or.inr rfl, by simp⟩

lemma GrownZ.nonempty {S : Finset (Fin d → ℤ)} {a : Fin d → ℕ} (h : GrownZ S a) : S.Nonempty := by
  cases h with
  | single c => exact Finset.singleton_nonempty c
  | step h hq i s hs hnew => exact Finset.insert_nonempty _ _

/-- Every polycube is grown one neighbour at a time from any of its cells. -/
theorem polycube_grown {S : Finset (Fin d → ℤ)} (hS : IsPolycube S) :
    ∃ a, GrownZ S a := by
  obtain ⟨⟨c0, hc0⟩⟩ := hS.nonempty
  suffices ∀ k, ∀ T ⊆ S, (∃ a, GrownZ T a) → (S \ T).card = k → ∃ a, GrownZ S a from
    this _ {c0} (by simpa using hc0) ⟨0, GrownZ.single c0⟩ rfl
  intro k
  induction k with
  | zero =>
    intro T hT hTa hk
    have : S = T := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hk)) hT
    rwa [this]
  | succ k ih =>
    intro T hT ⟨a, ha⟩ hk
    obtain ⟨y, hy⟩ : (S \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := ha.nonempty
    rw [Finset.mem_sdiff] at hy
    obtain ⟨p⟩ := hS.preconnected ⟨x, hT hx⟩ ⟨y, hy.1⟩
    obtain ⟨dt, -, hfst, hsnd⟩ := p.exists_boundary_dart {z | z.1 ∈ T} hx hy.2
    obtain ⟨i, s, hs, hw0⟩ := cellGraph_adj dt.adj
    have hw : dt.snd.1 = dt.fst.1 + s • Pi.single i 1 := hw0
    have hfst' : dt.fst.1 ∈ T := hfst
    have hnew : dt.snd.1 ∉ T := hsnd
    rw [hw] at hnew
    have hmem : dt.snd.1 ∈ S := dt.snd.2
    refine ih (insert dt.snd.1 T) (Finset.insert_subset hmem hT)
      ⟨a + Pi.single i 1, by rw [hw]; exact ha.step hfst' i s hs hnew⟩ ?_
    have hsd : dt.snd.1 ∈ S \ T := by
      rw [Finset.mem_sdiff]; exact ⟨hmem, by rw [hw]; exact hnew⟩
    rw [Finset.sdiff_insert, Finset.card_erase_of_mem hsd, hk]
    rfl

/-- **The polycube bound in every dimension.** -/
theorem polycube_bound (hd : 0 < d) {S : Finset (Fin d → ℤ)} (hS : IsPolycube S) :
    volume (convexHull ℝ (Cubes.cregion S))
      ≤ ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)) := by
  obtain ⟨a, ha⟩ := polycube_grown hS
  exact (propC hd ha).2

end DiscreteGeometry.Dim
