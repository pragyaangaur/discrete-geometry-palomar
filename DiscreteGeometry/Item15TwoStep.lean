module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic

@[expose] public section

/-! The two-step colour-class graph used for odd regular polygon cells. -/
namespace DiscreteGeometry.TwoStep
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V) (A : Set V)

/-- Distinct vertices of one colour class sharing a neighbour. -/
def graph : SimpleGraph A where
  Adj x y := x ≠ y ∧ ∃ b, G.Adj x b ∧ G.Adj b y
  symm := ⟨by rintro x y ⟨hne,b,hxb,hby⟩; exact ⟨hne.symm,b,hby.symm,hxb.symm⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

/-- Alternation of colour classes along every edge. -/
def Alternates : Prop := ∀ ⦃u v⦄, G.Adj u v → (u ∈ A ↔ v ∉ A)

lemma walk_reachable (hA : Alternates G A) {u v : V} (p : G.Walk u v)
    (hu : u ∈ A) (hv : v ∈ A) :
    (graph G A).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction hn : p.length using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    cases p with
    | nil => exact .refl _
    | @cons u b v hub p =>
      cases p with
      | nil => exact False.elim ((hA hub).mp hu hv)
      | @cons b w v hbw q =>
        have hw : w ∈ A := by
          by_contra hw
          exact ((hA hub).mp hu) ((hA hbw).mpr hw)
        have hnext : (graph G A).Reachable ⟨u,hu⟩ ⟨w,hw⟩ := by
          by_cases he : u=w
          · subst w; exact .refl _
          · exact SimpleGraph.Adj.reachable ⟨fun h => he (congrArg Subtype.val h),b,hub,hbw⟩
        exact hnext.trans (ih q.length (by simp only [Walk.length_cons] at hn; omega) q hw hv rfl)

/-- Each nonempty colour class of a connected bipartite graph is connected by two-step edges. -/
theorem connected (hG : G.Connected) (hA : Alternates G A) (hne : A.Nonempty) :
    (graph G A).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨u,hu⟩ := hne
  refine ⟨⟨u,hu⟩,fun v => ?_⟩
  obtain ⟨p⟩ := hG u v
  exact walk_reachable G A hA p hu v.property

/-- The smaller orientation class therefore has a spanning tree using only two-step edges. -/
theorem exists_tree (hG : G.Connected) (hA : Alternates G A) (hne : A.Nonempty) :
    ∃ T : SimpleGraph A, T ≤ graph G A ∧ T.IsTree :=
  (connected G A hG hA hne).exists_isTree_le

/-- Every omitted vertex has a neighbour in the retained colour class. -/
theorem neighbour_in_class (hG : G.Connected) (hA : Alternates G A) (hne : A.Nonempty)
    {v : V} (hv : v ∉ A) : ∃ u ∈ A, G.Adj v u := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨p⟩ := hG v u
  cases p with
  | nil => exact False.elim (hv hu)
  | @cons v w u hvw p =>
    refine ⟨w,?_,hvw⟩
    by_contra hw
    exact hv ((hA hvw).mpr hw)

/-- Exact edge count of the two-step spanning tree. -/
theorem exists_tree_card [Fintype V] (hG : G.Connected) (hA : Alternates G A)
    (hne : A.Nonempty) : ∃ T : SimpleGraph A,
      T ≤ graph G A ∧ T.IsTree ∧ Nat.card T.edgeSet + 1 = Nat.card A := by
  obtain ⟨T,hT,htree⟩ := exists_tree G A hG hA hne
  exact ⟨T,hT,htree,(SimpleGraph.isTree_iff_connected_and_card.mp htree).2⟩

end DiscreteGeometry.TwoStep
