module

public import DiscreteGeometry.Plane.Transport

@[expose] public section

/-!
# Growth orders of connected sets of lattice cells

A finite set `S ⊆ ℤ × ℤ` that is connected in a graph `G` can be listed as
`pt 0, pt 1, …, pt s` so that every `pt j` with `j ≥ 1` is adjacent to an earlier point
`pt (par j)`. The steps `e j = pt j - pt (par j)` are the edges of a rooted spanning tree.

Origin: the structure and the existence proof follow `PolyhexHull/Growth.lean` and
`PolyhexHull/Connect.lean` of the Polyhex-Hull project (same author, MIT licence), generalised
here from the hexagonal adjacency to an arbitrary graph on `ℤ × ℤ`.
-/

namespace HullPlane

open Finset

/-- A growth order (rooted spanning tree listing) of `S` in the graph `G`. -/
structure Growth (G : SimpleGraph (ℤ × ℤ)) (S : Finset (ℤ × ℤ)) where
  s : ℕ
  pt : ℕ → ℤ × ℤ
  par : ℕ → ℕ
  par_lt : ∀ j, 1 ≤ j → j ≤ s → par j < j
  adj : ∀ j, 1 ≤ j → j ≤ s → G.Adj (pt (par j)) (pt j)
  image_eq : (range (s + 1)).image pt = S
  injOn : Set.InjOn pt (range (s + 1))

namespace Growth

variable {G : SimpleGraph (ℤ × ℤ)} {S : Finset (ℤ × ℤ)} (g : Growth G S)

/-- The tree edge ending at `j`. -/
def e (j : ℕ) : ℤ × ℤ := g.pt j - g.pt (g.par j)

lemma pt_eq (j : ℕ) : g.pt j = g.pt (g.par j) + g.e j := by simp [e]

lemma card_eq : g.s + 1 = S.card := by
  have h := card_image_of_injOn g.injOn
  rw [g.image_eq, card_range] at h
  exact h.symm

lemma pt_mem {i : ℕ} (hi : i ≤ g.s) : g.pt i ∈ S := by
  have h := mem_image_of_mem g.pt (show i ∈ range (g.s + 1) by simp; omega)
  rwa [g.image_eq] at h

lemma mem_iff {c : ℤ × ℤ} : c ∈ S ↔ ∃ i ≤ g.s, g.pt i = c := by
  constructor
  · intro hc
    have h := hc
    rw [← g.image_eq, mem_image] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, by simp at hi; omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact g.pt_mem hi

/-- The range of an additive integer functional over the first `t + 1` points grows by at most
`|f (e i)|` at each step. -/
lemma range_le (f : ℤ × ℤ → ℤ) (hf : ∀ a b, f (a + b) = f a + f b) (t : ℕ) (ht : t ≤ g.s) :
    ∃ lo hi : ℤ, hi - lo ≤ ∑ i ∈ Icc 1 t, |f (g.e i)| ∧
      ∀ i ≤ t, lo ≤ f (g.pt i) ∧ f (g.pt i) ≤ hi := by
  induction t with
  | zero =>
    refine ⟨f (g.pt 0), f (g.pt 0), by simp, fun i hi => ?_⟩
    rw [Nat.le_zero.mp hi]; exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    obtain ⟨lo, hi, hw, hb⟩ := ih (by omega)
    have hp := g.par_lt (t + 1) (by omega) ht
    have hval : f (g.pt (t + 1)) = f (g.pt (g.par (t + 1))) + f (g.e (t + 1)) := by
      rw [← hf, ← g.pt_eq]
    obtain ⟨hlo, hhi⟩ := hb (g.par (t + 1)) (by omega)
    have hsum : ∑ i ∈ Icc 1 (t + 1), |f (g.e i)| = ∑ i ∈ Icc 1 t, |f (g.e i)| + |f (g.e (t + 1))| := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp), add_comm]
    refine ⟨min lo (f (g.pt (t + 1))), max hi (f (g.pt (t + 1))), ?_, fun i hi' => ?_⟩
    · rw [hsum]
      have h1 := le_abs_self (f (g.e (t + 1)))
      have h2 := neg_abs_le (f (g.e (t + 1)))
      rcases le_total lo (f (g.pt (t + 1))) with hl | hl <;>
        rcases le_total hi (f (g.pt (t + 1))) with hh | hh
      all_goals
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hl, hh]
        linarith
    · rcases Nat.lt_or_ge i (t + 1) with h | h
      · obtain ⟨a, b⟩ := hb i (by omega)
        exact ⟨(min_le_left _ _).trans a, b.trans (le_max_left _ _)⟩
      · rw [show i = t + 1 by omega]
        exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- The same range bound in its final form, for all points of `S`. -/
lemma range_le_all (f : ℤ × ℤ → ℤ) (hf : ∀ a b, f (a + b) = f a + f b) :
    ∃ lo hi : ℤ, hi - lo ≤ ∑ i ∈ Icc 1 g.s, |f (g.e i)| ∧ ∀ c ∈ S, lo ≤ f c ∧ f c ≤ hi := by
  obtain ⟨lo, hi, hw, hb⟩ := g.range_le f hf g.s le_rfl
  refine ⟨lo, hi, hw, fun c hc => ?_⟩
  obtain ⟨i, hi', rfl⟩ := g.mem_iff.mp hc
  exact hb i hi'

end Growth

/-- A connected finite set of cells has a growth order rooted at any chosen cell. -/
theorem exists_growth_root {G : SimpleGraph (ℤ × ℤ)} {S : Finset (ℤ × ℤ)}
    (hS : (G.induce (S : Set (ℤ × ℤ))).Connected) {x0 : ℤ × ℤ} (hx0 : x0 ∈ S) :
    ∃ g : Growth G S, g.pt 0 = x0 := by
  classical
  have claim : ∀ k, k < S.card → ∃ T ⊆ S, T.card = k + 1 ∧ ∃ g : Growth G T, g.pt 0 = x0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{x0}, by simpa using hx0, by simp, ?_⟩
      refine ⟨
        { s := 0
          pt := fun _ => x0
          par := fun _ => 0
          par_lt := fun j h1 h2 => by omega
          adj := fun j h1 h2 => by omega
          image_eq := by ext; simp
          injOn := fun i hi j hj _ => by simp at hi hj; omega }, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hTS, hTc, g, hg0⟩ := ih (by omega)
      obtain ⟨w, hwS, hwT⟩ : ∃ w ∈ S, w ∉ T := by
        by_contra h
        push Not at h
        have := card_le_card (show S ⊆ T from h)
        omega
      have hT0 : g.pt 0 ∈ T := g.pt_mem (Nat.zero_le _)
      obtain ⟨p⟩ := hS.preconnected ⟨g.pt 0, hTS hT0⟩ ⟨w, hwS⟩
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | v.1 ∈ T} hT0 hwT
      simp only [Set.mem_ofPred_eq] at hd1 hd2
      have hadj : G.Adj d.fst.1 d.snd.1 := d.adj
      obtain ⟨i, hi', hipt⟩ := g.mem_iff.mp hd1
      set u := d.snd.1 with hu
      refine ⟨insert u T, insert_subset_iff.mpr ⟨d.snd.2, hTS⟩,
        by rw [card_insert_of_notMem hd2, hTc], ?_⟩
      refine ⟨
        { s := g.s + 1
          pt := fun j => if j = g.s + 1 then u else g.pt j
          par := fun j => if j = g.s + 1 then i else g.par j
          par_lt := fun j h1 h2 => by
            by_cases hj : j = g.s + 1
            · simp only [hj, ite_true]; omega
            · simp only [hj, ite_false]; exact g.par_lt j h1 (by omega)
          adj := fun j h1 h2 => by
            by_cases hj : j = g.s + 1
            · simp only [hj, ite_true, show i ≠ g.s + 1 by omega, ite_false, hipt]
              exact hadj
            · have hp := g.par_lt j h1 (by omega)
              simp only [hj, ite_false, show g.par j ≠ g.s + 1 by omega]
              exact g.adj j h1 (by omega)
          image_eq := by
            rw [range_add_one, image_insert, ite_eq_left rfl]
            congr 1
            refine Eq.trans (image_congr fun j hj => ?_) g.image_eq
            simp at hj
            simp [show j ≠ g.s + 1 by omega]
          injOn := by
            intro a ha b hb hab
            simp only [coe_range, Set.mem_Iio] at ha hb
            by_cases haa : a = g.s + 1 <;> by_cases hbb : b = g.s + 1
            · rw [haa, hbb]
            · simp only [haa, hbb, ite_true, ite_false] at hab
              exfalso; apply hd2
              rw [hab]; exact g.pt_mem (by omega)
            · simp only [haa, hbb, ite_true, ite_false] at hab
              exfalso; apply hd2
              rw [← hab]; exact g.pt_mem (by omega)
            · simp only [haa, hbb, ite_false] at hab
              exact g.injOn (by simp; omega) (by simp; omega) hab }, ?_⟩
      simp [hg0]
  have hne : S.Nonempty := ⟨x0, hx0⟩
  obtain ⟨T, hTS, hTc, hg⟩ := claim (S.card - 1) (by have := hne.card_pos; omega)
  have : T = S := eq_of_subset_of_card_le hTS (by have := hne.card_pos; omega)
  subst this
  exact hg

theorem exists_growth {G : SimpleGraph (ℤ × ℤ)} {S : Finset (ℤ × ℤ)} (hne : S.Nonempty)
    (hS : (G.induce (S : Set (ℤ × ℤ))).Connected) : Nonempty (Growth G S) := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨g, -⟩ := exists_growth_root hS hx0
  exact ⟨g⟩

end HullPlane
