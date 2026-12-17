module

public import DiscreteGeometry.Item35
public import DiscreteGeometry.Plane.IamondTree

@[expose] public section

/-!
# The bookkeeping of Source's potential for polyiamonds

This file is the arithmetic layer of the potential proof (Source, Part II, Section II.8,
"A potential function for polyiamonds"). A record `St` holds the numbers attached to a pair
`(S, T)` of a polyiamond and a spanning tree: the numbers `nn c` of cells of each colour
(`0` up, `1` down), the numbers `a k` of tree edges of each class, the six support numbers
`M c k = max_S φ_{c,k}` and the hull area `ar` in cells. Here `φ_{0,k}` is `y`, `x`, `-σ` for
`k = 0, 1, 2` and `φ_{1,k} = -φ_{0,k}`.

`Step s1 s c k` says that `s` arises from `s1` by adding a leaf of colour `c` and class `k`, with
the facts of Lemma I (only `M c k` changes, by `δ ∈ {0, 1}`) and Lemma P3 (the area grows by at
most `µ_{c,k}` of the smaller set). From these facts alone we prove Lemma P2, Lemma II (b), (c),
(d) and Lemma IV: removing a pendant domino or a pendant cherry does not increase
`Ψ - area`. All potentials are multiplied by 4 so that they are integers (`fourPsi` of item 35).
-/

namespace HullPlane

/-- The numbers attached to a polyiamond with a spanning tree. -/
structure St where
  nn : Fin 2 → ℤ
  a : Fin 3 → ℤ
  M : Fin 2 → Fin 3 → ℤ
  ar : ℝ

namespace St

/-- The number of cells. -/
def n (s : St) : ℤ := s.nn 0 + s.nn 1

/-- Four times Source's potential `Ψ(S, T)`. -/
def psi4 (s : St) : ℤ := DiscreteGeometry.fourPsi s.n (s.a 0) (s.a 1) (s.a 2) (s.nn 0 - s.nn 1)

/-- `b_k = a_k + 1 - w_k`, with `w_k = M_{0,k} + M_{1,k}` the width in direction `k`. -/
def b (s : St) (k : Fin 3) : ℤ := s.a k + 1 - s.M 0 k - s.M 1 k

/-- `d_c = n_{c̄} + 1 - A_c`, with `A_c = Σ_j M_{c̄,j}`. -/
def d (s : St) (c : Fin 2) : ℤ :=
  s.nn (c + 1) + 1 - (s.M (c + 1) 0 + s.M (c + 1) 1 + s.M (c + 1) 2)

/-- `µ_{c,k} = A_c - w_k`. -/
def mu (s : St) (c : Fin 2) (k : Fin 3) : ℤ := s.M (c + 1) (k + 1) + s.M (c + 1) (k + 2) - s.M c k

/-- A tree has one edge fewer than cells. -/
def Inv (s : St) : Prop := s.a 0 + s.a 1 + s.a 2 = s.n - 1

/-- The conclusion of Lemma II (d). -/
def Nonneg (s : St) : Prop := (∀ k, 0 ≤ s.b k) ∧ ∀ c, 0 ≤ s.d c

/-- The potential bound `area ≤ Ψ`. -/
def Good (s : St) : Prop := 4 * s.ar ≤ s.psi4

end St

/-- `s` arises from `s1` by adding a leaf of colour `c` and class `k`. -/
structure Step (s1 s : St) (c : Fin 2) (k : Fin 3) : Prop where
  nn : ∀ c', s.nn c' = s1.nn c' + if c' = c then 1 else 0
  a : ∀ k', s.a k' = s1.a k' + if k' = k then 1 else 0
  M : ∃ δ : ℤ, 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ c' k', s.M c' k' = s1.M c' k' + if c' = c ∧ k' = k then δ else 0
  ar : s.ar ≤ s1.ar + s1.mu c k

namespace Step

variable {s1 s : St} {c : Fin 2} {k : Fin 3}

lemma inv (h : Step s1 s c k) (h1 : s1.Inv) : s.Inv := by
  have a0 := h.a 0; have a1 := h.a 1; have a2 := h.a 2
  have n0 := h.nn 0; have n1 := h.nn 1
  unfold St.Inv St.n at *
  fin_cases c <;> fin_cases k <;> simp at a0 a1 a2 n0 n1 <;> omega

/-- **Lemma P2.** -/
lemma psi4_eq (h : Step s1 s c k) (h1 : s1.Inv) :
    s.psi4 = s1.psi4 + 4 * (1 + s.nn (c + 1) - s.a k) := by
  have a0 := h.a 0; have a1 := h.a 1; have a2 := h.a 2
  have n0 := h.nn 0; have n1 := h.nn 1
  unfold St.Inv St.n at h1
  unfold St.psi4 St.n DiscreteGeometry.fourPsi
  fin_cases c <;> fin_cases k <;> simp at a0 a1 a2 n0 n1 ⊢ <;>
    rw [a0, a1, a2, n0, n1] <;> linear_combination (4 : ℤ) * h1

/-- **Lemma II (c), (d)** in the growing direction: adding a leaf keeps `b` and `d`
nonnegative. -/
lemma nonneg (h : Step s1 s c k) (h1 : s1.Nonneg) : s.Nonneg := by
  obtain ⟨δ, hδ0, hδ1, hM⟩ := h.M
  have a0 := h.a 0; have a1 := h.a 1; have a2 := h.a 2
  have n0 := h.nn 0; have n1 := h.nn 1
  have m00 := hM 0 0; have m01 := hM 0 1; have m02 := hM 0 2
  have m10 := hM 1 0; have m11 := hM 1 1; have m12 := hM 1 2
  obtain ⟨hb, hd⟩ := h1
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
  have d0 := hd 0; have d1 := hd 1
  refine ⟨fun k' => ?_, fun c' => ?_⟩ <;>
  · simp only [St.b, St.d] at *
    fin_cases c <;> fin_cases k <;> simp at a0 a1 a2 n0 n1 m00 m01 m02 m10 m11 m12 b0 b1 b2 d0 d1 <;>
      first
      | (fin_cases k' <;> simp <;> omega)
      | (fin_cases c' <;> simp <;> omega)

end Step

/-- **Lemma IV (a)**: removing a pendant domino does not increase `Ψ - area`. The leaf has colour
`c` and class `k`; after it is removed, its neighbour is a leaf of colour `c + 1` and class
`j ≠ k`. -/
theorem good_of_domino {s s1 s2 : St} {c : Fin 2} {k j : Fin 3} (h1 : Step s1 s c k)
    (h2 : Step s2 s1 (c + 1) j) (hjk : j ≠ k) (hinv : s2.Inv) (hnn : s2.Nonneg)
    (hg : s2.Good) : s.Good := by
  have hinv1 := h2.inv hinv
  have p1 := h1.psi4_eq hinv1
  have p2 := h2.psi4_eq hinv
  have key : 4 * (s1.mu c k + s2.mu (c + 1) j) ≤ s.psi4 - s2.psi4 := by
    obtain ⟨δ, hδ0, hδ1, hM⟩ := h1.M
    obtain ⟨ε, hε0, hε1, hM'⟩ := h2.M
    have a0 := h1.a 0; have a1 := h1.a 1; have a2 := h1.a 2
    have n0 := h1.nn 0; have n1 := h1.nn 1
    have a0' := h2.a 0; have a1' := h2.a 1; have a2' := h2.a 2
    have n0' := h2.nn 0; have n1' := h2.nn 1
    have m00 := hM 0 0; have m01 := hM 0 1; have m02 := hM 0 2
    have m10 := hM 1 0; have m11 := hM 1 1; have m12 := hM 1 2
    have m00' := hM' 0 0; have m01' := hM' 0 1; have m02' := hM' 0 2
    have m10' := hM' 1 0; have m11' := hM' 1 1; have m12' := hM' 1 2
    obtain ⟨hb, hd⟩ := hnn
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
    have d0 := hd 0; have d1 := hd 1
    simp only [St.b, St.d] at b0 b1 b2 d0 d1
    have hI := hinv
    simp only [St.Inv, St.n] at hI
    unfold St.mu
    rw [p1, p2]
    fin_cases c <;> fin_cases k <;> fin_cases j <;> simp at hjk ⊢ <;>
      simp at a0 a1 a2 n0 n1 a0' a1' a2' n0' n1' m00 m01 m02 m10 m11 m12 m00' m01' m02' m10' m11' m12' b0 b1 b2 d0 d1 <;> omega
  have hstep1 := h1.ar
  have hstep2 := h2.ar
  unfold St.Good at *
  have hk1' : 4 * (((s1.mu c k : ℤ) : ℝ) + (s2.mu (c + 1) j : ℤ)) ≤ (s.psi4 : ℝ) - s2.psi4 := by
    exact_mod_cast key
  linarith

/-- **Lemma IV (b)**: removing a pendant cherry does not increase `Ψ - area`. The two leaves
have colour `c` and classes `k ≠ l`; their common neighbour is then a leaf of colour `c + 1` and
the third class `i`. -/
theorem good_of_cherry {s s1 s2 s3 : St} {c : Fin 2} {k l i : Fin 3} (h1 : Step s1 s c k)
    (h2 : Step s2 s1 c l) (h3 : Step s3 s2 (c + 1) i) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hinv : s3.Inv) (hnn : s3.Nonneg) (hg : s3.Good) : s.Good := by
  have hinv2 := h3.inv hinv
  have hinv1 := h2.inv hinv2
  have p1 := h1.psi4_eq hinv1
  have p2 := h2.psi4_eq hinv2
  have p3 := h3.psi4_eq hinv
  have key : 4 * (s1.mu c k + s2.mu c l + s3.mu (c + 1) i) ≤ s.psi4 - s3.psi4 := by
    obtain ⟨δ, hδ0, hδ1, hM⟩ := h1.M
    obtain ⟨ε, hε0, hε1, hM'⟩ := h2.M
    obtain ⟨η, hη0, hη1, hM''⟩ := h3.M
    have a0 := h1.a 0; have a1 := h1.a 1; have a2 := h1.a 2
    have n0 := h1.nn 0; have n1 := h1.nn 1
    have a0' := h2.a 0; have a1' := h2.a 1; have a2' := h2.a 2
    have n0' := h2.nn 0; have n1' := h2.nn 1
    have a0'' := h3.a 0; have a1'' := h3.a 1; have a2'' := h3.a 2
    have n0'' := h3.nn 0; have n1'' := h3.nn 1
    have m00 := hM 0 0; have m01 := hM 0 1; have m02 := hM 0 2
    have m10 := hM 1 0; have m11 := hM 1 1; have m12 := hM 1 2
    have m00' := hM' 0 0; have m01' := hM' 0 1; have m02' := hM' 0 2
    have m10' := hM' 1 0; have m11' := hM' 1 1; have m12' := hM' 1 2
    have m00'' := hM'' 0 0; have m01'' := hM'' 0 1; have m02'' := hM'' 0 2
    have m10'' := hM'' 1 0; have m11'' := hM'' 1 1; have m12'' := hM'' 1 2
    obtain ⟨hb, hd⟩ := hnn
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
    have d0 := hd 0; have d1 := hd 1
    simp only [St.b, St.d] at b0 b1 b2 d0 d1
    have hI := hinv
    simp only [St.Inv, St.n] at hI
    unfold St.mu
    rw [p1, p2, p3]
    fin_cases c <;> fin_cases k <;> fin_cases l <;> fin_cases i <;> simp at hkl hik hil ⊢ <;>
      simp at a0 a1 a2 n0 n1 a0' a1' a2' n0' n1' a0'' a1'' a2'' n0'' n1'' m00 m01 m02 m10 m11 m12 m00' m01' m02' m10' m11' m12' m00'' m01'' m02'' m10'' m11'' m12'' b0 b1 b2 d0 d1 <;> omega
  have hstep1 := h1.ar
  have hstep2 := h2.ar
  have hstep3 := h3.ar
  unfold St.Good at *
  have hk1' : 4 * (((s1.mu c k : ℤ) : ℝ) + (s2.mu c l : ℤ) + (s3.mu (c + 1) i : ℤ)) ≤
      (s.psi4 : ℝ) - s3.psi4 := by
    exact_mod_cast key
  linarith

/-- A single leaf can be removed when `b_k ≤ d_c` for the smaller pair (Corollary III with
`κ(p) ≤ 0`); this is used for two cells. -/
theorem good_of_leaf {s s1 : St} {c : Fin 2} {k : Fin 3} (h1 : Step s1 s c k) (hinv : s1.Inv)
    (hbd : s1.b k ≤ s1.d c) (hg : s1.Good) : s.Good := by
  have p1 := h1.psi4_eq hinv
  have key : s1.mu c k ≤ 1 + s.nn (c + 1) - s.a k := by
    obtain ⟨δ, hδ0, hδ1, hM⟩ := h1.M
    have a0 := h1.a 0; have a1 := h1.a 1; have a2 := h1.a 2
    have n0 := h1.nn 0; have n1 := h1.nn 1
    simp only [St.b, St.d] at hbd
    unfold St.mu
    fin_cases c <;> fin_cases k <;> simp at a0 a1 a2 n0 n1 hbd ⊢ <;> omega
  have hstep := h1.ar
  unfold St.Good at *
  have : (s.psi4 : ℝ) = s1.psi4 + 4 * (1 + s.nn (c + 1) - s.a k : ℤ) := by exact_mod_cast p1
  have hk : ((s1.mu c k : ℤ) : ℝ) ≤ (1 + s.nn (c + 1) - s.a k : ℤ) := by exact_mod_cast key
  linarith

end HullPlane
