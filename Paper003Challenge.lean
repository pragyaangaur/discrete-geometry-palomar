module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set SimpleGraph Finset Filter
open scoped Pointwise Topology BigOperators

open Real

/-! For odd k ≥ 5, the supremum of convex-hull area of the modeled edge-connected nonoverlapping arrangements of n unit-side regular k-gons, normalized by one cell area, equals cos²(π/(2k)) cot(π/k) cot(π/(2k)) n²/k² up to O(n) for fixed k. -/

namespace DiscreteGeometry.TwoStep

variable {V : Type*} (G : SimpleGraph V) (A : Set V)
def Alternates : Prop := ∀ ⦃u v⦄, G.Adj u v → (u ∈ A ↔ v ∉ A)

end DiscreteGeometry.TwoStep

namespace DiscreteGeometry.Sine

variable {k : ℕ}
abbrev Plane := Fin 2 → ℝ
def normal (t : ℝ) (i : Fin k) : ℝ × ℝ := (cos (2*i.val*t),sin (2*i.val*t))

end DiscreteGeometry.Sine

namespace DiscreteGeometry.Zigzag

noncomputable def proj (θ : ℝ) (x : Fin 2 → ℝ) := x 0*cos θ + x 1*sin θ

end DiscreteGeometry.Zigzag

namespace DiscreteGeometry.Regular

open Sine Zigzag
variable {k n : ℕ}
def cap (R : ℝ) (z p : Plane) := ∀ θ : ℝ, |Zigzag.proj θ p-Zigzag.proj θ z| ≤ R

def faces (k : ℕ) (a : Prop) (z p : Plane) (j : Fin k) : ℝ := by
  classical
  let θ := 2*j.val*(π/k)
  exact if a then Zigzag.proj θ p - Zigzag.proj θ z else Zigzag.proj θ z - Zigzag.proj θ p

def cell (k : ℕ) (ρ R : ℝ) (a : Prop) (z : Plane) : Set Plane :=
  {p | cap R z p ∧ ∀ j : Fin k, faces k a z p j ≤ ρ}

def strictCell (k : ℕ) (ρ R : ℝ) (a : Prop) (z : Plane) : Set Plane :=
  {p | cap R z p ∧ ∀ j : Fin k, faces k a z p j < ρ}

structure Layout (k n : ℕ) (ρ R : ℝ) where
  G : SimpleGraph (Fin n)
  A : Set (Fin n)
  c : Fin n → Plane
  conn : G.Connected
  alt : TwoStep.Alternates G A
  nonempty : A.Nonempty
  smaller : 2*Nat.card A ≤ n
  step : ∀ x ∈ A, ∀ y, G.Adj x y → ∃ j : Fin k,
    (c y 0-c x 0,c y 1-c x 1) = (2*ρ) • normal (π/k) j
  packing : ∀ x y : Fin n, x ≠ y → Disjoint (strictCell k ρ R (x ∈ A) (c x))
    (strictCell k ρ R (y ∈ A) (c y))

def region {ρ R : ℝ} (L : Layout k n ρ R) := ⋃ x, cell k ρ R (x ∈ L.A) (L.c x)

def best (k n : ℕ) (ρ R : ℝ) := ⨆ L : Layout k n ρ R, volume (convexHull ℝ (region L))

def M (k n : ℕ) : ℝ :=
  let R := 1/(2*sin (π/k))
  (best k n (R*cos (π/k)) R).toReal / ((k:ℝ)/4*cot (π/k))
theorem odd_polygon (hk : 5 ≤ k) (odd : Odd k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2*k+1 ≤ n →
      |M k n - cos (π/(2*k))^2 * (cot (π/k)*cot (π/(2*k))/(k:ℝ)^2) * (n:ℝ)^2| ≤ C*n := by
  sorry

end DiscreteGeometry.Regular
