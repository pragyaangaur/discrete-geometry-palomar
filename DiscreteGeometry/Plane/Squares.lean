module

public import DiscreteGeometry.Plane.TreeArea

@[expose] public section

/-!
# Unions of lattice unit squares

The cell with lower left corner `c ∈ ℤ × ℤ` is the closed unit square `[c₁, c₁+1] × [c₂, c₂+1]`.
The union of the cells of `S` is `C + [0,1]²` with `C` the set of lower left corners, so its convex
hull is `conv C + [0, e₁] + [0, e₂]`. Two segment insertions give

  `area(conv (region S)) ≤ area(conv C) + (x-range of C) + (y-range of C) + 1`,

which is Lemma B of Source in dimension two, in the form of an inequality.
-/

namespace HullPlane

open MeasureTheory Set
open scoped Pointwise

/-- The closed unit square with lower left corner `c`. -/
def cell (c : ℤ × ℤ) : Set (ℝ × ℝ) := Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Icc (c.2 : ℝ) (c.2 + 1)

/-- The union of the cells of `S`. -/
def region (S : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) := ⋃ c ∈ S, cell c

/-- The unit square `[0,1]²`. -/
def usq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

lemma cell_eq (c : ℤ × ℤ) : cell c = toR c +ᵥ usq := by
  ext p
  simp only [cell, usq, mem_prod, mem_Icc, mem_vadd_set, vadd_eq_add, toR]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨(p.1 - c.1, p.2 - c.2), ⟨⟨by simp; linarith, by simp; linarith⟩,
      ⟨by simp; linarith, by simp; linarith⟩⟩, ?_⟩
    ext <;> simp
  · rintro ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma region_eq (S : Finset (ℤ × ℤ)) : region S = toR '' (S : Set (ℤ × ℤ)) + usq := by
  ext p
  simp only [region, mem_iUnion, cell_eq, mem_add, mem_image, Finset.mem_coe, mem_vadd_set,
    vadd_eq_add]
  constructor
  · rintro ⟨c, hc, h, hh, rfl⟩; exact ⟨_, ⟨c, hc, rfl⟩, h, hh, rfl⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, h, hh, rfl⟩; exact ⟨c, hc, h, hh, rfl⟩

lemma usq_eq : usq = segment ℝ 0 ((1 : ℝ), (0 : ℝ)) + segment ℝ 0 ((0 : ℝ), (1 : ℝ)) := by
  ext p
  simp only [usq, mem_prod, mem_Icc, mem_add, segment_eq_image, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨(p.1, 0), ⟨p.1, ⟨h1, h2⟩, by ext <;> simp⟩, (0, p.2), ⟨p.2, ⟨h3, h4⟩, by ext <;> simp⟩,
      by ext <;> simp⟩
  · rintro ⟨_, ⟨a, ⟨ha0, ha1⟩, rfl⟩, _, ⟨b, ⟨hb0, hb1⟩, rfl⟩, rfl⟩
    simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
      add_zero]
    exact ⟨⟨ha0, ha1⟩, hb0, hb1⟩

lemma convex_usq : Convex ℝ usq := (convex_Icc 0 1).prod (convex_Icc 0 1)

lemma convexHull_region (S : Finset (ℤ × ℤ)) :
    convexHull ℝ (region S)
      = convexHull ℝ (toR '' (S : Set (ℤ × ℤ))) + segment ℝ 0 ((1 : ℝ), (0 : ℝ))
          + segment ℝ 0 ((0 : ℝ), (1 : ℝ)) := by
  rw [region_eq, convexHull_add, convex_usq.convexHull_eq, usq_eq, add_assoc]

lemma convexHull_add_pair' (F : Set (ℝ × ℝ)) (u : ℝ × ℝ) :
    convexHull ℝ F + segment ℝ 0 u = convexHull ℝ (F + {0, u}) := by
  rw [convexHull_add, convexHull_pair]

/-- Lemma B for `d = 2`, as an inequality: the hull of the union of the cells has area at most the
hull of the corners plus the two coordinate ranges plus one. -/
theorem volume_hull_region_le (S : Finset (ℤ × ℤ)) {xlo xhi ylo yhi : ℤ}
    (hx : ∀ c ∈ S, xlo ≤ c.1 ∧ c.1 ≤ xhi) (hy : ∀ c ∈ S, ylo ≤ c.2 ∧ c.2 ≤ yhi) :
    volume (convexHull ℝ (region S))
      ≤ volume (convexHull ℝ (toR '' (S : Set (ℤ × ℤ))))
          + ENNReal.ofReal ((yhi - ylo : ℤ) : ℝ) + ENNReal.ofReal ((xhi - xlo : ℤ) + 1 : ℝ) := by
  set C := toR '' (S : Set (ℤ × ℤ))
  have hC : C.Finite := (S.finite_toSet).image _
  have hF : (C + {0, ((1 : ℝ), (0 : ℝ))}).Finite := hC.add (toFinite _)
  have h1 := volume_add_segment_le hC (v := ((1 : ℝ), (0 : ℝ))) (by simp [Prod.ext_iff])
    (lo := ylo) (hi := yhi) (by
      rintro _ ⟨c, hc, rfl⟩
      have := hy c hc
      have hyl : (ylo : ℝ) ≤ c.2 := by exact_mod_cast this.1
      have hyh : (c.2 : ℝ) ≤ yhi := by exact_mod_cast this.2
      simp only [det2, toR]
      constructor <;> linarith)
  have h2 := volume_add_segment_le hF (v := ((0 : ℝ), (1 : ℝ))) (by simp [Prod.ext_iff])
    (lo := -((xhi : ℝ) + 1)) (hi := -(xlo : ℝ)) (by
      rintro _ ⟨_, ⟨c, hc, rfl⟩, w, hw, rfl⟩
      have := hx c hc
      have hxl : (xlo : ℝ) ≤ c.1 := by exact_mod_cast this.1
      have hxh : (c.1 : ℝ) ≤ xhi := by exact_mod_cast this.2
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> simp only [det2, toR, Prod.fst_add, Prod.snd_add] <;>
        constructor <;> simp <;> linarith)
  rw [← convexHull_add_pair'] at h2
  rw [convexHull_region]
  refine h2.trans ?_
  have e : -(xlo : ℝ) - -((xhi : ℝ) + 1) = ((xhi - xlo : ℤ) + 1 : ℝ) := by push_cast; ring
  rw [e]
  gcongr
  refine h1.trans ?_
  apply le_of_eq
  congr 2
  push_cast; ring

end HullPlane
