module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

/-!
# Shifted real grids in a bounded interval
-/

@[expose] public section

noncomputable section

open Finset

namespace SphericalPoints

def clip (S : Finset ℝ) (a b : ℝ) := S.filter fun t => a ≤ t ∧ t ≤ b

lemma mem_clip {S : Finset ℝ} {a b t : ℝ} :
    t ∈ clip S a b ↔ t ∈ S ∧ a ≤ t ∧ t ≤ b := mem_filter

structure Mesh (R : ℝ) where
  nodes : Finset ℝ
  h : ℝ
  pos : 0 < h
  inside : ∀ t ∈ nodes, -R ≤ t ∧ t ≤ R
  approx : ∀ a b, -R ≤ a → a ≤ b → b ≤ R →
    |h * #(clip nodes a b) - (b-a)| ≤ h

namespace Mesh

variable {R : ℝ} {h : ℝ}

lemma width (G : Mesh R) (hR : 0 ≤ R) : G.h * #G.nodes ≤ 2*R + G.h := by
  have he : clip G.nodes (-R) R = G.nodes := filter_true_of_mem G.inside
  have hb := (abs_le.mp (G.approx _ _ le_rfl (neg_le_self hR) le_rfl)).2
  rw [he] at hb
  linarith

lemma discrepancy (a b : ℝ) (hab : a ≤ b) :
    |(#(Icc ⌈a⌉ ⌊b⌋) : ℝ) - (b-a)| ≤ 1 := by
  rw [Int.card_Icc, abs_le]
  let d := ⌊b⌋ + 1 - ⌈a⌉
  constructor
  · have he : (d : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat d
    unfold d at he
    push_cast at he
    linarith [Int.ceil_lt_add_one a, Int.sub_one_lt_floor b]
  · rcases le_total d 0 with hd|hd
    · rw [Int.toNat_eq_zero.mpr hd, Nat.cast_zero]
      linarith
    have he : (d.toNat : ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg hd
    rw [he]
    unfold d
    push_cast
    linarith [Int.le_ceil a, Int.floor_le b]

def grid (a h x y : ℝ) :=
  (Icc ⌈(x-a)/h⌉ ⌊(y-a)/h⌋).image fun i : ℤ => a + i*h

lemma mem_grid {a x y t : ℝ} (hh : 0 < h) :
    t ∈ grid a h x y ↔ (x ≤ t ∧ t ≤ y) ∧ ∃ i : ℤ, a+i*h = t := by
  rw [grid, mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hh, le_div_iff₀ hh] at hi
    exact ⟨⟨by linarith [hi.1],by linarith [hi.2]⟩,i,rfl⟩
  · rintro ⟨⟨hx,hy⟩,i,rfl⟩
    refine ⟨i,?_,rfl⟩
    rw [mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hh, le_div_iff₀ hh]
    constructor <;> linarith

lemma approx_grid (a x y : ℝ) (hh : 0 < h) (hxy : x ≤ y) :
    |h * #(grid a h x y) - (y-x)| ≤ h := by
  have he := discrepancy ((x-a)/h) ((y-a)/h)
    (div_le_div_of_nonneg_right (by linarith) hh.le)
  rw [grid, card_image_of_injective]
  · have hb := mul_le_mul_of_nonneg_left he hh.le
    rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh] at hb
    rw [mul_sub, mul_sub h, mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hh.ne',
      sub_sub_sub_cancel_right, mul_one] at hb
    exact hb
  · intro i j hij
    exact Int.cast_injective (mul_right_cancel₀ hh.ne' (add_left_cancel hij))

def shifted (R a : ℝ) (hh : 0 < h) : Mesh R where
  nodes := grid a h (-R) R
  h := h
  pos := hh
  inside _ ht := ((mem_grid hh).mp ht).1
  approx x y hx hxy hy := by
    have he : clip (grid a h (-R) R) x y = grid a h x y := by
      ext t
      rw [mem_clip, mem_grid hh, mem_grid hh]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h =>
        ⟨⟨⟨hx.trans h.1.1,h.1.2.trans hy⟩,h.2⟩,h.1⟩⟩
    rw [he]
    exact approx_grid _ _ _ hh hxy

end Mesh

end SphericalPoints
