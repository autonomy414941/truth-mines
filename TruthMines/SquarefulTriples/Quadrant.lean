import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Lattice cells in a quadrant of an ellipse

The two grids differ only on the axes. Their cardinalities divided by the
square of the radius give lower and upper sums for the same area.
-/

open Finset Real

noncomputable section

namespace SquarefulTriples

/-- Coefficients of a diagonal conic `a X² + b Y² = c Z²`. -/
structure Form where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

namespace Form

variable (f : Form) {r s : ℝ} {w : ℕ × ℕ}

def quad (x y : ℕ) : ℕ := f.a * x^2 + f.b * y^2

lemma quad_scale (d x y : ℕ) : f.quad (d*x) (d*y) = d^2 * f.quad x y := by
  unfold quad
  ring

lemma quad_mono {x y u v : ℕ} (hx : x ≤ u) (hy : y ≤ v) : f.quad x y ≤ f.quad u v := by
  unfold quad
  gcongr

lemma bounds (hr : 0 ≤ r) (h : (f.quad w.1 w.2 : ℝ) ≤ r^2) :
    (w.1 : ℝ) ≤ r ∧ (w.2 : ℝ) ≤ r := by
  have ha := Nat.mul_le_mul_right (w.1^2) f.ha
  have hb := Nat.mul_le_mul_right (w.2^2) f.hb
  have hx : w.1 ^ 2 ≤ f.quad w.1 w.2 := by unfold quad; omega
  have hy : w.2 ^ 2 ≤ f.quad w.1 w.2 := by unfold quad; omega
  constructor
  · apply le_of_sq_le_sq _ hr
    exact le_trans (by exact_mod_cast hx) h
  · apply le_of_sq_le_sq _ hr
    exact le_trans (by exact_mod_cast hy) h

def grid (r : ℝ) : Finset (ℕ × ℕ) :=
  ((range (⌊r⌋₊+1)) ×ˢ (range (⌊r⌋₊+1))).filter fun w => (f.quad w.1 w.2 : ℝ) ≤ r^2

def disc (r : ℝ) := (f.grid r).filter fun w => 0 < w.1 ∧ 0 < w.2

lemma mem_grid (hr : 0 ≤ r) : w ∈ f.grid r ↔ (f.quad w.1 w.2 : ℝ) ≤ r^2 := by
  rw [grid,mem_filter,and_iff_right_of_imp]
  intro h
  obtain ⟨hx,hy⟩ := f.bounds hr h
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hx)),
    mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hy))⟩

lemma mem_disc (hr : 0 ≤ r) : w ∈ f.disc r ↔
    (f.quad w.1 w.2 : ℝ) ≤ r^2 ∧ 0 < w.1 ∧ 0 < w.2 := by
  rw [disc,mem_filter,f.mem_grid hr]

lemma disc_mono (hr : 0 ≤ r) (hrs : r ≤ s) : f.disc r ⊆ f.disc s := by
  intro w hw
  obtain ⟨h,hx,hy⟩ := (f.mem_disc hr).mp hw
  exact (f.mem_disc (hr.trans hrs)).mpr ⟨h.trans (by gcongr),hx,hy⟩

lemma grid_diff (hr : 0 ≤ r) : (#(f.grid r) : ℝ) ≤ #(f.disc r) + 2*(r+1) := by
  let t := range (⌊r⌋₊+1)
  have hs : f.grid r ⊆ f.disc r ∪ (({0} ×ˢ t) ∪ (t ×ˢ {0})) := by
    intro w hw
    have ht := (mem_filter.mp hw).1
    rw [disc,mem_union,mem_filter,mem_union]
    have hm : w.1 ∈ t ∧ w.2 ∈ t := mem_product.mp ht
    by_cases h : w.1 = 0
    · exact .inr (.inl (mem_product.mpr ⟨mem_singleton.mpr h,hm.2⟩))
    by_cases h' : w.2 = 0
    · exact .inr (.inr (mem_product.mpr ⟨hm.1,mem_singleton.mpr h'⟩))
    exact .inl ⟨hw,Nat.pos_of_ne_zero h,Nat.pos_of_ne_zero h'⟩
  have h := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  simp only [t,card_product,card_singleton,card_range,mul_one,one_mul] at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  linarith [Nat.floor_le hr]

lemma card_disc (hr : 0 ≤ r) : (#(f.disc r) : ℝ) ≤ r^2 := by
  have hs : f.disc r ⊆ Icc 1 ⌊r⌋₊ ×ˢ Icc 1 ⌊r⌋₊ := by
    intro w hw
    obtain ⟨h,hx,hy⟩ := (f.mem_disc hr).mp hw
    obtain ⟨hu,hv⟩ := f.bounds hr h
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hx,Nat.le_floor hu⟩,mem_Icc.mpr ⟨hy,Nat.le_floor hv⟩⟩
  have h := card_le_card hs
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at h
  rw [sq]
  exact le_trans (by exact_mod_cast h : (#(f.disc r) : ℝ) ≤ ⌊r⌋₊ * (⌊r⌋₊ : ℝ))
    (mul_self_le_mul_self (by positivity) (Nat.floor_le hr))

end Form

end SquarefulTriples
