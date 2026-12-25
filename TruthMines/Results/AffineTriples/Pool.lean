module

public import TruthMines.Results.AffineTriples.Defect
public import TruthMines.Results.AffineTriples.Low

/-! # A common price for the two parity classes -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

noncomputable section

private theorem pool_support {a b : Tri} {W y z P Q R : ℝ} (f : Fits P Q R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hW : tot a = W) (hy : tot b = y) :
    wrap a b z ≤ 3 * (P*(W*z) + Q*cyc a b + R*(y*z)) := by
  subst W y
  unfold wrap cyc tot
  linear_combination 3 * (f.2.2.2 (ha 0) hz (hb 1) + f.2.2.2 (ha 1) hz (hb 2) +
    f.2.2.2 (ha 2) hz (hb 0))

/-- The target triple is scaled by the cyclic correlation, avoiding division
by a possibly vanishing rectangle area. -/
theorem pool_price {a b : Tri} {W y z h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hW : tot a = W) (hy : tot b = y)
    (hh : 0 ≤ h) (hhW : h ≤ W) (hhy : h ≤ y) :
    W*y*(wrap a b z - 3*h*z) ≤ 3*(W-h)*(y-h)*cyc a b := by
  let m := cyc a b
  have hm : 0 ≤ m := add_nonneg
    (add_nonneg (mul_nonneg (ha 0) (hb 1)) (mul_nonneg (ha 1) (hb 2)))
    (mul_nonneg (ha 2) (hb 0))
  have hW0 := hh.trans hhW
  have hy0 := hh.trans hhy
  change _ ≤ 3*(W-h)*(y-h)*m
  rcases hm.eq_or_lt with he | hp
  · have fit : Fits 0 1 0 := by
      refine ⟨le_rfl, zero_le_one, le_rfl, ?_⟩
      intro r s t hr hs ht
      simpa using phiFacts.cap13 hr hs ht
    have H := pool_support fit ha hb hz hW hy
    change 0 = cyc a b at he
    rw [← he] at H
    rw [show m = 0 from he.symm, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith only [H, mul_nonneg hh hz])
  obtain ⟨P,Q,R,hfit,heq⟩ := phiFacts.support (mul_nonneg hm hW0)
    (mul_nonneg (mul_nonneg hW0 hy0) hz) (mul_nonneg hm hy0)
  have hc := phiFacts.price (mul_nonneg hm hW0)
    (mul_nonneg (mul_nonneg hW0 hy0) hz) (mul_nonneg hm hy0) (mul_nonneg hm hh)
  rw [max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hhW hm)),
    max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hhy hm)), heq] at hc
  have hf := pool_support hfit ha hb hz hW hy
  change wrap a b z ≤ 3 * (P*(W*z) + Q*m + R*(y*z)) at hf
  refine le_of_mul_le_mul_left ?_ hp
  linear_combination (m*W*y) * hf + 3 * hc

set_option maxHeartbeats 600000 in
theorem pool_low {a b : Tri} {x y t z h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : tot a = x) (hby : tot b = y) (hx : 0 < x) (hxy : x ≤ y)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hh : 0 ≤ h) (hhx : h ≤ x)
    (he : h = 2*(x+y-(t+z))/3) :
    wrap (a+b) a t + wrap (a+b) b z ≤
      2*(x+y)*(t+z) - (t+z)^2 + max 0 (gap a b x y) - h^2/1000 := by
  have hs : tot (a+b) = x+y := by
    simp only [tot, Pi.add_apply] at hax hby ⊢
    linarith
  have hab : 0 ≤ a+b := fun i => add_nonneg (ha i) (hb i)
  have hy := hx.trans_le hxy
  have hw : h ≤ x+y := by linarith
  have h₁ := pool_price hab ha ht hs hax hh hw hhx
  have h₂ := pool_price hab hb hz hs hby hh hw (hhx.trans hxy)
  have h₃ := low ha hb hax hby rfl hx hxy hh hhx
  have hp : 0 < (x+y)*x*y := by positivity
  have eq : 3*h*(t+z) + (x+y-3*h/2)^2 = 2*(x+y)*(t+z) - (t+z)^2 := by rw [he]; ring
  refine le_of_mul_le_mul_left ?_ hp
  linear_combination y*h₁ + x*h₂ + h₃ + ((x+y)*x*y) * eq

end

end TruthMines.Results.AffineTriples
