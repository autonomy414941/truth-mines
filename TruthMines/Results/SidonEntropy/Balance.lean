module

public import TruthMines.Results.SidonEntropy.Binary

/-!
# Two arbitrary binary inputs

Write x and y for the masses of the two extreme sums and b for
the middle mass. Independence implies 4xy ≤ b². At a fixed b
we may bring x and y closer until they coincide or 4xy = b².
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonEntropy

open Finset Function Real
open scoped Classical

private theorem inside {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {x y u v : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (huy : u ≤ y) (hs : x+y = u+v) :
    f x + f y ≤ f u + f v := by
  rcases (hxu.trans huy).eq_or_lt with he|hl
  · rw [show u = x by linarith,show v = y by linarith]
  have hp := sub_pos.mpr hl
  have ha := div_nonneg (sub_nonneg.mpr huy) hp.le
  have hb := div_nonneg (sub_nonneg.mpr hxu) hp.le
  have hw : (y-u)/(y-x) + (u-x)/(y-x) = 1 := by rw [← add_div]; field_simp; ring
  have hy : 0 ≤ y := by linarith
  have h₁ := hf.2 hx hy ha hb hw
  have h₂ := hf.2 hy hx ha hb hw
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (y-u)/(y-x)*x+(u-x)/(y-x)*y = u by field_simp; ring] at h₁
  rw [show (y-u)/(y-x)*y+(u-x)/(y-x)*x = v by field_simp; linear_combination (y-x)*hs] at h₂
  linear_combination h₁ + h₂ - (f x + f y) * hw

theorem spread {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = u+v) (hp : x*y ≤ u*v) :
    f x + f y ≤ f u + f v := by
  have hh : (x-u)*(y-u) ≤ 0 := by linear_combination hp - u * hs
  rcases mul_nonpos_iff.mp hh with h|h
  · rw [add_comm (f x)]
    exact inside hf hy (by linarith [h.2]) (by linarith [h.1]) (by linarith)
  · exact inside hf hx (by linarith [h.1]) (by linarith [h.2]) hs

theorem average {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x + f y ≤ f ((x+y)/2) + f ((x+y)/2) :=
  spread hf hx hy (by ring) (by nlinarith [sq_nonneg (x-y)])

private theorem high {a x y b w : ℝ} (ha : Allowed a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y+b = 4*w) (hh : 2*w ≤ b) :
    score a x + score a y + score a b ≤ score a w + score a w + score a (2*w) := by
  have hc := score_concave ha.1
  let z := (x+y)/2
  have hz : 0 ≤ z := by unfold z; positivity
  have ht : 2*z + b = 4*w := by unfold z; linarith
  have h₁ := inside hc hz (show z ≤ w by linarith) (show w ≤ b by linarith)
    (show z+b = w+(3*w-z) by linarith)
  have h₂ := inside hc hz (show z ≤ w by linarith) (show w ≤ 3*w-z by linarith)
    (show z+(3*w-z) = w+2*w by ring)
  have h₃ : score a x + score a y ≤ score a z + score a z := average hc hx hy
  linarith only [h₁,h₂,h₃]

private theorem low {a x y b w : ℝ} (ha : Allowed a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hs : x+y+b = 4*w) (hh : b < 2*w) (hp : 4*x*y ≤ b^2) :
    score a x + score a y + score a b ≤ score a w + score a w + score a (2*w) := by
  have hw : 0 < w := by linarith
  let t := √((2*w-b)/(2*w))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hu : t ≤ 1 := by
    unfold t
    rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity)]
    exact ⟨zero_le_one,by linarith⟩
  have he : t^2 = (2*w-b)/(2*w) := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hm := (eq_div_iff (by positivity : 2*w ≠ 0)).mp he
  have hb' : b = w * (2*((1+t)*(1-t))) := by linarith
  have hi : x+y = w*(1+t)^2 + w*(1-t)^2 := by linarith
  have hj : x*y ≤ w*(1+t)^2 * (w*(1-t)^2) := by rw [hb'] at hp; linarith
  refine le_trans (add_le_add (spread (score_concave ha.1) hx hy hi hj) (le_refl (score a b))) ?_
  rw [hb',score_mul _ hw.le (sq_nonneg _),score_mul _ hw.le (sq_nonneg _),
    score_mul _ hw.le (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))]
  have h := mul_le_mul_of_nonneg_left (binary_le ha ht hu) (by positivity : 0 ≤ w^a)
  simp only [binary,add_zero,sub_zero,one_pow,one_mul] at h
  simp only [← mul_add]
  refine le_trans h (le_of_eq ?_)
  simp [score,mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hw.le]
  ring

theorem binary_block {a x y b w : ℝ} (ha : Allowed a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hs : x+y+b = 4*w) (hp : 4*x*y ≤ b^2) :
    score a x + score a y + score a b ≤ score a w + score a w + score a (2*w) :=
  (le_or_gt (2*w) b).elim (high ha hx hy hs) (fun h ↦ low ha hx hy hb hs h hp)

end TruthMines.Results.SidonEntropy
