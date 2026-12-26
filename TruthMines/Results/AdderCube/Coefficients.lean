module

public import TruthMines.Results.AdderCube.Moments

/-!
# Coefficient comparisons for the curvature polynomials
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

namespace Index

variable (v : Index)

theorem quartic (hq : 4 ≤ v.q) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (he : 2*s = v.q-4) :
    (1-s)*(v.moment 1+v.moment 2) + 6*s*v.moment 2 ≤ 1+v.b ∧
    (1-s)*v.moment 2 + s*v.moment 3 ≤ 1 := by
  have hb : v.b ≤ 1/3 := by linarith [v.b_upper (k := 3) (by linarith)]
  have hw : 2*s*v.b = 1-3*v.b := by rw [he]; linarith [v.q_sub]
  have hn := sub_nonneg.mpr hu
  constructor
  · have hh : (1-s)*(v.b+3*v.b^2) + 6*s*(3*v.b^2) ≤ 1+v.b := by
      linarith only [hw, congrArg (fun z ↦ z*v.b) hw, sq_nonneg (4*v.b-1), sq_nonneg v.b]
    exact (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (v.second (by linarith)) (v.fourth_small hq)) hn)
      (mul_le_mul_of_nonneg_left (v.fourth_small hq) (by positivity : 0 ≤ 6*s))).trans hh
  have hm : v.moment 3 ≤ 1 := by linarith [v.sixth hq, pow_le_pow_left₀ v.pos.le hb 3]
  linarith only [mul_le_mul_of_nonneg_left (v.fourth (by linarith)) hn,
    mul_le_mul_of_nonneg_left hm hs]

theorem sextic (hq : 6 ≤ v.q) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (he : 2*s = v.q-6) :
    (1-s)*(v.moment 1+6*v.moment 2) + 15*s*v.moment 2 ≤ 1+2*v.b ∧
    (1-s)*(6*v.moment 2+v.moment 3) + 15*s*v.moment 3 ≤ 2+v.b ∧
    (1-s)*v.moment 3 + s*v.moment 4 ≤ 1 := by
  have h4 : 4 ≤ v.q := by linarith
  have hb : v.b ≤ 1/5 := by linarith [v.b_upper (k := 5) (by linarith)]
  have hw : 2*s*v.b = 1-5*v.b := by rw [he]; linarith [v.q_sub]
  have hn := sub_nonneg.mpr hu
  have h3 : v.moment 3 ≤ 12/125 := by linarith [v.sixth h4, pow_le_pow_left₀ v.pos.le hb 3]
  refine ⟨?_, ?_, ?_⟩
  · have hh : (1-s)*(v.b+6*(3*v.b^2)) + 15*s*(3*v.b^2) ≤ 1+2*v.b := by
      linarith only [congrArg (fun z ↦ z*v.b) hw, sq_nonneg (7*v.b-25/28), sq_nonneg v.b,
        mul_nonneg hs v.pos.le]
    exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (v.second (by linarith))
        (mul_le_mul_of_nonneg_left (v.fourth_small h4) (by norm_num : (0:ℝ) ≤ 6))) hn)
      (mul_le_mul_of_nonneg_left (v.fourth_small h4) (by positivity : 0 ≤ 15*s))).trans hh
  · have hm : 6*v.moment 2+v.moment 3 ≤ 2 := by
      linarith [v.fourth_small h4, pow_le_pow_left₀ v.pos.le hb 2]
    linarith only [mul_le_mul_of_nonneg_left hm hn,
      mul_le_mul_of_nonneg_left (by linarith : 15*v.moment 3 ≤ 2) hs, v.pos]
  have hm : v.moment 4 ≤ 1 := by linarith [v.eighth h4, pow_le_pow_left₀ v.pos.le hb 4]
  linarith only [mul_le_mul_of_nonneg_left (by linarith : v.moment 3 ≤ 1) hn,
    mul_le_mul_of_nonneg_left hm hs]

end Index

end TruthMines.Results.AdderCube
