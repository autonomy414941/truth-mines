module

public import TruthMines.Results.TripleGap.Angle

/-!
# A fourth-power comparison at two perpendicular phases
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

private theorem disk {h x y : ℝ} (hh : 0 ≤ h) (he : x^2+y^2 ≤ h^2) :
    (3-4*r)*((h+x)^2+(h+y)^2) ≤ (3+4*r)*((h-x)^2+(h-y)^2) := by
  have hh' : r*(x+y) ≤ h := by
    apply le_of_sq_le_sq _ hh
    rw [mul_pow, r_sq]
    linarith [sq_nonneg (x-y)]
  have hi := mul_nonneg (sub_nonneg.mpr hh')
    (sub_nonneg.mpr (hh'.trans (show h ≤ 2*h by linarith)))
  have ht : 3*r*h*(x+y) ≤ 2*h^2+x^2+y^2 := by
    have hs : (r*(x+y))^2 = (x+y)^2/2 := by rw [mul_pow, r_sq]; ring
    linarith [sq_nonneg (x-y)]
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*r by have := r_pos; positivity)
  have he' : (2*r)*(3*r*h*(x+y)) = 3*h*(x+y) := by linear_combination 6*h*(x+y) * r_sq
  rw [he'] at hm
  linarith

theorem perpendicular (u v : ℂ) :
    (3-4*r)*(‖u+v‖^4 + ‖u+Complex.I*v‖^4) ≤
    (3+4*r)*(‖u-v‖^4 + ‖u-Complex.I*v‖^4) := by
  let h := ‖u‖^2 + ‖v‖^2
  let x := 2*(u.re*v.re + u.im*v.im)
  let y := 2*(u.im*v.re - u.re*v.im)
  have hh : 0 ≤ h := by unfold h; positivity
  have he : x^2+y^2 ≤ h^2 := by
    have hin : h^2-(x^2+y^2) = (‖u‖^2 - ‖v‖^2)^2 := by
      unfold h x y
      simp only [Complex.sq_norm, Complex.normSq_apply]
      ring
    linarith [sq_nonneg (‖u‖^2-‖v‖^2)]
  have e1 : ‖u+v‖^2 = h+x := by
    simp [h, x, Complex.sq_norm, Complex.normSq_apply]
    ring
  have e2 : ‖u+Complex.I*v‖^2 = h+y := by
    simp [h, y, Complex.sq_norm, Complex.normSq_apply]
    ring
  have e3 : ‖u-v‖^2 = h-x := by
    simp [h, x, Complex.sq_norm, Complex.normSq_apply]
    ring
  have e4 : ‖u-Complex.I*v‖^2 = h-y := by
    simp [h, y, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, pow_mul, pow_mul, pow_mul, e1,e2,e3,e4]
  exact disk hh he

theorem perpendicular_sign (d : Bool) (u v : ℂ) :
    let a := if d then -Complex.I else Complex.I
    (3-4*r)*(‖u+v‖^4 + ‖u+a*v‖^4) ≤ (3+4*r)*(‖u-v‖^4 + ‖u-a*v‖^4) := by
  cases d
  · exact perpendicular u v
  · have hh := perpendicular u (-Complex.I*v)
    rw [show Complex.I * (-Complex.I * v) = v by rw [← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul], add_comm (‖u + -Complex.I*v‖^4),
      add_comm (‖u - -Complex.I*v‖^4)] at hh
    exact hh

end TruthMines.Results.TripleGap
