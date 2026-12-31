module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinAbsorption
import Mathlib.Tactic

/-! # Scale-independent coercivity at a Bernstein contact.
Here u is the norm of the log-radius gradient, y the square of the spin norm,
and h,n the two appropriately normalized Hessian norms. -/
@[expose] public noncomputable section
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

theorem bernstein_coercivity {r u y h n:ℝ}(r0:0≤r)(r1:r≤1)(u0:0≤u)
    (u1:u^2≤1/20)(y0:0≤y)(y1:y≤1/5)(h0:0≤h)(n0:0≤n):
    let m:=3/2+u^2;let z:=1-r^2
    0<h^2+m*n^2-4*u*h*n-(4*m*z+8*u*r)*h-
      (2*u*y*z+8*m*r)*n-6*m*z+69/2:=by
  dsimp only
  let m:ℝ:=3/2+u^2
  let z:ℝ:=1-r^2
  have mlo:3/2≤m:=by dsimp [m]; linarith only [sq_nonneg u]
  have mhi:m≤31/20:=by dsimp [m];linarith only [u1]
  have z0:0≤z:=by dsimp [z];nlinarith only [mul_nonneg r0 (sub_nonneg.mpr r1),r1]
  have ub:u≤9/40:=by
    by_contra! H
    nlinarith only [u1,mul_pos (sub_pos.mpr H) (show 0<u+9/40 by positivity)]
  have uy:u*y≤9/200:=
    (mul_le_mul_of_nonneg_right ub y0).trans (by linarith only [mul_le_mul_of_nonneg_left y1 (by norm_num:(0:ℝ)≤9/40)])
  have a:4*m*z+8*u*r≤bA r:=by
    unfold bA
    change 4*m*z+8*u*r≤(31/5:ℝ)*z+(9/5:ℝ)*r
    nlinarith only [mul_nonneg (sub_nonneg.mpr mhi) z0,mul_nonneg (sub_nonneg.mpr ub) r0]
  have b:2*u*y*z+8*m*r≤bB r:=by
    unfold bB
    change 2*u*y*z+8*m*r≤(9/100:ℝ)*z+(62/5:ℝ)*r
    nlinarith only [mul_nonneg (sub_nonneg.mpr uy) z0,mul_nonneg (sub_nonneg.mpr mhi) r0]
  have H:=bernsteinHessianAbsorption (h:=h) (n:=n) r0 r1
  change 0<h^2+m*n^2-4*u*h*n-(4*m*z+8*u*r)*h-(2*u*y*z+8*m*r)*n-6*m*z+69/2
  change 0<h^2+(3/2:ℝ)*n^2-(9/10:ℝ)*h*n-bA r*h-bB r*n-(93/10:ℝ)*z+69/2 at H
  have H1:=mul_nonneg (sub_nonneg.mpr mlo) (sq_nonneg n)
  have H2:=mul_nonneg (mul_nonneg (sub_nonneg.mpr ub) h0) n0
  have H3:=mul_nonneg (sub_nonneg.mpr a) h0
  have H4:=mul_nonneg (sub_nonneg.mpr b) n0
  have H5:=mul_nonneg (sub_nonneg.mpr mhi) z0
  exact H.trans_le (by nlinarith only [H1,H2,H3,H4,H5])

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
