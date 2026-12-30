module

public import TruthMines.Results.JacobianConsecutive.Bands
public import TruthMines.Results.JacobianConsecutive.Contact


/-!
# Parameters of a last edge with one basic transverse factor
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- The incoming weight is (u,v), the terminal one (r,s). D and d
are the respective basic weights. The point with second coordinate one
is on both supporting lines. -/
structure Window (m : ℕ) (r s u v d D L : ℤ) : Prop where
  hm : 2 ≤ m
  hr : 0 < r
  hu : 0 < u
  hd : 0 < d
  hD : 0 < D
  hs : u*s < r*v
  slope : r*D-u*d = r*v-u*s
  terminal : r+s = (2*m+1)*d
  incoming : u+v = D+2*L
  scale : r*L = u*(m*d)
  room : 2*L ≤ (m-2)*D

variable {m : ℕ} {r s u v d D L : ℤ} {F : LaurentPolyY K}

theorem Window.transverse (h : Window m r s u v d D L)
    (ho : Bound u v D F) :
    Cap r s (d-s) 0 (pderivY F) := by
  apply cap_of_limits h.hr h.hs (dy_limit ho)
  have := h.slope
  linarith

theorem Window.dy_pow (h : Window m r s u v d D L)
    (ho : Bound u v (m*D) F) :
    Cap r s (m*(m*d-s)) (m*(m-1)) ((pderivY F)^m) := by
  apply cap_of_limits h.hr h.hs ((dy_limit ho).pow m)
  linear_combination (m:ℤ)^2*h.slope

theorem Window.quadratic (h : Window m r s u v d D L) {a : ℕ → K}
    {P Q Z : LaurentPolyY K}
    (hp : Bound u v (m*D) P) (hq : Bound u v ((m+1)*D) Q)
    (hz : Bound u v D Z) :
    Cap r s ((m-1)*(m*d-s+d)) (m*(m-1)) (rem2 m a (pderivY P) (pderivY Q) Z) := by
  have hq' : Bound u v (m*D-v+D) (pderivY Q) :=
    (dy_limit hq).weaken (by linarith)
  apply cap_of_limits h.hr h.hs (rem2_bound (dy_limit hp) hq' hz h.hD.le m a)
  linear_combination ((m:ℤ)-1)*(m+1)*h.slope

theorem Window.large (h : Window m r s u v d D L) {w i j : ℤ}
    (hw : (m+1)*(m*d-s) < w) (hi : r*i+s*j = w)
    (hj : (m+1)*(m-1) ≤ j) : (m+1)*(m*D-v) < u*i+v*j := by
  apply lt_of_mul_lt_mul_left _ h.hr.le
  have hx := mul_le_mul_of_nonneg_left hj (sub_pos.mpr h.hs).le
  have hlt := mul_lt_mul_of_pos_left hw h.hu
  linear_combination hx + hlt - u*hi + ((m:ℤ)+1)*m*h.slope

end
end TruthMines.JacobianConsecutive
