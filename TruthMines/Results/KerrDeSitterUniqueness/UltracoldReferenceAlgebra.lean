/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The regular polar part of the triple-root throat.
The radial factor degenerates, but the polar polynomial and its
two axis-normalization identities remain nonsingular. -/
@[expose] public noncomputable section
open Real
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison

def t : ℝ := 2*sqrt 3-3
theorem t_rel : t^2+6*t-3=0 := by
  unfold t
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3)]
theorem t_pos : 0<t := by
  unfold t
  have := sq_sqrt (by norm_num : (0:ℝ)≤3)
  nlinarith [sqrt_nonneg (3:ℝ)]
theorem t_lt_one : t<1 := by
  unfold t
  have := sq_sqrt (by norm_num : (0:ℝ)≤3)
  nlinarith [sqrt_nonneg (3:ℝ)]
def B : ℝ:=t^2/3
def A (z:ℝ):ℝ:=(1-z^2)*(1+B*z^2)
def P (z:ℝ):ℝ:=1+t*z^2
def A' (z:ℝ):ℝ:= -2*z*(1+B*z^2)+(1-z^2)*(2*B*z)
def P' (z:ℝ):ℝ:=2*t*z
def A'' (z:ℝ):ℝ:=2*(B-1)-12*B*z^2
def T (z:ℝ):ℝ:=z*(1-t*z^2/3)
def T' (z:ℝ):ℝ:=1-t*z^2
def K (Λ:ℝ):ℝ:=t*(3+t)^2/(Λ*(3-t)^2)
def r2 (Λ:ℝ):ℝ:=t/Λ

theorem B_nn : 0≤B := by unfold B; positivity
theorem P_pos (z:ℝ):0<P z := by unfold P; positivity [t_pos]
theorem K_pos {Λ:ℝ}(hΛ:0<Λ):0<K Λ:=by
  unfold K
  have h:0<3-t:=by linarith [t_lt_one]
  positivity [t_pos]
theorem r2_pos {Λ:ℝ}(hΛ:0<Λ):0<r2 Λ:=div_pos t_pos hΛ

theorem A_second (z:ℝ):A'' z= -4*t*P z:=by
  unfold A'' P B
  linear_combination (2/3)*t_rel
theorem primitive_identity (z:ℝ):T' z*P z-T z*P' z=A z:=by
  unfold T' T P P' A B
  linear_combination (-z^2/3)*t_rel
theorem euler_identity (z:ℝ):
    2*t*(P z)^3 + (A' z*P' z+2*t*A z)*P z-A z*(P' z)^2=4*t*A z:=by
  unfold A A' P P' B
  linear_combination (2*t*z^2*(t*z^2+1)/3)*t_rel

theorem k_identity (z:ℝ):
    -2*A' z*P' z*P z+A z*(P' z)^2+4*t*A z=4*t*(P z)^3:=by
  unfold A A' P P' B
  linear_combination (-4*t*z^2*(t*z^2+1)/3)*t_rel

theorem endpoint_spin {Λ:ℝ}(hΛ:0<Λ):
    2*K Λ*(1-t/3)/(1+t)=1/Λ:=by
  unfold K
  have h1:0<1+t:=by linarith [t_pos]
  have h3:0<3-t:=by linarith [t_lt_one]
  field_simp [hΛ.ne',h1.ne',h3.ne']
  linear_combination (2*t+3)*t_rel

theorem axis_scale_sq {Λ:ℝ}(hΛ:0<Λ):
    K Λ*(1+B)^2=r2 Λ*(1+t)^2:=by
  unfold K r2 B
  have h3:0<3-t:=by linarith [t_lt_one]
  field_simp [hΛ.ne',h3.ne']
  linear_combination (t^2*(t^3+9*t+18))*t_rel

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
