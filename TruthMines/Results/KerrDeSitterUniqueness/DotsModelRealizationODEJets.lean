/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Differentiated isothermal coordinate ODEs

The second derivatives on the open rectangle follow by
differentiating the already proved squared speed identities and
cancelling the strictly nonzero actual interior speed. No
second-order ODE is assumed. -/

@[expose] public noncomputable section
open Set Real
open scoped ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

namespace Polar
variable {l a : ℝ} (C : PolarClock l a)

theorem u_rate_neg (hl : 0≤l) {y : ℝ} (hy : y∈Ioo 0 π) : deriv (u C) y<0 := by
  rw [(u_rate C y).deriv]
  have hs : 0<signedSin C y := by
    have h := (clockAngle_mem C y).2 hy
    exact sin_pos_of_pos_of_lt_pi h.1 h.2
  exact neg_neg_of_pos (mul_pos (mul_pos (clockScale_pos C) hs) (sqrt_pos.mpr (δ_pos C hl y)))

theorem u_rate_second (hl : 0≤l) {y : ℝ} (hy : y∈Ioo 0 π) :
    deriv (deriv (u C)) y = clockScale C^2 *
      (-(u C y)*δ C y+l*a^2*(u C y)*(1-(u C y)^2)) := by
  have hs := u_smooth C hl
  have h : HasDerivAt (deriv (u C)) (deriv (deriv (u C)) y) y :=
    ((hs.of_le (by simp : (2:ℕ∞ω)≤∞)).differentiable_deriv_two y).hasDerivAt
  have L := h.pow 2
  have E : (fun z=>deriv (u C) z^2) = fun z=>clockScale C^2*(1-(u C z)^2)*δ C z :=
    funext (u_rate_sq C hl)
  change HasDerivAt (fun z=>deriv (u C) z^2) _ y at L
  rw [E] at L
  have U := ((hs.differentiable (by simp) y).hasDerivAt)
  have HR := ((((U.pow 2).const_sub 1).const_mul (clockScale C^2)).mul
    (((U.pow 2).const_mul (l*a^2)).const_add 1))
  change HasDerivAt (fun z=>clockScale C^2*(1-(u C z)^2)*δ C z) _ y at HR
  have he := L.unique HR
  norm_num at he
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) (u_rate_neg C hl hy).ne)
  unfold δ
  linear_combination he

end Polar

namespace Radial
variable (P : SubextremalKerrDeSitterParams) (C : RadialClock P)

theorem r_rate_pos {x : ℝ} (hx : x∈Ioo 0 π) : 0<deriv (r P C) x := by
  rw [(r_rate P C x).deriv]; exact mul_pos (clockScale_pos C) (root_pos P C hx)

theorem r_rate_second {x : ℝ} (hx : x∈Ioo 0 π) :
    deriv (deriv (r P C)) x = clockScale C^2*
      (r P C x*(1-(P.Λ/3)*(2*(r P C x)^2+P.a^2))-P.M) := by
  have hs := r_smooth P C
  have h : HasDerivAt (deriv (r P C)) (deriv (deriv (r P C)) x) x :=
    ((hs.of_le (by simp : (2:ℕ∞ω)≤∞)).differentiable_deriv_two x).hasDerivAt
  have L := h.pow 2
  have E : (fun z=>deriv (r P C) z^2)=fun z=>clockScale C^2*kdsDeltaRScalar P.Λ P.M P.a (r P C z) :=
    funext (r_rate_sq P C)
  change HasDerivAt (fun z=>deriv (r P C) z^2) _ x at L
  rw [E] at L
  have D := (hs.differentiable (by simp) x).hasDerivAt
  have HR := ((((D.pow 2).add_const (P.a^2)).mul (((D.pow 2).const_mul (P.Λ/3)).const_sub 1)).sub
    (D.const_mul (2*P.M))).const_mul (clockScale C^2)
  change HasDerivAt (fun z=>clockScale C^2*kdsDeltaRScalar P.Λ P.M P.a (r P C z)) _ x at HR
  have he := L.unique HR
  norm_num at he
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) (r_rate_pos P C hx).ne')
  linear_combination he

end Radial
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
