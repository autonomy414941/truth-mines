module
public import TruthMines.Results.MyersPerryRigidity.SpatialQuotient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounded tensors with strictly damped Lie derivative on a complete flow. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open LC Surface
namespace Tube.Affine
theorem damped {c C : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (-c * f t) t) (hb : ∀ t, |f t| ≤ C) : f 0 = 0 := by
  let g := fun t => Real.exp (c * t) * f t
  have hg (t) : HasDerivAt g 0 t := by
    have hf := ((((hasDerivAt_id' t).const_mul c).exp).mul (hd t))
    exact hf.congr_deriv (by ring)
  have he (t : ℝ) : Real.exp (c*t) * f t = f 0 := by
    have h := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
    simpa only [g,mul_zero,Real.exp_zero,one_mul] using h
  by_contra hn
  have hp := abs_pos.mpr hn
  let r := |f 0| / (|C|+1)
  have hr : 0 < r := div_pos hp (by positivity)
  let s := Real.log r / c
  have hs : Real.exp (c*s) = r := by
    rw [show c*s = Real.log r from (mul_comm _ _).trans (div_mul_cancel₀ _ hc.ne'),Real.exp_log hr]
  have hh := congrArg abs (he s)
  rw [hs,abs_mul,abs_of_pos hr] at hh
  have he' : |f 0| = r * (|C|+1) := (div_mul_cancel₀ _ (by positivity : |C|+1 ≠ 0)).symm
  exact (ne_of_lt (mul_lt_mul_of_pos_left ((hb s).trans_lt
    ((le_abs_self C).trans_lt (lt_add_one _))) hr)) (hh.trans he')

theorem tangent_congr (m : Sym2Field5) {X Y : VecField5} {x : Vec5} (hx : x ∈ horizon)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (he : EqOn X Y horizon)
    {u v : Vec5} (hu : fderiv ℝ radius x u = 0) (hv : fderiv ℝ radius x v = 0) :
    bilinForm5 (lie m X x) u v = bilinForm5 (lie m Y x) u v := by
  rw [lie_apply,lie_apply,Flow.contract m hX,Flow.contract m hY,he hx,
    congr_tangent hx hX hY he hu,congr_tangent hx hX hY he hv]

theorem tensor_rate {X : VecField5} {U W : Set Vec5} {F : ℝ → VecField5}
    (d : Flow.Solves X U F) {H : Sym2Field5}
    (ho : IsOpen W) (h : Palatini.Smooth2 W H) {x : Vec5} (hx : x ∈ U) (t : ℝ)
    (hm : F t x ∈ W) (u v : Vec5) :
    HasDerivAt (fun s => bilinForm5 (H (F s x)) (fderiv ℝ (F s) x u) (fderiv ℝ (F s) x v))
      (bilinForm5 (lie H X (F t x)) (fderiv ℝ (F t) x u) (fderiv ℝ (F t) x v)) t := by
  rw [lie_apply,Flow.contract H (regular d.openSet (d.maps t hx) d.smooth)]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hg := (regular ho hm (h i j)).hasFDerivAt.comp_hasDerivAt t (d.ode x hx t)
  exact (hg.mul (d.column hx t u i)).mul (d.column hx t v j)

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
