module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicLength
import Mathlib.Tactic

/-! # The upper half-plane exponential from the physical initial velocities

In upper half-plane coordinates (log X,Y), the affine-time geodesic
satisfies u'' = −exp(−2u)(Y')² and Y'' = 2u'Y'. The following formulas
give global trajectories for every pair of real initial components.
-/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial
variable (k r b : ℝ)
def den (t : ℝ) := evenFlow k t - r * oddFlow k t
def num (t : ℝ) := b * oddFlow k t
def denRate (t : ℝ) := k * oddFlow k t - r * evenFlow k t

theorem den_positive {k r b : ℝ} (h : r^2+b^2=k) (t : ℝ) : 0 < den k r t := by
  have hk : 0 ≤ k := by nlinarith [sq_nonneg r,sq_nonneg b]
  obtain ⟨hp,hi⟩ := flow_norm hk t
  have id : (evenFlow k t)^2-(r*oddFlow k t)^2 = 1+(b*oddFlow k t)^2 := by
    linear_combination hi-(oddFlow k t)^2*h
  unfold den
  by_contra! hc
  have hh : evenFlow k t ≤ r*oddFlow k t := by linarith
  nlinarith [sq_nonneg (b*oddFlow k t),mul_self_le_mul_self hp.le hh]

theorem den_hasDerivAt {k : ℝ} (hk : 0 ≤ k) (r t : ℝ) :
    HasDerivAt (den k r) (denRate k r t) t :=
  (flow_derivatives hk t).1.sub ((flow_derivatives hk t).2.const_mul r)

theorem num_hasDerivAt {k : ℝ} (hk : 0 ≤ k) (b t : ℝ) :
    HasDerivAt (num k b) (b * evenFlow k t) t :=
  (flow_derivatives hk t).2.const_mul b

theorem denRate_hasDerivAt {k : ℝ} (hk : 0 ≤ k) (r t : ℝ) :
    HasDerivAt (denRate k r) (k * den k r t) t := by
  have H := ((flow_derivatives hk t).2.const_mul k).sub ((flow_derivatives hk t).1.const_mul r)
  convert H using 1 <;> first | rfl | (unfold den; ring)

theorem wronskian {k : ℝ} (hk : 0 ≤ k) (r b t : ℝ) :
    b*evenFlow k t*den k r t - num k b t*denRate k r t = b := by
  unfold den num denRate
  linear_combination b*(flow_norm hk t).2

theorem energy {k r b : ℝ} (h : r^2+b^2=k) (t : ℝ) :
    (denRate k r t)^2+b^2 = k*(den k r t)^2 := by
  have hk : 0 ≤ k := by nlinarith [sq_nonneg r,sq_nonneg b]
  unfold denRate den
  linear_combination -(b^2)*(flow_norm hk t).2+((evenFlow k t)^2-k*(oddFlow k t)^2)*h

def pathU (u0 k r t : ℝ) := u0 - log (den k r t)
def pathY (u0 y0 k r b t : ℝ) := y0 + exp u0 * (num k b t/den k r t)

theorem pathU_deriv {k r b : ℝ} (h : r^2+b^2=k) (u0 t : ℝ) :
    HasDerivAt (pathU u0 k r) (-(denRate k r t) / den k r t) t := by
  have hk : 0 ≤ k := by nlinarith [sq_nonneg r,sq_nonneg b]
  convert (hasDerivAt_const t u0).sub ((den_hasDerivAt hk r t).log (den_positive h t).ne') using 1 <;> first | rfl | ring

theorem pathY_deriv {k r b : ℝ} (h : r^2+b^2=k) (u0 y0 t : ℝ) :
    HasDerivAt (pathY u0 y0 k r b) (exp u0*b / (den k r t)^2) t := by
  have hk : 0 ≤ k := by nlinarith [sq_nonneg r,sq_nonneg b]
  have d := (num_hasDerivAt hk b t).div (den_hasDerivAt hk r t) (den_positive h t).ne'
  convert (hasDerivAt_const t y0).add (d.const_mul (exp u0)) using 1 <;> first | rfl | (rw [wronskian hk r b t]; ring)

theorem path_ode {k r b : ℝ} (h : r^2+b^2=k) (u0 y0 t : ℝ) :
    HasDerivAt (deriv (pathU u0 k r))
      (-exp (-2*pathU u0 k r t)*(deriv (pathY u0 y0 k r b) t)^2) t ∧
    HasDerivAt (deriv (pathY u0 y0 k r b))
      (2*(deriv (pathU u0 k r) t*deriv (pathY u0 y0 k r b) t)) t := by
  have hk : 0 ≤ k := by nlinarith [sq_nonneg r,sq_nonneg b]
  have d := den_hasDerivAt hk r t
  have dr := denRate_hasDerivAt hk r t
  have nz := (den_positive h t).ne'
  have de : deriv (pathU u0 k r) = fun s => -(denRate k r s)/den k r s :=
    funext fun s => (pathU_deriv h u0 s).deriv
  have dy : deriv (pathY u0 y0 k r b) = fun s => exp u0*b/(den k r s)^2 :=
    funext fun s => (pathY_deriv h u0 y0 s).deriv
  rw [de,dy]
  have ex : exp (-2*pathU u0 k r t) = (den k r t)^2 / (exp u0)^2 := by
    rw [pathU,show -2*(u0-log (den k r t)) = (log (den k r t)+log (den k r t))-(u0+u0) by ring,
      exp_sub,exp_add,exp_add,exp_log (den_positive h t)]
    ring
  rw [ex]
  constructor
  · convert dr.neg.div d nz using 1
    simp only [Pi.neg_apply] at *
    field_simp [nz,(exp_pos u0).ne']
    nlinarith [energy h t]
  · convert (hasDerivAt_const t (exp u0*b)).div (d.pow 2) (pow_ne_zero 2 nz) using 1
    simp only [Pi.pow_apply]
    field_simp [nz]
    ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial
