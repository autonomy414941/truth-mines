module

public import TruthMines.Results.VacuumHarmonicContinuation.CubicSpatial
public import TruthMines.Results.VacuumHarmonicContinuation.PastSixth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Homogeneous Young inequalities for the three divergences -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

theorem quad_mix {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*x^2*y ≤ 2*x^3 + y^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-y))
    (show 0 ≤ 2*x+y by positivity)]

theorem mix_cubic {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2*y ≤ x^3 + y^3 := by
  linarith only [quad_mix hx hy,pow_nonneg hx 3,pow_nonneg hy 3]

theorem mix_small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2*y ≤ x^3/4 + 3*y^3 := by
  linarith only [quad_mix hx (show 0 ≤ 3*y by positivity),pow_nonneg hx 3]

def traceK (k : ℝ) := 4 * (9+8*k)^3

theorem scalar_absorb {w d t z a k q m s : ℝ}
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hz : 0 ≤ z) (hk : 0 ≤ k) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (ha : a ≤ s) (hq : q ≤ m+z*s)
    (hd : |d + 2*w*t^3| ≤ w*t^2*(9*z*a+8*k*q)) :
    d + w*t^3 ≤ traceK k * (w * (m^3+(z*s)^3)) := by
  have hx : 0 ≤ z*s := by positivity
  have he : 9*z*a + 8*k*q ≤ (9+8*k)*(m+z*s) := by
    linarith only [hm,mul_le_mul_of_nonneg_left ha hz,mul_le_mul_of_nonneg_left hq hk]
  have h1 := ((le_abs_self _).trans hd).trans
    (mul_le_mul_of_nonneg_left he (show 0 ≤ w*t^2 by positivity))
  have h2 := mul_le_mul_of_nonneg_left (mix_cubic ht
    (show 0 ≤ (9+8*k)*(m+z*s) by positivity)) hw
  have h3 := mul_le_mul_of_nonneg_left (Past.cubic_add hm hx)
    (show 0 ≤ w*(9+8*k)^3 by positivity)
  unfold traceK
  linarith only [h1,h2,h3]

def traceCoeff : ℝ := 24 * (5184:ℝ)^3
def tensorK (k : ℝ) := 96 * (96+56*k)^3 + traceCoeff * traceK k

theorem tensor_absorb {w d e u z x a k q m s : ℝ}
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hz : 0 ≤ z) (hk : 0 ≤ k) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hx : x ≤ s) (hq : q ≤ m+z*s)
    (hd : |d - w*ratioSq x u^3| ≤ w*ratioSq x u^2*(96*z*x+72*u*a*x+56*k*q))
    (he : e + w*ratioSq a u^3 ≤ traceK k * (w*(m^3+(z*s)^3))) :
    w*ratioSq x u^3 ≤ 2*d - traceCoeff * e + tensorK k * (w*(m^3+(z*s)^3)) := by
  let b := ratioSq x u
  let t := ratioSq a u
  let v := (96+56*k)*(m+z*s)
  have ht : 0 ≤ t := mul_nonneg hu (sq_nonneg _)
  have hb : 0 ≤ b := mul_nonneg hu (sq_nonneg _)
  have hv : 0 ≤ v := by unfold v; positivity
  have hh : 72*u*a*x ≤ b/4 + 5184*t := by
    unfold b t ratioSq
    linarith only [mul_nonneg hu (sq_nonneg (x-144*a))]
  have hi : 96*z*x + 72*u*a*x + 56*k*q ≤ b/4 + (v+5184*t) := by
    unfold v
    linarith only [hm,hh,mul_le_mul_of_nonneg_left hx hz,mul_le_mul_of_nonneg_left hq hk]
  have h1 := ((neg_le_abs _).trans hd).trans
    (mul_le_mul_of_nonneg_left hi (show 0 ≤ w*b^2 by positivity))
  have h2 := mul_le_mul_of_nonneg_left (mix_small hb (show 0 ≤ v+5184*t by positivity)) hw
  have h3 := mul_le_mul_of_nonneg_left (Past.cubic_add hv
    (show 0 ≤ 5184*t by positivity)) hw
  have h4 : w*b^3 ≤ 2*d + 24*w*v^3 + traceCoeff*(w*t^3) := by
    change -(d-w*b^3) ≤ w*b^2*(b/4+(v+5184*t)) at h1
    unfold traceCoeff
    linarith only [h1,h2,h3]
  have h5 := mul_le_mul_of_nonneg_left (Past.cubic_add hm (mul_nonneg hz hs))
    (show 0 ≤ w*(96+56*k)^3 by positivity)
  have h6 := mul_le_mul_of_nonneg_left he (show 0 ≤ traceCoeff by unfold traceCoeff; positivity)
  unfold tensorK
  unfold b v t at h4
  linarith only [h4,h5,h6]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
