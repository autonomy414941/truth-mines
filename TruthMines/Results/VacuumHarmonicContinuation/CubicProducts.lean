module

public import TruthMines.Results.VacuumHarmonicContinuation.YoungProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the regularized cubic error -/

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

def cubicTerm (e k : ℝ) := 2*e*(4+4*k)
def cubicK (e k : ℝ) := 24*(1+cubicTerm e k ^ 3) + 4*e

theorem cubic_absorb {w m e k x f d s l : ℝ}
    (hw : 0 ≤ w) (hm : 1 ≤ m) (he : 0 ≤ e) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hr : m^2 ≤ 1 + 2*e*(f^2+x^2))
    (hd : |d-w*m*f^2| ≤ w*m*s*(4*k*l) + w*m^2*((3+4*k)*x)) :
    w*m^3 ≤ 4*e*d + 16*e*k * (w*s*m*l) + cubicK e k * (w*(1+x^3)) := by
  have h0 : 0 ≤ m := zero_le_one.trans hm
  have h1 := mul_le_mul_of_nonneg_left hr (mul_nonneg hw h0)
  have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hd) he
  have hm2 : m ≤ m^2 := by nlinarith only [hm]
  have hu : m*x^2 ≤ m^2*x + x^3 := by
    linarith only [mul_nonneg hx (sq_nonneg (m-x)),pow_nonneg hx 3,mul_nonneg hx (sq_nonneg m)]
  have h4 : w*m^3 ≤ 2*e*d+8*e*k*(w*s*m*l)+w*m^2*(1+cubicTerm e k*x)+2*e*w*x^3 := by
    unfold cubicTerm
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hm2 hw,
      mul_le_mul_of_nonneg_left hu (mul_nonneg he hw)]
  have hc : 0 ≤ cubicTerm e k := by unfold cubicTerm; positivity
  have h5 := mul_le_mul_of_nonneg_left (mix_small h0
    (show 0 ≤ 1+cubicTerm e k*x by positivity)) hw
  have h6 := mul_le_mul_of_nonneg_left (Past.cubic_add zero_le_one
    (show 0 ≤ cubicTerm e k*x by positivity)) hw
  have h7 := mul_nonneg hw (add_nonneg
    (mul_nonneg (pow_nonneg hc 3) zero_le_one) (pow_nonneg hx 3))
  unfold cubicK
  linarith only [h4,h5,h6,h7,mul_nonneg he hw,mul_nonneg hw (pow_nonneg h0 3)]

theorem ratio_est {a y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u)
    (he : u*y ≤ 8) : ratioSq (a+y^2) u ^ 3 ≤ 32 * (ratioSq a u ^ 3 + 512*y^9) := by
  have hx : ratioSq (a+y^2) u ≤ 2 * (ratioSq a u + 8*y^3) := by
    unfold ratioSq
    linarith only [mul_nonneg hu (sq_nonneg (a-y^2)),
      mul_le_mul_of_nonneg_right he (pow_nonneg hy 3)]
  have h1 := pow_le_pow_left₀ (mul_nonneg hu (sq_nonneg _)) hx 3
  have h2 := Past.cubic_add (show 0 ≤ ratioSq a u from mul_nonneg hu (sq_nonneg _))
    (show 0 ≤ 8*y^3 by positivity)
  unfold ratioSq at *
  linarith only [h1,h2]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
