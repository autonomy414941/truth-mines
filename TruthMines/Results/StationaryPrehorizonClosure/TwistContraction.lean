module

public import TruthMines.Results.StationaryPrehorizonClosure.StationaryFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

open TruthMines.DegenerateErgoregionKillingExtension
  (leviCivita4 twistDualVec4 covDerivCovec4 covectorLower4 twistOneForm4)

/-! # Direct twist contraction in a horizontal basis -/

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4}
namespace Stationary
variable (h : Stationary g U)

include h

theorem curl0 (hp : p ∈ U) (j : Ix) : curl g 0 j p = -Xd g j p := by
  unfold curl
  rw [h.tconst hp, zero_sub]
  rfl

set_option maxHeartbeats 500000 in
theorem dual0_raw (hp : p ∈ U) :
    dual g p 0 =
      α g 1 p * curl g 2 3 p - α g 2 p * curl g 1 3 p + α g 3 p * curl g 1 2 p := by
  unfold dual twistDualVec4
  simp only [lower, ← h.curl_eq hp]
  norm_num [Fin.sum_univ_four, leviCivita4]
  ring

set_option maxHeartbeats 500000 in
theorem dual1_raw (hp : p ∈ U) :
    dual g p 1 =
      -α g 0 p * curl g 2 3 p + α g 2 p * curl g 0 3 p - α g 3 p * curl g 0 2 p := by
  unfold dual twistDualVec4
  simp only [lower, ← h.curl_eq hp]
  norm_num [Fin.sum_univ_four, leviCivita4]
  ring

set_option maxHeartbeats 500000 in
theorem dual2_raw (hp : p ∈ U) :
    dual g p 2 =
      α g 0 p * curl g 1 3 p - α g 1 p * curl g 0 3 p + α g 3 p * curl g 0 1 p := by
  unfold dual twistDualVec4
  simp only [lower, ← h.curl_eq hp]
  norm_num [Fin.sum_univ_four, leviCivita4]
  ring

set_option maxHeartbeats 500000 in
theorem dual3_raw (hp : p ∈ U) :
    dual g p 3 =
      -α g 0 p * curl g 1 2 p + α g 1 p * curl g 0 2 p - α g 2 p * curl g 0 1 p := by
  unfold dual twistDualVec4
  simp only [lower, ← h.curl_eq hp]
  norm_num [Fin.sum_univ_four, leviCivita4]
  ring

theorem dual0 (hr : Regular g U p) :
    dual g p 0 = c g p * twistScreen g p := by
  rw [h.dual0_raw hr.mem]
  unfold twistScreen Q
  have h1 := A_mul hr.trans 1
  have h2 := A_mul hr.trans 2
  change _ - _ + c g p * _ = _
  linear_combination (curl g 2 3 p) * h1 - (curl g 1 3 p) * h2

theorem dual1 (hr : Regular g U p) :
    dual g p 1 = -X g p * Q g 2 p + c g p * u g 2 p := by
  rw [h.dual1_raw hr.mem, h.curl0 hr.mem, h.curl0 hr.mem]
  unfold u horiz Q
  change -X g p * _ + _ - c g p * _ = _
  linear_combination -(Xd g 3 p) * A_mul hr.trans 2

theorem dual2 (hr : Regular g U p) :
    dual g p 2 = X g p * Q g 1 p - c g p * u g 1 p := by
  rw [h.dual2_raw hr.mem, h.curl0 hr.mem, h.curl0 hr.mem]
  unfold u horiz Q
  change X g p * _ - _ + c g p * _ = _
  linear_combination (Xd g 3 p) * A_mul hr.trans 1

theorem dual3 (hr : Regular g U p) :
    dual g p 3 = A g 1 p * dual g p 1 + A g 2 p * dual g p 2 -
      X g p * twistScreen g p := by
  rw [h.dual3_raw hr.mem, h.curl0 hr.mem, h.curl0 hr.mem, h.dual1 hr, h.dual2 hr]
  unfold twistScreen u horiz
  change -X g p * _ + _ - _ = _
  linear_combination -(Xd g 2 p) * A_mul hr.trans 1 + (Xd g 1 p) * A_mul hr.trans 2


theorem tw_lower (hr : Regular g U p) (i : Ix) :
    density g p * tw g i p =
    -α g i p * c g p * twistScreen g p -
      (g p i 1 + A g 1 p * g p i 3) * dual g p 1 -
      (g p i 2 + A g 2 p * g p i 3) * dual g p 2 +
      g p i 3 * X g p * twistScreen g p := by
  have he : density g p * tw g i p = -∑ j, g p i j * dual g p j := by
    change density g p * (-(density g p)⁻¹ * _) = _
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ (h.density_pos hr.mem).ne', neg_one_mul]
    rfl
  rw [he, Fin.sum_univ_four, h.dual0 hr, h.dual3 hr]
  unfold α
  ring

theorem tw_screen (hr : Regular g U p) (i : Ix) :
    density g p * horiz g i (tw g) p =
    G g i 1 p * (X g p * Q g 2 p - c g p * u g 2 p) +
    G g i 2 p * (c g p * u g 1 p - X g p * Q g 1 p) +
    mixed g i p * X g p * twistScreen g p := by
  unfold horiz
  rw [mul_add, mul_left_comm _ (A g i p), h.tw_lower hr i, h.tw_lower hr 3,
    h.dual1 hr, h.dual2 hr]
  unfold G mixed
  change _ + A g i p * (-c g p * _ * _ - _ - _ + _) = _
  linear_combination -(c g p * twistScreen g p) * A_mul hr.trans i

theorem tw_vertical (hr : Regular g U p) :
    density g p * tw g 3 p =
    -(c g p ^ 2 - X g p * g p 3 3) * twistScreen g p +
    mixed g 1 p * (X g p * Q g 2 p - c g p * u g 2 p) +
    mixed g 2 p * (c g p * u g 1 p - X g p * Q g 1 p) := by
  rw [h.tw_lower hr 3, h.dual1 hr, h.dual2 hr, h.sym hr.mem 3 1, h.sym hr.mem 3 2]
  unfold mixed c
  ring

theorem density_sq (hr : Regular g U p) :
    density g p ^ 2 = (c g p * area g p) ^ 2 - X g p * spatialDet g p := by
  unfold density area
  rw [Real.sq_sqrt (neg_pos.mpr (h.vacuum.lorentzian p hr.mem).det_neg).le,
    h.det_eq hr.mem hr.trans, mul_pow, Real.sq_sqrt hr.det.le]
  ring

end Stationary
end TruthMines.Results.StationaryPrehorizonClosure

