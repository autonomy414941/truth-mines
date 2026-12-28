module

public import TruthMines.Results.VacuumPastContinuation.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Directional bound for the derivative of the squared optical speed -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

def charge (K : ℝ) := K * (K^4 + K^4 * K^2)

theorem quotient_bound {K A N D B C r : ℝ}
    (hk : 1 ≤ K) (ha : 0 ≤ A) (hr : 0 ≤ r)
    (hd : 0 < D) (hl : 1 ≤ K * D) (hn : |N| ≤ K^3)
    (hb : |B| ≤ K^4 * A * r) (hc : |C| ≤ K^2 * A * r) :
    |(B*D - N*C) / D^2| ≤ charge K * A * r := by
  have hp := zero_lt_one.trans_le hk
  have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ K^3 by positivity)
  have he : |N| ≤ K^4 * D := hn.trans (by nlinarith only [hm])
  rw [abs_div,abs_of_nonneg (sq_nonneg D),div_le_iff₀ (sq_pos_of_pos hd)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hd]
  refine (add_le_add (mul_le_mul_of_nonneg_right hb hd.le)
    (mul_le_mul he hc (abs_nonneg _) (by positivity))).trans ?_
  have hu := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (K^4 + K^4*K^2) * A * r * D by positivity)
  unfold charge
  nlinarith only [hu]

def opticalRate (g : Tensor) (q u : V) (v : Space) :=
  let n := lengthSq (g q) v
  let d := -g q 0 0
  let b := rate g q u (event 0 v)
  let e := -rate g q u (event 1 0)
  (b*d-n*e)/d^2

theorem opticalRate_bound {g : Tensor} {q : V} {K A : ℝ} (hk : 1 ≤ K)
    (hq : Block (g q)) (hp : Pinch (g q) K) (hA : 0 ≤ A) (hv : variationLe g q A)
    (u : V) {v : Space} (he : ‖v‖ ≤ K) :
    |opticalRate g q u v| ≤ charge K * A * ‖u‖ := by
  have hn := zero_lt_one.trans_le hk
  have hs := pow_le_pow_left₀ (norm_nonneg v) he 2
  apply quotient_bound hk hA (norm_nonneg u) hq.time (hp.clock hq).1
  · rw [abs_of_nonneg (hq.nonneg v)]
    exact (hp.spatial v).2.trans ((mul_le_mul_of_nonneg_left hs hn.le).trans
      (le_of_eq (by ring)))
  · refine (raw hk hq hp hA hv u (event 0 v)).trans ?_
    rw [norm_event,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ K^2 * A * ‖u‖)).trans
      (le_of_eq (by ring))
  rw [abs_neg]
  simpa [norm_event] using raw hk hq hp hA hv u (event 1 0)

end Geometry

end TruthMines.Results.VacuumPastContinuation
