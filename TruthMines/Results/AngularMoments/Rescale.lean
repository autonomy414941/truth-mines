module

public import TruthMines.Results.AngularMoments.Charge

/-!
# Pay the variable-radius estimates with the summed angular costs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

variable {d n i j N : ℕ} {a s t u x y r β m q K H L B D R C : ℝ}
variable [NeZero d] {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {u v : Orth d → ℝ} {f : Test d}

omit [NeZero d] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma absorb (hD : 0 < D) (x : ℝ) : x ≤ D + x^2/D := by
  rw [add_comm D,← sub_le_iff_le_add,le_div_iff₀ hD]
  nlinarith [sq_nonneg (D-x)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma payment (A : Setting d r q) (hD : 0 < D) (i : ℕ) :
    let t := scale (i+1)
    let R := t^windowPower d r q
    let β := speed d r q
    (R/t)^((d:ℝ)-1) / t * (∫ g, upperPart μ ν D β i g ∂orthHaar d) +
        (R/t)^loss d / t * √(∫ g, lowerPart μ ν D β i g ^ 2 ∂orthHaar d) ≤
      (D + charge μ ν D β r i) / t^critical d r q := by
  intro t R β
  have ht := scale_pos (i+1)
  have he : 0 < t := ht
  have hr : 0 < R := by unfold R; positivity
  have hq : t^critical d r q * ((R/t)^loss d / t) *
      √(∫ g, lowerPart μ ν D β i g ^ 2 ∂orthHaar d) = squareCharge μ ν D β r i := by
    rw [squareCharge,← A.quadratic ht,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rw [le_div_iff₀' (by positivity),mul_add,← mul_assoc,← mul_assoc, A.linear ht,hq,charge]
  exact (add_le_add le_rfl (absorb hD _)).trans_eq (by unfold linearCharge; ring)

omit [NeZero d] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma combine (hK : 0 < K) (hL : 0 < L) (ht : 0 < t) (hD : 0 < D)
    (hH : 0 < H) (ha : 0 ≤ a) (hb : x ≤ 2*H) (hf : x ≤ K * H / L * ((D+a) / t^s)) :
    x ≤ ((K+2) * min (t^s) (D/L) / t^s + K/L * a / t^s) * H := by
  rcases le_total (t^s) (D/L) with h|h
  · rw [min_eq_left h,mul_div_cancel_right₀ _ (by positivity)]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (by linarith) (by positivity)) hH.le)
  rw [min_eq_right h]
  refine hf.trans ?_
  rw [show K * H / L * ((D+a) / t^s) = (K * (D/L) / t^s + K/L * a / t^s) * H by ring]
  gcongr
  linarith

end TruthMines.AngularMoments
