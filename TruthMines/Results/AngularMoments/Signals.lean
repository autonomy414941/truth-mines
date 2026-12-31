module

public import TruthMines.Results.AngularMoments.Heights

/-!
# Angular norm of the superposition
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

open TruthMines.FourierCritical.Examples
open TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.SlicingSharpness hiding axis tilt
open Fan (Model signal spacingFactor cost)

variable {d n i j N : ℕ} {a s t u x y r β m q K L B D R C : ℝ}
variable [NeZero d] {U : ℕ → Pair d} {E : ℝ}

/-- Allowance for summing the angular signals. -/
def allowance (d : ℕ) [NeZero d] (r q : ℝ) :=
  multiplier r (ratio d r q) ^ r⁻¹ * Fan.cost d

lemma allowance_pos (A : Setting d r q) : 0 < allowance d r q :=
  mul_pos (Real.rpow_pos_of_pos (multiplier_pos A.low (ratio_lt A)) _) (Fan.cost_pos d)

namespace Annuli

variable (H : Annuli U r q E N)
include H

lemma power_sum (A : Setting d r q) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ g, discrepancy (blend (fun i => (U i).l) q t N)
      (blend (fun i => (U i).r) q t N) g ^ r ∂orthHaar d) ≤
      t^r * (multiplier r (ratio d r q) * (N * (Fan.cost d*E)^r)) := by
  let _ := blend_prob (fun i => (U i).l) N H.q_pos ht
  let _ := blend_prob (fun i => (U i).r) N H.q_pos ht
  refine sum_signals (F := response U q) (blend_inside H.left).first (blend_inside H.right).first A.low ht.1
    (ratio_lt A) H.height_pos (fun i => (H.falling i).le) ?_ ?_ (fun _ hi => H.maximum hi)
    (fun _ hi => H.weighted A hi) (H.blend_signal ht.1)
  · intro i hi g
    exact mul_nonneg (mul_pos (mass_pos_of_pos H.q_pos i) (radius_pos' i)).le
      ((H.model i hi).nn g)
  intro i hi
  exact (H.model i hi).integrable.const_mul _

lemma mixed_bound (A : Setting d r q) (ht : t ∈ Icc (0:ℝ) 1) :
    mixed (blend (fun i => (U i).l) q t N) (blend (fun i => (U i).r) q t N) r ≤
      t * allowance d r q * E * (N:ℝ)^r⁻¹ := by
  let _ := blend_prob (fun i => (U i).l) N H.q_pos ht
  let _ := blend_prob (fun i => (U i).r) N H.q_pos ht
  have hc := Fan.cost_pos d
  have he := H.pos
  have hp := A.rp
  have hm := multiplier_pos A.low (ratio_lt A)
  have ht' := ht.1
  unfold mixed
  refine (Real.rpow_le_rpow (integral_nonneg (fun g => Real.rpow_nonneg
    (disc_nn (blend_inside H.left).first (blend_inside H.right).first g) r))
      (H.power_sum A ht) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_rpow_inv ht' hp.ne',
    Real.mul_rpow hm.le (by positivity),Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_rpow_inv (mul_pos hc he).le hp.ne',allowance]
  ring

end Annuli

end TruthMines.AngularMoments
