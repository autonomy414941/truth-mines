module

public import TruthMines.Results.AngularMoments.Prices

/-!
# Strong critical moment bound for unbounded laws with mixed sliced input
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

variable {d n i j N : ℕ} {a s t u x y r β m q K H L B D R C : ℝ}

/-- For a fixed dimension, angular order and tail order, the bound is
uniform over the whole moment range from one up to log(1/D). At the
top of this range weak tails alone suffice. -/
theorem upper [NeZero d] (A : Setting d r q) :
    let s := critical d r q
    ∃ C : ℝ, 0 < C ∧
    ∀ {D B : ℝ}, Regime D B →
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Available μ q D B → Available ν q D B → mixed μ ν r ≤ target r D →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ s) η ∧
      ∫ z, dist z.1 z.2 ^ s ∂η ≤ C * FourierCritical.rate (spatial d r) q D B := by
  intro s
  have hs := zero_lt_one.trans A.critical_gt
  obtain ⟨K,Q⟩ := local_estimate d A.dim.le
  have hf : 0 < factor d r q K :=
    add_pos (sumFactor_pos _ _ Q.pos) (mul_pos Q.pos (price_pos A.speed_pos A.low A.high))
  refine ⟨powerFactor s * factor d r q K + tailFactor s q,
    add_pos (mul_pos (powerFactor_pos s) hf) (tailFactor_pos hs A.critical_lt),?_⟩
  intro D B h μ ν _ _ hμ hν hm
  let L := splitAt 1 q D B
  have hL : 0 < L := h.split_pos 1 q
  obtain ⟨γ,hγ,hl,hr,he⟩ := (bills A Q hL h.pos (hμ.tail.first A.tail)
    (hν.tail.first A.tail)).plan A.critical_gt.le (total_bill A Q.pos h hμ hν hm)
  rw [← mul_assoc] at he
  refine ⟨_,lift_prob ..,lift_left μ ν L γ hl,lift_right μ ν L γ hr,?_⟩
  rw [← h.optimized A.scaling]
  exact paid hs A.critical_lt hL h.one hμ.tail hν.tail hl hr he

end TruthMines.AngularMoments
