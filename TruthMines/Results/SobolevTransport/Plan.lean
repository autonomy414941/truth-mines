module

public import TruthMines.Results.SobolevTransport.Sum
public import TruthMines.Results.SobolevTransport.Control

/-!
# A single plan from the stopped quadratic budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (total total_pos)
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.WeightedFourier

variable {d k : ℕ} [NeZero d] {h p a b D F B K : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {W : WeightedFourier.Profile}

def planFactor (p a K : ℝ) :=
  powerFactor p * (6 * total p + K * (4 + total a)) + (2:ℝ)^p * 4

lemma planFactor_pos (hp : 0 < p) (ha : 0 < a) (hK : 0 < K) : 0 < planFactor p a K := by
  have := powerFactor_pos p
  have := total_pos hp
  have := total_pos ha
  unfold planFactor
  positivity

theorem Budget.plan (C : Budget W b (a/p) D F k) (E : Energy μ ν h D)
    (hp : 1 ≤ p) (hh : 0 < h) (ha : 0 < a) (hm : loss d = a+b)
    (hb : b + h = p) (hD : 0 < D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay h ξ)
    (hμ : W.Fits p μ) (hν : W.Fits p ν) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ p) η ∧
      ∫ z, dist z.1 z.2 ^ p ∂η ≤ planFactor p a (constant d h B) * F := by
  have hp' := zero_lt_one.trans_le hp
  have hk := constant_pos d h hB
  have hc : Controls W μ ν p F k (charge W μ ν h p b a D F (constant d h B) k) :=
    E.controls W k hp' hh ha hm hb C.pos hD hB hK
  have hs := C.scales hp' hμ hν
    (fun _ hx => charge_nn W μ ν h p b a D k C.pos hk hx) hc
  refine C.transfer hp' hμ hν (compact_of_schedule hp hs fun N => allowance_sum ?_)
  exact WeightedFourier.Profile.rate_sum hp' C.pos hμ hν (radius_pos' _) N
    (C.total_charge E hD ha hk (radius_pos' _) N)

end TruthMines.SobolevTransport
