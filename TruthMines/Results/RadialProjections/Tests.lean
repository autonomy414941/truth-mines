module

public import TruthMines.Results.RadialProjections.Pullback

/-!
# Zolotarev tests from angular data
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)} {W : Profile}
    {f χ : Space d → ℝ} {M r L : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable [NeZero d]

theorem all_tests (hp : 0 < p) (hμ : W.Fits p μ) (hν : W.Fits p ν) (hD : 0 < D)
    (h : Angular μ ν p D) (hf : Smooth f p L) :
    Integrable f μ ∧ Integrable f ν ∧
    |gap μ ν f| ≤ Zolotarev.absolute^p * L / p.factorial *
      W.modulus (loss d / p) (p.factorial * D) := by
  have ha : Budget W p μ := ⟨hμ.1,by linarith [hμ.2]⟩
  have hb : Budget W p ν := ⟨hν.1,by linarith [hν.2]⟩
  obtain ⟨hi,hj,g,hg,he⟩ := anchor_of_cancel (fun _ hn => angular_cancel h ha hb hn)
    ha hb le_rfl hf (fun _ hl hi => (hi.not_ge hl).elim)
  refine ⟨hi,hj,?_⟩
  rw [he]
  exact Zolotarev.weighted hg hp ha hb hD h

def testFactor (d p : ℕ) := Zolotarev.absolute^p * (√d)^p / p.factorial

lemma scaled_test (hp : 0 < p) (ht : 0 < t)
    (hμ : W.Fits p (μ.map (t • ·))) (hν : W.Fits p (ν.map (t • ·))) (hD : 0 < D)
    (h : Angular (μ.map (t • ·)) (ν.map (t • ·)) p D)
    (hz : W.modulus (loss d / p) (p.factorial * D) ≤ A) (hf : Coordinate f p) :
    Integrable f μ ∧ Integrable f ν ∧ |gap μ ν f| ≤ testFactor d p * A / t^p := by
  have := dilation_prob μ t
  have := dilation_prob ν t
  have hf' := scale_smooth hf.smooth ht
  obtain ⟨hi,hj,he⟩ := all_tests hp hμ hν hD h hf'
  refine ⟨?_,?_,?_⟩
  · simpa only [Function.comp_def,inv_smul_smul₀ ht.ne'] using
      hi.comp_aemeasurable (show AEMeasurable (fun x => t • x) μ by fun_prop)
  · simpa only [Function.comp_def,inv_smul_smul₀ ht.ne'] using
      hj.comp_aemeasurable (show AEMeasurable (fun x => t • x) ν by fun_prop)
  have hc := hf'.regular.continuous
  rw [gap,integral_map (by fun_prop) hc.aestronglyMeasurable,
    integral_map (by fun_prop) hc.aestronglyMeasurable] at he
  simp only [inv_smul_smul₀ ht.ne'] at he
  have := Zolotarev.absolute_pos
  refine he.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_)
  unfold testFactor
  ring

end TruthMines.RadialProjections
