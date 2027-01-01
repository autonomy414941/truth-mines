module

public import TruthMines.Results.Zolotarev.Statement
public import TruthMines.Results.Zolotarev.Shells
public import TruthMines.Results.CramerWold.Moments

/-!
# Charging the weighted tails to one integral
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.CramerWold (charge charge_int charge_eq charge_pointwise)

variable {d p : ℕ} {W : Profile} {μ : Measure (Space d)} [IsProbabilityMeasure μ]

lemma charge_weight (W : Profile) (p i : ℕ) (x : Space d) :
    charge (p:ℝ) 1 i x * W.atLevel i ≤ charge (p:ℝ) 1 i x * W.w (max 1 ‖x‖) := by
  by_cases hx : CramerWold.radius 1 i ≤ ‖x‖
  · have hh : radius i ≤ ‖x‖ := by simpa [CramerWold.radius,radius] using hx
    refine mul_le_mul_of_nonneg_left (W.mono (hh.trans (le_max_right ..))) ?_
    unfold charge
    rw [indicator_of_mem (show x ∈ {y : Space d | CramerWold.radius 1 i ≤ ‖y‖} from hx)]
    unfold CramerWold.radius
    positivity
  unfold charge
  rw [indicator_of_notMem (show x ∉ {y : Space d | CramerWold.radius 1 i ≤ ‖y‖} from hx),
    zero_mul,zero_mul]

lemma Budget.sum (h : Budget W p μ) (hp : 0 < p) (k : ℕ) :
    (∑ i ∈ range k, radius i ^ p * W.atLevel i * massBeyond μ (radius i)) ≤ 4 := by
  let g (i : ℕ) (x : Space d) := charge (p:ℝ) 1 i x * W.atLevel i
  have hi (i : ℕ) : Integrable (g i) μ := (charge_int μ _ 1 i).mul_const _
  have he (i : ℕ) : radius i ^ p * W.atLevel i * massBeyond μ (radius i) =
      ∫ x, g i x ∂μ := by
    unfold g
    rw [integral_mul_const,charge_eq]
    simp only [CramerWold.radius,one_mul,Real.rpow_natCast,radius]
    ring
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (h.1.const_mul 2)
    (fun x => ?_)).trans (by rw [integral_const_mul]; linarith [h.2])
  refine (sum_le_sum (s := range k) (fun i _ => charge_weight W p i x)).trans ?_
  rw [← sum_mul,Profile.cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (charge_pointwise zero_lt_one (by exact_mod_cast (show 1 ≤ p from hp) : (1:ℝ) ≤ p) x k)
    (zero_le_one.trans (W.weight_ge _))

end TruthMines.Zolotarev
