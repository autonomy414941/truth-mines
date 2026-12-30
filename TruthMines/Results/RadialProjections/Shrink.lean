module

public import TruthMines.Results.RadialProjections.Homogeneous
public import TruthMines.Results.RadialProjections.WeakLower

/-!
# Scaling the input measures and their moment budgets
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)} {W : Profile}
    {f χ : Space d → ℝ} {M r L : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def AtMost (μ : Measure (Space d)) (q M : ℝ) :=
  Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ M

lemma power_shrink (hq : (p:ℝ) ≤ q) (ht : 0 < t) (hu : t ≤ 1) (x : Space d) :
    (powerProfile p hq).cost p (t • x) ≤ t^p * (1 + ‖x‖^q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (powerProfile_bound hq x)
    (by positivity : 0 ≤ t^p))
  rw [Profile.cost,Profile.cost,norm_smul,Real.norm_of_nonneg ht.le,Real.mul_rpow ht.le (norm_nonneg _),
    Real.rpow_natCast,← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((powerProfile p hq).mono
    (max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hu))) (by positivity)

lemma AtMost.shrink (hμ : AtMost μ q M) (hq : (p:ℝ) ≤ q) (ht : 0 < t) (hu : t ≤ 1)
    (hm : 1 ≤ M) (he : t^p = 1/(2*M)) :
    (powerProfile p hq).Fits p (μ.map (t • ·)) := by
  let W := powerProfile p hq
  have hc := (W.cost_meas (d := d) p).aestronglyMeasurable (μ := μ.map (t • ·))
  have hi := ((integrable_const (1:ℝ)).add hμ.1).const_mul (t^p)
  have hj : Integrable (fun x => W.cost p (t • x)) μ := by
    refine hi.mono' (by exact ((W.cost_meas p).comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (W.cost_nn _ _)]
    exact power_shrink hq ht hu _
  refine ⟨(integrable_map_measure hc (by fun_prop)).mpr hj,?_⟩
  rw [integral_map (by fun_prop) hc]
  refine (integral_mono hj hi (power_shrink hq ht hu)).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) hμ.1,
    integral_const,probReal_univ,one_smul]
  have hM := zero_lt_one.trans_le hm
  rw [he,one_div,inv_mul_le_iff₀ (by positivity)]
  linarith [hμ.2]

lemma tails_intermediate (hp : 0 < p) (hq : (p:ℝ) < q) (hμ : Tails μ q 1) :
    AtMost μ ((q+p)/2) (2 * (q/(q-p))) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have ht : 0 < (q+p)/2 := by linarith
  have hu : (q+p)/2 < q := by linarith
  have he := interpolate (by fun_prop) (fun _ => norm_nonneg _) ht ht hu
    (Weak.trivial μ _) hμ zero_lt_one
  refine ⟨he.1,he.2.trans_eq ?_⟩
  have hqp := sub_pos.mpr hq
  have hqp' := sub_pos.mpr hu
  simp only [sub_zero,mul_one,Real.one_rpow,div_self ht.ne']
  rw [show q - (q + p) / 2 = (q - p) / 2 by ring]
  field_simp
  ring

end TruthMines.RadialProjections
