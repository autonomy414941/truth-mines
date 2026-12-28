module

public import TruthMines.Results.VacuumCumulativeContinuation.CubicTrace
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Tactic.NormNum

/-! # A real compact-support Sobolev inequality in three spatial dimensions -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {t : ℝ} {U : Set Vec3} {f G : Vec3 → ℝ}

open scoped ENNReal

def euclideanConstant : ℝ :=
  lintegralPowLePowLIntegralFDerivConst (volume : Measure Vec3) (3/2)

theorem euclidean_nonneg : 0 ≤ euclideanConstant := NNReal.coe_nonneg _

theorem euclidean_sobolev {u : Vec3 → ℝ} (hu : ContDiff ℝ 1 u) (hu' : HasCompactSupport u)
    (hf : ContinuousOn f (ballAt t)) (hn : ∀ x ∈ ballAt t, 0 ≤ f x)
    (he : ∀ x ∈ ballAt t, u x = f x ^ 4) :
    (body t).total (fun x => (f x ^ 3) ^ 2) ≤
      euclideanConstant * (∫ x, ‖fderiv ℝ u x‖) ^ (3/2:ℝ) := by
  have hp : Real.HolderConjugate (Module.finrank ℝ Vec3) (3/2) := by
    norm_num [Vec3,Real.holderConjugate_iff]
  have hd : Integrable (fderiv ℝ u) volume :=
    (hu.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hu'.fderiv ℝ)
  let L := ∫⁻ x, ‖fderiv ℝ u x‖ₑ
  let C := lintegralPowLePowLIntegralFDerivConst (volume : Measure Vec3) (3/2)
  have hnL : L ≠ ⊤ := ne_of_lt hd.hasFiniteIntegral
  have hfin : (C : ℝ≥0∞) * L ^ (3/2:ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hnL)
  have hi : ∫ x, ‖fderiv ℝ u x‖ = L.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hd.norm.aestronglyMeasurable]
    simp only [ofReal_norm,L]
  have hm : IntegrableOn (fun x => (f x ^ 3) ^ 2) (ballAt t) volume :=
    ((hf.pow 3).pow 2).integrableOn_compact (isCompact_closedBall _ _)
  change _ ≤ (C : ℝ) * _
  rw [body_eq,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hm.aestronglyMeasurable, hi, ENNReal.toReal_rpow,← ENNReal.coe_toReal,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono hfin
    (le_trans ?_ (lintegral_pow_le_pow_lintegral_fderiv volume hu hu' hp))
  refine le_trans ?_ (lintegral_mono_fn' (Measure.restrict_le_self (s := ballAt t)) (fun _ => le_rfl))
  refine setLIntegral_mono' measurableSet_closedBall fun x hx => le_of_eq ?_
  have h := hn x hx
  rw [he x hx,Real.enorm_eq_ofReal (by positivity),ENNReal.ofReal_rpow_of_nonneg
    (by positivity) (by norm_num),← Real.rpow_natCast_mul h]
  congr 1
  norm_num [← pow_mul]

end TruthMines.Results.VacuumCumulativeContinuation
