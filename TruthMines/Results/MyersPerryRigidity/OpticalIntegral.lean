module
public import TruthMines.Results.MyersPerryRigidity.OpticalCutoff
import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.MyersPerryRigidity.ShellIntegration
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The stationary divergence theorem forces zero expansion on the full horizon. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Multiplier
open UnadaptedReslicing MeasureTheory
namespace Optics

variable {g : MetricField} {U : Set E} {x : Vec5}

theorem embed_radius (X : Vec4) : radius (embed04CLM X) = ‖X‖ := by
  rw [embed04CLM_apply,EuclideanSpace.norm_eq]
  simp only [radius,r,Real.norm_eq_abs,sq_abs,Fin.sum_univ_four]
  rfl

theorem embed_spatial (x : Vec5) :
    embed04CLM (spatialProj45CLM x) = translate (-(x 0)) x := by
  rw [embed04CLM_apply,spatialProj45CLM_apply]
  ext i
  fin_cases i <;> simp [embed4_5,proj4,mkVec5,mkVec4,translate,basisVec5,EuclideanSpace.single]

theorem cd_spatial (h : StationaryVacuum g U) :
    ContDiff ℝ 1 (extension univ (localized (g ∘ coords))) := by
  simp only [extension,preimage_univ,indicator_univ]
  apply (contDiff_piLp 2).mpr
  intro i
  exact ((cd_localized h i.succ).comp embed04CLM.contDiff).of_le (by simp)

theorem compact_spatial (m : Sym2Field5) :
    HasCompactSupport (extension univ (localized m)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec4) 2) (fun X hx => ?_)
  have he : 2 ≤ radius (embed04CLM X) := by
    rw [embed_radius]
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    exact hx.le
  ext i
  simp only [extension,preimage_univ,indicator_univ]
  change localized m (embed04CLM X) i.succ = 0
  rw [localized,bump_outer he,zero_mul]

theorem integral_flux (h : StationaryVacuum g U) :
    let f := div (localized (g ∘ coords)) ∘ embed04CLM
    Integrable f ∧ (∫ X, f X) = 0 := by
  have hh := integrate isOpen_univ (J := localized (g ∘ coords))
    (fun i => (cd_localized h i).contDiffOn) (fun y _ t => localized_stationary h y t 0)
    (cd_spatial h) (compact_spatial _) (by simp) _ (fun _ _ => rfl)
  simpa only [Function.comp_apply,preimage_univ,integrableOn_univ,setIntegral_univ] using hh

theorem div_zero (h : StationaryVacuum g U) (hi : Comparison.horizonInput (g ∘ coords))
    (X : Vec4) : div (localized (g ∘ coords)) (embed04CLM X) = 0 := by
  let J := localized (g ∘ coords)
  have hc : Continuous (div J) := by
    unfold div pderiv5 Coordinate.partialAlong
    exact continuous_finsetSum _ fun i _ =>
      ((cd_localized h i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hf : 0 ≤ div J ∘ embed04CLM := fun Y => localized_nonneg h hi _
  have he := (integral_eq_zero_iff_of_nonneg hf (integral_flux h).1).mp (integral_flux h).2
  have hz := ((hc.comp embed04CLM.continuous).ae_eq_iff_eq volume
    (continuous_const (y := (0 : ℝ)))).mp he
  exact congrFun hz X

theorem expansion_zero (h : StationaryVacuum g U) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : radius x = 1) : expansion (g ∘ coords) x = 0 := by
  have he := div_zero h hi (spatialProj45CLM x)
  let y := translate (-(x 0)) x
  have hy : radius y = 1 := (radius_translate _ _).trans hx
  have hb : bump 1 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  rw [embed_spatial,localized_div h (zero_lt_one.trans_le hy.ge),project_eq hy,hy,
    inv_one,hb,one_mul,one_mul] at he
  have hd := nativeMetricDensity_pos5 ((region_patch h).hd y (covers h hy))
  exact (invariant_expansion h (covers h hx) (-(x 0))).symm.trans
    ((mul_eq_zero.mp he).resolve_left hd.ne')

end Optics

end TruthMines.Results.MyersPerryRigidity
