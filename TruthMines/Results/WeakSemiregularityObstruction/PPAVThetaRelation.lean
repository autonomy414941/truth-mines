module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeWedge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVScalarMixed
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChartConnection
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false





section ThetaRelation

open TorusDolbeaultSymbols TorusLefschetzWedge TorusLefschetz
variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

private theorem ttAntiCoord_leftWedge (d : Fin 3) :
    ttAntiCoord hg d=leftWedge (d4ActiveAnti hg d) (unitCov : Alt 0 PV) := by
  ext v
  rw [leftWedge_unit]
  change Complex.conjCLE ((ppavCoordZ hg d) (v 0))=_
  rfl

private theorem ttTheta_contraction_eq (x : PV) :
    (d4ThetaInterior hg x).val=ttThetaContraction hg x := by
  change holomorphicInterior x (ppavPulledThetaCovector hg)=ttThetaContraction hg x
  have hsum := ppavEtaHodgeForm_sum_covector hg
  rw [ppavThetaHodgeForm_covector] at hsum
  change ∑ j : Fin 3,(ppavEtaHodgeForm hg j).covector=(2:ℂ) • ppavPulledThetaCovector hg at hsum
  have h := congrArg (holomorphicInteriorCLM 1 x) hsum
  rw [map_sum,map_smul] at h
  simp only [holomorphicInteriorCLM_apply] at h
  have hj (j : Fin 3) : holomorphicInterior x (ppavEtaHodgeForm hg j).covector=
      ((-Complex.I/2:ℂ)*ppavCoordZ hg j x) • ttAntiCoord hg j := by
    rw [d4Eta_covector_pair,←ttAntiCoord_leftWedge]
    have he := holomorphicInterior_leftWedge_holo (d4ActiveHoloArea hg j) (d4ActiveHoloArea_I hg j)
      (ttAntiCoord hg j) x
    rw [holomorphicInterior_antiholomorphic_zero _ (ttAntiCoord_pure hg j) x] at he
    have hz : leftWedge (d4ActiveHoloArea hg j) (0 : Alt 0 PV)=0 :=
      by
        ext v
        rw [leftWedge_apply]
        simp
    rw [hz,add_zero] at he
    exact he
  simp_rw [hj] at h
  apply (smul_right_injective _ (by norm_num : (2:ℂ)≠0))
  change (2:ℂ) • holomorphicInterior x (ppavPulledThetaCovector hg)=_
  rw [←h]
  change _=(2:ℂ) • (∑ j : Fin 3, (-(Complex.I)/4*ppavCoordZ hg j x) • ttAntiCoord hg j)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  congr 1
  ring

private theorem ttTheta_contraction_pure (x : PV) :
    K (ttThetaContraction hg x)=weight 1 0 • ttThetaContraction hg x := by
  rw [←ttTheta_contraction_eq]
  exact (mem_torusPureCovectors_iff 0 1 _).mp (d4ThetaInterior hg x).property

private theorem ttTheta_pair_eq (u v : PV) :
    (d4ThetaPair hg u v).val=wedgeCovector (ttThetaContraction hg u) (ttThetaContraction hg v) := by
  rw [←ttTheta_contraction_eq,←ttTheta_contraction_eq]
  ext w
  rw [d4ThetaPair,pureCovectorWedge_apply]
  congr 1

private theorem ttAtA_diag_eval (x y t : PV) :
    ttEval (ttAtA hg x) y ![t]=Matrix.diagonal (fun i=>
      ttThetaContraction hg x ![t]+ttUntwistedContraction hg (d5BlockLabel i) x ![t]) := by
  ext i j
  by_cases h:i=j <;> simp [ttEval,ttAtA,h]

private theorem ttAtB_diag_eval (x y t : PV) :
    ttEval (ttAtB hg x) y ![t]=ttThetaContraction hg x ![t] • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  by_cases h:i=j <;> simp [ttEval,ttAtB,h]

private theorem ttUntwisted_eval (n : Fin 6) (x t : PV) :
    ttUntwistedContraction hg n x ![t]=
      (Complex.I/2*d5BlockScale n*ppavCoordZ hg (d5ProbeDir n) x)*
      (starRingEnd ℂ) (ppavCoordZ hg (d5ProbeDir n) t) := by
  rw [ttUntwistedContraction,ContinuousAlternatingMap.smul_apply,ttAntiCoord_eval,smul_eq_mul]

private theorem ttAtV_axis_mul (r : Fin 6) (i : Fin 10) (x y : PV) :
    ttAtV hg x y r i =
      (ttν*(fderiv ℂ (ttGAxis r i) (ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) y) 1+
        ttG hg y r i*(2*(Real.pi:ℂ)*Complex.I*d5BlockScale (d5BlockLabel i)*
          ((ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) y).im:ℂ))))*
      ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) x := by
  rw [ttAtV,Matrix.smul_apply,smul_eq_mul,ttCovariantG_axis]
  ring

private theorem ttTotal_bivector_relation (u v : PV) :
    (1/2:ℂ) • (ttAtProductTotal hg u v-ttAtProductTotal hg v u)=
      ttMixedTotal hg (ttThetaContraction hg u) (ttTheta_contraction_pure hg u) v-
      ttMixedTotal hg (ttThetaContraction hg v) (ttTheta_contraction_pure hg v) u-
      ttScalarTotal hg (d4ThetaPair hg u v).val ((mem_torusPureCovectors_iff 0 2 _).mp (d4ThetaPair hg u v).property) := by
  apply Prod.ext
  · change (1/2:ℂ) • ((0 : ttSections A B 3)-0)=0-0-0
    rw [ttSec_sub_self,smul_zero,ttSec_sub_self]
  apply Prod.ext
  · apply Subtype.ext
    change (1/2:ℂ) • (ttWedge11 (ttAtA hg u) (ttAtA hg v)-ttWedge11 (ttAtA hg v) (ttAtA hg u))=
      ttWedge11 (ttScalar 10 (ttThetaContraction hg u)) (ttAtA hg v)-
      ttWedge11 (ttScalar 10 (ttThetaContraction hg v)) (ttAtA hg u)-ttScalar 10 (d4ThetaPair hg u v).val
    apply ttForm_ext
    intro y t
    have ht : t=![t 0,t 1] := by funext j; fin_cases j <;> rfl
    rw [ht]
    simp only [ttEval_smul,ttEval_sub,ttWedge11_eval,ttAtA_diag_eval,ttScalar_eval,ttTheta_pair_eq,
      ttWedgeScalar_eval,Matrix.diagonal_mul_diagonal,Matrix.smul_mul,Matrix.one_mul]
    ext i j
    by_cases h:i=j
    · subst j
      simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,
        smul_eq_mul,mul_one,ttUntwisted_eval]
      ring
    · simp [h]
  apply Prod.ext
  · apply Subtype.ext
    change (1/2:ℂ) • (ttWedge11 (ttAtB hg u) (ttAtB hg v)-ttWedge11 (ttAtB hg v) (ttAtB hg u))=
      ttWedge11 (ttScalar 6 (ttThetaContraction hg u)) (ttAtB hg v)-
      ttWedge11 (ttScalar 6 (ttThetaContraction hg v)) (ttAtB hg u)-ttScalar 6 (d4ThetaPair hg u v).val
    apply ttForm_ext
    intro y t
    have ht : t=![t 0,t 1] := by funext j; fin_cases j <;> rfl
    rw [ht]
    simp only [ttEval_smul,ttEval_sub,ttWedge11_eval,ttAtB_diag_eval,ttScalar_eval,ttTheta_pair_eq,
      ttWedgeScalar_eval,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
    ext i j
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  · apply Subtype.ext
    change (1/2:ℂ) • ((ttAtProductV hg u v).val-(ttAtProductV hg v u).val)=
      ttRight (ttScalar 6 (ttThetaContraction hg u)) (ttAtV hg v)-
      ttRight (ttScalar 6 (ttThetaContraction hg v)) (ttAtV hg u)-0
    apply ttForm_ext
    intro y t
    have ht : t=![t 0] := by funext j; fin_cases j; rfl
    rw [ht]
    simp only [ttEval_smul,ttEval_sub,ttAtProductV_eval,ttEval_right,ttScalar_eval,
      ttAtA_diag_eval,ttAtB_diag_eval,ttEval_zero,Matrix.smul_mul,Matrix.one_mul]
    ext r i
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.zero_apply,smul_eq_mul,ttUntwisted_eval,ttAtV_axis_mul]
    ring

end ThetaRelation

end
end TruthMines.Results.WeakSemiregularityObstruction
