module
import all TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Nonvanishing
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeBundlePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTotalPullback
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVThetaRelation
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeWedge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVGeneralEndD

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeWedge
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





section AtiyahPullComparison

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "E" => ppavWitnessBundle g hg
local notation "E₃" => ppavWitnessBundle 3 le_rfl
local notation "pr" => ppavCoverProj g hg
local notation "d" => bundleEndDolbeaultD L₀ E
local notation "d₃" => bundleEndDolbeaultD L₃ E₃
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance (x : ComplexTorus L₀) : AddCommGroup (E x) := inferInstanceAs (AddCommGroup (Fin 4→ℂ))
local instance (x : ComplexTorus L₀) : Module ℂ (E x) := inferInstanceAs (Module ℂ (Fin 4→ℂ))
local instance (k : ℕ) : AddCommGroup (RawEndForm L₀ E k) := Pi.addCommGroup
local instance (k : ℕ) : Module ℂ (RawEndForm L₀ E k) := Pi.module _ _ _

private theorem ttCoord_pull (j : Fin 3) (x : PV) :
    ppavCoordZ (g:=3) le_rfl j (pr x)=ppavCoordZ hg j x := by
  simp only [ppavCoordZ_apply,d5CoverProj_three]

private theorem ttTheta_eval_pull (x y : PV) :
    ttThetaContraction (g:=3) le_rfl (pr x) ![pr y]=ttThetaContraction hg x ![y] := by
  simp [ttThetaContraction,ttAntiCoord_eval,ttCoord_pull hg,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]

private theorem ttAtTotal_pull (x : PV) :
    ttAtTotal hg x=ttPullTotal hg 0 (ttAtTotal (g:=3) le_rfl (pr x)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (0 : ttSections (ppavCocycle10 hg) (ppavCocycle6 hg) 2)=ttPullAB hg 2 0
    rw [map_zero]
  · apply Subtype.ext
    change ttAtA hg x=ttPull pr (ttAtA (g:=3) le_rfl (pr x))
    apply ttForm_ext
    intro y v
    have hv : v=![v 0] := by funext j; fin_cases j; rfl
    rw [hv,ttPull_eval,show pr ∘ ![v 0]=![pr (v 0)] by funext i; fin_cases i; rfl,ttAtA_diag_eval,ttAtA_diag_eval]
    simp only [ttTheta_eval_pull hg,ttUntwisted_eval,ttCoord_pull hg]
  · apply Subtype.ext
    change ttAtB hg x=ttPull pr (ttAtB (g:=3) le_rfl (pr x))
    apply ttForm_ext
    intro y v
    have hv : v=![v 0] := by funext j; fin_cases j; rfl
    rw [hv,ttPull_eval,show pr ∘ ![v 0]=![pr (v 0)] by funext i; fin_cases i; rfl,ttAtB_diag_eval,ttAtB_diag_eval,
      ttTheta_eval_pull hg]
  · apply Subtype.ext
    change ttAsZero (ttAtV hg x)=ttPull pr (ttAsZero (ttAtV (g:=3) le_rfl (pr x)))
    apply ttForm_ext
    intro y v
    rw [ttPull_eval,ttAsZero_eval,ttAsZero_eval]
    ext r i
    simp only [ttAtV_axis_mul,ttCoord_pull hg,ttG,d5CoverProj_three]

private theorem ttPull_add_of_forms {m n k : ℕ} (F H : ttForm 3 m n k) :
    ttPull pr (F+H)=ttPull pr F+ttPull pr H := by
  apply ttForm_ext
  intro y v
  rw [ttPull_eval,ttEval_add,ttEval_add,ttPull_eval,ttPull_eval]

private theorem ttPull_smul_of_forms {m n k : ℕ} (a : ℂ) (F : ttForm 3 m n k) :
    ttPull pr (a • F)=a • ttPull pr F := by
  apply ttForm_ext
  intro y v
  rw [ttPull_eval,ttEval_smul,ttEval_smul,ttPull_eval]

private theorem ttRetract_pull (n : ℕ) (F : ttTotal (g:=3) le_rfl n) :
    (ttRetract hg n (ttPullTotal hg n F)).val=ttPull pr (ttRetract (g:=3) le_rfl n F).val := by
  rw [ttRetract_raw,ttRetract_raw,ttPull_right,ttPull_left,←ttP_pull hg,
    ttPull_add_of_forms hg,ttPull_smul_of_forms hg]
  change ttRight (ttLeft (ttP hg) (ttPull pr F.2.1.val+ttSign (n+1) •
    ttD (ttLeft (ttR hg) (ttPull pr F.2.2.2.val)))) (ttP hg)=_
  rw [ttR_pull hg,←ttPull_left,ttPull_D pr _ (fun a b=>
    (ttLeft_good (ppavCocycle10 (g:=3) le_rfl) (ppavCocycle6 (g:=3) le_rfl)
      (ppavCocycle10 (g:=3) le_rfl) (ttR_map (g:=3) le_rfl) F.2.2.2.property).1 a b)]

private theorem ttProjectedAt_pull (x : PV) :
    (ttProjectedAtNative hg x).val=ttNativePull hg (ttProjectedAtNative (g:=3) le_rfl (pr x)).val := by
  rw [ttProjectedAtNative_val,ttAtTotal_pull hg,ttRetract_pull hg,ttNativePull]
  let C := ttRetract (g:=3) le_rfl 0 (ttAtTotal (g:=3) le_rfl (pr x))
  have hG := ttRetract_G_zero (g:=3) le_rfl 0 (ttAtTotal (g:=3) le_rfl (pr x))
  have hP := ttRetract_P_right (g:=3) le_rfl 0 (ttAtTotal (g:=3) le_rfl (pr x))
  have he := ttLift_descend_raw (g:=3) le_rfl C.val C.property.2.2
    (ttSection_kernel (g:=3) le_rfl C hG) (ttSection_right (g:=3) le_rfl C hP)
  rw [ttProjectedAtNative_val,he]

private theorem ttNativePull_linear_add {k : ℕ} (η ξ : RawEndForm L₃ E₃ k) :
    ttNativePull hg (η+ξ)=ttNativePull hg η+ttNativePull hg ξ := by
  have h := congrArg (ttDescend hg) (show ttLift hg (ttNativePull hg (η+ξ))=
      ttLift hg (ttNativePull hg η+ttNativePull hg ξ) by
    rw [ttNativePull_lift,ttLift_add_raw,ttPull_add_of_forms hg,ttLift_add_raw,ttNativePull_lift,ttNativePull_lift])
  rw [ttDescend_lift,ttDescend_lift] at h
  exact h

private theorem ttNativePull_zero {k : ℕ} : ttNativePull hg (0:RawEndForm L₃ E₃ k)=0 := by
  unfold ttNativePull
  rw [ttLift_zero_raw,show ttPull pr (0:ttForm 3 10 10 k)=0 from (ttPullLM 10 10 k pr).map_zero,ttDescend_zero_raw]

private theorem ttNativePull_linear_smul {k : ℕ} (a : ℂ) (η : RawEndForm L₃ E₃ k) :
    ttNativePull hg (a • η)=a • ttNativePull hg η := by
  have h := congrArg (ttDescend hg) (show ttLift hg (ttNativePull hg (a • η))=
      ttLift hg (a • ttNativePull hg η) by
    rw [ttNativePull_lift,ttLift_smul_raw,ttPull_smul_of_forms hg,ttLift_smul_raw,ttNativePull_lift])
  rw [ttDescend_lift,ttDescend_lift] at h
  exact h

end AtiyahPullComparison

end
end TruthMines.Results.WeakSemiregularityObstruction
