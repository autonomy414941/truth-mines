module

import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeAlgebra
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




section ActualHKRBivector

open Equiv TorusHodgeRiemann
variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "V₀" => ppavWitnessBundle g hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local notation "X" => ComplexTorus L₀
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ,PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ,PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) V₀ 𝓘(ℂ,PV) := ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) V₀ := nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=V₀)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) V₀ 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification (E:=PV) (F:=Fin 4→ℂ) (V:=V₀)

/-- The frozen two-vector shuffle is literally the antisymmetric tensor
of the two one-vector evaluations, with no normalization inserted here. -/
private theorem ttDomCoprod_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : PV [⋀^Fin 1]→ₗ[ℂ] W) (u v : PV) :
    ((m.domCoprod m).domDomCongr finSumFinEquiv) (![u,v] : Fin 2→PV)=
      m ![u] ⊗ₜ[ℂ] m ![v]-m ![v] ⊗ₜ[ℂ] m ![u] := by
  classical
  let t : Fin (1+1)→PV := ![u,v]
  simp only [AlternatingMap.domDomCongr_apply,AlternatingMap.domCoprod_apply,sum_apply]
  rw [←Equiv.sum_comp (oneShuffleEquiv 1)]
  rw [Fin.sum_univ_two,oneShuffleEquiv_apply,oneShuffleEquiv_apply,
    AlternatingMap.domCoprod.summand_mk'',AlternatingMap.domCoprod.summand_mk'']
  simp only [smul_apply,MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply,Function.comp_def]
  change (oneShuffle (0:Fin 2)).sign •
    (m (fun j=>t (oneTailEquiv 1 (oneShuffle (0:Fin 2) (Sum.inl j)))) ⊗ₜ[ℂ]
      m (fun j=>t (oneTailEquiv 1 (oneShuffle (0:Fin 2) (Sum.inr j)))))+
    (oneShuffle (1:Fin 2)).sign •
    (m (fun j=>t (oneTailEquiv 1 (oneShuffle (1:Fin 2) (Sum.inl j)))) ⊗ₜ[ℂ]
      m (fun j=>t (oneTailEquiv 1 (oneShuffle (1:Fin 2) (Sum.inr j))))) = _
  simp only [oneShuffle_left,oneShuffle_right,oneShuffle_sign,Units.smul_def,Fin.val_zero,
    Fin.val_one,pow_zero,pow_one,Units.val_one,Units.val_neg,neg_one_zsmul,one_zsmul]
  have h00 : (fun _ : Fin 1=>t 0)=![u] := by funext j; fin_cases j; rfl
  have h11 : (fun _ : Fin 1=>t 1)=![v] := by funext j; fin_cases j; rfl
  have h01 : (fun j : Fin 1=>t ((0:Fin 2).succAbove j))=![v] := by funext j; fin_cases j; rfl
  have h10 : (fun j : Fin 1=>t ((1:Fin 2).succAbove j))=![u] := by funext j; fin_cases j; rfl
  rw [h00,h11,h01,h10]
  abel

private theorem ttRawAtiyah_bivector {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u v : PV) :
    rawAtiyahHKREval L₀ V₀ c (d4BivectorGen L₀ ![u,v]) =
      (1/2:ℂ) • (rawEndWedge L₀ V₀ (ttActualAtNative hg c u).val (ttActualAtNative hg c v).val-
        rawEndWedge L₀ V₀ (ttActualAtNative hg c v).val (ttActualAtNative hg c u).val) := by
  unfold rawAtiyahHKREval d4BivectorGen
  simp only [LinearMap.add_apply,LinearMap.comp_apply,DirectSum.component.of,
    show ¬ (⟨(0,2),rfl⟩ : {pq : ℕ × ℕ // pq.1+pq.2=2}) = ⟨(2,0),rfl⟩ by decide,
    show ¬ (⟨(0,2),rfl⟩ : {pq : ℕ × ℕ // pq.1+pq.2=2}) = ⟨(1,1),rfl⟩ by decide,
    dite_true,dite_false,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,map_zero,zero_add,
    TensorProduct.lift.tmul]
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [LinearMap.smul_apply,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  let m := toFin1Alt ((rawEndHoloInterior L₀ V₀).flip (atiyahCurvatureForm L₀ V₀ c))
  change ((torusDolbeaultEquiv L₀ 0 0).symm (torusDolbeaultEquiv L₀ 0 0 (oneZeroCovector (g:=g)))).val Fin.elim0 •
    ((1/2:ℂ) • (TensorProduct.lift (rawEndWedge L₀ V₀)).compAlternatingMap
      ((m.domCoprod m).domDomCongr finSumFinEquiv)) ![u,v]=_
  rw [LinearEquiv.symm_apply_apply]
  simp only [oneZeroCovector,smul_apply,LinearMap.compAlternatingMap_apply,
    ttDomCoprod_one,map_sub,TensorProduct.lift.tmul,ContinuousAlternatingMap.constOfIsEmpty_apply,one_smul]
  rfl

end ActualHKRBivector
end
end TruthMines.Results.WeakSemiregularityObstruction
