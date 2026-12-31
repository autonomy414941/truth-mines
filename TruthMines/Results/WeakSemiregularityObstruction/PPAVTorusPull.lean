module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativePullback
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




section ActualScalarTorusPullback
variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "pr" => ppavCoverProj g hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : DiscreteTopology L₃ := (ppavPeriodData 3).fiberDiscrete 0
local instance : IsZLattice ℝ L₃ := (ppavPeriodData 3).fiberLattice 0

private def ttTorusPull {k : ℕ} (F : TorusSmoothForm L₃ k) : TorusSmoothForm L₀ k := by
  let C : Alt k (AbelianCover 3)→L[ℝ] Alt k PV :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM ((pr).restrictScalars ℝ)
  refine TorusSmoothForm.ofPeriodic (fun y=>C (F.lift (pr y)))
    (C.contDiff.comp (F.lift_contDiff.comp ((pr).restrictScalars ℝ).contDiff)) ?_
  intro l hl y
  rw [map_add,F.period (pr l) (ppavCoverProj_mem_L0 hg hl)]

private theorem ttTorusPull_lift {k : ℕ} (F : TorusSmoothForm L₃ k) :
    (ttTorusPull hg F).lift=fun y=>(F.lift (pr y)).compContinuousLinearMap ((pr).restrictScalars ℝ) :=
  TorusSmoothForm.lift_ofPeriodic _ _ _

private theorem ttTorusPull_pure {k p : ℕ} (F : TorusSmoothForm L₃ k)
    (hF : F∈torusPureForms L₃ p) : ttTorusPull hg F∈torusPureForms L₀ p := by
  apply (mem_torusPureForms_iff _ _ _).2
  intro y
  rw [ttTorusPull_lift]
  apply (hodgeWeight_iff_rotationCharacter _ p).2
  intro v t
  change F.lift (pr y) (pr ∘ rotateSlots v t)=Complex.exp (t • weight k p)*F.lift (pr y) (pr ∘ v)
  have he : pr ∘ rotateSlots v t=rotateSlots (pr ∘ v) t := by
    funext i
    change pr (Complex.exp (t • Complex.I) • v i)=Complex.exp (t • Complex.I) • pr (v i)
    exact map_smul pr _ _
  rw [he]
  exact (hodgeWeight_iff_rotationCharacter _ p).1 ((mem_torusPureForms_iff _ _ _).1 hF (pr y)) (pr ∘ v) t

private theorem ttTorusPull_D {k p : ℕ} (F : TorusSmoothForm L₃ k) (hp : p≤k)
    (hF : F∈torusPureForms L₃ p) :
    TorusDolbeault.dTypeMinus p (ttTorusPull hg F)=ttTorusPull hg (TorusDolbeault.dTypeMinus p F) := by
  apply TorusSmoothForm.ext_of_lift
  rw [chartDbar_torusLift _ hp ((mem_torusPureForms_iff _ _ _).1 (ttTorusPull_pure hg F hF)),
    ttTorusPull_lift,ttTorusPull_lift,chartDbar_torusLift F hp ((mem_torusPureForms_iff _ _ _).1 hF)]
  funext y
  exact ttPull_cov_D pr F.lift y (F.lift_contDiff.differentiable (by simp) _)

private theorem ttTorusPull_zero (k : ℕ) : ttTorusPull hg (0 : TorusSmoothForm L₃ k)=0 := by
  apply TorusSmoothForm.ext_of_lift
  rw [ttTorusPull_lift,TorusSmoothForm.lift_zero,TorusSmoothForm.lift_zero]
  funext y
  ext v
  rfl

private theorem ttTorusPull_exact {p q : ℕ} (F : torusDolbeaultClosed L₃ p (q+1))
    (hF : F∈torusDolbeaultExact L₃ p (q+1)) :
    ∃ G : torusPureForms (k:=p+q) L₀ p,
      TorusDolbeault.dTypeMinus p G.val=ttTorusPull hg F.val := by
  obtain ⟨G,hG⟩ := (mem_torusDolbeaultExact_succ_iff L₃ p q F).mp hF
  refine ⟨⟨ttTorusPull hg G.val,ttTorusPull_pure hg _ G.property⟩,?_⟩
  rw [ttTorusPull_D hg G.val (Nat.le_add_right p q) G.property,hG]

end ActualScalarTorusPullback
end
end TruthMines.Results.WeakSemiregularityObstruction
