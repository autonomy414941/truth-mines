module
import Mathlib.LinearAlgebra.DirectSum.Finite
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralDetector
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNativeCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeBundlePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTotalPullback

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




section NativeCentralSigma
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "E₃" => ppavWitnessBundle 3 le_rfl
local notation "A₃" => ppavCocycle10 (g:=3) le_rfl
local notation "B₃" => ppavCocycle6 (g:=3) le_rfl
local instance : DiscreteTopology L₃ := (ppavPeriodData 3).fiberDiscrete 0
local instance : IsZLattice ℝ L₃ := (ppavPeriodData 3).fiberLattice 0
local notation "X₃" => ComplexTorus L₃
local instance : ChartedSpace (AbelianCover 3) X₃ := torusChartedSpace L₃
local instance : IsManifold 𝓘(ℝ,AbelianCover 3) ∞ X₃ := torus_isRealManifold L₃
local instance : T2Space X₃ := (ppavPeriodData 3).fiberT2 0
local instance : CompactSpace X₃ := (ppavPeriodData 3).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ X₃ :=
  haveI : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤ : ℕ∞ω) X₃ := torus_isManifold L₃
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E₃ 𝓘(ℂ,AbelianCover 3) := ppavWitnessBundle_isHolomorphic 3 le_rfl
local instance : VectorBundle ℝ (Fin 4→ℂ) E₃ := nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E₃)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E₃ 𝓘(ℝ,AbelianCover 3) :=
  nativeSmoothBundleRealification («E»:=AbelianCover 3) (F:=Fin 4→ℂ) (V:=E₃)
local instance (p q : ℕ) : Module.Finite ℂ (TorusDolbeaultCohomology L₃ p q) :=
  Module.Finite.of_injective (torusTotalDolbeaultLof L₃ p q) (by
    intro a b h
    exact DirectSum.of_injective (p,q)
      (by simpa only [torusTotalDolbeaultLof,DirectSum.lof_eq_of] using h))

private theorem ttCentralSigma_noninjective {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts (g:=3) le_rfl ι) :
    ¬ Function.Injective (canonicalSemiregularity L₃ E₃ c) := by
  let : Module.Finite ℂ (ttHomCohom A₃ B₃ 1) := ppavNegativeHom2_finite.1
  let : Module.Finite ℂ (ttHomCohom B₃ A₃ 1) := ppavPositiveHom2_finite.1
  let σ := canonicalSemiregularity L₃ E₃ c
  let S := σ.comp (ttNativeExt₂Equiv (g:=3) le_rfl).symm.toLinearMap
  have hdim : Module.finrank ℂ (ttHomCohom B₃ A₃ 1)+Module.finrank ℂ (ttHomCohom A₃ B₃ 1)+
    Module.finrank ℂ (⨁ q : Fin (3-1),TorusDolbeaultCohomology L₃ q.val (q.val+2)) <
    Module.finrank ℂ (Fin 48→ℂ) := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hpos := ppavPositiveHom2_finite.2
    have hneg := ppavNegativeHom2_finite.2
    have hs := d4CentralSigma_finrank
    omega
  have hn := ttMiddle_dimension_noninjective (g:=3) le_rfl ttDetectorMiddle ttDetectorMiddle_injective S hdim
  intro h
  exact hn (h.comp (ttNativeExt₂Equiv (g:=3) le_rfl).symm.injective)

private theorem ttCentralSigma_witness {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts (g:=3) le_rfl ι) :
    ∃ η : bundleEndDolbeaultClosed L₃ E₃ 0 2, η∉bundleEndDolbeaultExact L₃ E₃ 0 2 ∧
      canonicalSemiregularity L₃ E₃ c ((bundleEndDolbeaultExact L₃ E₃ 0 2).mkQ η)=0 := by
  classical
  have hn := ttCentralSigma_noninjective c
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  let z := x-y
  have hz : z≠0 := sub_ne_zero.mpr hne
  have hσ : canonicalSemiregularity L₃ E₃ c z=0 := by dsimp only [z]; rw [map_sub,hxy,sub_self]
  obtain ⟨η,hη⟩ := (bundleEndDolbeaultExact L₃ E₃ 0 2).mkQ_surjective z
  refine ⟨η,?_,by rw [hη]; exact hσ⟩
  intro he
  apply hz
  rw [←hη,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact he


end NativeCentralSigma
end
end TruthMines.Results.WeakSemiregularityObstruction
