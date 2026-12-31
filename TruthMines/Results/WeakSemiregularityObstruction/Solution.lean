module
public import TruthMines.Results.WeakSemiregularityObstruction.Statement
import TruthMines.Results.WeakSemiregularityObstruction.PPAVPeriodFamily
import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import TruthMines.Results.WeakSemiregularityObstruction.PPAVChernCharacter
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVD4Final
import TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle TruthMines.Core.AlgebraicGeometry.Hodge
open scoped BigOperators ContDiff DirectSum ExteriorAlgebra Manifold Matrix Topology TensorProduct
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped TruthMines.Core.AlgebraicGeometry.Hodge.TorusHochschildShortcuts

/-- A simple rank-four bundle on the central principally polarized abelian
variety, with horizontal rational Chern classes and weak semiregularity,
fails to extend even as a twisted holomorphic bundle. -/
public theorem markmanQuestion11_4Disproof : Claim.markmanQuestion11_4Disproof := by
  intro g hg
  classical
  refine ⟨ppavPeriodData g,PPAVTotalSpace g,inferInstance,inferInstance,
    inferInstance,inferInstance,ppavAnalyticTotalSpace g,?_⟩
  let L := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L := (ppavPeriodData g).fiberDiscrete 0
  let _ : IsZLattice ℝ L := (ppavPeriodData g).fiberLattice 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L) := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L) := torus_isRealManifold L
  let _ : IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L) :=
    haveI : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L) := torus_isManifold L
    IsManifold.of_le le_top
  let _ : T2Space (ComplexTorus L) := (ppavPeriodData g).fiberT2 0
  let _ : CompactSpace (ComplexTorus L) := (ppavPeriodData g).fiberCompact 0
  refine ⟨ppavWitnessBundle g hg,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,ppavWitnessBundle_isHolomorphic g hg,?_⟩
  let _ : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg) 𝓘(ℂ, AbelianCover g) :=
    ppavWitnessBundle_isHolomorphic g hg
  let _ : VectorBundle ℝ (Fin 4 → ℂ) (ppavWitnessBundle g hg) :=
    nativeVectorBundleRealification (F := Fin 4 → ℂ) (V := ppavWitnessBundle g hg)
  let _ : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg) 𝓘(ℝ, AbelianCover g) :=
    nativeSmoothBundleRealification (E := AbelianCover g) (F := Fin 4 → ℂ) (V := ppavWitnessBundle g hg)
  refine ⟨ppavWitnessBundle_finrank_ext0 hg,ppavWitnessBundle_chern1_eq_zero hg,
    ppavWitnessBundle_chern_threefold hg,ppavWitnessBundle_chern_rational_and_pure hg,
    ppavWitnessBundle_exists_weightedCharts g hg,?_,?_⟩
  · intro ι _ _ c
    exact ppavWitnessBundle_weakSemiregularity hg c
  · intro U hU h0 _
    exact ppavSecondOrderObstruction g hg U hU h0

end TruthMines.Results.WeakSemiregularityObstruction
