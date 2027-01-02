/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInteriorFlow
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticParallelFlowVariation

/-! # The actual conformal eigenline flow is locally isometric -/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "A" => StaticInterior (StaticEigenlineCover S hgap)
local notation "I₀" => 𝓘(ℝ,Euc3)

theorem interiorFlow_isometric {t : ℝ} {p : A} (ht : (t,p)∈(interiorFlow S hgap).domain)
    (u v : TangentSpace I₀ p) :
    (interiorMetric S hgap).form ((interiorFlow S hgap).flow t p)
      (mfderiv I₀ I₀ ((interiorFlow S hgap).flow t) p u)
      (mfderiv I₀ I₀ ((interiorFlow S hgap).flow t) p v) =
      (interiorMetric S hgap).form p u v :=
  ParallelFlow.metric_isometry _ _ (interiorCov_compatible S hgap)
    (interiorCov_torsionFree S hgap) _ (interiorLine_smooth S hgap)
    (interiorLine_parallel S hgap) (interiorFlow S hgap) ht u v

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
