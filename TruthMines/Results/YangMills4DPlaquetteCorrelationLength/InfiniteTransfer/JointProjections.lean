module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelProjectionTheorem
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.JointProjectionSpecification

/-! # A global Borel projection resolution for the actual Wilson transfer and momentum -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- One family of actual orthogonal projection operators realizes every vector-state
measure of the infinite-volume Wilson joint time and spatial translations. -/
theorem wilson_joint_projection_valued_measure : WilsonJointProjectionValuedMeasure := by
  intro N β μ hμ hβ
  have ex := exists_wilson_joint_calculus (N := N) (β := β) (μ := μ) hμ hβ
  refine Exists.elim ex ?_
  intro Φ hΦ
  let ht := hΦ.1
  let hs := hΦ.2
  refine ⟨Φ,ht,hs,BorelResolution.continuous_representation_spectral_theorem Φ,?_⟩
  intro F
  exact vectorMeasure_wilson_moments hμ Φ ht hs F

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
