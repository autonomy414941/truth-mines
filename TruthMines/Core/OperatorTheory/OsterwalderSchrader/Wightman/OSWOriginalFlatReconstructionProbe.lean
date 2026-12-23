import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWOriginalFlatAxiomsProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWOriginalWickRepresentativeProbe

noncomputable section
open scoped Topology ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWConstructedWickPair OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness OSWForwardTubeCoreSpec
open OSWOriginalWickRepresentative

namespace OSWOriginalFlatInput

/-- Reconstruction from primitive zero-diagonal Euclidean distributions.
Uniqueness includes any competing assignment of full tests, even if
the competitor uses another ambient representative. -/
theorem original_scalar_OSII_reconstruction (S : OriginalScalarFamily)
    (h : OriginalScalarOSAxioms S) :
    ∃ W : ScalarFamily, ScalarWightmanAxioms W ∧ ConstructedWickPair (ambientFamily S) W ∧
      ∀ (G : ScalarFamily) (V : ScalarTestAssignment),
        (∀ n (w : Fin n → PUnit) (f : collisionFlatSubmodule n), G n w f = S n f) →
        RawFullWickPair G V → V = scalarTestValues W := by
  obtain ⟨W,hW,hK,hU⟩ := corrected_OSII_scalar_Wightman_public_spec h
  refine ⟨W,hW,hK,fun G V hG hV => ?_⟩
  have he (n : ℕ) (f : Test n) (hf : CollisionFlat f) :
      G n (fun _ => PUnit.unit) f = ambientFamily S n (fun _ => PUnit.unit) f :=
    (hG n _ ⟨f,hf⟩).trans (ambientFamily_restrict S n _ ⟨f,hf⟩).symm
  exact hU V ((rawFullWickPair_congr_flat_representatives he V).mp hV)

#print axioms original_scalar_OSII_reconstruction
end OSWOriginalFlatInput
