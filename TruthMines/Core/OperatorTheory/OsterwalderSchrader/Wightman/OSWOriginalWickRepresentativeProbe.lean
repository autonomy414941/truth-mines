import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCoreSpecProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWOriginalFlatInputExtensionProbe

noncomputable section
open Set Filter MeasureTheory Complex Module
open scoped Topology SchwartzMap FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness OSWForwardTubeCoreSpec OSWOriginalFlatInput

namespace OSWOriginalWickRepresentative

/-- Coincident contact distributions are invisible to the exact
zero-diagonal Wick relation, including the degree-zero term. -/
theorem rawFullWickPair_congr_flat_representatives {F G : ScalarFamily}
    (e : ∀ n (f : Test n),CollisionFlat f → F n (fun _=>PUnit.unit) f=G n (fun _=>PUnit.unit) f)
    (V : ScalarTestAssignment) : RawFullWickPair F V ↔ RawFullWickPair G V := by
  have h0 (f : Test 0) : CollisionFlat f := by
    intro _ h
    obtain ⟨i,j,_,_⟩ := h
    exact Fin.elim0 i
  have transfer (F G : ScalarFamily)
      (E : ∀ n (f : Test n),CollisionFlat f→F n (fun _=>PUnit.unit) f=G n (fun _=>PUnit.unit) f)
      (P : RawFullWickPair F V) : RawFullWickPair G V := by
    obtain ⟨hW,A,hA⟩ := P
    refine ⟨fun f=>(hW f).trans (E 0 f (h0 f)),A,hA.forward_hol,hA.strict_ray,?_⟩
    exact fun k f hf=>(E (k+1) f hf).symm.trans (hA.original_euclid k f hf)
  exact ⟨transfer F G e,transfer G F (fun n f hf=>(e n f hf).symm)⟩

/-- Both of Hahn--Banach's ambient representatives reconstruct the same
Wightman output. No numerical information about their contact terms
has to be given or asserted equal. -/
theorem original_scalar_Wightman_independent_of_ambient_choice
    (S : ∀ n,StrongDual ℂ (collisionFlatSubmodule n))
    {F G : ScalarFamily}
    (hF : ∀ n (f : collisionFlatSubmodule n),F n (fun _=>PUnit.unit) f=S n f)
    (hG : ∀ n (f : collisionFlatSubmodule n),G n (fun _=>PUnit.unit) f=S n f)
    {W V : ScalarTestAssignment} (hW : RawFullWickPair F W) (hV : RawFullWickPair G V) : V=W := by
  have e (n : ℕ) (f : Test n) (hf : CollisionFlat f) :
      F n (fun _=>PUnit.unit) f=G n (fun _=>PUnit.unit) f :=
    (hF n ⟨f,hf⟩).trans (hG n ⟨f,hf⟩).symm
  exact rawFullWickPair_unique hW ((rawFullWickPair_congr_flat_representatives e V).mpr hV)

#print axioms original_scalar_Wightman_independent_of_ambient_choice
end OSWOriginalWickRepresentative
