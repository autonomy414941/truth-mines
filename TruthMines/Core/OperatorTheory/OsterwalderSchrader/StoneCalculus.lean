module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicMeasure
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StonePhase
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Complex-valued functions of the positive resolvent

Use the genuine continuous functional calculus on the complex spectrum of the
positive contraction, identified with a subset of the real unit interval.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

open CyclicSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectrum_point (R : H →L[ℂ] H) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)
    (z : spectrum ℂ R) : z.val.re ∈ Set.Icc (0:ℝ) 1 ∧ (z.val.re : ℂ) = z.val := by
  have es : (algebraMap ℝ ℂ) '' spectrum ℝ R = spectrum ℂ R :=
    hR.isSelfAdjoint.spectrumRestricts.algebraMap_image
  have hz := es.ge z.property
  obtain ⟨x, hx, he⟩ := hz
  change (x : ℂ) = z.val at he
  rw [← he]
  exact ⟨by simpa using spectrum_subset_unit R hR hn hx, by simp⟩

/-- The complex functional calculus on the resolvent interval, including continuous
functions whose imaginary part does not vanish. -/
def calculus (R : H →L[ℂ] H) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    C(unitInterval, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  let e : C(spectrum ℂ R, unitInterval) :=
    ⟨fun z => ⟨z.val.re, (spectrum_point R hR hn z).1⟩,
      (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _⟩
  (cfcHom (R := ℂ) hR.isSelfAdjoint.isStarNormal).comp (e.compStarAlgHom' ℂ ℂ)

theorem continuous_calculus (R : H →L[ℂ] H) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    Continuous (calculus R hR hn) :=
  (cfcHom_continuous (R := ℂ) hR.isSelfAdjoint.isStarNormal).comp (ContinuousMap.continuous_precomp _)

@[simp] theorem calculus_coord (R : H →L[ℂ] H) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    calculus R hR hn complexTime = R := by
  unfold calculus
  rw [StarAlgHom.comp_apply]
  convert cfcHom_id (R := ℂ) hR.isSelfAdjoint.isStarNormal using 2
  ext z
  exact (spectrum_point R hR hn z).2

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
