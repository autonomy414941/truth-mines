module

public import TruthMines.Results.MatrixTrace.Model
public import TruthMines.Core.InformationTheory.FiniteExperiment.ComplexExpectation

/-!
# From a complex test to a bounded real test
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {ι : Type} {F : ι → ℂ} {A : ℝ}

variable {P Q : Experiment ι}

lemma project (hP : ∀ U, 0 < P.mass U → ‖F U‖ ≤ exp A)
    (hQ : ∀ U, 0 < Q.mass U → ‖F U‖ ≤ exp A)
    (hg : 0 < ‖cm P F - cm Q F‖) :
    ∃ T : ι → ℝ, bounded T ∧ P.E T - Q.E T = exp (-A)*‖cm P F - cm Q F‖ := by
  obtain ⟨T,hT,he⟩ := exists_real_test_of_cm_gap P Q (exp_pos A) hP hQ hg
  exact ⟨T,hT,by simpa only [Real.exp_neg] using he⟩

end

end TruthMines.Results.MatrixTrace
