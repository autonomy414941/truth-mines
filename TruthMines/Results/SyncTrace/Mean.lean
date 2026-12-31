module

public import TruthMines.Results.SyncTrace.Block
public import TruthMines.Core.InformationTheory.FiniteExperiment.ComplexExpectation

/-!
# Complex expectations over a random block
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}

lemma cm_second (hf : ∀ w : Bits, ‖f w‖ ≤ (w.length:ℝ)^2 * t)
    (hs : second P ≤ H) (ht : 0 ≤ t) : ‖cm P f‖ ≤ H*t := by
  refine ((cm_norm _ _).trans (P.mono hf)).trans ?_
  simp_rw [mul_comm _ t,P.mul]
  exact mul_le_mul_of_nonneg_left hs ht

lemma cm_snoc (C : Emission) (x : Bits) (b : Sym) (f : Signal) :
    cm (reads C (x++[b])) f = cm (reads C x) (fun u => cm (C b) (fun w => f (u++w))) := by
  apply Complex.ext <;> simp only [cm,reads_snoc]

/-- The probability generating function of the emitted length. -/
def pgf (P : Experiment Bits) (z : ℂ) := cm P fun w => z^w.length

lemma pgf_one (P : Experiment Bits) : pgf P 1 = 1 := by simp [pgf,cm_const]

lemma Regular.pgf_eq (hC : Regular C H n) (b : Sym) (z : ℂ) :
    pgf (C b) z = pgf (C 0) z := by
  apply Complex.ext
  · exact hC.common b (fun i => (z^i).re)
  exact hC.common b (fun i => (z^i).im)

end

end TruthMines.Results.SyncTrace
