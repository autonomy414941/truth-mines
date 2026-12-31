module

public import TruthMines.Results.AverageTrace.Statement
public import TruthMines.Results.AverageTrace.Budget

/-!
# Ordinary local testing versus average reconstruction
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

open Filter

/-- Two ordinary short inputs with no distinguishing bounded test on a read
window. There is no random shift in this obstruction. -/
def obstruction (p : Parameter) (s m : ℕ) :=
  ∃ x y : Bits, x.length = s^40+s^68 ∧ y.length = s^40+s^68 ∧ splitAt x y (s^40) ∧
    ∀ z ≤ s^40, hard p m (s^66) (m*s^15) (x.drop z) (y.drop z)

/-- Uniform in the precision m. A failure of average reconstruction at cost
8192 s^68 16^m forces indistinguishability of an ordinary short pair to
precision 3/2^m. The same pair works for every cut of its prefix. -/
theorem reconstruction_or_pair (p : Parameter) :
    ∀ᶠ s : ℕ in atTop, ∀ n m : ℕ, (n:ℝ) ≤ exp s → m ≤ s →
      (∃ decode : List Bits → Bits, risk p n (budget s m) decode ≤ exp (-(s:ℝ))) ∨
      obstruction p s m := by
  obtain ⟨c,hc⟩ := large_eventually p
  filter_upwards [hc] with s h
  intro n m hn hm
  rcases (h.scale hm).finite_reduction n (budget s m) with ho | ⟨decode,hd⟩
  · exact .inr ho
  exact .inl ⟨decode,hd.trans (h.error_small hm hn)⟩

end

end TruthMines.Results.AverageTrace
