module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# Statements for worst-case trace reconstruction over oblivious synchronization channels

Declares `countMean`, `BlockChannel`, `BlockChannel.Light`, `BlockChannel.ones`,
`BlockChannel.emit`, `BlockChannel.read`, `BlockChannel.batch`, `BlockChannel.failure`,
and the headline claim `Claim.sync_trace_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Real Filter
open TruthMines.Core.InformationTheory.UniformAverage (ind)

def countMean (P : Experiment Bits) (b : Sym) := P.E fun w => w.count b

/-- Each input letter is replaced independently by a binary word. Its
length has distribution p for either input. Conditional on length k
the distribution of the whole word may depend on the input letter.
The output contains no markers delimiting words. -/
structure BlockChannel where
  p : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ p k
  total : HasSum p 1
  law : Sym → ℕ → Experiment Bits
  support : ∀ b k w, 0 < (law b k).mass w → w.length = k

namespace BlockChannel

variable (D : BlockChannel)

def Light : Prop := ∃ c : ℝ, 0 < c ∧ Summable (fun k => D.p k * exp (c*k))

def ones (b : Sym) : ℝ := ∑' k, D.p k * countMean (D.law b k) 1

/-- Expected value of a bounded real test on one emission. -/
def emit (b : Sym) (f : Test) := ∑' k, D.p k * (D.law b k).E f

/-- Expected value on the concatenation of independent emissions. -/
def read : Bits → Test → ℝ
  | [], f => f []
  | b::x, f => D.emit b fun w => read x (fun y => f (w++y))

/-- Expected value on a list of independent traces of the same word. -/
def batch (x : Bits) : ℕ → (List Bits → ℝ) → ℝ
  | 0, F => F []
  | k+1, F => D.read x fun w => batch x k fun u => F (w::u)

def failure (x : Bits) (k : ℕ) (decode : List Bits → Bits) :=
  D.batch x k fun u => ind (decode u ≠ x)

end BlockChannel

/-- For every fixed binary block channel with a common length law,
a finite positive exponential moment and different expected one counts,
one deterministic decoder for each sufficiently large length n works
simultaneously for all words of that length. It uses at most
exp(11 (log n)^131) independent traces and has exponentially small error.
This is a sample bound, with no bound on decoding time. -/
def Claim.sync_trace_reconstruction : Prop :=
  ∀ (D : BlockChannel), D.Light → D.ones 0 ≠ D.ones 1 →
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (decode : List Bits → Bits),
      (k:ℝ) ≤ exp (11*(log n)^131) ∧ ∀ x : Bits, x.length = n →
        D.failure x k decode ≤ exp (-(a*n))

end

end TruthMines.Results.SyncTrace
