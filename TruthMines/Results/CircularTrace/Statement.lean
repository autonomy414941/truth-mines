module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# Statements for subexponential worst-case circular trace reconstruction

Declares `spin`, `circular`, `risk`, `exponent`, and the headline claim
`Claim.circular_trace_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Real Filter
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

/-- Choose a uniform cyclic shift of the output including repeated
rotations with their multiplicities. The empty word stays empty. -/
def spin (u : Bits) : Experiment Bits :=
  if h : 0 < u.length then
    push (fair (Fin u.length) (by simpa using h)) (fun i => u.rotate i.val)
  else .point u

/-- Independently delete letters with probability p.d, then rotate. -/
def circular (p : Parameter) (x : Bits) := (trace p x).bind spin

def risk (p : Parameter) (x : Bits) (m : ℕ) (D : List Bits → Bits) :=
  prob (sample (circular p x) m) (fun u => ¬List.IsRotated x (D u))

def exponent (p : Parameter) (n : ℕ) :=
  1600000 / rate p * (n:ℝ)^((2:ℝ)/3) * (log n)^131

/-- At every sufficiently large length n a single deterministic decoder
works on all circular binary words from independent deletion traces with
a fresh uniform rotation after each deletion experiment. For fixed
deletion probability p.d in (0,1), the required count is at most
exp((1600000 / (1 - p.d)) n^(2/3) (log n)^131) and the failure probability
is at most exp(-n). -/
def Claim.circular_trace_reconstruction : Prop :=
  ∀ (p : Parameter) (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (D : List Bits → Bits),
      (m:ℝ) ≤ exp (exponent p n) ∧ (m:ℝ) ≤ exp (ε*n) ∧
        ∀ x : Bits, x.length = n → risk p x m D ≤ exp (-(n:ℝ))

end

end TruthMines.Results.CircularTrace
