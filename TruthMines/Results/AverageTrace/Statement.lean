module

public import TruthMines.Results.LargeAlphabetDeletion.Statement
public import TruthMines.Results.RepeatChannel.Statement
public import TruthMines.Results.MultiTrace.Statement

/-!
# Statements for average-case deletion trace reconstruction

Declares `Bits`, `Sym`, `Test`, `source`, `selectBits`, `rate`, `toss`, `trace`,
`flag`, `prob`, `total`, `risk`, and the headline claim
`Claim.average_trace_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real Filter LargeAlphabetDeletion RepeatChannel MultiTrace

variable {α : Type}

abbrev Bits := Word 2
abbrev Sym := Fin 2
abbrev Test := Bits → ℝ

def source := sample (letter (q := 2) (by decide))

def selectBits : List Bool → List α → List α
  | b::u, a::x => if b then a :: selectBits u x else selectBits u x
  | _, _ => []

def rate (p : Parameter) := 1 - p.d

def toss (p : Parameter) := law p.bit (fun b => (p.bit_pos b).le) p.bit_sum

/-- Each source position survives independently with probability 1 − d. -/
def trace (p : Parameter) (x : List α) :=
  push (sample (toss p) x.length) (fun u => selectBits u x)

open scoped Classical in
def flag (A : Prop) : ℝ := if A then 1 else 0

def prob (P : Experiment α) (A : α → Prop) := P.E (fun a => flag (A a))

def total (f : α → ℝ) (x : List α) := (x.map f).sum

def risk (p : Parameter) (n t : ℕ) (decode : List Bits → Bits) :=
  (source n).E fun x => prob (sample (trace p x) t) (fun r => decode r ≠ x)

/-- For every fixed deletion probability strictly between zero and one,
and all sufficiently large n, a deterministic decoder recovers an iid fair
binary word with failure probability at most 1/n. The number of independent
traces is at most exp(10^44 (log log n)^131). -/
def Claim.average_trace_reconstruction : Prop :=
  ∀ (p : Parameter),
    ∀ᶠ n : ℕ in atTop, ∃ (t : ℕ) (decode : List Bits → Bits),
      (t:ℝ) ≤ exp (10^44*(log (log n))^131) ∧ risk p n t decode ≤ 1/n

end

end TruthMines.Results.AverageTrace
