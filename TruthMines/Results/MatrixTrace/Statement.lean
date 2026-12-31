module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# Statements for quasipolynomial worst-case matrix trace reconstruction

Declares `Grid`, `Square`, `entry`, `pick`, `columns`, `submatrix`, and the
headline claim `Claim.matrix_trace_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Real Filter
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

abbrev Grid := List Bits

def Square (n : ℕ) (U : Grid) := U.length = n ∧ ∀ x ∈ U, x.length = n

def entry {ι : Type} [Inhabited ι] (l : List ι) (i : ℕ) := l[i]?.getD default

def pick (I : List ℕ) (x : Bits) : Bits := I.map (entry x)

def columns (U : Grid) (I : List ℕ) : Grid := U.map (pick I)

/-- Deleting indices from the ordered list of columns gives a single mask
for the whole grid. Independent row deletion follows, with no side information. -/
def submatrix (p : Parameter) (n : ℕ) (U : Grid) : Experiment Grid :=
  (trace p (List.range n)).bind fun I => trace p (columns U I)

/-- For every fixed deletion probability in (0,1), at all sufficiently
large side lengths, one deterministic decoder recovers every binary
square matrix with failure probability at most exp(-n²) from at most
exp(25 (log n)^266) independent submatrix traces. -/
def Claim.matrix_trace_reconstruction : Prop :=
  ∀ (p : Parameter),
    ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (D : List Grid → Grid),
      (m:ℝ) ≤ exp (25*(log n)^266) ∧ ∀ U, Square n U →
        prob (sample (submatrix p n U) m) (fun u => D u ≠ U) ≤ exp (-(n:ℝ)^2)

end

end TruthMines.Results.MatrixTrace
