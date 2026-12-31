module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace
public import TruthMines.Results.MatrixTrace.Statement

/-!
# Statements for quasipolynomial worst-case hypermatrix trace reconstruction

Declares `Tensor`, `Full`, `Axes`, `whole`, `restrict`, `masks`, `slices`,
and the headline claim `Claim.hypermatrix_trace_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Real Filter MatrixTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

/-- A zero-dimensional array is one bit. Higher-dimensional arrays
are lists of parallel slices. -/
def Tensor : ℕ → Type
  | 0 => Sym
  | d+1 => List (Tensor d)

instance (d : ℕ) : Inhabited (Tensor d) := by
  cases d
  · exact ⟨(0 : Sym)⟩
  · exact ⟨[]⟩

def Full (n : ℕ) : (d : ℕ) → Tensor d → Prop
  | 0, _ => True
  | d+1, U => List.length U = n ∧ ∀ x : Tensor d, List.Mem x U → Full n d x

/-- An ordered index list on each axis. -/
def Axes : ℕ → Type
  | 0 => Unit
  | d+1 => List ℕ × Axes d

def whole (n : ℕ) : (d : ℕ) → Axes d
  | 0 => ()
  | d+1 => (List.range n, whole n d)

/-- The same inner mask J is used for every outer slice. All lookups
in a sample from a full tensor are inside the corresponding list. -/
def restrict : (d : ℕ) → Axes d → Tensor d → Tensor d
  | 0, _, x => x
  | d+1, (I,J), U => (I.map (entry (U : List (Tensor d)))).map (restrict d J)

/-- Independent deletions on the ordered index lists. -/
def masks (p : Parameter) : (d : ℕ) → Axes d → Experiment (Axes d)
  | 0, _ => Experiment.point ()
  | d+1, (I,J) => joint (trace p I) (masks p d J)

def slices (p : Parameter) (n d : ℕ) (U : Tensor d) : Experiment (Tensor d) :=
  push (masks p d (whole n d)) fun I => restrict d I U

/-- At every fixed deletion probability in (0,1), the side-length
threshold is independent of the dimension. The decoder sees only
the nested lists of surviving bits. -/
def Claim.hypermatrix_trace_reconstruction : Prop :=
  ∀ (p : Parameter),
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → ∃ (m : ℕ) (D : List (Tensor d) → Tensor d),
      (m:ℝ) ≤ exp (15*(log n)^(2*d^2+134*d)) ∧ ∀ X, Full n d X →
        prob (sample (slices p n d X) m) (fun u => D u ≠ X) ≤ exp (-((n:ℝ)^d))

end

end TruthMines.Results.HyperTrace
