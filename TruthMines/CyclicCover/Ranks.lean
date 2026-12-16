import TruthMines.SharpBias.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Extension

/-! Ranks of a tensor with input spaces indexed by S and output coordinates
indexed by O. The inputs have a common coordinate type I. -/

namespace TruthMines.CyclicCover
open AlgebraicIndependent Finset
open scoped Classical
noncomputable section

variable {F I S O : Type} [Field F] [Fintype S] [DecidableEq S] [Fintype I]

def extend (K : Type) [Field K] [Algebra F K] (T : O → (S → I) → F) : O → (S → I) → K :=
  fun o j => algebraMap F K (T o j)

def contract (T : O → (S → I) → F) (x : S → I → F) (o : O) : F :=
  ∑ j : S → I, T o j * ∏ i, x i (j i)

/-- Codimension of the zero locus of the contraction is at least r.
The algebraic matroid measures the transcendence degree of the coordinates. -/
def GeomAtLeast (T : O → (S → I) → F) (r : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] (x : S → I → E),
    (∀ o, contract (extend E T) x o = 0) →
      (matroid F E).eRk (Set.range (Function.uncurry x)) + r ≤
        (↑(Fintype.card S * Fintype.card I) : ℕ∞)

variable [Fintype F]

/-- Probability of the zero contraction, equivalently the additive-character
bias obtained by first averaging over the last slot. -/
def bias (T : O → (S → I) → F) : ℝ :=
  (Fintype.card {x : S → I → F // ∀ o, contract T x o = 0} : ℝ) /
    Fintype.card (S → I → F)

def analyticRank (T : O → (S → I) → F) : ℝ :=
  -Real.log (bias T) / Real.log (Fintype.card F)

end
end TruthMines.CyclicCover
