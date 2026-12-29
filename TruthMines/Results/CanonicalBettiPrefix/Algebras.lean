module

public import TruthMines.Core.RingTheory.LocalHomological.AugmentedRationalAlgebra
public import Mathlib.RingTheory.DualNumber

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open TruthMines.Core.RingTheory.LocalHomological
open scoped TensorProduct

namespace AugAlg

/-- The standard commutative square-zero algebra ℚ ⊕ ℚ^e. -/
def square (e : ℕ) : AugAlg where
  R := TrivSqZeroExt ℚ (Fin e → ℚ)
  ring := inferInstance
  algebra := inferInstance
  finite := by
    exact inferInstanceAs (FiniteDimensional ℚ (ℚ × (Fin e → ℚ)))
  ε := TrivSqZeroExt.fstHom ℚ ℚ (Fin e → ℚ)
  nil x hx := by
    rw [TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst]
    change x.fst = 0 at hx
    rw [hx]; exact IsNilpotent.zero

/-- A tensor product indexed by a list of square-zero dimensions. -/
def family : List ℕ → AugAlg
  | [] => TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial
  | e::es => (square (2^e)).tensor (family es)

end AugAlg

end TruthMines.Results.CanonicalBettiPrefix
