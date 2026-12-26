module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Indexing twists by primitive characters, including the character of level one -/

@[expose] public section

namespace TruthMines.Results.HybridDensity

/-- A finite order Dirichlet character, counted once at its conductor. -/
structure Twist where
  q : ℕ
  pos : 0 < q
  χ : DirichletCharacter ℂ q
  primitive : χ.IsPrimitive

end TruthMines.Results.HybridDensity

