module

public import TruthMines.Core.NumberTheory.Arith.Local.Basic

/-!
# Cardinality of the residue field of the p-adic integers

The residue-cardinality form for Mathlib's p-adic integers is transported
from `card_res_qp` via the canonical integer-ring equivalence. The
Hasse and Euler-factor calculations use this same form.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Arith.Local

/-- The residue field of the p-adic integers has cardinality p. -/
theorem natCard_residueField_padicInt (p : ℕ) [Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv (equivZp p)).toEquiv]
  exact card_res_qp p

end TruthMines.Core.NumberTheory.Arith.Local
