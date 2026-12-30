module

public import TruthMines.Core.NumberTheory.Arith.Place.Padic

/-! # The rational place belonging to a prime -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

variable {p : ℕ} [Fact p.Prime]

def primePlace (p : ℕ) [Fact p.Prime] : Place ℚ :=
  .fin (PPlace.ofHom p (algebraMap ℚ ℚ_[p])).val

theorem at_prime (q : ℚ) : (primePlace p).abv q = ‖(q : ℚ_[p])‖ :=
  PPlace.abv_ofHom p (algebraMap ℚ ℚ_[p]) q

end TruthMines.Core.NumberTheory.Arith
