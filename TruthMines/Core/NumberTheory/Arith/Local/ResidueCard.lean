-- SPDX-License-Identifier: MIT
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! Cardinality of the residue field of a local ring. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.Local

/-- Residue field cardinality `q = |R ⧸ 𝔪_R|` of a local commutative ring `R`. -/
def residueCard (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  Nat.card (IsLocalRing.ResidueField R)

theorem residueCard_one_lt (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] :
    1 < residueCard R :=
  Finite.one_lt_card

theorem residueCard_pos (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] :
    0 < residueCard R :=
  zero_lt_one.trans (residueCard_one_lt R)

end TruthMines.Core.NumberTheory.Arith.Local
