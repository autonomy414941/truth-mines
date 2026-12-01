import TruthMines.Frontier
import TruthMines.RadoDiskCovering.Questions
import TruthMines.RadoBallCovering.Defs
import TruthMines.RadoBallCovering.MainBound

/-!
# Named Questions and Frontier for Radó's Covering Problem on 3D and Higher-Dimensional Unit Balls

This module settles the open `#frontier` question `TruthMines.RadoDiskCovering.RadoUnitBalls3DBeatsFCC`
with the explicit constructive ratio `9661 / 100000 = 0.09661` (and the exact symbolic bound
`65267 * π / (1500625 * √2) ≈ 0.0966176`, a factor `1566408 / 1500625 > 1.0438` above the
classical Blichfeldt–FCC bound `π / (24 √2) ≈ 0.092560`), complementing the classical upper bound
`f(B^d) ≤ 1 / 2^d` proved in `Defs.lean` for every `d ≥ 1`, and registers two open follow-up
questions in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.RadoBallCovering

/-! ## Settling the existing 3D `#frontier` question -/

/-- **Resolution of `TruthMines.RadoDiskCovering.RadoUnitBalls3DBeatsFCC`**:
Every finite collection of closed unit balls in `ℝ³` admits a pairwise-disjoint subcollection
covering strictly more than the classical Blichfeldt–FCC fraction `π / (24 √2)` of the union
volume, witnessed explicitly by `c = 9661 / 100000 = 0.09661`. -/
theorem radoUnitBalls3DBeatsFCC_proved :
    TruthMines.RadoDiskCovering.RadoUnitBalls3DBeatsFCC :=
  ⟨9661 / 100000, fcc_bound_lt_9661_100000, unitBallCoveringRatio_3_9661_100000⟩

/-! ## Settled questions -/

/-- **Exact Symbolic 3D Improvement over Blichfeldt–FCC**:
Every finite collection of closed unit balls in `ℝ³` admits a pairwise-disjoint subcollection
covering at least `65267 * π / (1500625 * √2)` (`= (1566408 / 1500625) * (π / (24 √2))`) of the
total union volume. -/
@[open_question, search_keys "Rado covering problem unit balls R^3" "pi/(24 sqrt 2)" "65267"]
def RadoUnitBalls3DSymbolicBound : Prop :=
  UnitBallCoveringRatio 3 (65267 * Real.pi / (1500625 * √2))

theorem radoUnitBalls3DSymbolicBound_proved : RadoUnitBalls3DSymbolicBound :=
  unitBallCoveringRatio_3_symbolic

/-- **Explicit `9661 / 100000` Lower Bound for Congruent Unit Balls in `ℝ³` (`0.09661`)**:
Every finite collection of closed unit balls in `ℝ³` contains a pairwise-disjoint subcollection
whose union occupies at least `9661 / 100000` of the total union volume. -/
@[open_question, search_keys "Rado covering problem unit balls R^3" "9661/100000" "f(B^3)"]
def RadoUnitBalls3D9661Div100000 : Prop :=
  UnitBallCoveringRatio 3 (9661 / 100000)

theorem radoUnitBalls3D9661Div100000_proved : RadoUnitBalls3D9661Div100000 :=
  unitBallCoveringRatio_3_9661_100000

/-! ## Open next questions in the vein -/

/-- **Four-Dimensional Congruent Unit Balls Beyond the Blichfeldt–`D₄` Lattice Bound**:
Does there exist `c > π² / 256` (the classical Blichfeldt bound for the Hurwitz `D₄` lattice of
minimal spacing `4`, covolume `128`) such that every finite collection of closed unit balls in
`ℝ⁴` contains a pairwise-disjoint subcollection covering at least a fraction `c` of the union
volume? -/
@[open_question, search_keys "Rado covering problem unit balls R^4" "D_4 lattice" "pi^2/256"]
def RadoUnitBalls4DBeatsD4 : Prop :=
  ∃ c : ℝ, Real.pi ^ 2 / 256 < c ∧ UnitBallCoveringRatio 4 c

/-- **Does `f(B³)` Strictly Fall Below `1 / 8`?**
In `ℝ³`, the Rankin / Davenport–Hajós elementary upper bound `(3 + 1)(1 + √2)⁻³ ≈ 0.284`
(Dall'Ara–Dumitrescu, `arXiv:2604.17509v3`, Theorem 6.2) is weaker than the classical upper bound
`1 / 8 = 0.125`. Does Radó's covering constant for congruent unit balls in `ℝ³` satisfy
`f(B³) < 1 / 8`? -/
@[open_question, search_keys "Rado covering problem unit balls R^3" "f(B^3) < 1/8" "2604.17509"]
def RadoUnitBalls3DStrictlyBelowEighth : Prop :=
  radoUnitBallConstant 3 < 1 / 8

end TruthMines.RadoBallCovering
