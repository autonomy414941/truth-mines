import TruthMines.Frontier
import TruthMines.RadoBallCovering.Questions
import TruthMines.RadoLatticeCovering.GeneralBound
import TruthMines.RadoLatticeCovering.D4AndE8

/-!
# Named Questions and Frontier for General-Dimension Shrunken-Lattice Covering Bounds

This module:
1. Settles the open `#frontier` question `TruthMines.RadoBallCovering.RadoUnitBalls4DBeatsD4`
   with the explicit ratio `413 / 10000 = 0.0413 > π² / 256 ≈ 0.038553` (`+7.12%`).
2. Registers four newly proved `@[open_question]` results:
   - `RadoUnitBallsUniversalBeatsBlichfeldt`: universal non-sharpness of Blichfeldt's 1949 bound
     for every dimension `d ≥ 2` and every full-rank lattice `L ⊂ ℝ^d`.
   - `RadoUnitBalls4D413Div10000`: explicit 4D lower bound `UnitBallCoveringRatio 4 (413 / 10000)`.
   - `RadoUnitBalls8DBeatsE8`: breaking the classical Blichfeldt–`E₈` bound `π⁴ / 98304` in `ℝ⁸`.
   - `RadoUnitBalls8D126Div100000`: explicit 8D lower bound
     `UnitBallCoveringRatio 8 (126 / 100000)` (`+27.16%` over Blichfeldt–`E₈`).
3. Registers two open next questions in `#frontier`:
   - `RadoUnitBalls24DTripleLeech`: tripling the classical Blichfeldt–Leech bound in `ℝ²⁴`.
   - `RadoUnitBalls4DStrictlyBelowSixteenth`: whether `f(B⁴) < 1 / 16`.
-/

set_option autoImplicit false

namespace TruthMines.RadoLatticeCovering

open TruthMines.RadoDiskCovering (intVec)
open TruthMines.RadoBallCovering (UnitBallCoveringRatio radoUnitBallConstant)

/-! ## Settling the existing 4D `#frontier` question -/

/-- **Resolution of `TruthMines.RadoBallCovering.RadoUnitBalls4DBeatsD4`**:
Every finite collection of closed unit balls in `ℝ⁴` admits a pairwise-disjoint subcollection
covering strictly more than the classical Blichfeldt–`D₄` fraction `π² / 256`, witnessed explicitly
by `c = 413 / 10000 = 0.0413`. -/
theorem radoUnitBalls4DBeatsD4_proved :
    TruthMines.RadoBallCovering.RadoUnitBalls4DBeatsD4 :=
  ⟨413 / 10000, d4_bound_lt_413_10000, unitBallCoveringRatio_4_413_10000⟩

/-! ## Settled questions -/

/-- **Universal Non-Sharpness of Blichfeldt's 1949 Lattice Bound (`∀ d ≥ 2, ∀ L ⊂ ℝ^d`)**:
In every dimension `d ≥ 2`, Radó's covering constant `f(B^d)` strictly exceeds the classical
Blichfeldt lattice bound `vol(B^d) / (|det L| * (4 / l₁)^d)` of every full-rank lattice `L` in
`ℝ^d` with minimal nonzero vector length `≥ l₁ > 0`. -/
@[open_question, search_keys "Rado covering problem unit balls" "Blichfeldt" "all dimensions" "lattice"]
def RadoUnitBallsUniversalBeatsBlichfeldt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (l₁ : ℝ),
      0 < l₁ →
      (∀ z : Fin d → ℤ, z ≠ 0 → l₁ ≤ ‖L (intVec z)‖) →
      unitBallVol d /
          (|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
            (4 / l₁) ^ d) < radoUnitBallConstant d

theorem radoUnitBallsUniversalBeatsBlichfeldt_proved :
    RadoUnitBallsUniversalBeatsBlichfeldt :=
  fun _ hd L _ hl₁ hmin => radoUnitBallConstant_gt_blichfeldt hd L hl₁ hmin

/-- **Explicit `413 / 10000` Lower Bound for Congruent Unit Balls in `ℝ⁴` (`0.0413`)**:
Every finite collection of closed unit balls in `ℝ⁴` contains a pairwise-disjoint subcollection
covering at least `413 / 10000` of the total union volume. -/
@[open_question, search_keys "Rado covering problem unit balls R^4" "413/10000" "D_4"]
def RadoUnitBalls4D413Div10000 : Prop :=
  UnitBallCoveringRatio 4 (413 / 10000)

theorem radoUnitBalls4D413Div10000_proved : RadoUnitBalls4D413Div10000 :=
  unitBallCoveringRatio_4_413_10000

/-- **Eight-Dimensional Congruent Unit Balls Beyond the Blichfeldt–`E₈` Lattice Bound**:
Does there exist `c > π⁴ / 98304` (the classical Blichfeldt bound for the `E₈` root lattice
of minimal spacing `4`, covolume `4⁸ / 16 = 4096`) such that every finite collection of closed unit
balls in `ℝ⁸` contains a pairwise-disjoint subcollection covering at least a fraction `c` of the
union volume? -/
@[open_question, search_keys "Rado covering problem unit balls R^8" "E_8 lattice" "pi^4/98304"]
def RadoUnitBalls8DBeatsE8 : Prop :=
  ∃ c : ℝ, Real.pi ^ 4 / 98304 < c ∧ UnitBallCoveringRatio 8 c

theorem radoUnitBalls8DBeatsE8_proved : RadoUnitBalls8DBeatsE8 :=
  ⟨126 / 100000, e8_bound_lt_126_100000, unitBallCoveringRatio_8_126_100000⟩

/-- **Explicit `126 / 100000` Lower Bound for Congruent Unit Balls in `ℝ⁸` (`0.00126`)**:
Every finite collection of closed unit balls in `ℝ⁸` contains a pairwise-disjoint subcollection
covering at least `126 / 100000` of the total union volume (`+27.16%` above Blichfeldt–`E₈`). -/
@[open_question, search_keys "Rado covering problem unit balls R^8" "126/100000" "f(B^8)"]
def RadoUnitBalls8D126Div100000 : Prop :=
  UnitBallCoveringRatio 8 (126 / 100000)

theorem radoUnitBalls8D126Div100000_proved : RadoUnitBalls8D126Div100000 :=
  unitBallCoveringRatio_8_126_100000

/-! ## Open next questions in the vein -/

/-- **Tripling the Blichfeldt–Leech Bound in `ℝ²⁴`**:
The Leech lattice `Λ₂₄` (covolume `1`, minimal length `2`, kissing number `196560`) gives the
classical Blichfeldt bound `vol(B²⁴) / 2²⁴ = π¹² / (12! * 2²⁴) ≈ 1.1501 × 10⁻¹⁰`. Applying the
shrunken-lattice engine `unitBallCoveringRatio_of_shrunkenLattice` at `s ≈ 3.804` yields a
predicted factor `≈ 3.11×`. Can one formalize `Λ₂₄` and prove an explicit covering ratio at least
three times the Blichfeldt–Leech bound? -/
@[open_question, search_keys "Rado covering problem unit balls R^24" "Leech lattice" "196560"]
def RadoUnitBalls24DTripleLeech : Prop :=
  UnitBallCoveringRatio 24 (3 * (Real.pi ^ 12 / ((Nat.factorial 12 : ℝ) * (2 : ℝ) ^ 24)))

/-- **Does `f(B⁴)` Strictly Fall Below `1 / 16`?**
In `ℝ⁴`, our shrunken-`D₄` bound and the compactness upper bound place `f(B⁴)` in
`[413 / 10000, 1 / 16] = [0.0413, 0.0625]`, while the Rankin / Davenport–Hajós elementary upper
bound `(4 + 1)(1 + √2)⁻⁴ ≈ 0.147` (Dall'Ara–Dumitrescu, `arXiv:2604.17509v3`, Theorem 6.2) is
weaker than `1 / 16`. Does `f(B⁴) < 1 / 16` hold? -/
@[open_question, search_keys "Rado covering problem unit balls R^4" "f(B^4) < 1/16"]
def RadoUnitBalls4DStrictlyBelowSixteenth : Prop :=
  radoUnitBallConstant 4 < 1 / 16

end TruthMines.RadoLatticeCovering
