import TruthMines.Frontier
import TruthMines.RadoDiskCovering.Defs
import TruthMines.RadoDiskCovering.VoronoiShell
import TruthMines.RadoDiskCovering.MainBound

/-!
# Named Questions and Frontier for Radó's Covering Problem on Congruent Euclidean Balls

This module registers the settled theorems breaking R. Rado's 1949 Theorem 10 lower bound
`f(B²) ≥ π / (8 √3) ≈ 0.226725` for congruent unit disks in `ℝ²` — directly resolving Open
Problem 2 of Gian Maria Dall'Ara and Adrian Dumitrescu, *"Rado's covering problem for cubes and
balls: a survey"* (`arXiv:2604.17509v3`, Section 7.2) — with the explicit constructive ratio
`571 / 2500 = 0.2284`, together with the standalone general-dimension Voronoi homothety theorem
and two open next questions in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.RadoDiskCovering

open MeasureTheory

/-! ## Settled questions -/

/-- **Dall'Ara–Dumitrescu Open Problem 2 (`arXiv:2604.17509v3`, §7.2)**:
Does there exist a covering ratio strictly larger than R. Rado's 1949 Theorem 10 lower bound
`π / (8 √3)` for congruent unit disks in `ℝ²`? -/
@[open_question, search_keys "2604.17509" "Rado covering problem unit disks" "pi/(8 sqrt 3)"]
def DallAraDumitrescuOpenProblem2 : Prop :=
  ∃ c : ℝ, Real.pi / (8 * Real.sqrt 3) < c ∧ UnitDiskCoveringRatio c

theorem dallAraDumitrescuOpenProblem2_proved : DallAraDumitrescuOpenProblem2 :=
  ⟨571 / 2500, rado_1949_bound_lt_571_2500, unitDiskCoveringRatio_571_2500⟩

/-- **Strict Improvement on Radó's Covering Constant `f(B²)`**:
The supremum covering constant `f(B²)` for congruent unit disks in `ℝ²` strictly exceeds
R. Rado's 1949 lower bound `π / (8 √3)`. -/
@[open_question, search_keys "2604.17509" "Rado 1949 Theorem 10" "Rado covering problem unit disks"]
def RadoUnitDisksBeats1949 : Prop :=
  Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant

theorem radoUnitDisksBeats1949_proved : RadoUnitDisksBeats1949 :=
  rado_unit_disks_beats_1949

/-- **Explicit `571 / 2500` Lower Bound for Congruent Unit Disks (`0.2284`)**:
Every finite collection of closed unit disks in `ℝ²` contains a pairwise-disjoint subcollection
whose union occupies at least `571 / 2500` (`0.2284`) of the total area of the union. -/
@[open_question, search_keys "2604.17509" "Rado covering congruent unit disks" "571/2500"]
def RadoUnitDisks571Div2500 : Prop :=
  UnitDiskCoveringRatio (571 / 2500)

theorem radoUnitDisks571Div2500_proved : RadoUnitDisks571Div2500 :=
  unitDiskCoveringRatio_571_2500

/-- **General-Dimension Voronoi Shell Homothety**:
For every dimension `d`, every finite set of centers `X ⊂ ℝ^d`, and every `r ∈ [0, 1]`,
shrinking every unit ball to radius `r` retains at least `r^d` of the union volume:
`ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls X r)`. -/
@[open_question, search_keys "Voronoi homothety" "union of unit balls" "Rado covering"]
def VoronoiShellHomothety : Prop :=
  ∀ (d : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ),
    0 ≤ r → r ≤ 1 →
      ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls X r)

theorem voronoiShellHomothety_proved : VoronoiShellHomothety :=
  fun _ X _ hr0 hr1 => volume_unionClosedBalls_homothety X hr0 hr1

/-! ## Open next questions in the vein -/

/-- **Quarter-Area Conjecture for Congruent Unit Disks**
(implied by Bereg–Dumitrescu–Jiang's conjecture `F(B²) = 1/4`, Open Problems 4–5 of
`arXiv:2604.17509v3`): Does Radó's covering constant for congruent unit disks in `ℝ²` equal `1/4`? -/
@[open_question, search_keys "2604.17509" "Bereg Dumitrescu Jiang" "f(B^2) = 1/4"]
def RadoUnitDisksQuarterConjecture : Prop :=
  radoUnitDiskConstant = 1 / 4

/-- **Three-Dimensional Congruent Unit Balls Beyond the Blichfeldt–FCC Lattice Bound**:
Does there exist `c > π / (24 √2)` (the classical Blichfeldt bound for the FCC lattice of
minimal spacing `4`, covolume `32 √2`) such that every finite collection of closed unit balls in
`ℝ³` contains a pairwise-disjoint subcollection covering at least a fraction `c` of the union
volume? -/
@[open_question, search_keys "2604.17509" "Rado covering unit balls R^3" "pi/(24 sqrt 2)"]
def RadoUnitBalls3DBeatsFCC : Prop :=
  ∃ c : ℝ, Real.pi / (24 * Real.sqrt 2) < c ∧
    ∀ X : Finset (EuclideanSpace ℝ (Fin 3)),
      ∃ Y ⊆ X,
        (Y : Set (EuclideanSpace ℝ (Fin 3))).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
        ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)

end TruthMines.RadoDiskCovering
