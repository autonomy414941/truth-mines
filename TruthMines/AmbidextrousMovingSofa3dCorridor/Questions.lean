import TruthMines.Frontier
import TruthMines.AmbidextrousMovingSofa3dCorridor.TwoAngleUpperBound

/-!
# Named Questions and Frontier for the 3D Snaky-Corridor Moving Sofa Problem

Problem 6.64 of Georgiev, Gómez-Serrano, Tao, and Wagner (`arXiv:2511.02864`) and O'Rourke (2016,
MathOverflow Q246914; formalized in Definition 2.1 of Tang, `arXiv:2610.14051`) ask for the
supremum volume `V*(K_M)` (and specifically `V*(K_4)` at `M = 4`) of a connected solid `B ⊂ ℝ³`
that can move continuously by `SO(3)` rigid motions from `ChamberSX` to `ChamberSZM M` inside the
three-dimensional snaky corridor `CorridorKM M`.

Prior external upper bounds were `V*(K_4) ≤ 7.8691` and `≤ 3.4083` (Tang, Oct 2026,
`arXiv:2610.14050`) and `V*(K_M) ≤ 2√2 ≈ 2.8284271247` for all `M > 2 + √2` (Tomar, Dec 3, 2026,
Zenodo `10.5281/zenodo.24644779`, `PALOMAR-2026-12-03-000035`).

This module registers our two-angle `SO(3)` upper bounds `V*(K_M) ≤ 14 / 5 = 2.80 < 2√2` for all
`M > 2 + √2` and `V*(K_4) ≤ 557 / 200 = 2.785 < 2√2` at `M = 4`, together with the open sub-`2`
upper-bound question for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.AmbidextrousMovingSofa3dCorridor

open MeasureTheory

/-- Any bounded connected set `B ⊂ ℝ³` admitting a continuous `SO(3)` rigid transit from
`ChamberSX` to `ChamberSZM M` inside `CorridorKM M` has 3D Lebesgue volume at most `c`. -/
def SnakyCorridorVolumeUpperBound (M c : ℝ) : Prop :=
  ∀ (B : Set Pt3) (R_traj : ℝ → Mat3) (t_traj : ℝ → Pt3),
    Bornology.IsBounded B → IsConnected B →
    ContinuousOn R_traj (Set.Icc 0 1) →
    ContinuousOn t_traj (Set.Icc 0 1) →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ)) →
    rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX →
    rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZM M →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorKM M) →
    volume B ≤ ENNReal.ofReal c

/-! ## Settled questions -/

/-- **Universal `14 / 5` Upper Bound for Long 3D Snaky Corridors (`M > 2 + √2`)**:
Every bounded connected body transiting `CorridorKM M` (`M > 2 + √2`) by continuous `SO(3)` rigid
motions has volume at most `14 / 5 = 2.80`, strictly improving Tomar's `2√2 ≈ 2.828427` bound. -/
@[open_question, search_keys "3D moving sofa" "snaky corridor" "2511.02864" "2610.14050" "24644779"]
def LongSnakyCorridorUpperBoundFourteenFifths : Prop :=
  ∀ M : ℝ, 2 + Real.sqrt 2 < M → SnakyCorridorVolumeUpperBound M (14 / 5)

theorem longSnakyCorridorUpperBoundFourteenFifths_proved :
    LongSnakyCorridorUpperBoundFourteenFifths :=
  fun _ hM _ _ _ hB hC hRc htc hSO3 h0 h1 hc =>
    corridorKM_volume_le_fourteen_fifths hM hB hC hRc htc hSO3 h0 h1 hc

/-- **Strict Improvement Below `2√2` for Long 3D Snaky Corridors (`M > 2 + √2`)**:
Does there exist an explicit constant `c < 2√2` bounding the volume of every bounded connected body
transiting `CorridorKM M` for all `M > 2 + √2`? -/
@[open_question, search_keys "snake-shaped corridor" "2*sqrt(2)" "24644779" "PALOMAR-2026-12-03-000035"]
def LongSnakyCorridorBeatsTwoSqrtTwo : Prop :=
  ∃ c : ℝ, c < 2 * Real.sqrt 2 ∧ ∀ M : ℝ, 2 + Real.sqrt 2 < M → SnakyCorridorVolumeUpperBound M c

theorem longSnakyCorridorBeatsTwoSqrtTwo_proved :
    LongSnakyCorridorBeatsTwoSqrtTwo :=
  ⟨14 / 5, fourteen_fifths_lt_two_mul_sqrt_two, longSnakyCorridorUpperBoundFourteenFifths_proved⟩

/-- **`557 / 200` (`2.785`) Upper Bound for Problem 6.64 (`CorridorK4`, `M = 4`)**:
Every bounded connected body transiting `CorridorK4` by continuous `SO(3)` rigid motions from
`ChamberSX` to `ChamberSZ` has volume at most `557 / 200 = 2.785`. -/
@[open_question, search_keys "Problem 6.64" "2511.02864" "2610.14051" "CorridorK4" "3D moving sofa"]
def SnakyCorridorK4UpperBound557Div200 : Prop :=
  ∀ (B : Set Pt3) (R_traj : ℝ → Mat3) (t_traj : ℝ → Pt3),
    Bornology.IsBounded B → IsConnected B →
    ContinuousOn R_traj (Set.Icc 0 1) →
    ContinuousOn t_traj (Set.Icc 0 1) →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ)) →
    rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX →
    rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZ →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorK4) →
    volume B ≤ ENNReal.ofReal (557 / 200)

theorem snakyCorridorK4UpperBound557Div200_proved :
    SnakyCorridorK4UpperBound557Div200 :=
  fun _ _ _ hB hC hRc htc hSO3 h0 h1 hc =>
    corridorK4_volume_le_557_div_200 hB hC hRc htc hSO3 h0 h1 hc

/-! ## Open next question in the vein -/

/-- **Sub-`2` Upper Bound Question for the 3D Snaky Corridor `CorridorK4` (`M = 4`)**:
Does every bounded connected body transiting `CorridorK4` by continuous `SO(3)` rigid motions have
volume at most `2`? -/
@[open_question, search_keys "Problem 6.64" "2511.02864" "24541432" "3D moving sofa volume 2"]
def SnakyCorridorK4UpperBoundTwo : Prop :=
  ∀ (B : Set Pt3) (R_traj : ℝ → Mat3) (t_traj : ℝ → Pt3),
    Bornology.IsBounded B → IsConnected B →
    ContinuousOn R_traj (Set.Icc 0 1) →
    ContinuousOn t_traj (Set.Icc 0 1) →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ)) →
    rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX →
    rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZ →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorK4) →
    volume B ≤ ENNReal.ofReal 2

end TruthMines.AmbidextrousMovingSofa3dCorridor
