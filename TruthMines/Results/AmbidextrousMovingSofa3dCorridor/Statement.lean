module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Statements for the 3D Snaky-Corridor Moving Sofa Upper Bounds

Problem 6.64 of Georgiev, Gómez-Serrano, Tao, and Wagner (`arXiv:2511.02864`) and O'Rourke (2016,
MathOverflow Q246914; formalized in Definition 2.1 of Tang, `arXiv:2610.14051`) ask for the
supremum volume `V*(K_M)` (and specifically `V*(K_4)` at `M = 4`) of a connected solid `B ⊂ ℝ³`
that can move continuously by `SO(3)` rigid motions from `ChamberSX` to `ChamberSZM M` inside the
three-dimensional snaky corridor `CorridorKM M`.

This module states the three settled upper-bound claims:
1. `Claim.longSnakyCorridorUpperBoundFourteenFifths`: `V*(K_M) ≤ 14 / 5` for all `M > 2 + √2`.
2. `Claim.longSnakyCorridorBeatsTwoSqrtTwo`: existence of an explicit constant `c < 2√2`
   bounding `V*(K_M)` for all `M > 2 + √2`.
3. `Claim.snakyCorridorK4UpperBound557Div200`: `V*(K_4) ≤ 557 / 200` at `M = 4`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.AmbidextrousMovingSofa3dCorridor

open MeasureTheory

noncomputable section

/-- A point in Euclidean 3-space `ℝ³`. -/
abbrev Pt3 := Fin 3 → ℝ

/-- A `3 × 3` real matrix. -/
abbrev Mat3 := Fin 3 → Fin 3 → ℝ

def ChamberSX : Set Pt3 :=
  {p | p 0 ≤ 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

def ChamberSY : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 5 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

def ChamberSZ : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 5 ≤ p 1 ∧ p 1 ≤ 6 ∧ 0 ≤ p 2}

def CorridorK4 : Set Pt3 :=
  ChamberSX ∪ ChamberSY ∪ ChamberSZ

def det3 (R : Mat3) : ℝ :=
  R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1) -
  R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0) +
  R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0)

def matVec3 (R : Mat3) (q : Pt3) : Pt3 :=
  fun i => R i 0 * q 0 + R i 1 * q 1 + R i 2 * q 2

def rigidMap (R : Mat3) (t q : Pt3) : Pt3 :=
  fun i => matVec3 R q i + t i

def IsSO3 (R : Mat3) : Prop :=
  (∀ i j : Fin 3, R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0) ∧
  det3 R = 1

/-- Middle arm `[0, 1] × [0, 1 + M] × [0, 1]` of the snaky corridor `K_M` of clear length `M`. -/
def ChamberSYM (M : ℝ) : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 + M ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

/-- Exit arm `[0, 1] × [1 + M, 2 + M] × [0, ∞)` of the snaky corridor `K_M`. -/
def ChamberSZM (M : ℝ) : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 + M ≤ p 1 ∧ p 1 ≤ 2 + M ∧ 0 ≤ p 2}

/-- Three-dimensional snaky corridor `K_M = S_X ∪ S_Y(M) ∪ S_Z(M)`. -/
def CorridorKM (M : ℝ) : Set Pt3 :=
  ChamberSX ∪ ChamberSYM M ∪ ChamberSZM M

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

/-- **Universal `14 / 5` Upper Bound for Long 3D Snaky Corridors (`M > 2 + √2`)**:
Every bounded connected body transiting `CorridorKM M` (`M > 2 + √2`) by continuous `SO(3)` rigid
motions has volume at most `14 / 5 = 2.80`, strictly improving Tomar's `2√2 ≈ 2.828427` bound. -/
def Claim.longSnakyCorridorUpperBoundFourteenFifths : Prop :=
  ∀ M : ℝ, 2 + Real.sqrt 2 < M → SnakyCorridorVolumeUpperBound M (14 / 5)

/-- **Strict Improvement Below `2√2` for Long 3D Snaky Corridors (`M > 2 + √2`)**:
There exists an explicit constant `c < 2√2` bounding the volume of every bounded connected body
transiting `CorridorKM M` for all `M > 2 + √2`. -/
def Claim.longSnakyCorridorBeatsTwoSqrtTwo : Prop :=
  ∃ c : ℝ, c < 2 * Real.sqrt 2 ∧ ∀ M : ℝ, 2 + Real.sqrt 2 < M → SnakyCorridorVolumeUpperBound M c

/-- **`557 / 200` (`2.785`) Upper Bound for Problem 6.64 (`CorridorK4`, `M = 4`)**:
Every bounded connected body transiting `CorridorK4` by continuous `SO(3)` rigid motions from
`ChamberSX` to `ChamberSZ` has volume at most `557 / 200 = 2.785`. -/
def Claim.snakyCorridorK4UpperBound557Div200 : Prop :=
  ∀ (B : Set Pt3) (R_traj : ℝ → Mat3) (t_traj : ℝ → Pt3),
    Bornology.IsBounded B → IsConnected B →
    ContinuousOn R_traj (Set.Icc 0 1) →
    ContinuousOn t_traj (Set.Icc 0 1) →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ)) →
    rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX →
    rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZ →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorK4) →
    volume B ≤ ENNReal.ofReal (557 / 200)

end

end TruthMines.Results.AmbidextrousMovingSofa3dCorridor
