module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Statements for the Five-Stage Upper Bound on Lebesgue's Universal Covering Problem

Defines the foundational Euclidean-plane covering definitions (`Plane`, `IsDiameterAtMostOne`,
`IsUniversalCover`, `lebesgueUniversalCoverConstant`, `convexLebesgueUniversalCoverConstant`)
extracted verbatim from `Defs.lean` and `GentleStageBound.lean`, and declares the six settled
`Claim.*` propositions proved in `TruthMines.Results.LebesgueUniversalCovering.Solution`. Open
questions are preserved verbatim in `TruthMines.Results.LebesgueUniversalCovering.Questions`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory

/-- The Euclidean plane `ℝ²` equipped with the standard `L²` inner product and metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A planar set `S` has Euclidean diameter at most `1` if all pairwise distances in `S` are `≤ 1`. -/
def IsDiameterAtMostOne (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

/-- **Lebesgue's Universal Cover Predicate (1914)**:
A subset `C ⊆ ℝ²` is a universal cover for planar sets of diameter at most `1` if every planar set
`S` satisfying `∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1` admits a planar rigid motion (isometry) `f`
mapping `S` into `C`. -/
def IsUniversalCover (C : Set Plane) : Prop :=
  ∀ S : Set Plane, IsDiameterAtMostOne S → ∃ f : Plane ≃ᵢ Plane, f '' S ⊆ C

/-- **Lebesgue's Universal Covering Constant (1914)**:
The infimum of two-dimensional Lebesgue measure `volume C` over all planar universal covers
`C ⊆ Plane` for sets of diameter at most `1`. -/
noncomputable def lebesgueUniversalCoverConstant : ENNReal :=
  ⨅ (C : Set Plane) (_ : IsUniversalCover C), volume C

/-- **Convex Lebesgue Universal Covering Constant**:
The infimum of two-dimensional Lebesgue measure `volume C` over all convex planar universal covers
`C ⊆ Plane` for sets of diameter at most `1`. -/
noncomputable def convexLebesgueUniversalCoverConstant : ENNReal :=
  ⨅ (C : Set Plane) (_ : Convex ℝ C ∧ IsUniversalCover C), volume C

end TruthMines.LebesgueUniversalCovering

namespace TruthMines.Results.LebesgueUniversalCovering

open MeasureTheory
open TruthMines.LebesgueUniversalCovering

/-- **Five-Stage Convex Universal Cover Theorem (`< 8440875 / 10000000 = 0.8440875`)**:
There exists a convex planar universal cover for sets of diameter at most `1` with two-dimensional
Lebesgue measure strictly less than `8440875 / 10000000`. -/
def Claim.exists_convex_universal_cover_lt_gentle_bound : Prop :=
  ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ C ∧
    IsUniversalCover C ∧
    volume C < ENNReal.ofReal (8440875 / 10000000 : ℝ)

/-- Lebesgue's universal covering constant (over arbitrary planar sets) is strictly less than
`8440875 / 10000000 = 0.8440875`. -/
def Claim.lebesgueUniversalCoverConstant_lt_gentle_bound : Prop :=
  lebesgueUniversalCoverConstant < ENNReal.ofReal (8440875 / 10000000 : ℝ)

/-- Lebesgue's universal covering constant is strictly below Philip Gibbs's `2018` upper bound
(`0.844093594386…`). -/
def Claim.lebesgueUniversalCoverConstant_lt_gibbs_bound : Prop :=
  lebesgueUniversalCoverConstant < ENNReal.ofReal (8440935943 / 10000000000 : ℝ)

/-- The convex Lebesgue universal covering constant is strictly less than
`8440875 / 10000000 = 0.8440875`. -/
def Claim.convexLebesgueUniversalCoverConstant_lt_gentle_bound : Prop :=
  convexLebesgueUniversalCoverConstant < ENNReal.ofReal (8440875 / 10000000 : ℝ)

/-- The convex Lebesgue universal covering constant is strictly less than
`168817577271531 / 200000000000000`. -/
def Claim.convexLebesgueUniversalCoverConstant_lt_uyar_bound : Prop :=
  convexLebesgueUniversalCoverConstant < ENNReal.ofReal (168817577271531 / 200000000000000 : ℝ)

/-- Lebesgue's universal covering constant is strictly less than
`168817577271531 / 200000000000000`. -/
def Claim.lebesgueUniversalCoverConstant_lt_uyar_bound : Prop :=
  lebesgueUniversalCoverConstant < ENNReal.ofReal (168817577271531 / 200000000000000 : ℝ)

end TruthMines.Results.LebesgueUniversalCovering
