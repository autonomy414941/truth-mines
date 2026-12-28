module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Statements for Few-Distance Sets in Real Normed Spaces

Defines `TruthMines.FewDistances.distances` and the headline claims across the package:

* `Claim.few_distances_bound`
* `Claim.two_distance_finset_ratio_above_two_le_thirty`
* `Claim.six_class_finset_le_twenty_six`
* `Claim.three_dimensional_two_distances_large_ratio_25_finset`
* `Claim.two_distance_finset_ratio_above_two_le_twenty_six`
* `Claim.threeDistance64`
* `Claim.grid64_witness`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.FewDistances

open Finset
noncomputable section

/-- All positive distances in the configuration. -/
def distances {E : Type*} [MetricSpace E] (S : Finset E) : Finset ℝ :=
  ((S ×ˢ S).image fun p => dist p.1 p.2).erase 0

end

end TruthMines.FewDistances

namespace TruthMines.Results.FewDistances

open Finset
open TruthMines.FewDistances

universe u u_1 u_2

/-- Uniform over all norms and all ratios between the distances. -/
def Claim.few_distances_bound : Prop :=
  ∀ {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset E) (k : ℕ), 1 ≤ k →
    #(distances S) ≤ k →
    #S ≤ (1 + 4 * (k+1)^8) ^ (((12*k).sqrt + 1) * Module.finrank ℝ E)

/-- In any real three-dimensional normed space, a finite two-distance set with
`0 < short` and `2 * short < long` has at most 30 points (from `FiniteRatio.Assembly`). -/
def Claim.two_distance_finset_ratio_above_two_le_thirty : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    Module.finrank ℝ E = 3 → ∀ (S : Finset E) (short long : ℝ), 0 < short →
    2 * short < long →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = short ∨ dist x y = long) →
    S.card ≤ 30

/-- The normalized upper bound for a two-distance set split into exactly six
nonempty short-distance classes. No restriction on the unit ball is imposed. -/
def Claim.six_class_finset_le_twenty_six : Prop :=
  ∀ {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    Module.finrank ℝ E = 3 → ∀ (S : Finset E) (classOf : ↥S → Fin 6),
    Function.Surjective classOf → ∀ (short long : ℝ),
    0 < short → 2 * short < long →
    (∀ x y : ↥S, x ≠ y → classOf x = classOf y → dist x.val y.val = short) →
    (∀ x y : ↥S, classOf x ≠ classOf y → dist x.val y.val = long) →
    S.card ≤ 26

/-- Uniform 25-point upper bound for two-distance sets in any real three-dimensional
normed space at sufficiently large distance ratio `R₀ * short < long`. -/
def Claim.three_dimensional_two_distances_large_ratio_25_finset : Prop :=
  ∃ R₀ : ℝ, 3 < R₀ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = 3 →
      ∀ (S : Finset E) (short long : ℝ), 0 < short → R₀ * short < long →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ‖p - q‖ = short ∨ ‖p - q‖ = long) → S.card ≤ 25

/-- 26-point upper bound for two-distance sets in any real three-dimensional
normed space with `0 < short` and `2 * short < long`. -/
def Claim.two_distance_finset_ratio_above_two_le_twenty_six : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    Module.finrank ℝ E = 3 → ∀ (S : Finset E) (short long : ℝ), 0 < short →
    2 * short < long →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = short ∨ dist x y = long) →
    S.card ≤ 26

/-- Every finite three-distance set in any three-dimensional real
normed space contains at most sixty-four points. -/
def Claim.threeDistance64 : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) (D : Finset ℝ),
    Module.finrank ℝ E = 3 → D.card ≤ 3 →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y ∈ D) →
      S.card ≤ 64

/-- The maximum norm on three coordinates admits sixty-four marks with
at most three positive distances. -/
def Claim.grid64_witness : Prop :=
  ∃ S : Finset (Fin 3 → ℝ), S.card = 64 ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y ∈ ({1, 2, 3} : Finset ℝ)

end TruthMines.Results.FewDistances
