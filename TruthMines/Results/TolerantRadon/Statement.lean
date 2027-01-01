module

public import TruthMines.Core.Combinatorics.AntipodalShattering
public import TruthMines.Core.Geometry.TolerantPartition
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Definitions and Claims for Tolerant Radon Partitions and Neighborly Reorientations

Defines labeled affine convex hulls (`pointHull`), circuit–cocircuit orientations of matroids
(`Orientation`, `IsUniformOfRank`, `IsNeighborlyAfter`, `neighborlyCapacity`), real vector
realizations (`HasRealRealization`, `realNeighborlyCapacity`), and the headline propositions
`FiniteTolerantRadonBounds` and `GeneralizedMcMullenFormula` (Hernández-Ortiz, Knauer, and
Montejano, Question 1.5), together with five closed `Claim.*` definitions.
-/

@[expose] public section

namespace TruthMines.Results.TolerantRadon

open Finset TruthMines.Core.Geometry.TolerantTverberg
open TruthMines.Core.Combinatorics (binomialVolume)
open scoped symmDiff

/-- Hull of the points with the given labels. Different labels can coincide in space. -/
def pointHull {ι : Type*} {d : ℕ} (P : ι → Fin d → ℝ) (s : Finset ι) : Set (Fin d → ℝ) :=
  convexHull ℝ (P '' (s : Set ι))

/-- An orientation specified by a dual pair of signatures. Each positive part represents
the two opposite signed circuits (respectively cocircuits) on its support. -/
structure Orientation {n : ℕ} (M : Matroid (Fin n)) where
  circuitPlus (C : Finset (Fin n)) : M.IsCircuit (C : Set (Fin n)) →
    {p : Finset (Fin n) // p ⊆ C}
  cocircuitPlus (K : Finset (Fin n)) : M.IsCocircuit (K : Set (Fin n)) →
    {p : Finset (Fin n) // p ⊆ K}
  orthogonal : ∀ C hC K hK, (C ∩ K).Nonempty →
    (∃ i ∈ C ∩ K, i ∈ (circuitPlus C hC).val ↔ i ∈ (cocircuitPlus K hK).val) ∧
    (∃ i ∈ C ∩ K, ¬ (i ∈ (circuitPlus C hC).val ↔ i ∈ (cocircuitPlus K hK).val))

/-- The bases of the rank-`r` uniform matroid are exactly the `r`-subsets. -/
def IsUniformOfRank {n : ℕ} (M : Matroid (Fin n)) (r : ℕ) : Prop :=
  ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B.card = r

/-- After reversing the signs in `z`, each signed circuit has at least `k + 1`
elements of each sign. On a circuit, the new positive signs are the mismatches
between `z` and the original positive part. -/
def IsNeighborlyAfter {n : ℕ} {M : Matroid (Fin n)} (O : Orientation M) (k : ℕ)
    (z : Finset (Fin n)) : Prop :=
  ∀ C hC, let diff := (O.circuitPlus C hC).val ∆ z
          k < (C ∩ diff).card ∧ k < (C \ diff).card

/-- The generalized McMullen number: the supremum of the sizes at which every uniform
oriented matroid of rank `r` admits a `k`-neighborly reorientation. -/
noncomputable def neighborlyCapacity (r k : ℕ) : ENat :=
  sSup {v | ∃ n : ℕ, v = (n : ENat) ∧ r ≤ n ∧ ∀ M : Matroid (Fin n),
    IsUniformOfRank M r → ∀ O : Orientation M, ∃ z, IsNeighborlyAfter O k z}

/-- A real vector realization represents the underlying independence relation and
realizes the chosen circuit signs by coefficients of minimal linear dependencies. -/
def HasRealRealization {n : ℕ} {M : Matroid (Fin n)} (O : Orientation M) (r : ℕ) : Prop :=
  ∃ v : Fin n → Fin r → ℝ,
    (∀ S : Finset (Fin n), M.Indep (S : Set (Fin n)) ↔
      LinearIndependent ℝ (fun i : S => v i.val)) ∧
    ∀ (C : Finset (Fin n)) (hC : M.IsCircuit (C : Set (Fin n))), ∃ w : C → ℝ,
      (∑ i : C, w i • v i.val) = 0 ∧
      ∀ i : C, w i ≠ 0 ∧ (0 < w i ↔ i.val ∈ (O.circuitPlus C hC).val)

/-- The capacity restricted to real vector configurations. -/
noncomputable def realNeighborlyCapacity (r k : ℕ) : ENat :=
  sSup {v | ∃ n : ℕ, v = (n : ENat) ∧ r ≤ n ∧ ∀ M : Matroid (Fin n),
    IsUniformOfRank M r → ∀ O : Orientation M, HasRealRealization O r →
      ∃ z, IsNeighborlyAfter O k z}

/-- The two finite guarantees with the same binomial volume hypothesis. -/
def FiniteTolerantRadonBounds : Prop :=
  (∀ n d t : ℕ, 2 * binomialVolume (n - 1) d * binomialVolume n t < 2 ^ n →
    tolerantTverbergThreshold d 2 t ≤ (n : ENat)) ∧
  (∀ n r t : ℕ, 0 < r → r < n →
    2 * binomialVolume (n - 1) (n - r - 1) * binomialVolume n t < 2 ^ n →
    (n : ENat) ≤ neighborlyCapacity r t ∧ neighborlyCapacity r t ≤ realNeighborlyCapacity r t) ∧
  (∀ r : ℕ, 0 < r → neighborlyCapacity r 0 = ⊤)

/-- Hernández-Ortiz, Knauer, and Montejano, Question 1.5, in its admissible range. -/
def GeneralizedMcMullenFormula : Prop :=
  ∀ r k : ℕ, 1 ≤ k → 2 * k + 1 ≤ r →
    neighborlyCapacity r k = ((r + (r - 1) / k : ℕ) : ENat)

/-- The affine and oriented-matroid guarantees follow from antipodal shattering. -/
def Claim.finiteTolerantRadonBounds_proved : Prop :=
  FiniteTolerantRadonBounds

/-- Refutation of `GeneralizedMcMullenFormula` (at rank 78 and neighborliness 2, the formula gives
116 whereas `117 ≤ neighborlyCapacity 78 2`). -/
def Claim.not_generalizedMcMullenFormula : Prop :=
  ¬ GeneralizedMcMullenFormula

/-- Every 117 labeled points in real affine dimension 38 admit a bipartition whose hulls meet
after any two labels are deleted. -/
def Claim.tolerant_radon_117 : Prop :=
  ∀ P : Fin 117 → Fin 38 → ℝ,
    ∃ z : Finset (Fin 117), ∀ D : Finset (Fin 117), D.card ≤ 2 →
      (pointHull P (z \ D) ∩ pointHull P (zᶜ \ D)).Nonempty

/-- All four finite upper bounds in the table (`d = 15, t = 3`; `d = 38, t = 2`; `d = 1000, t = 2`;
`d = 1000, t = 5`). -/
def Claim.finite_radon_bounds : Prop :=
  tolerantTverbergThreshold 15 2 3 ≤ 64 ∧ tolerantTverbergThreshold 38 2 2 ≤ 117 ∧
  tolerantTverbergThreshold 1000 2 2 ≤ 2236 ∧ tolerantTverbergThreshold 1000 2 5 ≤ 2387

/-- The proposed values 63 and 116 are strictly below the guaranteed sizes (`64 ≤ ν(48, 3)` and
`117 ≤ ν(78, 2)`). -/
def Claim.finite_neighborliness_bounds : Prop :=
  64 ≤ neighborlyCapacity 48 3 ∧ 117 ≤ neighborlyCapacity 78 2

end TruthMines.Results.TolerantRadon
