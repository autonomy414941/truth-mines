module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Topology.Connected.Basic

/-!
# Statements for Permanental Stars: Direct-Sum Disproof, Edge Classification, and Isolation

Defines permanental stars in the Birkhoff polytope `Ω_n = doublyStochastic ℝ (Fin n)` over
Mathlib's `Matrix.permanent`, together with all five headline claims (the four individual theorems
and their bundled statement).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Results.PermanentalStars

/-- A doubly stochastic matrix `B ∈ Ω_n` is a **permanental star** if the permanent is convex
along every chord from `B` to any `A ∈ Ω_n`, i.e.
`per((1 - t) B + t A) ≤ (1 - t) per(B) + t per(A)` for all `t ∈ [0, 1]`. -/
def IsPermanentalStar {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  B ∈ doublyStochastic ℝ (Fin n) ∧
  ∀ A ∈ doublyStochastic ℝ (Fin n), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ((1 - t) • B + t • A).permanent ≤ (1 - t) * B.permanent + t * A.permanent

/-- The set of all permanental stars of order `n`. -/
def starSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {B | IsPermanentalStar B}

/-- The block direct sum `A ⊕ B` of matrices of orders `m` and `k`, indexed by `Fin (m + k)`. -/
def blockDiag {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (m + k)) (Fin (m + k)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv

/-- The doubly stochastic `2 × 2` matrix `S(x)` with diagonal `x` and off-diagonal `1 - x`. -/
def twoByTwoEdge (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![x, 1 - x], ![1 - x, x]]

/-- The transposition-edge matrix `S(x) ⊕ [1]` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def transpositionEdge (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  blockDiag (twoByTwoEdge x) (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- The three-cycle edge matrix `A_a = (1 - a) I_3 + a C` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def cycleEdge (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 - a, a, 0], ![0, 1 - a, a], ![a, 0, 1 - a]]

/-! ### Target Theorem Statements -/

/-- **Disproof of direct-sum closure of permanental stars in every order `n ≥ 3`**, with
minimality at orders `1` and `2`, the all-order identity star theorem, and the explicit
counterexample to Karuppan Chetty–Maria Arulraj (1998) Theorem 2.1, Conjecture 4.1, and the
sufficiency direction of Cheon–Wanless (2005) Conjecture 29′. -/
def DirectSumDisproofStatement : Prop :=
  (∀ B : Matrix (Fin 1) (Fin 1) ℝ, B ∈ doublyStochastic ℝ (Fin 1) → IsPermanentalStar B) ∧
  (∀ B : Matrix (Fin 2) (Fin 2) ℝ, B ∈ doublyStochastic ℝ (Fin 2) → IsPermanentalStar B) ∧
  (∀ m : ℕ, IsPermanentalStar (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
  (∀ n : ℕ, (hn : 3 ≤ n) →
    ∃ (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ),
      IsPermanentalStar B₁ ∧ IsPermanentalStar B₂ ∧
      ¬ IsPermanentalStar
        ((blockDiag B₁ B₂).reindex
          (finCongr (show 2 + (n - 2) = n by omega))
          (finCongr (show 2 + (n - 2) = n by omega)))) ∧
  (¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, IsPermanentalStar (transpositionEdge x)) ∧
  (transpositionEdge (19 / 20) ∈ doublyStochastic ℝ (Fin 3) ∧
   cycleEdge (1 / 25) ∈ doublyStochastic ℝ (Fin 3) ∧
   ((1 / 2 : ℝ) • transpositionEdge (19 / 20) + (1 / 2 : ℝ) • cycleEdge (1 / 25)).permanent -
     ((1 / 2 : ℝ) * (transpositionEdge (19 / 20)).permanent +
      (1 / 2 : ℝ) * (cycleEdge (1 / 25)).permanent) = 1 / 200000)

/-- **Central block star theorem** (independent self-contained recovery of the disproof of
Wang's 1979 conjecture): `J_2 ⊕ [1] = transpositionEdge (1/2)` is a non-permutation star in
`Ω_3`. -/
def CentralBlockStarStatement : Prop :=
  IsPermanentalStar (transpositionEdge (1 / 2)) ∧
  ¬ ∃ σ : Equiv.Perm (Fin 3), transpositionEdge (1 / 2) = σ.permMatrix ℝ

/-- **Sharp classification of the transposition edge in `Ω_3`**: `S(x) ⊕ [1]` is a permanental
star if and only if `x ∈ {0, 1} ∪ [1/16, 15/16]`. In particular, `starSet 3` is nonconvex. -/
def TranspositionEdgeClassificationStatement : Prop :=
  (∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
    (IsPermanentalStar (transpositionEdge x) ↔
      x = 0 ∨ x = 1 ∨ x ∈ Set.Icc (1 / 16 : ℝ) (15 / 16))) ∧
  ¬ Convex ℝ (starSet 3)

/-- **Topological isolation, disconnectedness, and non-star-shapedness in every order `n ≥ 3`**:
every permutation matrix is an isolated point of `starSet n`, so `starSet n` is neither connected
(nor preconnected) nor star-shaped about any of its points. -/
def TopologicalIsolationStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ σ : Equiv.Perm (Fin n),
      IsPermanentalStar (σ.permMatrix ℝ) ∧
      ∃ U : Set (Matrix (Fin n) (Fin n) ℝ),
        IsOpen U ∧ σ.permMatrix ℝ ∈ U ∧ U ∩ starSet n = {σ.permMatrix ℝ}) ∧
    ¬ IsPreconnected (starSet n) ∧
    ¬ IsConnected (starSet n) ∧
    ¬ ∃ B ∈ starSet n, StarConvex ℝ B (starSet n)

/-- Complete bundled statement combining all four main theorems for `experiments/permanental-stars/`. -/
def PermanentalStarsFullStatement : Prop :=
  DirectSumDisproofStatement ∧
  CentralBlockStarStatement ∧
  TranspositionEdgeClassificationStatement ∧
  TopologicalIsolationStatement


/-- Claim: direct-sum closure disproof and minimality at orders `1, 2`. -/
def Claim.directSum_disproof : Prop := DirectSumDisproofStatement

/-- Claim: `J_2 ⊕ [1] = transpositionEdge (1/2)` is a non-permutation star in `Ω_3`. -/
def Claim.centralBlock_isPermanentalStar : Prop := CentralBlockStarStatement

/-- Claim: sharp classification of the `Ω_3` transposition edge and nonconvexity of `starSet 3`. -/
def Claim.transpositionEdge_classification : Prop := TranspositionEdgeClassificationStatement

/-- Claim: topological isolation of every permutation matrix in `starSet n` for `n ≥ 3`. -/
def Claim.topological_isolation : Prop := TopologicalIsolationStatement

/-- Claim: bundled resolution of all four permanental-star theorems. -/
def Claim.permanentalStarsDirectSumClassificationAndIsolation_proved : Prop :=
  PermanentalStarsFullStatement

end TruthMines.Results.PermanentalStars
