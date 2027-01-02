/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Spectral Theory and Ergodic Convergence of Nonnegative Matrices

Specification module for Perron–Frobenius theory of irreducible, primitive, and row-stochastic
nonnegative real matrices, building directly on Mathlib's `Matrix.IsIrreducible` and
`Matrix.IsPrimitive`:

1. The lower Collatz–Wielandt functional `collatzWielandt` and Perron root `perronRoot`, together
   with positivity of `(1 + A)^|n|` and structural functional laws
   (`Claim.functional_and_irreducible_positivity_laws`).
2. Strictly positive right and left Perron eigenvectors, positivity and transpose invariance of
   `perronRoot`, biorthogonal normalization, and uniqueness of nonnegative eigenvectors up to
   positive scaling (`Claim.irreducible_dominant_eigenvectors_and_uniqueness`).
3. Weak and strict sub- and super-eigenvector bounds and the Collatz–Wielandt min-max theorem
   (`Claim.minmax_and_sub_super_eigenvector_bounds`).
4. Complex spectral radius bound `‖μ‖ ≤ perronRoot A`, boundary modulus characterization, and
   geometric and algebraic simplicity (`rootMultiplicity = 1` over `ℝ` and `ℂ`)
   (`Claim.irreducible_spectral_radius_and_simplicity`).
5. Weak and strict monotonicity of `perronRoot` and strict dominance of `perronRoot A` over
   eigenvalue moduli of `B` under entrywise inequalities `0 ≤ B ≤ A`, `B ≠ A`
   (`Claim.irreducible_spectral_monotonicity`).
6. Strict spectral dominance `‖μ‖ < perronRoot A` for `μ ≠ perronRoot A`, Gelfand spectral-radius
   contraction, and rank-`1` ergodic convergence `(perronRoot A)⁻¹ ^ k • A ^ k → vecMulVec v w`
   for primitive matrices (`Claim.primitive_spectral_dominance_and_ergodic_convergence`).
7. Perron root `1`, unique strictly positive stationary distribution, and ergodic power
   convergence `A ^ k → fun _ j => π j` for primitive row-stochastic Markov matrices
   (`Claim.primitive_markov_stationary_convergence`).
-/

set_option autoImplicit false

@[expose] public section

open Matrix Module Filter Topology

namespace TruthMines.LinearAlgebra.NonnegativeMatrices

/-- The lower Collatz–Wielandt functional `r(x) = sup {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i}` for a
matrix `A : Matrix n n ℝ` and vector `x : n → ℝ`. -/
noncomputable def collatzWielandt.{u} {n : Type u} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  sSup {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i}

/-- The Perron root of a matrix `A : Matrix n n ℝ`, defined as the supremum of `collatzWielandt A`
over all nonzero nonnegative vectors `{x : n → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}`. -/
noncomputable def perronRoot.{u} {n : Type u} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  sSup (collatzWielandt A '' {x : n → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0})

/-- Structural positivity and Collatz–Wielandt functional laws for nonnegative, irreducible, and
entrywise positive matrices (Wielandt 1950; Horn & Johnson 2013, Lemma 8.4.1 and §8.1). -/
def Claim.functional_and_irreducible_positivity_laws.{u} : Prop :=
  (∀ {n : Type u} {A : Matrix n n ℝ}, A.IsIrreducible → ∀ i : n, ∃ j : n, 0 < A i j) ∧
  (∀ {n : Type u} [DecidableEq n] {A : Matrix n n ℝ},
    (∀ i j, 0 ≤ A i j) → ∀ i j : n, 0 ≤ ((1 : Matrix n n ℝ) + A) i j) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ},
    A.IsIrreducible → ∀ i j : n, 0 < (((1 : Matrix n n ℝ) + A) ^ Fintype.card n) i j) ∧
  (∀ {n : Type u} [Fintype n] {M : Matrix n n ℝ},
    (∀ i j, 0 < M i j) → ∀ {x : n → ℝ}, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (M *ᵥ x) i) ∧
  (∀ {n : Type u} [Fintype n] {M : Matrix n n ℝ},
    (∀ i j, 0 ≤ M i j) →
      (∀ {x y : n → ℝ}, (∀ i, x i ≤ y i) → ∀ i, (M *ᵥ x) i ≤ (M *ᵥ y) i) ∧
      (∀ {x : n → ℝ}, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ (M *ᵥ x) i)) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ},
    A.IsIrreducible → ∀ {x : n → ℝ}, (∀ i, 0 ≤ x i) → x ≠ 0 →
      ∀ {μ : ℝ}, (∀ i, (A *ᵥ x) i ≤ μ * x i) → ∀ i, 0 < x i) ∧
  (∀ {n : Type u} [Fintype n] {A : Matrix n n ℝ},
    ((∀ i j, 0 ≤ A i j) → ∀ {x : n → ℝ}, (∀ i, 0 ≤ x i) → ∀ i, collatzWielandt A x * x i ≤ (A *ᵥ x) i) ∧
    (∀ {x : n → ℝ}, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ {t : ℝ}, (∀ i, t * x i ≤ (A *ᵥ x) i) →
      t ≤ collatzWielandt A x) ∧
    (∀ {x : n → ℝ} {c : ℝ}, 0 < c → collatzWielandt A (c • x) = collatzWielandt A x)) ∧
  (∀ {n : Type u} [Fintype n] [Nonempty n] (A : Matrix n n ℝ),
    (∀ {x : n → ℝ}, (∀ i, 0 < x i) →
      collatzWielandt A x = Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ∧
    ContinuousOn (collatzWielandt A) {x : n → ℝ | ∀ i, 0 < x i}) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ},
    (∀ i j, 0 < A i j) → A.IsPrimitive)

/-- Positivity and transpose invariance of `perronRoot`, existence of strictly positive right,
left, and biorthogonally normalized Perron eigenvectors, and uniqueness of nonnegative eigenvectors
up to positive scaling (Perron 1907; Frobenius 1912; Wielandt 1950; Horn & Johnson 2013,
Theorem 8.4.4). -/
def Claim.irreducible_dominant_eigenvectors_and_uniqueness.{u} : Prop :=
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ},
    A.IsIrreducible →
      0 < perronRoot A ∧
      perronRoot Aᵀ = perronRoot A ∧
      (∃ v : n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = perronRoot A • v) ∧
      (∃ w : n → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* A = perronRoot A • w) ∧
      (∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
        A *ᵥ v = perronRoot A • v ∧ w ᵥ* A = perronRoot A • w ∧ w ⬝ᵥ v = 1) ∧
      (∀ {v : n → ℝ}, (∀ i, 0 < v i) → A *ᵥ v = perronRoot A • v →
        (∀ {x : n → ℝ}, A *ᵥ x = perronRoot A • x → ∃ c : ℝ, x = c • v) ∧
        (∀ {x : n → ℝ}, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ {μ : ℝ}, A *ᵥ x = μ • x →
          μ = perronRoot A ∧ (∃ c : ℝ, 0 < c ∧ x = c • v) ∧ (∀ i, 0 < x i)))

/-- Weak and strict sub- and super-eigenvector bounds and the Collatz–Wielandt min-max
characterization of `perronRoot` (Wielandt 1950; Horn & Johnson 2013, Theorem 8.1.26,
Corollary 8.1.29, and Theorem 8.4.4). -/
def Claim.minmax_and_sub_super_eigenvector_bounds.{u} : Prop :=
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ},
    A.IsIrreducible →
      (∀ {x : n → ℝ}, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ {μ : ℝ},
        ((∀ i, (A *ᵥ x) i ≤ μ * x i) →
          perronRoot A ≤ μ ∧ (A *ᵥ x ≠ μ • x → perronRoot A < μ)) ∧
        ((∀ i, μ * x i ≤ (A *ᵥ x) i) →
          μ ≤ perronRoot A ∧ (μ • x ≠ A *ᵥ x → μ < perronRoot A))) ∧
      (∀ {x : n → ℝ}, (∀ i, 0 < x i) →
        Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i) ≤ perronRoot A ∧
        perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ∧
      (perronRoot A =
        sSup ((fun x : n → ℝ => Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ''
          {x : n → ℝ | ∀ i, 0 < x i}) ∧
       perronRoot A =
        sInf ((fun x : n → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ''
          {x : n → ℝ | ∀ i, 0 < x i}))

/-- Spectral radius bound, boundary-modulus eigenvector law, and geometric and algebraic simplicity
(`finrank = 1`, `maxGenEigenspace = eigenspace`, and `rootMultiplicity = 1` over both `ℝ` and `ℂ`)
for irreducible nonnegative matrices (Frobenius 1912; Horn & Johnson 2013, Theorem 8.4.4;
Seneta 2006, Theorem 1.5). -/
def Claim.irreducible_spectral_radius_and_simplicity.{u, v} : Prop :=
  (∀ {n : Type u} [Fintype n] [DecidableEq n] {K : Type v} [Field K] (M : Matrix n n K) (μ : K),
    μ ∈ spectrum K M ↔ ∃ z : n → K, z ≠ 0 ∧ M *ᵥ z = μ • z) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ},
    A.IsIrreducible →
      perronRoot A ∈ spectrum ℝ A ∧
      (perronRoot A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      (∀ {μ : ℂ} {z : n → ℂ}, z ≠ 0 → (A.map Complex.ofReal) *ᵥ z = μ • z →
        ‖μ‖ ≤ perronRoot A ∧
        (‖μ‖ = perronRoot A →
          A *ᵥ (fun i => ‖z i‖) = perronRoot A • (fun i => ‖z i‖) ∧ (∀ i, 0 < ‖z i‖))) ∧
      (∀ {μ : ℂ}, μ ∈ spectrum ℂ (A.map Complex.ofReal) → ‖μ‖ ≤ perronRoot A) ∧
      (∀ {v : n → ℝ}, (∀ i, 0 < v i) → A *ᵥ v = perronRoot A • v →
        (∀ {z : n → ℂ}, (A.map Complex.ofReal) *ᵥ z = (perronRoot A : ℂ) • z →
          ∃ c : ℂ, z = c • (fun i => (v i : ℂ))) ∧
        Module.End.eigenspace A.toLin' (perronRoot A) = Submodule.span ℝ {v}) ∧
      Module.finrank ℝ (Module.End.eigenspace A.toLin' (perronRoot A)) = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (A.map Complex.ofReal).toLin' (perronRoot A : ℂ)) = 1 ∧
      Module.End.maxGenEigenspace A.toLin' (perronRoot A) =
        Module.End.eigenspace A.toLin' (perronRoot A) ∧
      A.charpoly.rootMultiplicity (perronRoot A) = 1 ∧
      (Polynomial.derivative A.charpoly).eval (perronRoot A) ≠ 0 ∧
      (A.map Complex.ofReal).charpoly.rootMultiplicity (perronRoot A : ℂ) = 1)

/-- Weak and strict monotonicity of `perronRoot` and strict dominance of `perronRoot A` over
eigenvalue moduli of `B` under entrywise matrix inequalities `0 ≤ B ≤ A`, `B ≠ A` (Wielandt 1950; Horn & Johnson 2013, Corollary 8.1.20 and
Theorem 8.4.5). -/
def Claim.irreducible_spectral_monotonicity.{u} : Prop :=
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Matrix n n ℝ},
    A.IsIrreducible →
      (B.IsIrreducible → (∀ i j, B i j ≤ A i j) →
        perronRoot B ≤ perronRoot A ∧ (B ≠ A → perronRoot B < perronRoot A)) ∧
      ((∀ i j, 0 ≤ B i j) → (∀ i j, B i j ≤ A i j) → B ≠ A →
        (∀ {μ : ℂ} {z : n → ℂ}, z ≠ 0 → (B.map Complex.ofReal) *ᵥ z = μ • z → ‖μ‖ < perronRoot A) ∧
        (∀ {μ : ℂ}, μ ∈ spectrum ℂ (B.map Complex.ofReal) → ‖μ‖ < perronRoot A))

/-- Strict spectral dominance for primitive and positive matrices, Gelfand spectral-radius
contraction `M ^ k → 0`, and rank-`1` ergodic convergence
`(perronRoot A)⁻¹ ^ k • A ^ k → Matrix.vecMulVec v w` (Perron 1907; Frobenius 1912;
Horn & Johnson 2013, Theorems 5.6.12, 8.2.11, and 8.5.1; Seneta 2006, Theorems 1.1 and 1.2). -/
def Claim.primitive_spectral_dominance_and_ergodic_convergence.{u} : Prop :=
  (∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {M : Matrix n n ℝ},
    (∀ μ : ℂ, ∀ z : n → ℂ, z ≠ 0 → (M.map Complex.ofReal) *ᵥ z = μ • z → ‖μ‖ < 1) →
    Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0)) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ},
    (∀ i j, 0 < A i j) →
    ∀ {μ : ℂ}, μ ∈ spectrum ℂ (A.map Complex.ofReal) → μ ≠ (perronRoot A : ℂ) →
      ‖μ‖ < perronRoot A) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ},
    A.IsPrimitive →
      (∀ {μ : ℂ} {z : n → ℂ}, z ≠ 0 → (A.map Complex.ofReal) *ᵥ z = μ • z →
        μ ≠ (perronRoot A : ℂ) → ‖μ‖ < perronRoot A) ∧
      (∀ {μ : ℂ}, μ ∈ spectrum ℂ (A.map Complex.ofReal) → μ ≠ (perronRoot A : ℂ) →
        ‖μ‖ < perronRoot A) ∧
      (∀ {v w : n → ℝ}, (∀ i, 0 < v i) → A *ᵥ v = perronRoot A • v →
        w ᵥ* A = perronRoot A • w → w ⬝ᵥ v = 1 →
        Tendsto (fun k : ℕ => (perronRoot A)⁻¹ ^ k • A ^ k) atTop (𝓝 (Matrix.vecMulVec v w)) ∧
        (∀ i j : n,
          Tendsto (fun k : ℕ => (perronRoot A)⁻¹ ^ k * (A ^ k) i j) atTop (𝓝 (v i * w j)))))

/-- Stationary distribution and ergodic power convergence of irreducible and primitive finite
row-stochastic Markov matrices (Horn & Johnson 2013, §8.7; Seneta 2006, Theorem 1.2 and Ch. 4). -/
def Claim.primitive_markov_stationary_convergence.{u} : Prop :=
  (∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ},
    A.IsIrreducible → (∀ i, ∑ j, A i j = 1) →
      perronRoot A = 1 ∧
      (∃ π : n → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* A = π ∧
        ∀ π' : n → ℝ, (∀ i, 0 ≤ π' i) → ∑ i, π' i = 1 → π' ᵥ* A = π' → π' = π)) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ},
    A.IsPrimitive → (∀ i, ∑ j, A i j = 1) →
    ∀ {π : n → ℝ}, (∀ i, 0 ≤ π i) → ∑ i, π i = 1 → π ᵥ* A = π →
      (∀ i, 0 < π i) ∧ Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 (Matrix.of fun _ j => π j)))

end TruthMines.LinearAlgebra.NonnegativeMatrices
