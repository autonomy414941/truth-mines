/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Finite-dimensional graded Poincaré duality algebras and Hodge–Riemann properties

The internal graded algebra and orientation pairing of an oriented Artinian Gorenstein
algebra, with ordinary and mixed Hodge–Riemann and mixed Hard Lefschetz properties.
See E. Cattani, IMRN 2008, Theorems 3.2, 4.2 and 4.4 (doi:10.1093/imrn/rnn025),
and P. Macias Marques, C. McDaniel, and A. Seceleanu, IMRN 2025(13), rnaf183,
Definitions 2.1 and 2.7 (doi:10.1093/imrn/rnaf183).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality

open scoped BigOperators

/-- A finite-dimensional connected commutative graded Poincaré duality (oriented Artinian
Gorenstein) `ℝ`-algebra of formal socle degree `n`: an internally `ℕ`-graded commutative
`ℝ`-algebra `A = ⨁_{k = 0}^n A_k` with `A_0 = ℝ · 1` (`1 ≠ 0`), `A_k = 0` for `k > n`, and a
linear orientation map `deg : A →ₗ[ℝ] ℝ` supported on degree `n` whose multiplication pairing
`A_k × A_{n - k} → ℝ` is nondegenerate on both sides for every `0 ≤ k ≤ n`. -/
structure GradedPoincareDualityAlgebra (n : ℕ) where
  Carrier : Type
  [commRing : CommRing Carrier]
  [algebra : Algebra ℝ Carrier]
  [finiteDimensional : FiniteDimensional ℝ Carrier]
  piece : ℕ → Submodule ℝ Carrier
  [graded : GradedAlgebra piece]
  connected : piece 0 = Submodule.span ℝ {(1 : Carrier)} ∧ (1 : Carrier) ≠ 0
  vanish_gt : ∀ k : ℕ, n < k → piece k = ⊥
  deg : Carrier →ₗ[ℝ] ℝ
  deg_vanish : ∀ k : ℕ, k ≠ n → ∀ x ∈ piece k, deg x = 0
  poincare_duality :
    (∀ k : ℕ, k ≤ n → ∀ x ∈ piece k,
      (∀ y ∈ piece (n - k), deg (x * y) = 0) → x = 0) ∧
    (∀ k : ℕ, k ≤ n → ∀ y ∈ piece (n - k),
      (∀ x ∈ piece k, deg (x * y) = 0) → y = 0)

attribute [instance] GradedPoincareDualityAlgebra.commRing
  GradedPoincareDualityAlgebra.algebra
  GradedPoincareDualityAlgebra.finiteDimensional
  GradedPoincareDualityAlgebra.graded

/-- Multiplication by `P` restricts to a linear bijection from `A.piece k` onto
`A.piece (n - k)`. -/
def IsLefschetzMultiplier {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (k : ℕ) (P : A.Carrier) : Prop :=
  (∀ x ∈ A.piece k, P * x ∈ A.piece (n - k)) ∧
  (∀ x ∈ A.piece k, P * x = 0 → x = 0) ∧
  (∀ y ∈ A.piece (n - k), ∃ x ∈ A.piece k, P * x = y)

/-- The **ordinary Hodge–Riemann property (`HRP`)** for `(A, U)` (*IMRN* 2025 `rnaf183`,
Definition 2.1): for every `0 ≤ 2k ≤ n`, every `L ∈ U`, and every nonzero `L`-primitive element
`z ∈ A.piece k` (`L^{n - 2k + 1} * z = 0`), `(-1)^k * A.deg (L^{n - 2k} * z * z) > 0`. -/
def SatisfiesHodgeRiemann {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (U : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ L ∈ U, ∀ z ∈ A.piece k,
    z ≠ 0 → (L : A.Carrier) ^ (n - 2 * k + 1) * z = 0 →
      0 < (-1 : ℝ) ^ k * A.deg ((L : A.Carrier) ^ (n - 2 * k) * z * z)

/-- The **mixed strong Lefschetz property (`mixed SLP`)** for `(A, U)` (*IMRN* 2025 `rnaf183`,
Definition 2.7): for every `0 ≤ 2k ≤ n` and every `(n - 2k)`-tuple `L : Fin (n - 2k) → A.piece 1`
in `U`, multiplication by `∏ i, L i` is a bijection `A.piece k → A.piece (n - k)`. -/
def SatisfiesMixedHardLefschetz {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (U : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ L : Fin (n - 2 * k) → A.piece 1,
    (∀ i, L i ∈ U) →
      IsLefschetzMultiplier A k (∏ i : Fin (n - 2 * k), (L i : A.Carrier))

/-- The **mixed Hodge–Riemann property (`mixed HRP`)** for `(A, U)` (*IMRN* 2025 `rnaf183`,
Definition 2.7; Cattani *IMRN* 2008 `rnn025`, Theorem 4.4): for every `0 ≤ 2k ≤ n`, every
`L₀ ∈ U` and `L : Fin (n - 2k) → A.piece 1` in `U`, and every nonzero mixed-primitive element
`z ∈ A.piece k` (`L₀ * (∏ i, L i) * z = 0`), `(-1)^k * A.deg ((∏ i, L i) * z * z) > 0`. -/
def SatisfiesMixedHodgeRiemann {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (U : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ (L₀ : A.piece 1) (L : Fin (n - 2 * k) → A.piece 1),
    L₀ ∈ U → (∀ i, L i ∈ U) → ∀ z ∈ A.piece k,
      z ≠ 0 →
      (L₀ : A.Carrier) * (∏ i : Fin (n - 2 * k), (L i : A.Carrier)) * z = 0 →
        0 < (-1 : ℝ) ^ k *
          A.deg ((∏ i : Fin (n - 2 * k), (L i : A.Carrier)) * z * z)

end TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality
