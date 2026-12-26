/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Elementary Proof of Cattani's Mixed Hodge–Riemann Theorem on Convex Sets

For a graded oriented Artinian Gorenstein (commutatively graded Poincaré duality) `ℝ`-algebra
`(A, deg)` of formal socle degree `n` and a parameter subset `U ⊆ A¹`
([E. Cattani, *Mixed Lefschetz theorems and Hodge–Riemann bilinear relations*, *Int. Math. Res.
Not.* 2008, `rnn025`, `arXiv:0707.1352`](https://doi.org/10.1093/imrn/rnn025);
[P. Macias Marques, C. McDaniel, and A. Seceleanu, *Higher Lorentzian polynomials, higher
Hessians, and the Hodge–Riemann relations for graded oriented Artinian Gorenstein algebras in
codimension two*, *Int. Math. Res. Not.* 2025(13), `rnaf183`, §§2.1, 5](https://doi.org/10.1093/imrn/rnaf183);
[P. Macias Marques, C. McDaniel, A. Seceleanu, and J. Watanabe, `arXiv:2208.05653v4`,
§§2.1, 5](https://arxiv.org/abs/2208.05653)):

1. **Ordinary Hodge–Riemann property (`SatisfiesHodgeRiemann A U`)**: for every `0 ≤ 2k ≤ n`,
   every `L ∈ U`, and every nonzero `L`-primitive element `z ∈ A^k` (`L^{n - 2k + 1} z = 0`),
   `(-1)^k deg(L^{n - 2k} z²) > 0`;
2. **Mixed strong Lefschetz property (`SatisfiesMixedHardLefschetz A U`)**: for every `0 ≤ 2k ≤ n`
   and every `(n - 2k)`-tuple `L₁, …, L_{n - 2k} ∈ U`, multiplication by `L₁ ⋯ L_{n - 2k}` is a
   linear bijection `A^k → A^{n - k}`;
3. **Mixed Hodge–Riemann property (`SatisfiesMixedHodgeRiemann A U`)**: for every `0 ≤ 2k ≤ n`,
   every `L₀, L₁, …, L_{n - 2k} ∈ U`, and every nonzero mixed-primitive `z ∈ A^k`
   (`L₀ L₁ ⋯ L_{n - 2k} z = 0`), `(-1)^k deg(L₁ ⋯ L_{n - 2k} z²) > 0`.

Cattani (*IMRN* 2008, Theorems 3.2, 4.2, and 4.4) established mixed Hard Lefschetz and mixed
Hodge–Riemann on open polarizing cones of Hodge–Lefschetz modules via Griffiths period mappings,
Schmid's multivariable `SL₂`-orbit theorem, and the Cattani–Kaplan–Schmid `L²` descent lemma for
degenerating variations of polarized Hodge structure (*Invent. Math.* 87 (1987), Lemma 1.16).
Macias Marques, McDaniel, and Seceleanu (*IMRN* 2025(13), `rnaf183`, Open Problem 5.3; earlier
`arXiv:2208.05653v4`, Problem 5.1) posed the problem of finding an elementary proof of Cattani's
theorem in `m ≥ 2` variables; C. McDaniel (`arXiv:2507.15043v2`, Theorem 1 and Remark 2.4(1))
subsequently resolved the `m = 2` bivariate case via Toeplitz matrices and `GL₂(ℝ)` cone
transitivity.

`Claim.mixedPackage_of_convex_hodgeRiemann` gives a self-contained, elementary real-linear-algebraic
resolution across all formal dimensions `n ≥ 0`, arbitrary degree-`1` dimension `dim_ℝ A¹` (without
assuming `A` is generated in degree `1`), and arbitrary convex subsets `U ⊆ A¹` (without assuming
`U` is open or a cone): on every convex set `U ⊆ A¹`, ordinary `SatisfiesHodgeRiemann A U` is
equivalent to `SatisfiesMixedHodgeRiemann A U` and implies `SatisfiesMixedHardLefschetz A U`. The
second clause formalizes the two-variable cubic algebra `ℝ[x, y]/(x y, x³ - y³)` of *IMRN*
2025(13) `rnaf183`, Example 2.10, certifying both non-vacuous positive-degree primitive classes on
each individual convex cone `U₁, U₂` and failure of both mixed properties on their non-convex union
`U₁ ∪ U₂`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ConvexMixedHodgeRiemann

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

/-- **Elementary Resolution of Open Problem 5.3 (*IMRN* 2025 `rnaf183` / `arXiv:2208.05653v4`
Problem 5.1) and Sharpness of Convexity (*IMRN* 2025 `rnaf183`, Example 2.10)**:
1. For every formal socle degree `n : ℕ`, every graded Poincaré duality `ℝ`-algebra `A` (without
   assuming generation in degree `1`), and every convex subset `U ⊆ A.piece 1` (without assuming
   `U` is open or a cone), `SatisfiesHodgeRiemann A U` holds if and only if
   `SatisfiesMixedHodgeRiemann A U` holds, and `SatisfiesHodgeRiemann A U` implies
   `SatisfiesMixedHardLefschetz A U`.
2. There exist a graded Poincaré duality `ℝ`-algebra `A` of formal socle degree `3` and two convex
   subsets `U₁, U₂ ⊆ A.piece 1` admitting nonzero positive-degree primitive elements such that `A`
   satisfies `SatisfiesHodgeRiemann A (U₁ ∪ U₂)` on their union yet fails both
   `SatisfiesMixedHardLefschetz A (U₁ ∪ U₂)` and `SatisfiesMixedHodgeRiemann A (U₁ ∪ U₂)`. -/
def Claim.mixedPackage_of_convex_hodgeRiemann : Prop :=
  (∀ (n : ℕ) (A : GradedPoincareDualityAlgebra n) (U : Set (A.piece 1)),
    Convex ℝ U →
      ((SatisfiesHodgeRiemann A U ↔ SatisfiesMixedHodgeRiemann A U) ∧
       (SatisfiesHodgeRiemann A U → SatisfiesMixedHardLefschetz A U))) ∧
  (∃ (A : GradedPoincareDualityAlgebra 3) (U₁ U₂ : Set (A.piece 1)),
    Convex ℝ U₁ ∧ Convex ℝ U₂ ∧
    (∃ L ∈ U₁, ∃ z ∈ A.piece 1, z ≠ 0 ∧ (L : A.Carrier) ^ 2 * z = 0) ∧
    SatisfiesHodgeRiemann A (U₁ ∪ U₂) ∧
    ¬ SatisfiesMixedHardLefschetz A (U₁ ∪ U₂) ∧
    ¬ SatisfiesMixedHodgeRiemann A (U₁ ∪ U₂))

end TruthMines.Results.ConvexMixedHodgeRiemann
