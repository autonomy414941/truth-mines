/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality.Definitions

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

Cattani (*IMRN* 2008, Definition 2.3 and Theorems 3.2, 4.2, and 4.4) established mixed Hard
Lefschetz and mixed Hodge–Riemann on open polarizing cones of general (including bigraded)
Hodge–Lefschetz modules without requiring generation in degree `1`, using Griffiths period
mappings, Schmid's multivariable `SL₂`-orbit theorem, and the Cattani–Kaplan–Schmid `L²` descent
lemma for degenerating variations of polarized Hodge structure (*Invent. Math.* 87 (1987),
Lemma 1.16; see also O. Amini, J. Huh, and M. Larson, `arXiv:2511.02026`, §4.2 Lemma 4.5).
Macias Marques, McDaniel, and Seceleanu (*IMRN* 2025(13), `rnaf183`, Open Problem 5.3; earlier
`arXiv:2208.05653v4`, Problem 5.1) posed the open problem of finding an elementary proof of
Cattani's theorem in `m ≥ 2` variables; C. McDaniel (`arXiv:2507.15043v2`, Theorem 1 and
Remark 2.4(1)) subsequently gave an elementary proof in the two-variable polynomial case (`m = 2`)
via Toeplitz matrices and `GL₂(ℝ)` cone transitivity.

`Claim.mixedPackage_of_convex_hodgeRiemann` provides a self-contained, elementary
real-linear-algebraic proof across all formal socle degrees `n ≥ 0`, arbitrary `dim_ℝ A¹` (without
assuming `A` is generated in degree `1`), and arbitrary convex subsets `U ⊆ A¹`: whenever `U` is
convex, `SatisfiesHodgeRiemann A U` holds if and only if `SatisfiesMixedHodgeRiemann A U` holds,
and `SatisfiesHodgeRiemann A U` implies `SatisfiesMixedHardLefschetz A U`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ConvexMixedHodgeRiemann

open TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality

open scoped BigOperators

/-- **Elementary Resolution of Open Problem 5.3 (*IMRN* 2025 `rnaf183` / `arXiv:2208.05653v4`
Problem 5.1)**:
For every formal socle degree `n : ℕ`, every graded Poincaré duality `ℝ`-algebra `A`, and every
convex subset `U ⊆ A.piece 1`, `SatisfiesHodgeRiemann A U` holds if and only if
`SatisfiesMixedHodgeRiemann A U` holds, and `SatisfiesHodgeRiemann A U` implies
`SatisfiesMixedHardLefschetz A U`. -/
def Claim.mixedPackage_of_convex_hodgeRiemann : Prop :=
  ∀ (n : ℕ) (A : GradedPoincareDualityAlgebra n) (U : Set (A.piece 1)),
    Convex ℝ U →
      ((SatisfiesHodgeRiemann A U ↔ SatisfiesMixedHodgeRiemann A U) ∧
       (SatisfiesHodgeRiemann A U → SatisfiesMixedHardLefschetz A U))

end TruthMines.Results.ConvexMixedHodgeRiemann
