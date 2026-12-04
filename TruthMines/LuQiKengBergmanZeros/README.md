# Bergman Kernel Zeros on Bounded Convex Domains in `ℂ²` (Boas 2000 Problem 5)

This directory contains a complete, zero-`sorry` Lean 4 formalization of Theorem 1.2(a) from `papers/lu-qi-keng-bergman-kernel-zeros/main.tex`, resolving Problem 5 of Harold P. Boas (*J. Korean Math. Soc.* 37, 2000, no. 2, pp. 253–267, p. 265):

> For every `0 < e ≤ 2⁻²⁵⁶`, the bounded open connected convex domain
> $$D_e = \{(z, w) \in \mathbb{C}^2 : |z| + |w| < 1 \;\land\; (1 - e)|\operatorname{Im} z| + |w| < 1 - \tfrac{3}{4}e\}$$
> contains `(-1, 1) × {0}`, its Bergman kernel `K_{D_e}((1 - e², 0), (-(1 - e²), 0))` is real and strictly negative, and there exists `x ∈ (0, 1 - e²)` such that `K_{D_e}((x, 0), (-x, 0)) = 0`.

Every analytic ingredient—from the two-variable polydisc Cauchy integral formula and closedness of the Bergman space `A²(Ω)` to the Riesz-representation definition of `bergmanKernel Ω`, Hartogs reduction, radial kernel computation, Neumann-series perturbation, polar asymptotic comparison, and the 96-cell pure-integer interval enclosure—is proved directly from Mathlib (`DifferentiableOn ℂ` and `MeasureTheory.Lp ℂ 2`), depending only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `native_decide` and no broad `import Mathlib`.

## Proof structure

1. `CauchyPolydisc.lean`: proves the two-variable polydisc mean-value property, the `L²` point-evaluation bound `polydisc_L2_eval_bound`, the iterated polydisc Cauchy integral formula `polydisc_cauchyIntegral`, holomorphicity of uniform limits on polydiscs, and the local `L²`-Lipschitz bound `polydisc_lipschitz_L2`.
2. `Defs.lean`: defines the Bergman subspace `bergmanSubspace Ω` inside `Lp ℂ 2 (volume.restrict Ω)`, proves closedness (`bergmanSubspace_isClosed`), defines `bergmanKernel Ω` via `InnerProductSpace.toDual`, proves the reproducing formula and uniqueness, defines `bergmanDomain a e` and `boasDomain e`, proves open/bounded/convex/connected/conjugation-invariant geometry, and states `BoasDomainZeroFamilyStatement` and `BoasProblem5Statement`.
3. `BergmanProps.lean`: proves Lemma 2.1—conjugate symmetry (`bergmanKernel_conj_symm`), strict positivity on the diagonal (`bergmanKernel_diag_re_pos`), conjugation invariance and real-valuedness on `Ω ∩ ℝ²` (`bergmanKernel_conj_inv`, `bergmanKernel_im_eq_zero_of_real`), and joint continuity on `Ω × Ω` (`bergmanKernel_continuousOn`).
4. `Hartogs.lean`: proves Lemma 2.2—weighted Bergman space `weightedSubspace φ` and kernel `weightedKernel φ` on the unit disk `𝔻` with measure `(2π)⁻¹ φ(z)² dA(z)`, isometric lift to `A²(Ω_φ)`, fiber mean-value reduction `bergmanKernel_hartogsDomain`, and specialization `bergmanKernel_bergmanDomain_eq_weightedKernel` (`K_{D_{a,e}}((p,0),(q,0)) = k_{f_{a,e}}(p,q) / (2π²)`).
5. `RadialKernel.lean`: proves Lemma 2.3—explicit closed-form radial kernel `G(v) = 12(1+v)/(1-v)⁴` for `radialWeight z = 1 - ‖z‖` via orthogonal monomial expansion, together with derivative bounds (`M₀(3/4) = 5376`, `M₁(3/4) = 89088`) and `∫_𝔻 (2π)⁻¹ (1 - ‖z‖)² = 1/12`.
6. `Perturbation.lean`: proves Lemma 2.4 (`weightedKernel_perturbation`, abstract Hilbert-space Neumann perturbation via `Units.oneSub` and `ContinuousLinearMap.adjoint`), Lemma 3.1 (geometric bounds on `hPert`), and Proposition 4.1 (`perturbation_reduction_three_quarters`, `|(k_e(x_e, -x_e)).re - L_e| ≤ 41416728 * e²`).
7. `SignEstimate.lean`: proves direct finite-`e` polar comparison (`firstVariationL_polar`, `small_radii_bound` on `0 < r < 2⁻³²`, `large_radii_bound` on `2⁻³² ≤ r ≤ 3/4` with `U = 2¹⁸`), quasi-convexity of `polyQ(s) = 1 - 45s + 210s² - 210s³ + 45s⁴ - s⁵` on `[0, 9/16]`, the 96-cell multiplication-only integer witness certificate `integralI_three_quarters_lt` (`I(3/4) < -1/500`, checked by kernel `decide`), and `weightedKernel_neg_three_quarters` for all `0 < e ≤ 2⁻²⁵⁶`.
8. `Main.lean`: assembles `boasDomain_bergmanKernel_zero_family` and `boas_problem_5` via the intermediate value theorem on `[0, 1 - e²]`.
9. `Questions.lean`: registers the settled `@[open_question]` declarations (`BoasProblem5ConvexBergmanZero` and `LuQiKengConvexFamilyZeros`) for `#frontier`.

## Verification

Build and audit all nine modules from the repository root:

```bash
lake build TruthMines.LuQiKengBergmanZeros.Questions
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/LuQiKengBergmanZeros/*.lean
python3 -B experiments/lu-qi-keng-bergman-kernel-zeros/verify.py
```
