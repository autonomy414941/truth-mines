# Bergman Kernel Zeros on Bounded Convex and Strongly Convex Real-Analytic Domains in `ℂ²` (Boas 2000 Problem 5)

This directory contains a complete, zero-`sorry` Lean 4 formalization of Theorem 1.2(a) and Theorem 1.3 (`thm:smooth`, for all `0 < e ≤ 2⁻²⁵⁶`; the separate `e = 10⁻⁶` case depends on Theorem 1.2(b) and is not formalized here) from `papers/lu-qi-keng-bergman-kernel-zeros/main.tex`, resolving Problem 5 of Harold P. Boas (*J. Korean Math. Soc.* 37, 2000, no. 2, pp. 253–267, p. 265) both for the explicit convex Hartogs domains `D_e` and for their real-analytic strongly convex smoothings `D_{e,t}`:

> For every `0 < e ≤ 2⁻²⁵⁶`, the bounded open connected convex domain
> $$D_e = \{(z, w) \in \mathbb{C}^2 : |z| + |w| < 1 \;\land\; (1 - e)|\operatorname{Im} z| + |w| < 1 - \tfrac{3}{4}e\}$$
> contains `(-1, 1) × {0}`, its Bergman kernel `K_{D_e}((1 - e², 0), (-(1 - e²), 0))` is real and strictly negative, and there exists `x ∈ (0, 1 - e²)` such that `K_{D_e}((x, 0), (-x, 0)) = 0`.
> Moreover, for the smoothed defining function `ρ_t = t(|z|² + |w|²) + M_t(u_t, v_t)` and `D_{e,t} = {ρ_t < 1}`, `ρ_t` is globally real-analytic on `ℂ² ≃ ℝ⁴` with `∇² ρ_t ≥ 2 t I₄`, `∂ D_{e,t} = {ρ_t = 1}` is a regular level set of `ρ_t` (`D ρ_t ≠ 0`) for `0 < t < (1 - (3/4)e) / 3`, `D_{e,t} ↑ D_e` as `t ↓ 0`, and there exists `0 < t₁ ≤ (1 - (3/4)e) / 3` such that for every `0 < t < t₁` there exists `x ∈ (0, 1)` with `(±x, 0) ∈ D_{e,t}` and `K_{D_{e,t}}((x, 0), (-x, 0)) = 0`.

Every analytic ingredient—from the two-variable polydisc Cauchy integral formula and closedness of the Bergman space `A²(Ω)` to the Riesz-representation definition of `bergmanKernel Ω`, Hartogs reduction, radial kernel computation, Neumann-series perturbation, polar asymptotic comparison, the 96-cell pure-integer interval enclosure, real-analytic strong convexity and boundary regularity of `ρ_t`, and the pointwise form of Ramadanov's theorem—is proved directly from Mathlib (`DifferentiableOn ℂ`, `AnalyticOnNhd ℝ`, and `MeasureTheory.Lp ℂ 2`), depending only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `native_decide` and no broad `import Mathlib`.

## Proof structure

1. `CauchyPolydisc.lean`: proves the two-variable polydisc mean-value property, the `L²` point-evaluation bound `polydisc_L2_eval_bound`, the iterated polydisc Cauchy integral formula `polydisc_cauchyIntegral`, holomorphicity of uniform limits on polydiscs, and the local `L²`-Lipschitz bound `polydisc_lipschitz_L2`.
2. `Defs.lean`: defines the Bergman subspace `bergmanSubspace Ω` inside `Lp ℂ 2 (volume.restrict Ω)`, proves closedness (`bergmanSubspace_isClosed`), defines `bergmanKernel Ω` via `InnerProductSpace.toDual`, proves the reproducing formula and uniqueness, defines `bergmanDomain a e` and `boasDomain e`, proves open/bounded/convex/connected/conjugation-invariant geometry, and states `BoasDomainZeroFamilyStatement` and `BoasProblem5Statement`.
3. `BergmanProps.lean`: proves Lemma 2.1—conjugate symmetry (`bergmanKernel_conj_symm`), strict positivity on the diagonal (`bergmanKernel_diag_re_pos`), conjugation invariance and real-valuedness on `Ω ∩ ℝ²` (`bergmanKernel_conj_inv`, `bergmanKernel_im_eq_zero_of_real`), and joint continuity on `Ω × Ω` (`bergmanKernel_continuousOn`).
4. `Hartogs.lean`: proves Lemma 2.2—weighted Bergman space `weightedSubspace φ` and kernel `weightedKernel φ` on the unit disk `𝔻` with measure `(2π)⁻¹ φ(z)² dA(z)`, isometric lift to `A²(Ω_φ)`, fiber mean-value reduction `bergmanKernel_hartogsDomain`, and specialization `bergmanKernel_bergmanDomain_eq_weightedKernel` (`K_{D_{a,e}}((p,0),(q,0)) = k_{f_{a,e}}(p,q) / (2π²)`).
5. `RadialKernel.lean`: proves Lemma 2.3—explicit closed-form radial kernel `G(v) = 12(1+v)/(1-v)⁴` for `radialWeight z = 1 - ‖z‖` via orthogonal monomial expansion, together with derivative bounds (`M₀(3/4) = 5376`, `M₁(3/4) = 89088`) and `∫_𝔻 (2π)⁻¹ (1 - ‖z‖)² = 1/12`.
6. `Perturbation.lean`: proves Lemma 2.4 (`weightedKernel_perturbation`, abstract Hilbert-space Neumann perturbation via `Units.oneSub` and `ContinuousLinearMap.adjoint`), Lemma 3.1 (geometric bounds on `hPert`), and Proposition 4.1 (`perturbation_reduction_three_quarters`, `|(k_e(x_e, -x_e)).re - L_e| ≤ 41416728 * e²`).
7. `SignEstimate.lean`: proves direct finite-`e` polar comparison (`firstVariationL_polar`, `small_radii_bound` on `0 < r < 2⁻³²`, `large_radii_bound` on `2⁻³² ≤ r ≤ 3/4` with `U = 2¹⁸`), quasi-convexity of `polyQ(s) = 1 - 45s + 210s² - 210s³ + 45s⁴ - s⁵` on `[0, 9/16]`, the 96-cell multiplication-only integer witness certificate `integralI_three_quarters_lt` (`I(3/4) < -1/500`, checked by kernel `decide`), and `weightedKernel_neg_three_quarters` for all `0 < e ≤ 2⁻²⁵⁶`.
8. `StronglyConvexSmoothing.lean`: defines the smoothed defining function `smoothDefining a e t` and domain `boasSmoothDomain e t`, and proves Theorem 1.3(i)–(iii)—real analyticity (`analyticOnNhd_smoothDefining`), convexity of `ρ_t - t R` and real Hessian lower bound `∇² ρ_t ≥ 2 t I₄` (`hessian_smoothDefining_ge`), conjugation symmetry (`smoothDefining_conjProd`), monotonicity and quantitative enclosure `ρ₀ ≤ ρ_t ≤ ρ₀ + t(R + 5/2)`, regular real-analytic boundary `frontier (smoothDomain a e t) = {ρ_t = 1}` with `D ρ_t ≠ 0`, and monotone exhaustion `D_{e,t} ↑ D_e`.
9. `Ramadanov.lean`: proves the pointwise form of Ramadanov's theorem for Bergman kernels of monotone exhausting open sets in `ℂ²` (`ramadanov_tendsto` and continuous-parameter `ramadanov_tendsto_nhdsWithin_zero`) directly from Hilbert-space monotonicity and monotone convergence.
10. `Main.lean`: assembles Theorem 1.2(a) (`boasDomain_bergmanKernel_zero_family`, `boas_problem_5`) and Theorem 1.3 (`boasSmoothDomain_bergmanKernel_zero_family`, `strongly_convex_real_analytic_boas_problem_5`).
11. `Statement.lean` / `Solution.lean`: exposes the four public `Claim.*` specifications (`Claim.boasProblem5ConvexBergmanZero`, `Claim.luQiKengConvexFamilyZeros`, `Claim.stronglyConvexRealAnalyticBergmanZero`, and `Claim.luQiKengStronglyConvexFamilyZeros`) and their kernel-checked proofs.

## Verification

Build and audit all eleven modules from the repository root:

```bash
lake build TruthMines.Results.LuQiKengBergmanZeros.Solution
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/Results/LuQiKengBergmanZeros/*.lean
python3 -B experiments/lu-qi-keng-bergman-kernel-zeros/verify.py
```
