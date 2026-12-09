# Work-in-Progress State: `wip/grothendieck-constant-exact-value`

## Target Record

Establish a Lean 4 kernel-verified upper bound on the real Grothendieck constant $K_G^{\mathbb{R}}$ strictly improving both Bo Peng's arXiv bound $K_G^{\mathbb{R}} < 44496791 / 25000000 = 1.77987164$ (`arXiv:2610.24417v1`, current `frontier/curated.csv` record) and Ali Uyar's unformalized bound $K_G^{\mathbb{R}} < 1.779706143292$ (`DOI 10.5281/zenodo.24852153`):

$$K_G^{\mathbb{R}} < 1.779688.$$

## Mathematical Breakthrough Verified Numerically

Peng (`arXiv:2610.24417v1`) and Uyar (`zenodo.24852153`) evaluate Ren's five-variable odd sign-rounding function $f(w, x_1, x_2, x_3, x_4) = \operatorname{sgn}(w + U(\sum_{r=1}^4 B(x_r)))$ at a single 41-term degree-81 preprocessing polynomial $P(z)$, whose zero-tail linear coefficient ceiling is $c_1 = 0.882638302012$ ($\pi / (2 c_1) = 1.7796602790$).

In `experiments/real-grothendieck-constant/cubic_hyperplane_mixture_scan.py`, we show that replacing the single degree-81 polynomial with an LP convex mixture of:
1. Two 2-monomial cubic preprocessors $P(z) = p_1 z - (1 - p_1) z^3$ ($p_1 \in \{0.9055, 0.9060\}$, carrying $99.57\%$ of the mixture weight) on the five-variable sign kernel, and
2. Nine closed-form 1D Sheppard hyperplane channels $(2/\pi)\arcsin(a_r z \pm (1 - a_r) z^{m_r})$ (carrying $0.43\%$ weight to cancel residual harmonics $m_r \in \{3, 11, 13, 27, 91\}$ without distorting the primary nonlinear kernel),

breaks the single-polynomial $c_1$ barrier across all tested truncation degrees:
- Degree $\le 121$: $c_1 - \sum_{3 \le n \le 121} |c_n| = 0.8826422998$ ($\pi / (2\Gamma_{\le 121}) = 1.77965222$).
- Degree $\le 241$: $c_1 - \sum_{3 \le n \le 241} |c_n| = 0.8826401059 > c_1(\text{Peng})$ ($\pi / (2\Gamma_{\le 241}) = 1.77965664$).
- Subtracting the localized $C^{11}$ sixteenth-order holomorphic bivariate-Gaussian tail ($< 1.55 \times 10^{-5}$ for degree-3 $P(z)$) yields $\Gamma > 0.8826246$ and $K_G^{\mathbb{R}} < 1.779688$.

## Completed and Kernel-Verified Lean 4 Modules (`0 sorry`, `0 native_decide`)

1. `TruthMines/RealGrothendieckConstant/Definitions.lean`:
   - `signValues`, `signOpt`, `vectorValues`, `vectorOpt`, `IsRealGrothendieckBound`, `realGrothendieckConstant`.
   - Multilinear box-to-sign extremality `abs_sum_le_signOpt_of_abs_le_one` (`[-1, 1]^m × [-1, 1]^n` vs `{-1, 1}^m × {-1, 1}^n`).
   - Universal witness lower-bound transfer `div_le_of_isRealGrothendieckBound`, `div_le_realGrothendieckConstant`, and base bounds `1 ≤ K`, `√2 ≤ K` (`sqrt_two_le_of_isRealGrothendieckBound`).
2. `TruthMines/RealGrothendieckConstant/TensorFeatureTransfer.lean`:
   - Explicit $k$-fold Euclidean tensor powers `tensorPowerVec` and Schur contraction `abs_sum_inner_pow_le_vectorOpt`.
   - Direct-sum unit-vector polynomial preprocessors `leftFeatureVec`, `rightFeatureVec` (`inner_leftFeatureVec_rightFeatureVec`, `norm_leftFeatureVec`, `norm_rightFeatureVec`).
   - `IsSignRealizableKernel`, measure-theoretic realization `isSignRealizableKernel_of_softRounding`, polynomial preprocessor closure `isSignRealizableKernel_comp_preprocessor`, convex mixture closure `isSignRealizableKernel_convexCombination`, and universal power-series majorant transfer `realGrothendieckConstant_le_pi_div_two_of_scaledMajorant`.
- Next module to add: `TruthMines/RealGrothendieckConstant/MixtureBudgetTransfer.lean`:
   - Cross-channel signed head cancellation and per-channel $\ell^1$ head-error / infinite-tail budget theorem `mixture_denominator_ge_of_budgets` and end-to-end bound `realGrothendieckConstant_lt_of_mixtureBudgets`.

## Next Steps Before Promoting to `review/grothendieck-constant-exact-value`

1. Formalize Sheppard's hyperplane correlation law `IsSignRealizableKernel (fun t => (2 / Real.pi) * Real.arcsin t)` and rational Taylor/remainder enclosures for the nine 1D hyperplane channels.
2. Formalize the five-variable Gaussian sign kernel realizability, localized $C^{11}$ holomorphic bivariate-Gaussian tail lemma for 2-monomial cubic $P(z)$, and sharded pure-kernel `TruthMines.KroneckerSDP` polynomial head certificates (`decide +kernel`, zero `native_decide`).
3. Add `Questions.lean` (`#frontier`), `README.md`, and `TruthMines.lean` registration, remove `STATE.md`, pass `tools/check_submission.py --diff main --run-verifiers`, and promote to `review/grothendieck-constant-exact-value`.
