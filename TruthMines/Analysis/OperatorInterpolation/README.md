# Operator Interpolation

This concept package formalizes the two classical $L^p$ operator interpolation theorems over
arbitrary measure spaces $(X, \mu)$ and $(Y, \nu)$ (with no `SigmaFinite` hypothesis):

1. **Riesz–Thorin Interpolation Theorem** (complex interpolation for linear operators on $L^p$,
   covering all endpoints $1 \le p_0, p_1, q_0, q_1 \le \infty$ together with the unique bounded
   linear extension to $L^p(\mu) \to L^q(\nu)$ whenever $p \ne \infty$).
2. **Marcinkiewicz Interpolation Theorem** (real interpolation for quasi-sublinear operators of
   weak type $(p_0, p_0)$ and $(p_1, p_1)$ with $1 \le p_0 < p < p_1 \le \infty$, covering both
   $p_1 < \infty$ and $p_1 = \infty$ with an explicit layer-cake constant).

## Claims

| Claim | Theorem | Primary Literature Locator |
|---|---|---|
| `Claim.riesz_thorin_interpolation` | Riesz–Thorin interpolation on simple functions ($1 \le p_0, p_1, q_0, q_1 \le \infty$) and unique bounded extension `Lp ℂ p μ →L[ℂ] Lp ℂ q ν` for $p \ne \infty$ | Riesz (1926), *Acta Math.* 49 (3–4), 465–497 (`https://doi.org/10.1007/BF02564121`); Thorin (1939), *Kungl. Fysiogr. Sällsk. i Lund Förh.* 8 (14); Folland (1999), *Real Analysis* (2nd ed.), Section 6.5, Theorem 6.27 |
| `Claim.marcinkiewicz_interpolation` | Marcinkiewicz real interpolation for quasi-sublinear operators of weak type $(p_0, p_0)$ and $(p_1, p_1)$, $1 \le p_0 < p < p_1 \le \infty$, with explicit constant `marcinkiewiczConst` | Marcinkiewicz (1939), *C. R. Acad. Sci. Paris* 208, 1272–1273; Zygmund (1956), *J. Math. Pures Appl.* (9) 35, 223–248; Folland (1999), *Real Analysis* (2nd ed.), Section 6.5, Theorem 6.28 |

## Proof Architecture

- `Statement.lean`: transparent definitions `HasWeakType` and `marcinkiewiczConst` plus the two
  public `Claim.*` propositions. All $L^p$ and measure-theoretic types (`Measure`, `SimpleFunc`,
  `eLpNorm`, `MemLp`, `Lp`, `ContinuousLinearMap`) are reused directly from Mathlib.
- `Proof/RieszThorin.lean`:
  - Applies Mathlib's Hadamard three-lines theorem (`Mathlib.Analysis.Complex.Hadamard`) to
    holomorphic deformations $f_z$ and $g_z$ of finite-measure-support simple functions on the
    vertical strip $0 \le \operatorname{Re} z \le 1$.
  - Handles the $q = \infty$ endpoint ($q_0 = q_1 = \infty$) pointwise on a conull set by
    evaluating $T(f_z)$ on the countable dense boundary sets $\{i r : r \in \mathbb{Q}\}$ and
    $\{1 + i r : r \in \mathbb{Q}\}$ and passing to the closure by continuity, avoiding any
    `SigmaFinite` requirement.
  - Handles $q < \infty$ via finite-measure truncations inside the automatically $\sigma$-finite
    support of $T f$, recovering `eLpNorm (T f) q ν` from the bilinear duality estimate on
    finite-measure-support simple functions $g$.
  - Constructs the unique bounded linear extension `Lp ℂ p μ →L[ℂ] Lp ℂ q ν` for $p \ne \infty$
    via density of `Lp.simpleFunc ℂ p μ` in `Lp ℂ p μ`.
- `Proof/Marcinkiewicz.lean`:
  - Splits $f = f_0 + f_1$ at threshold $\gamma \cdot t$ (tail and truncated parts), proves
    $f_0 \in L^{p_0}(\mu)$ and $f_1 \in L^{p_1}(\mu)$ directly via the layer-cake formula
    (`Mathlib.MeasureTheory.Integral.Layercake`), and controls the distribution function of $T f$
    by quasi-sublinearity and the two weak-type bounds.
  - Integrates the distribution-function estimate using the layer-cake formula and Tonelli's
    theorem, then optimizes the splitting parameter $\gamma > 0$ (treating both $p_1 < \infty$
    and $p_1 = \infty$, as well as degenerate constants $M_0 = 0$ or $M_1 = 0$) to obtain the
    explicit factor `marcinkiewiczConst p₀ p₁ p K * (M₀^(1-θ) * M₁^θ)`.

## Mathlib Comparison and Edge Cases

- Mathlib provides Hadamard's three-lines theorem, the layer-cake representation, and the $L^p$
  API, but lacks weak-type operator bounds and both interpolation theorems.
- Only `HasWeakType` and `marcinkiewiczConst` are defined locally; neither uses custom wrapper
  structures or inductive predicates.
- Edge cases handled uniformly: $p = \infty$ (simple-function estimate in Riesz–Thorin),
  $q = \infty$, $p_1 = \infty$ (Marcinkiewicz), $M_0 = 0$, $M_1 = 0$, zero measures $\mu = 0$ or
  $\nu = 0$, and arbitrary non-$\sigma$-finite measure spaces.

## Verification

```bash
lake build TruthMines.Analysis.OperatorInterpolation.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Analysis/OperatorInterpolation/Statement.lean \
  TruthMines/Analysis/OperatorInterpolation/Theorem.lean \
  TruthMines/Analysis/OperatorInterpolation/Proof/RieszThorin.lean \
  TruthMines/Analysis/OperatorInterpolation/Proof/Marcinkiewicz.lean
python3 tools/check_concepts.py
```
