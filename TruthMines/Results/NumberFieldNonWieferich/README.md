# Quantitative Progression Lower Bound for Base-$\alpha$ Non-Wieferich Places over Arbitrary Number Fields

Assuming the fixed-field $abc$ conjecture over an algebraic number field $K$ (`NumberFieldAbcOn K`, or equivalently Masser's ramified-support formulation `MasserNumberFieldAbcOn K`), this package proves that for **every** algebraic number field $K$ (with **no** Galois hypothesis and **no** archimedean lower-bound hypothesis $|\sigma(\alpha)| \ge 2$), every modulus $k \ge 1$, and every nonzero non-root-of-unity $\alpha \in \mathcal{O}_K$:

$$\#\left\{\mathfrak{p} : \operatorname{Nm}(\mathfrak{p}) \le x,\ \operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k,\ \alpha \notin \mathfrak{p},\ \alpha^{\operatorname{Nm}(\mathfrak{p}) - 1} \not\equiv 1 \pmod{\mathfrak{p}^2}\right\} \ge \frac{\log x}{2 k [K : \mathbb{Q}] h_K(\alpha)} - C_{K,\alpha,k},$$

together with the exact dichotomy: there are infinitely many base-$\alpha$ non-Wieferich places $\mathfrak{p}$ with $\operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k$ if and only if $\alpha \neq 0$ and $\alpha$ is not a root of unity.

## Improvement over Prior Literature

- **Bhakta (2020)** ([arXiv:2002.11941v1](https://arxiv.org/abs/2002.11941v1), Theorem 1.0.3) proved a $\gg \log x$ lower bound in progressions $\operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k$ over arbitrary number fields $K$, restricted to units $\eta \in \mathcal{O}_K^\times$.
- **Graves & Weiss (2025)** ([arXiv:2503.19144v1](https://arxiv.org/abs/2503.19144v1)) proved $\gg \log x / \log\log x$ for any non-root-of-unity in Galois $K/\mathbb{Q}$ (Theorem 1), $\gg \log x$ in progressions $\operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k$ assuming $K/\mathbb{Q}$ is Galois and $|\sigma(\alpha)| \ge 2$ for every archimedean embedding $\sigma$ (Theorem 2), and $\gg \log x$ for all bases in imaginary quadratic fields outside 31 exceptions (Theorem 3).
- **Fellini & Murty (2026)** (*J. Number Theory* 278 (2026), 109883; [arXiv:2508.08472v2](https://arxiv.org/abs/2508.08472v2)) dropped the Galois and unit hypotheses under Masser's $abc$ conjecture on $K$ (and also under finiteness of super-Wieferich places), obtaining $\gg \log x / \log\log x$ without arithmetic progressions.
- This formalization simultaneously removes the Galois hypothesis, the unit restriction, and the archimedean $|\sigma(\alpha)| \ge 2$ hypothesis, achieving the full $\frac{\log x}{2 k [K : \mathbb{Q}] h_K(\alpha)} - C_{K,\alpha,k}$ progression lower bound over every number field $K$ via a self-contained adelic height-budget proof (without Siegel's theorem or Baker's linear forms in logarithms).

## Architecture

| Module | Contents |
| --- | --- |
| [`../Core/NumberTheory/Arith/`](../../Core/NumberTheory/Arith/) | Shared `openai/math` Apache-2.0 place, valuation, $p$-adic, adelic product formula, and height-budget core (with backward-compatible re-export shims retained under [`Arith/`](../../Core/NumberTheory/Arith/)) |
| [`CyclotomicPlaceOrder.lean`](CyclotomicPlaceOrder.lean) | Unconditional cyclotomic place-order theorem `unitary_cyclotomic_place_order_and_nonWieferich` (works at ramified places via `FinPlace.absNorm_eq` and maximal-ideal Bézout coprimality) and finiteness for zero/roots of unity |
| [`AdelicHeightAndMasserAbc.lean`](AdelicHeightAndMasserAbc.lean) | Kronecker's theorem (`absoluteLogHeight_pos_iff`), Dedekind-different equivalence `numberFieldAbcOn_iff_masserNumberFieldAbcOn`, and Siegel-free cyclotomic unitary mass bound `sum_unitary_cyclotomicEval_ge` |
| [`Main.lean`](Main.lean) | Multiplicative Markov density lemma `card_good_totient_sigmaOne_ge`, main theorems `numberField_nonWieferich_progression_lower_bound`, `numberField_nonWieferich_progression_lower_bound_of_masserAbc`, and `nonWieferichPlaces_progression_infinite_iff` |
| [`Questions.lean`](Questions.lean) | Statements and proofs of the three settled conditional theorems and the remaining unconditional open questions |

## Result Package Layout

This package follows the `TruthMines/Results/NumberFieldNonWieferich/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

- `TruthMines.Results.NumberFieldNonWieferich.Claim.numberFieldNonWieferichProgressionBound` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.NumberFieldNonWieferich.numberFieldNonWieferichProgressionBound`)
- `TruthMines.Results.NumberFieldNonWieferich.Claim.numberFieldNonWieferichProgressionBoundMasser` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.NumberFieldNonWieferich.numberFieldNonWieferichProgressionBoundMasser`)
- `TruthMines.Results.NumberFieldNonWieferich.Claim.numberFieldNonWieferichInfiniteIff` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.NumberFieldNonWieferich.numberFieldNonWieferichInfiniteIff`)
