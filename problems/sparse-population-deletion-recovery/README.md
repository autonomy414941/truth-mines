# Population recovery from independent deletion traces

Status: solved

## External question

[Narayanan, Theorem 1.2 and Section 1.2](https://arxiv.org/abs/2004.06828) gives a sample bound ε^(-2) exp(Õ(n^(1/3)) ℓ²) for ℓ-sparse populations of arbitrary binary strings and asks about improving the exponent. The lower bound of [Ban et al.](https://arxiv.org/abs/1904.05532) reaches n^Ω(ℓ) in a broad range. Target a quasipolynomial dependence on n for fixed support and the sharp support exponent up to logarithmic factors.

## Result

Lean. [Ready PR #703](https://github.com/tomato414941/truth-mines/pull/703) proves an upper bound ε⁻² exp(244ℓ²(log n)^131) with failure at most exp(−n), eventually for any fixed deletion probability, uniformly over ℓ and ε. Every candidate distribution fitting the same approximate table within ε exp(−80ℓ²(log n)^131) is close, including dense candidates. This settles the sample target in Section 1.2. Running time and the quadratic versus linear dependence on ℓ in log samples remain open.

Lean. Fixing output length and restricting to bit patterns lets one propagate a bound on query errors through an inverse statistic, with a new bit only at a drop of rank. The table uses length and at most 128002ℓ(log n)^3 selected bits. Split the signed difference at zero and compress its candidate surplus while preserving the table and total mass. A squared product of centered factors gives a nonnegative test annihilating the entire true surplus, so the remaining excess masses cannot cancel.

Computation. All 12 modules passed compiled verification with standard axioms only, and the static gate passed. Both prior-art checks completed. [Burudgunte, Valiant and Wang](https://arxiv.org/abs/2607.04073) address one deterministic word. [Rivkin et al.](https://arxiv.org/abs/2412.00674) ask a separate question for k nondeterministic coordinates. A direct application here pays for up to 2^k atoms, suggesting a need for a different interpolation argument.
