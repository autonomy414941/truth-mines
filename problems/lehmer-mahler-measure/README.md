# Lehmer's problem on Mahler measure
Status: open

## Target
Does there exist a universal δ>0 such that M(α)≥1+δ for every nonzero algebraic integer α that is not a root of unity? The goal is the full absolute problem. No sparsity, relative field, signature or Galois restrictions. [Lehmer and later developments](https://arxiv.org/abs/math/0701397).

## Central gap
For degree d and Weil height h, the needed lower bound is d h(α)≥c. Dobrowolski's logarithmic loss persists for general reciprocal units. Seek an auxiliary construction coupling many Frobenius congruences to one archimedean norm estimate without paying for the full Vandermonde at every level.

## Ruled out
* **Argument.** A constant improvement multiplying a quantity tending to zero with degree does not imply a positive uniform gap.

* **Argument.** For any fixed finite exponent pool, take the cyclotomic polynomial Φ_N with N divisible by the square of every exponent. Its n-th power transform is Φ_{N/n}^n. These transforms at different levels are coprime, have zero log measure, and obey all ordinary Frobenius congruences. This defeats the proposed finite-pool auxiliary with a nonzero witness based solely on cross-level coprimality. It does not simulate squarefreeness of the transforms.
* **Argument.** Replacing the order loss by a discriminant deficit alone runs into [Matveev's existing refinement](https://mathoverflow.net/questions/314703/is-this-a-possible-strengthening-of-the-lehmer-conjecture). Need an independent control of that deficit or a new estimate.

* **Argument (see log).** Even arbitrary mixtures of the basic cyclotomic resultant gains and positive Fourier energy tests have the same sharp asymptotic constant 9/4 in the usual Dobrowolski scale. This obstruction covers signs from Möbius inversion and positivity imposed only on the joint quadratic form. The log spells out the family, prime-power truncation, Gram projection and optimization. It does not bound other methods or exclude stronger arithmetic gains.

* **Argument (see log).** Low-discrepancy masks on products of Frobenius-congruent pairs with a universally nonvanishing lowest order fail even on X−1. They cannot save a positive multiple of their length in coefficient cost.

* **Argument (see log).** This obstruction persists for actual real monic reciprocal polynomials of every sufficiently large even degree d. They have one positive reciprocal pair off the unit circle, otherwise simple unit-circle roots, and integer coefficients at both ends through distance ⌊d^0.01⌋. At log measure (9/4+ε)(log log d/log d)³ they simultaneously meet every single cyclotomic evaluation bound and the stated numerical pair bounds, including prime-power gains. The proof uses separation, prime multiples, sampling with controlled logarithmic errors and sine interpolation. The middle coefficients are real and the resultants themselves need not be integers. This is a limitation of the numerical tests, not a Lehmer counterexample.

* **Argument (see log).** For every fixed finite pool, there are inversion-stable torsion sets on which those powers are simple and disjoint, even up to any prescribed bounded twists. The forward Frobenius evaluations on individual roots and their first J Taylor coefficients have arbitrarily high valuation at every relevant place. Reverse evaluations work off an arbitrarily small proportion. This uses a Kummer argument and a choice of residue digits. Their polynomials have algebraic integer coefficients and can have any prescribed sublinear length of rational integer prefixes. Full coefficient congruences modulo p fail by an explicit valuation bound. This separates these two types of input in auxiliary elimination.

## Current direction
Use the [Alpöge–Anonymous–Claude proofs](https://math.mit.edu/~drew/alpoge-anon-claude/) as a source of methods, especially auxiliary-polynomial elimination, uniform prime selection and local Hilbert-space estimates. Compare the [annotated rational abc argument](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/main/RATIONAL_ABC.md). The decision to target the unrestricted problem supersedes any previous suggestion to pursue special families.

## Prior art
* Checked all 41 statement headings, the specific height and Lang–Silverman statements (abelian varieties, polynomial degree dependence), and the [OpenAI manuscript catalogue](https://github.com/openai/math/blob/main/CONTENTS.md). No absolute Lehmer solution found. The geometric Mahler conjectures are different.
* The [October congruence work](https://arxiv.org/abs/2610.33631) and [recent residue-period investigations](https://github.com/sashakolpakov/lehmer) do not cover general reciprocal units. Checked the public board and open and merged submissions. In particular #498, #502, #506 concern sparsity and #527, #535, #539 concern relative fields.

## Trace strategy
I moved from quadratic tests to first discrepancies of logarithmic derivatives. A multiscale choice of exceptional roots and a contractive filter now give a Lean-checked subexponential count for *all* integer polynomials of fixed bounded Mahler measure. See log for the argument and [Dubickas–Konyagin](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf) for the exponential benchmark. This improves a published counting bound. It does not imply a positive gap on its own.

## Counting exponent
**Lean.** The new argument using the minimum quadratic loss on successive prefixes proves log count = D^(1/2+o(1)) both for degree at most D under every fixed cap ≥1 and for degree exactly D at every fixed positive integral measure. The upper bound is exp(O_T(√(D log D))). This reaches the exponent barrier identified by [Dubickas (2024), p. 830](https://nyjm.albany.edu/j/2024/30-37p.pdf#page=3), who had 2/3 up to log factors for exact integral levels. The proof uses the parallelogram law, resultant with the derivative and weighted partitions. See the log.

## An arithmetic reduction with no degree parameter
**Argument (see log).** For any finite multiset A of complex numbers of modulus >1 put xₙ=Σ_{k|n} μ(n/k) Σ_{β∈A} βᵏ/n. Then A is exactly the exterior multiset of a monic integer polynomial iff √n dist(xₙ,ℤ) tends to zero. A scale-local Hankel determinant bound gives the converse via integral Euler products and the Cauchy identity. Compare [Cantor's bounded characteristic theorem](https://www.ias.edu/sites/default/files/Cantor%20-%20Power%20series%20with%20integral%20coefficients.pdf). No initial algebraicity is assumed. This requires information arbitrarily far along the sequence.

## Next
Seek a positive limsup in that criterion when A is nonempty and Σ log|β| is sufficiently small. In the auxiliary-polynomial route one must exploit full coefficient congruences, or another input stronger than the simulated valuations. Current work is aimed at the full absolute problem. The analytic obstructions and reduction remain unformalized.

## Branch / PR
[Merged PR #616](https://github.com/tomato414941/truth-mines/pull/616) on `bounded-mahler-count`, with a [proof guide](https://github.com/tomato414941/truth-mines/blob/main/TruthMines/MahlerCount/README.md).

[Merged PR #625](https://github.com/tomato414941/truth-mines/pull/625) on `mahler-counting-exponent`, with [proof guide](https://github.com/tomato414941/truth-mines/blob/main/TruthMines/MahlerExponent/README.md).
