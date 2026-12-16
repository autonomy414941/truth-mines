# Lehmer's problem on Mahler measure
Status: parked

## Target
Does there exist a universal δ>0 such that M(α)≥1+δ for every nonzero algebraic integer α that is not a root of unity? The goal is the full absolute problem. No sparsity, relative field, signature or Galois restrictions. [Lehmer and later developments](https://arxiv.org/abs/math/0701397).

## Central gap
For degree d and Weil height h, the needed lower bound is d h(α)≥c. Dobrowolski's logarithmic loss persists for general reciprocal units. Seek an auxiliary construction coupling many Frobenius congruences to one archimedean norm estimate without paying for the full Vandermonde at every level.

## Ruled out
* **Argument.** A constant improvement multiplying a quantity tending to zero with degree does not imply a positive uniform gap.

* **Argument.** For any fixed finite exponent pool, take the cyclotomic polynomial Φ_N with N divisible by the square of every exponent. Its n-th power transform is Φ_{N/n}^n. These transforms at different levels are coprime, have zero log measure, and obey all ordinary Frobenius congruences. This defeats the proposed finite-pool auxiliary with a nonzero witness based solely on cross-level coprimality. It does not simulate squarefreeness of the transforms.
* **Argument.** Replacing the order loss by a discriminant deficit alone runs into [Matveev's existing refinement](https://mathoverflow.net/questions/314703/is-this-a-possible-strengthening-of-the-lehmer-conjecture). Need an independent control of that deficit or a new estimate.

* **Argument (see log).** Even arbitrary mixtures of the basic cyclotomic resultant gains and positive Fourier energy tests have the same sharp asymptotic constant 9/4 in the usual Dobrowolski scale. This obstruction covers signs from Möbius inversion and positivity imposed only on the joint quadratic form. The log spells out the family, prime-power truncation, Gram projection and optimization. It does not bound other methods or exclude stronger arithmetic gains.

* **Argument (see supplement).** Mask combinations of linearly high vanishing order and at most exponential coefficient cost with uniform sublinear Fourier discrepancy vanish identically on every pair of fixed polynomials. A complex parameter and the maximum principle eliminate the old need for a unique lowest-order term.

* **Argument (see log).** The numerical resultant obstruction persists for actual real monic reciprocal polynomials of every sufficiently large even degree d. They have one positive reciprocal pair off the unit circle, otherwise simple unit-circle roots, and integer coefficients at both ends through distance ⌊d^0.01⌋. At log measure (9/4+ε)(log log d/log d)³ they simultaneously meet every single cyclotomic evaluation bound and the stated numerical pair bounds, including prime-power gains. The proof uses separation, prime multiples, sampling with controlled logarithmic errors and sine interpolation. The middle coefficients are real and the resultants themselves need not be integers. This is a limitation of the numerical tests, not a Lehmer counterexample.

* **Argument (see log).** For every fixed finite pool, there are inversion-stable torsion sets on which those powers are simple and disjoint, even up to any prescribed bounded twists. The forward Frobenius evaluations on individual roots and their first J Taylor coefficients have arbitrarily high valuation at every relevant place. Reverse evaluations work off an arbitrarily small proportion. This uses a Kummer argument and a choice of residue digits. Their polynomials have algebraic integer coefficients and can have any prescribed sublinear length of rational integer prefixes. Full coefficient congruences modulo p fail by an explicit valuation bound. This separates these two types of input in auxiliary elimination.

## First-turn direction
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

## Positive result on the individual minimum (argument, not Lean)
I obtained a degree-independent inequality for every nonzero integer polynomial P with m=log M(P)>0. Write V for the variance of log|P| on the circle. The supplement gives

$$
m(1+V)(1+\log\log(e+V))^2 \gg 1.
$$

In fact for each fixed p>1 **any bounded p-th absolute moment of the centered logarithm forces a uniform gap**, with explicit exponents in the supplement. One may minimize over multiplication by cyclotomic rational functions first. No term count, signature or Galois restrictions. This concerns the interaction of first and second measures raised in [Lalín–Sinha, p. 293](https://dms.umontreal.ca/~mlalin/higherlehmerfinal.pdf#page=37). The proof combines the Blaschke convolution from the counting work with integer Euler exponents, a first large transformed discrepancy, two Schur estimates and a restricted GCD matrix bound. A simpler proof with ordinary log loss avoids the random Euler product.

## Endpoint via entropy (argument, not Lean)
I now get the uniform gap assuming just a bounded integral of the positive part of log|P|, even after cyclotomic rational correction. The endpoint log includes a direct proof. If an integral power series F is G/H with H(0)=1 and both real sequences of 2-norm ≤B, then F has a presentation U/V with integer polynomials of coefficient 1-norm bounded solely by B. This is a uniform strengthening of [Cantor's rationality theorem](https://www.ias.edu/sites/default/files/Cantor%20-%20Power%20series%20with%20integral%20coefficients.pdf). A choice of scale, a small sumset of shifts and an entropy bound force an exact integral relation. The degree is unrestricted. A short presentation need not imply sparsity after cancelling common factors.

## First-turn plan
First priority is to verify and formalize the individual minimum estimate and the uniform rational presentation theorem, starting with the folded power-sum inequality with ordinary log loss. Any sequence refuting Lehmer must make the mean absolute logarithm diverge even after arbitrary cyclotomic rational correction if this argument holds. The unresolved step is controlling that growth or avoiding that dependence. The inequality, endpoint, obstructions and arithmetic reduction remain unformalized.

## Branch / PR
[Merged PR #616](https://github.com/tomato414941/truth-mines/pull/616) on `bounded-mahler-count`, with a [proof guide](https://github.com/tomato414941/truth-mines/blob/main/TruthMines/MahlerCount/README.md).

[Merged PR #625](https://github.com/tomato414941/truth-mines/pull/625) on `mahler-counting-exponent`, with [proof guide](https://github.com/tomato414941/truth-mines/blob/main/TruthMines/MahlerExponent/README.md).

## Second turn strategy
**Argument.** Use two contractive power series. B reflects exterior roots into the disk as in the counting proof. C moves the reflected roots to their arguments. For a reflected root ru (0 < r ≤ 1 and |u|=1) use the normalized factor r(1−uX)/(1−ruX). Thus BC times the difference between ordinary and angular power sums equals B·XC′−C·XB′. For integer polynomials with unit endpoints of small log measure m, both constant terms have modulus 1−O(m). Until the prefix square energy of the normalized ordinary-minus-angular discrepancy reaches T, the next discrepancy is O(√(m(1+T))).

**Argument.** Write W_n for the ordinary sums divided by n, allowing subtraction of a polynomial of measure one, and A_n for the corresponding angular sums divided by n. The integral binomial exponents e_d satisfy W_n=∑_{d|n} d e_d/n. With prefix ∑e_d²≤T, truncating dilation factors at R gives ∑|W|² ≪ T log²R+T²/R. At a first crossing use Möbius inversion on the support of e, of size ≤T+1. The tail from factors >R is O(√(T/R) log R) per index. For small enough m the discrepancies at smaller factors cost at most 1/4 per index. This forces T ≪ log²R ∑|A|². Try R polynomial in T for a near inverse-square sparse bound even for a sparse quotient, via Descartes and the angular Bessel bound. Check this first.

**Argument.** For the integral-log endpoint use a separate entropy argument. Given integral F=G/H, real coefficient square energy bounded and H₀=1, find short integer polynomials U,V with UH−VG uniformly below one by comparing rounded outputs on random bounded integer inputs. Choose shifts S with |S+A|≤1.5|S| for the significant coefficient positions A. A gap of scales gives small row variances outside the sumset, where fourth moments bound the encoding cost. Integrality forces exact equality. Apply with G/H obtained by reflecting the zeros of the polynomial corresponding to |P|²+|Q|² on the circle. This reconstructs the route from the card. Detailed logs from the previous turn were not used.

## Sparse quotient gap
**Lean, second turn.** [Merged PR #651](https://github.com/tomato414941/truth-mines/pull/651) proves the angular estimate and a near inverse-square bound, for arbitrary integer P,Q with M(P)>1 and M(Q)=1. If P/Q=A/B with s nonzero coefficients among A and B together, then M(P)−1>1/(80000 k² [8(1+log k)]⁶) for k=2000+32(s+2). Even complex presentations and arbitrary common factors are allowed. The simpler input is 32∑|A_n|²≤k² with the normalized angular sums above. For the radial transfer use ((1+r)/2)(1−uX)/(1−ruX), an average of a rotated Blaschke factor and 1. This improves the term dependence in [Dobrowolski (2006), Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=2) and covers the general reducible case. Local compiled audit and static checks passed. The full gap is open.

**Intermediate plan, argument.** Establish the uniform strengthening of Cantor via finite coding on bounded shifts. Then obtain the logarithmic endpoint using the sparse quotient bound.

## Uniform rationality
**Lean, second turn.** [Merged PR #655](https://github.com/tomato414941/truth-mines/pull/655) proves the uniform strengthening of Cantor for F integral and G,H complex square-summable with FH=G and H₀=1. The combined coefficient length of some integral U,V with VF=U and V nonzero is bounded in terms of the squared norms of G,H alone. Local verification passed. A direct increment replaces the choice of scales. Start with an empty set A of sites. Take shifts S of bounded size such that S+A lies in a set T of size ≤1.5|S|. If a row outside T has squared norm >δ, add all its sites to A, capturing >δ of new energy. Repeat. Use geometric weights on each rounded output, with scale q inside T and the row's Euclidean norm outside T. The fourth moment makes the latter cost summable.

**Argument.** To obtain the logarithmic endpoint let R be the outer reflection of the polynomial corresponding to |P|²+|Q|². Each linear factor with its zero b outside the open disk divides polynomials 1−∑_{j=1}^m (X/b)^{dj}/m. Choose successive d larger than the degree so far and the desired prefix length. The resulting multiple of R equals 1 through that prefix and has squared norm at most (1+1/m)^{deg R}, by disjoint translates. Thus |Y|≤|R| on the circle forces all squared prefix norms of Y/R to be ≤1 by polynomial Parseval. Use Y=P Q* or Q Q* for a reversed denominator Q*. The size of R(0) is controlled by the average positive logarithm.

## Two-turn decision
**Lean, second turn.** [Closed PR #657](https://github.com/tomato414941/truth-mines/pull/657) on `logarithmic-lehmer` verifies the bounded positive logarithm implication, with compiled proof audit and CI passing. Independent review closed this as a consequence of the previous two results and classical spectral factorization. **Argument.** Indeed take the outer Fejér–Riesz factor S with |S|²=|P|²+|Q|². Jensen bounds |S(0)| under the integral assumption and P/S, Q/S are bounded by one. Normalize Q at zero by reversal of factors as necessary. This gives exactly the input to uniform rationality.

**Argument.** The missing bound cannot hold for arbitrary uncorrected presentations. For instance (X−1)^n has measure one while its mean positive logarithm grows linearly. This says nothing about the minimum over cyclotomic rational corrections. A bounded-length multiple A of P does not give a short presentation P=A/B unless the cofactor B can also be controlled. No way to establish either bound in general was found. The reciprocal polynomial itself yields a constant for the simple quotient by its reversal.

The unrestricted gap remains open. Park for a fresh approach after the second turn. Following the coordinator's correction, do not pursue further conditional variants as submissions. A new direction must attack the unconditional gap or a separate external question on its original terms.
