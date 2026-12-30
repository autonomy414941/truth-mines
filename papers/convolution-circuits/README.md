# A cancellation barrier for disjoint-block counting

2026-12-30. [Formal decomposition theorem](../../TruthMines/Results/ConvolutionCircuits/README.md) · [Finite checks](check.py)

## Consequences at a glance

* There is an explicit polynomial-time Boolean predicate on N bits requiring **2^{N−O(log N)}** gates in general DNNF, even allowing nondeterministic OR and unrestricted sharing. The same support lower bound holds for circuits of unions and XOR sumsets. The corresponding multilinear polynomial needs that many monotone arithmetic gates.
* For every fixed polynomial K≥1 there are polynomial-size Boolean circuits for which **every** pointwise disjoint-block product expansion with total absolute mass ≤K times the number of accepting inputs has table cost at least 2^{N−O(log N)}. The factors may be signed or complex. Each term may choose a different number of blocks, partition and invertible affine change of coordinates. An error of up to a quarter of the accepting mass is allowed. A stronger version permits arbitrary sharing in the lifted convolution DAG.
* These are obstructions to restricted representations. The unrestricted signed rank, unrestricted Boolean circuit size and general counting time of these predicates are separate questions.

The structural result applies to the following single additive model. Work in G=𝔽₂^N. A point mass eₓ has coefficient one at x. Convolution satisfies eₓ∗eᵧ=e_{x+y}. A circuit starts with arbitrary scalar multiples of point masses and uses binary addition, subtraction and convolution. There is no restriction on sharing, depth, repeated squaring, overlap of supports or intermediate degree.

## 1. A majorant, with all quantifiers

Let S⊆G have M points. Suppose that for independent X,Y on G, each with maximum atom ≤1/d,

    Pr[X+Y ∈ S] ≤ δ.                                            (1)

Let a circuit have s gates and signed or complex output y. Evaluate it again with absolute scalar weights, replacing subtraction by addition. Call the resulting nonnegative measure f and its mass W. The triangle inequality gives |y(x)|≤f(x). The mass W equals the value obtained by erasing the indices and using scalar addition and multiplication on the absolute inputs. It counts all contributions before cancellation, including all uses of shared subcircuits.

If E=∑_{x∈S}|1−y(x)| then

    M − E ≤ ∑_{x∈S} min(1,f(x)) ≤ d + sd³ + δ W.                 (2)

The first inequality holds pointwise. The second is the formal coverage theorem with the group reduction. No accuracy assumption off S is needed. More generally each target on S may have its own complex phase of modulus one.

For a nonnegative computation whose support is exactly S, the formal contained theorem gives M≤d+sd³ as soon as δ<1. This remains true for arbitrary positive multiplicity on S, even when W/M is enormous.

## 2. Explicit dense support

Use [Li, Theorem 7.13](https://arxiv.org/abs/2303.06802) for the sum of two independent sources with error 1/8 and min-entropy c log₂ N. Take S to be the 1-set, d=⌈N^c⌉ and δ=5/8. Uniform X,Y show 3·2^N/8≤M≤5·2^N/8. For sufficiently large N the test is nonvacuous. The predicate is computable in polynomial time.

**Sets.** Replace a union by addition and an XOR sumset by convolution, and lift every singleton to a unit point mass. The support of the output is the computed set even if the same point has many derivations. Hence every such binary DAG generating S needs at least (M−d)/d³ gates. Listing all points gives the matching exponent.

**DNNF.** In negation normal form the leaves are literals and constants. At every AND the children have disjoint sets of variables, while OR is unrestricted. Make the root mention all variables and complete each OR child to the scope of its parent by conjoining missing tautologies on fresh coordinates of that child. This preserves decomposability and costs O(N) binary gates per wire. Alternatively perform the completion directly on sets. Represent satisfying assignments on each scope by vectors zero outside it. A positive literal yields a singleton basis vector, a negative literal yields the singleton zero, true on empty scope yields the singleton zero, and false yields the empty set. A free bit is the union of its two singleton choices. A smooth OR gives union. A decomposable AND gives XOR sumset because disjoint assignments concatenate. Thus binary DNNF size is at least 2^{N−O(log N)}. The same bound applies to wire size for unbounded fan-in by binarization. Allowing intermediate XOR sumsets with overlapping coordinates only enlarges the target model.

**Algebraic circuits.** Define

    P_S(z) = ∑_{x∈S} ∏_{j:xⱼ=1} zⱼ.

Map each variable zⱼ to the mass at the j-th basis vector, and each scalar to a mass at zero. This is a ring homomorphism into the group algebra, folding exponents modulo two. Distinct multilinear monomials remain distinct. A nonnegative arithmetic circuit for P_S, even one asked only to have the right support after folding, therefore needs 2^{N−O(log N)} gates. The polynomial has a polynomial-time coefficient predicate. In characteristic zero it is in VNP by the Boolean-sum criterion, or by arithmetizing a verifier for the predicate with its unique gate-value witnesses. The latter uses a product of constant-degree gate checks, summed over the input and all witness bits.

**Small cancellation on the same explicit target.** Equation (2) already handles W≤K M at any fixed K<2 by choosing a smaller constant extractor error η with (1/2+η)K<1. For exact real output 1_S the range extends to K<3. Maintain a positive and a negative measure per wire. Addition and subtraction need two additions, and a product uses four products and two additions. Their difference is the original output and their sum is the absolute computation. The positive measure thus has mass (W+M)/2 and covers S. Apply (2) to it with s replaced by 6s and η chosen so (1/2+η)(K+1)/2<1. No error reduction for a logarithmic-entropy extractor is assumed here.

## 3. An inverse-polynomial test with a small circuit

Fix a polynomially bounded integer K=K(N)≥1 in advance. The following nonuniform construction supplies M≥2^N/(256K), δ=1/(4K) and d polynomial in N and K. All claims below hold for sufficiently large N. The exponent of the circuit-size bound can depend on the chosen polynomial K.

Set ℓ=⌈log₂(64K)⌉, ρ=2^{−ℓ}, m=64KN and d=16Km⁴. Choose an m²-wise independent membership table with marginal ρ. For example, label the cube by a fixed binary basis of the field of order 2^N. Choose a random polynomial over that field of degree below m². Accept when the first ℓ coordinates of its evaluation vanish. Interpolation gives independence at distinct labels. Fixing the coefficients and a multiplication table gives a polynomial-size Boolean circuit by ordinary field arithmetic. The mean size is ρ2^N. Pairwise independence and Chebyshev bound the probability of size below half the mean by 4/(ρ2^N).

For ordered m-subsets A,B with all m² pair sums distinct, the number of hits is binomial with mean at most m²/(64K)=Nm. With probability tending to one, **all** such grids have at most m²/(8K)=8Nm hits. Indeed, for any fixed grid, the probability of at least 8Nm hits is at most

    binom(m²,8Nm) ρ^{8Nm} ≤ (e/8)^{8Nm}.

There are at most 2^{2Nm} grids. The union bound and the preceding size estimate leave positive probability.

Now take arbitrary d-subsets A′, B′ and independently sample m distinct points without replacement on each side. Two equal pair sums from different cells must use different rows and different columns. After exposing the two rows and the first column, the other column has exactly one possible label for a collision among at least d−1 choices. A union bound over at most m⁴/2 pairs gives failure probability ≤m⁴/(2(d−1))≤1/(8K). The expected hit fraction in the sampled grid is the original hit fraction. Using the distinct-sum estimate on success and one on failure gives at most 1/(4K). Finally every distribution with maximum atom ≤1/d is a convex combination of uniform d-subsets. Indeed, in the capped probability simplex two strictly interior coordinates admit opposite small perturbations and a single interior coordinate is impossible by the total sum. This proves (1) for all diffuse sources.

This is a deliberately elementary use of the random sumset-extractor sampling method. See [Alrabiah et al., Appendix A and the attribution there](https://arxiv.org/abs/2405.10297) on previous random-function results. The sparse event and limited independence suffice here. No optimal extractor parameters are claimed.

## 4. Consequences for signed counting

Fix the circuit from Section 3. For every expansion with W≤KM and E≤M/4, equation (2) gives

    s ≥ (M/2 − d) / d³ ≥ 2^{N−O(log N)}     .                (3)

This is simultaneous over all representations of that predicate. The usual disjoint-block (number-in-hand) expansion has terms indexed by a. Within term a choose a direct sum decomposition of G into Bₐ nonzero subspaces and a translation. In those coordinates let the term be the product of arbitrary complex functions on the respective blocks. Raw variable partitions and invertible affine changes are special cases. The choice can vary by term.

Lift each factor table to a measure supported on its subspace. Absorb the translation into the first table and any scalar into a factor. The affine direct sum gives exactly one assignment of table indices for every input. Convolving the tables therefore gives the required term, with absolute mass equal to the product of the factor ℓ₁ norms. Summing terms gives

    W = ∑ₐ ∑ₓ |termₐ(x)|,
    s ≤ ∑ₐ ∑ⱼ 2^{dim blockₐⱼ} − 1.

The gate count follows by adding entries of each table, multiplying the factors, then adding the terms. Zero entries can be skipped. Hence (3) forces total table cost at least 2^{N−O(log N)}. If all terms have B balanced blocks, this implies

    log₂ R ≥ N − ⌈N/B⌉ − O(log N),

even for growing B. This contradicts the universal saving needed by the term-by-term table summation route under the stated mass bound. Allowing subcircuit sharing in the convolution representation preserves (3) when the resulting absolute evaluation obeys the same bound. Exact signed expansions satisfying the mass bound are covered, as are all disjoint or nonnegative exact expansions of the predicate. If using nonnegative products only, Section 2 suffices.

### What can evade this bound?

* A polynomial bound on coefficient bit length, or even pointwise small integer factors, does not bound W/M. The theorem does not give unrestricted signed tensor rank. For example, for the zero-XOR relation on B words of m bits, use Walsh orthogonality on t≤m coordinates and singleton products for the remaining coordinates. For M=2^{m(B−1)}, the resulting expansion has W/M=2^t and R=M/2^{t(B−2)}. Thus constant amplification can buy a superpolynomial saving on the linear example for B≫log N. The new target uses a different support.
* The quantifiers are **for each prescribed polynomial K, there is a polynomial-size family**. They do not exclude a different cancellation exponent for every input size exponent. Section 3 gives no deterministic polynomial-time search for the coefficients. Near-maximality of the general signed rank would require a different argument.
* Counting only the mean, doing a computation implicitly without constructing the tables, or changing the representation outside this model can avoid the obstruction. No general counting-time lower bound follows.
* The argument uses the concrete convolution law and an extractor test. An oracle with an arbitrary truth table need not respect the gate decomposition. There is no proof that the method separates relativized or algebraically relativized complexity classes. The sumset property also holds for random sets and gives no useful property against unrestricted polynomial-size Boolean circuits. Indeed the witnesses themselves have small Boolean circuits. No evasion of the natural-proofs barrier is claimed.

## Checks and related work

The accompanying integer script checks 51,640 small DAG prefixes, including 4,880 repeated internal operands, and 5,760 signed gate evaluations, 4,565 with strict cancellation. It enumerates 4,081 unordered pairs of flat sources in the signed tests. A separate 1,024-point set has 523,776 distinct unordered pair sums. Any two distinct translates intersect in at most two points. Two full rows in a 3×3 test are therefore impossible, and the script exhibits seven hits. This gives δ=7/9 and a support bound of at least 38 gates. The d=2 example in the script shows why checking only collision-free sums without a sampling loss can be unsound.

The external ingredients above are used as mathematical results. For nearby models see [strongly read-once linear branching programs](https://arxiv.org/abs/2303.06802), [DNNF lower bounds](https://arxiv.org/abs/1411.1995), [d-DNNF negation](https://arxiv.org/abs/2612.32138) and [approximate knowledge compilation](https://arxiv.org/abs/2011.13721). Priority of the applications has not been established.
