# Rényi entropy of sums of binary vectors

Status: open

[Ajjanagadde and Polyanskiy, Conjecture 1](https://gajjanag.github.io/doc/allerton15_renyi.pdf) ask whether for independent, possibly different, laws on the n-cube, coordinatewise integer sums maximize Hₐ at uniform inputs for every order 0<a<1. [Gu, Conjectures 5.3 and 5.4](https://arxiv.org/abs/1809.07364) also asks for the h-fold sum of an arbitrary common law, h≥2, 0≤a≤2. Gu gives the upper endpoint and a local result for h=2.

## Strategy

For a<1 use a variational form of Rényi entropy as Shannon entropy of the sum minus an information cost on joint laws. Investigate tensorization via auxiliary observations. For identical input laws try positive definite kernels from the tangent at the uniform convolution and compare higher orders via projection and interpolation.

## Pair case, orders below one

Argument under verification. Put t = 2^(a−1), d = 1−t. The normalized a-power μ of the uniform convolution W is a product law with one-coordinate weights (1,2t,1)/(2+2t). For independent retention mask D of density d let A(s,D) be the p-average of the product of consistency tests on retained coordinates. A test is 1 on a mixed sum and twice the indicator of the prescribed bit otherwise. Add ε>0 to A to allow zeros. Write B(s) for the geometric mean of A over D and T(s) for the actual output mass divided by W(s).

Two bounds suffice by weighted AM–GM. First Eμ B^(a/(1−a)) ≤ (1+ε)^(a/(1−a)). Integrate out one sum coordinate at a time, using that each test has mean one and total exponent on masks containing the coordinate is ad/(1−a) ≤ 1. Second Eμ T/B ≤ 1 by AM–GM on reciprocal A. For each fixed second input y, combine the tilt μ/W and the marking law to sum over the actual marked agreements. The result is a Bernoulli mask of density d/(1+t) times the product of the same consistency tests against y, canceled by the denominator after averaging over p. Pass ε to zero. This argument would resolve Conjecture 1 in full.

## Priority check and next target

Lean checked the full two-vector assertion including order zero and attainment. A second literature search found [Zixuan He, Dec 14](https://doi.org/10.5281/zenodo.25193387), whose DataCite abstract states the whole result and the same retained-agreement channel via KL contraction. This settles the priority question. The geometric-mean proof is a reusable derivation of known work. No submission of that result alone.

Next target is Gu 5.4 for h≥3. Try a latent-bias mixture representing the tilted binomial law, and seek a contraction bound that pays for all but one of the inputs in the mask argument. Also investigate orders between one and two by duality.

## All h, new argument under verification

For 0<a<1 set Z equal to the a-power sum of Bin(h,1/2). Slice the output mass by the first coordinate k, with slices F_k. Write z_k = (∑ F_k^a / Z^(n−1))^(1/a). Reverse Minkowski and induction, with each input tilted according to its first bit, give ∑ z_k x^k y^(h−k) ≤ ∏ (p_i x+(1−p_i)y) ≤ (p x+(1−p)y)^h for all x,y>0, where p_i are the first-bit means and p their average.

This polynomial comparison implies ∑ z_k^a ≤ ∑ b_k^a for b the Bin(h,p) masses. Apply the tangent at b. Its coefficient b_k^(a−1) is a positive moment sequence, since for d=1−a>0 both (k!)^d and ((h−k)!)^d are. One can prove this directly from the Laplace integral for (m+k)^(−d) and the finite products m^k ∏_{j=1}^m j/(j+k) → k!. Scalar binomial Rényi maximization at the fair coin then closes the induction. This would give all h with arbitrary distinct independent input laws and arbitrary dependence within each input. The sign of Minkowski reverses at order one.

Scalar argument. Let K have probability proportional to the a-th powers of Bin(h,p), with p≥1/2. Reindexing gives (E K^a)/(E(h−K)^a)=(p/(1−p))^a. Set M=E K≥h/2. To show M≤hp, it suffices to prove E[(K/M)^a−((h−K)/(h−M))^a]≥0. The bracket is convex on [h/2,h] and vanishes at M. Each pair of complementary counts has more mass on the upper side. The symmetric part of the pair averages to at least the bracket at h/2 by concavity of the power and M≥h/2. Apply the tangent at M to the excess mass and to the symmetric part replaced by h/2. Thus the power sum has nonpositive derivative. This avoids formalizing general joint concavity.

## Lower orders completed

Lean verified all h≥1 and arbitrary independent inputs for 0≤a<1 including attainment. [PR #650](https://github.com/tomato414941/truth-mines/pull/650) gives the proof, with 17 modules passing the compiled audit. The scalar maximum also follows from [Wang's general theorem](https://arxiv.org/abs/2609.27433). The input dependence allowed here requires an argument beyond coordinatewise subadditivity.

Next target is the unresolved 1<a<2 range with identical inputs. The tangent at the binomial now has log-concave coefficients, so a positive real moment test cannot work. For h=2 dualize Fourier phases or seek a nonlinear certificate controlling the antisymmetric part of the law. Check for counterexamples for more inputs.

## Two summands above order one

New argument under verification. Put b=a−1, q=a/b, t=2^b, c=1/t, s=√(1−c²). Evaluate binary words at independent random phases c±is. For any input p the average squared modulus of the generating function is at least ((1+c)/2)^n by the positive kernel c^distance and uniform minimization. For F=p*p the transform is the square, up to a unit phase after centering output digits at one. Thus its L² norm is at least the same number.

Aim to prove the matching upper operator estimate from ℓᵃ to L² with norm (1+c)^(n/q). Tensorization uses reverse Minkowski at a/2, reducing by duality to

  t |x|^q + (|x+r y|^q + |x−r y|^q)/2 ≤ (t+1) (x²+y²)^(q/2)

where r²=t²−1. For q≥3 compare with the sum of two independent fair signs and use the two-point Bonami bound twice, since (q−1)r²≤2. For 2≤q≤3 use the quadratic upper bound for the symmetric power average when |r y|≤|x|. In the opposite range normalize r y to 1, use |x|^q≤x², and compare the resulting affine function of x² with the tangent to the right side at x²=1. The endpoint at zero needs 1/(t−1)≥1+11(q−2)/8. This follows by studying the inflection point of (11−3b)2^b−11−5b. This real three-term estimate also survived numerical maximization over directions.

## Pair case completed and obstruction for more summands

Lean verified all n and 1<a≤2 for two independent draws from an arbitrary common law. [PR #653](https://github.com/tomato414941/truth-mines/pull/653) gives the proof. All 14 modules passed the compiled audit. The lower-order PR merged. Together with the known Shannon case, the two-summand question is settled.

Argument and exact arithmetic. For h=4 the unit phase ansatz cannot cover a=11/10. Equality of an ℓᵃ to L² evaluation operator bound at the fair binomial forces its Gram matrix times the binomial vector to be proportional to its entrywise (a−1)-th power by differentiation. Weighting the phase measure by cos⁴(θ/2) and normalizing then requires E cos θ = (2/3)^(1/10) and E cos 2θ = (1/6)^(1/10). But (4/9)^(1/10)>0.922 and (1/6)^(1/10)<0.837, by comparing rational tenth powers. This gives negative variance for cos θ. The obstruction is specific to phases on the unit circle. For h=3, with one pair of phases, scalar maximization fails near a=2 (computation). Allow multipliers 1±u for symmetric complex u instead. The analytic moments must match the standardized Krawtchouk moments of the law proportional to C(h,k)^a.

## Three summands

New argument being checked. Put b=a−1, q=1+1/b, t=3^b, Z=2+6t, m=8/Z. Evaluate bits at 1−u and 1+u for independent symmetric imaginary u per coordinate. The mean of the input transform is one, so the L² norm of its cube is at least one. This cube is the transform of the sum with multipliers (1−u)^(3−k)(1+u)^k. Seek operator norm at most 8/Z^(1/a) from real ℓᵃ to L² per coordinate, then tensorize. Numerical tests indicated a single pair of phases fails near a=2, motivating a second distribution.

For q≥3 choose u=±ir with r²=(t−1)/(1+3t). By Hölder duality it suffices to show E|x+yW|^q ≤ (x²+y²)^(q/2), with W symmetric of magnitude R=(2t+1)r with probability 1/(1+3t) and r otherwise. For q≥8 dominate by three signs scaled by √(b/3), then apply Bonami. For 3≤q≤8 compare second derivatives in y. After normalizing x²+y²=1 one needs E W²|x+yW|^(q−2) ≤ b x²+y². Interpolate between adjacent even powers with AM–GM. The polynomial coefficient checks use E W²≤b, E W⁴≤1, and for q≥4 the stronger E W⁴≤3b² and R²≤4b.

For 2≤q≤3 choose u=0 with probability α=2(t+1)/(1+3t), otherwise ±i. Write d=2(t−1)/(1+t), S(z)=(|1+z|^q+|1−z|^q)/2 and D=S(d/2)/(1+d/4)^(q/2). The scalar dual estimate reduces to (S(v)+S(w))/2 ≤ D(1+(v²+w²)/(2d))^(q/2). On [0,1] the derivative S' is concave, so S as a function of z² lies below its tangent at d/2. This gives exactly the tangent to the right side when v=w=d/2. In particular D≥1. For z≥1 the derivative of S(z)/2 is at most q z (z+1)^(q−2)/2, absorbed by the derivative on the right since (z+1)²≤3(1+z²/(2d)) and 1/d≥3^((q−2)/2). The last inequality follows by convexity of (3−b)3^b and the chord bound for the exponential.

Lean verified the complete three-summand result for 1<a≤2. [PR #666](https://github.com/tomato414941/truth-mines/pull/666) includes the moment comparisons, central tangent, clipping and tensorization. All 32 affected modules passed the scoped build and compiled audit. In the single pair calculation above the variance of W tends to 29/25 as q approaches 2, violating the necessary bound 1/(q−1) (argument). Thus the change of distribution matters.

## Larger numbers of summands

Argument. An alternative sufficient condition uses a positive semidefinite matrix K on counts 0 to h. Normalize B, the binomial coefficient vector, in ℓᵃ. Require K B = B^(a−1), vᵀKv ≤ ‖v‖ₐ² for all real v, and positive semidefiniteness also for the matrix R indexed by (i,x) with i in 0 to h−1 and x binary, R((i,x),(j,y)) = K(i+y,j+x). The upper bound tensorizes by reverse Minkowski. For F_k the convolution of k copies of p and h−k uniform words, Cauchy with tensor powers of R gives log-convexity of the K-energies of F_k. Pair the shorter convolution of k−1 copies of p and h−k uniform words with a singled-out uniform row, and the shorter convolution of k copies of p and h−1−k uniform words with a singled-out p row. Their R cross term is the K-energy of F_k. The first energy increase follows by averaging translates under bit flips if K is invariant under count reflection. Thus the last energy is at least the fair one.

Computation, exploratory only. Optimizing K with the contact equation, both matrix constraints, the Hessian test at B and successively added trial directions of the norm inequality gave plausible matrices for h=4,5. At a=1.01 for h≥6 and a=1.1 at h≥7 the sampled constraints appear infeasible. Investigate whether a different lower bound can relax the second matrix condition, or whether the conjecture fails. No proof of infeasibility.

## Obstructions for arbitrary h

[PR #666](https://github.com/tomato414941/truth-mines/pull/666) merged after independent review. For h=32, a=1.001, both the matrix criterion above and even an ℓᵃ to Lᵃ norm bound for arbitrary complex evaluation measures are impossible (argument and exact rational computation, see the turn log). The proof uses the second variation at the fair binomial in Krawtchouk directions and positivity of a small Gram minor for the matrix case. A different approach is needed for general h.

## Current strategy

Target the full unresolved range of Gu's Conjecture 5.4. The number
of summands is arbitrary. The earlier order-one and order-two
endpoints are sharp. Compared with attacking Fourier entropy–influence,
the explicit product optimizer here gives a direct variational
test on each finite dimension.

Rechecked the h=4 unit-circle obstruction by exact computation.
At a=11/10, the stated moment requirements would yield
Var(cos θ)=(1+(1/6)^(1/10))/2−(4/9)^(1/10)<−7/2000 by comparing
rational tenth powers. Avoid the unit-circle method. Instead examine
the nonlinear functional in the conditional count variables, especially
variational tests for a common input and tensorization in the coordinate
dimension. No claim is made for a fixed additional h.

## New obstruction for four summands (argument and exact computation)

Write F=p^4, C=p³g, D=p²g² with powers by ordinary integer
convolution, for a signed direction g supported by p. For a=3/2 put
P=∑ C²/√F, Q=∑ D√F using pointwise products on the support. The
second derivative of ∑F^a is 6(3Q+2P). For integer weights in order,

    p=(1,3,100,100,1,1,20,50),
    g=(8,−32,65,−95,100,−77,44,−14)

give Q/P>1.60 by integer convolution and rational bounds on square
roots. This ratio can be approximated arbitrarily closely on binary
cubes. Give every word of weight K+j in dimension N the coefficient
p_j (4K)^(−j/3) (K+j)! N^(−(K+j)/a), similarly for g. In either
sum the terms with any output digit above one vanish in the limit
N→∞. The others of total degree 4K+i have weight
sqrt((4K+i)!/(4K)^i), which after common rescaling tends to 1
as K→∞. See log for details.

Ratios multiply on tensoring both arrays. Tensor with p'=(1,1),
g'=(1,−1), ratio (2−2√6)/6<−0.48. This gives a negative second
derivative at a law with an independent fair last bit in a direction
preserving the entire marginal on the other bits. Both signs of the
perturbation decrease the power sum. Thus neither global convexity
nor monotonically replacing individual bits by fair bits is viable.
Also, log-convexity in k of the a-power sum for the convolution of k
copies of one law and 4−k of another fails locally (see log). All
of these had passed numerous low-dimensional numerical tests. The
example is far from uniform and does not disprove Gu.

## Next

Any successful variational argument should use the global size of
the original power sum relative to the uniform value. The sparse
lift obstructs methods requiring a gain at every input. An alternative
is to examine simultaneous symmetrization of many coordinates or
a lower bound on the deficit via the global row correlations.

## Independent Dots: fixed dimension, eventual optimality

Paper proof pending independent review. Fixed n and 1<a<2: uniform is strictly optimal among all input laws for sufficiently many summands. A counterexample sequence has fair pairwise-independent limit by weak CLT, box Jensen and Hadamard. Expand about the moving product of the marginals with weighted Walsh norm B; its quadratic form is positive diagonal in the limit, while the linear term is absorbed by the marginal deficit (C^2 tilted-binomial Laplace expansion). Full lattice limits have a common off-origin spectral gap. For a proper-lattice limit, B tends to zero but is at least order h^(1-n/2). Let T be the degree-K finite binomial expansion of the convolution about the moving product. On the central box of standardized radius C sqrt(log(1/B)), T/Q is a fixed-degree polynomial perturbation of one and is positive. In L^a duality test against a smooth cutoff times (h^(n/2)T)^(a-1). Replace P by T: low frequencies have scaled error O(B^(K+1)) and high frequencies are negligible by arbitrarily many discrete summations by parts on the test, regardless of lattice peaks. Binomial tails remove the cutoff with o(B^2) error, recovering the positive quadratic term. No explicit threshold, dimension uniformity, or general finite-h proof. Prior target: Gu arXiv:1809.07364.

#717 updated (7b1c55a7): two-row dual proves finite four-adder at order 3/2 for small damped Fourier-l1, even with all XOR relations. Exact 128 column-moment checks and static gate passed; independent proof review and unrestricted correlated inputs remain open.


#717 updated: arbitrary marginals and correlations under density deviation <=.33, certified by 2465 boxes. General case open.



#717 3/2: stable and tree Ehrenfest monotonicity (6534e3f3).
















