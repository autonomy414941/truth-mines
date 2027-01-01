# Proposed Chebyshev power approximation and the Varopoulos–Carne bound

Early-feedback design only, revised after
`20270101T075444Z-d878f0aa56bd`. Neither a Lean theorem nor a new result
is claimed. The full named random-walk theorem is the natural
standalone headline; the polynomial approximation and finite
propagation are its mathematical ingredients. No unrelated chapter,
physical hypothesis or fixed lattice constant is included as a
headline.

## Precise standard sources

* R. Lyons and Y. Peres, *Probability on Trees and Networks*,
  Cambridge University Press (2016), §13.2, **Theorem 13.4
  (Varopoulos–Carne Bound)**, printed pp.432–434. The authors'
  book page is https://rdlyons.pages.iu.edu/prbtree/ and PDF is
  https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf.
  The actual theorem for any reversible network walk includes
  the factor ||P||_{L²(π)}^n, not only the weaker contraction
  bound obtained by replacing that norm by one. Its proof
  identifies normalized delta functions in L²(π), the spectral
  Chebyshev expansion, and the vanishing of all powers below
  the graph distance.
* S. Sachdeva and N. K. Vishnoi, *Faster Algorithms via Approximation
  Theory*, Foundations and Trends in Theoretical Computer Science
  9(2) (2013, copyright 2014), pp.125–210,
  DOI 10.1561/0400000065, author's PDF
  https://sachdevasushant.github.io/pubs/fast-algos-via-approx-theory.pdf.
  Section 3, Theorem 3.1 and equation (3.1)/Theorem 3.3
  (pp.145–147) give exactly the monomial Chebyshev expansion
  and quantitative low-degree truncation. Section 8,
  Theorem 8.2 (pp.175–176), gives its operator-norm corollary.
* A. K. Saibaba, *Approximating monomials using Chebyshev
  polynomials*, arXiv:2101.06818, Theorem 1, makes explicit the
  exact truncation error attained at x=1. This is the same
  polynomial and the same discarded probability, not another
  unrelated approximation theorem.

The proposed construction uses the established proof in these
sources with existing Mathlib and Core definitions.

## Actual native polynomial

For n,d : ℕ, put

    P_{n,d} = 2^(−n) · ∑_{0≤k≤n, |2k−n|≤d}
                             choose(n,k) T_{2k−n}.

Here each integer index is computed in ℤ, the coefficients are
in ℝ, and T_j is Mathlib's `Polynomial.Chebyshev.T ℝ j`.
The public polynomial is the binomial sum of n+1 available terms,
not a chosen approximant and not a computational enumeration of
2^n inputs. Independently prove the equivalent normalized finite
sum over signs in Fin n → Bool, whose integer sum D_n is 2k−n.
The count is the actual cardinality of the k-element subset of
plus signs (Mathlib Finset.powersetCard). The equivalent
sign-sequence formula is convenient for the proof.

Prove the full:
1. Untruncated polynomial equality P_{n,d}=X^n when d≥n,
   and P_{0,d}=1, using the native recurrence
   2 X T_j=T_{j+1}+T_{j−1} and finite splitting into the
   last ±1 sign.
2. Degree bound natDegree P_{n,d}≤d with no proxy.
3. Exact uniform error on [-1,1] equals the actual discarded
   binomial probability (upper bound by triangle inequality,
   equality at x=1). For n>0, by the existing counting Hoeffding
   bound, this is at most 2 exp(−(d+1)²/(2n)), hence also
   2 exp(−d²/(2n)) as in the monograph. The requested
   approximation tolerance degree corollary follows.
4. On a bounded self-adjoint contraction of a complex Hilbert
   space (or the general native isometric real-functional-calculus
   star-algebra setting), the actual polynomial evaluation
   `Polynomial.aeval A P_{n,d}` approximates A^n in operator
   norm with the same bound. Use `cfc_polynomial`,
   `norm_cfc_le`, and the native spectrum norm bound.
   This covers Hermitian matrices acting on complex vectors,
   and in particular real symmetric matrices viewed through
   their ordinary complexified Hilbert-space action. Do not claim
   an unsupported isometric instance over arbitrary real algebras.
   Handle a trivial algebra separately if the API requires it.

For a positive contraction Q, the needed shifted polynomial
is the same construction with 2t signs and half the (even)
index:

    R_{t,d}(X) = 4^(−t) · ∑_{0≤k≤2t, |k−t|≤d}
                         choose(2t,k) T_{k−t}(2X−1).

There is no integer division in the polynomial definition.
Using the native composition identity T_{2j}(z)=T_j(2z²−1),
prove R_{t,d}(z²)=P_{2t,2d+1}(z). For t>0 this gives degree
at most d and actual positive-contraction operator error at most
2 exp(−(d+1)²/t). For t=0 the polynomial is one exactly. These
are basic approximation API, not an independent physical theorem.
The truncation does not generally preserve the constant
eigenvector exactly: R_{1,0}(1)=1/2. The exact value at one
is the retained probability.

## General operator off-diagonal bound

For arbitrary bounded self-adjoint operator A on a complex
Hilbert space and vectors f,g, suppose that their actual
matrix element vanishes for the first d powers:

    ∀ j : ℕ, j<d → ⟪f, A^j g⟫ = 0.

Then for every n>0,

    |⟪f,A^n g⟫|
       ≤ 2 · ||f|| · ||g|| · ||A||^n · exp(−d²/(2n)).

Absolute value denotes the complex modulus where appropriate.
The d=0 and A=0 cases are direct norm bounds. Otherwise apply
the degree-(d−1) polynomial to A/||A||, whose monomials all
vanish in the displayed matrix element, and use its exact
operator error bound and Cauchy–Schwarz. This is the actual
finite-propagation Chebyshev step in the proof of the named
theorem, not a graph-distance assumption baked into a new model.
It also allows actual separated subspaces for other local
bounded operators without requiring a fictitious Markov chain.

## Full reversible random-walk theorem

Use native Mathlib types, not a new transition matrix record.
Let X be an arbitrary nonempty countable discrete measurable
state space, let `κ : Kernel X X` be a native Markov kernel,
and let π be a reversing measure having finite, strictly
positive mass on each singleton. π need not be a probability
or finite total mass; its sigma finiteness follows from the
countable cover by singletons. Use Mathlib's
`Kernel.IsReversible κ π` and the actual iterated kernel κ^n.

The transition operator is constructed, not assumed:

    P : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π,
    (P f)(x) = ∑_y (κ x {y}).toReal · f(y).

Specifically, use the existing genuine weighted Schur operator
on Lp with scalar kernel
k(x,y) = ((κ x {y}) / π {y}).toReal (and complex scalar action).
Weights are identically one. The row integral equals one,
by countability and the Markov law; the column equals one by
singleton detailed balance. Hence the norm is at most one by
the existing `SchurIntegral` theorem, which also proves its
actual Bochner integral representation and uniqueness. Positive
atomic masses upgrade the almost-everywhere representation
to equality at every state. This works on the true weighted
L² even when π(X)=∞.

Prove actual self-adjointness of P rather than assuming it:
for the primitive Lp singleton indicators e_x, native
`L2.inner_indicatorConstLp_one` and the integral over a
singleton identify ⟪e_x,P e_y⟫ with π{x}·κ(x,{y})
in real scalar coordinates. Singleton detailed balance gives
the equal adjoint matrix element. Testing the adjoint on
each e_y by all the e_x identifies the vectors pointwise;
testing arbitrary vectors with these same indicators then
identifies P=P*. There is no completeness assumption on
a custom eigenbasis and no finite-state restriction.

Prove by induction, using native kernel composition applied
to singletons and the actual operator representation, that
P^n e_y(x) equals (κ^n x {y}).toReal. The probability is
the genuine n-step transition probability. Normalize e_x
by sqrt(π{x}.toReal) to obtain unit L² vectors and the
standard relation

    (κ^n x {y}).toReal =
      sqrt(π{y}.toReal / π{x}.toReal) · ⟪normalized e_x,
                                              P^n normalized e_y⟫.

The inner product on the right is real and nonnegative,
as established by the preceding actual identity.

Use the native `SimpleGraph` on X whose edges join distinct
states with positive one-step transition probability. Symmetry
is proved by detailed balance. For every j, positivity of
κ^j(x,{y}) implies a native walk of length ≤j (induct on j
through countable nonnegative kernel composition). Self-loops
are allowed and add no graph distance. Equivalently if
G.edist x y > j then κ^j(x,{y})=0. Disconnected pairs have
zero transition probability in every time; for reachable
pairs use the actual finite graph distance d.

The operator estimate now gives precisely Lyons–Peres
Theorem 13.4, including its operator norm factor:

    (κ^n x {y}).toReal
       ≤ 2 · sqrt(π{y}.toReal / π{x}.toReal)
           · ||P||^n · exp(−(G.dist x y)^2/(2n)), n>0.

This is a real general countable-state theorem, not a list of
finite examples, a theorem conditional on the desired transition
bound, or a result about an unidentified matrix model.
The contraction-only consequence follows from ||P||≤1.
The finite reversible Markov chain case is an immediate instance.

## Native dependencies and scope

* Mathlib `Probability/Kernel/Invariance.lean`:
  `Kernel.IsReversible`, `Kernel.IsReversible.invariant`;
  native kernel composition/powers and measures. Do not
  duplicate reversibility or Markov kernel definitions.
* Core `OperatorTheory/SchurIntegral.lean`:
  `schurOperator`, `schurOperator_spec` and true integral
  representation. Its existing theorem is applicable to
  arbitrary sigma-finite measure and the weights one here;
  this avoids a duplicate bounded-kernel construction.
* Mathlib `MeasureTheory/Integral/Lebesgue/Countable.lean`,
  singleton integrals, `MeasureTheory/Function/L2Space.lean`,
  the native L² indicator and inner-product identities;
  Mathlib `SimpleGraph.Metric` and its extended graph distance.
* Core `Probability/DoeblinL2.lean` already defines
  real-valued `kernelAverage` and its actual stationary
  iterate identities in the probability case. Reuse the
  interpretation and avoid a parallel raw averaging definition;
  this new chapter constructs its complex L² analogue for
  general countable reversing measures. The Doeblin theorem
  is not the off-diagonal random-walk result.
* Native Chebyshev recurrence, composition and degree theorems,
  finite subset cardinality, Hoeffding
  (`Core/Probability/ProbabilisticPolynomials.hoeffding_count`
  or direct Mathlib sub-Gaussian), and CFC suffice for the
  approximation ingredients. Existing normalized gap-window
  `Detectability/PolynomialFilter` is a different filter.

No equivalent complete Varopoulos–Carne theorem or monomial
truncation was found in current Mathlib or Core searches.
The natural home is scalar approximation in Core/Analysis
and the actual kernel theorem in existing Core/Probability,
with imports in that direction. There will be no new Statement
file, frozen-model modification or duplicate measure vocabulary.

The special dyadic cutoff arithmetic and physical conditional
heat-bath geometry are recorded separately in research notes.
No Wilson H^(-1) domination, physical slow-mode inequality or
Yang–Mills mass gap is asserted by this Foundation chapter.

**Early-feedback question.** Does the exact named Theorem 13.4
with its full countable-chain hypotheses, actual L² operator
construction, norm factor and true graph-distance conclusion,
using the explicit standard Chebyshev approximation as a
supporting mechanism, satisfy the Foundation rule? Please flag
any existing duplicate or fidelity issue before substantial Lean
implementation. This is the one directly related recognized
theorem proposed in the prior feedback, not a broad unrelated
enlargement.
