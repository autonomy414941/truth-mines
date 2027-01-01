# Proposed Chebyshev approximation of high operator powers

Early-feedback design only. This is an established approximation
theory chapter, not a new research result and not a completed Lean
formalization.

## Exact standard source

S. Sachdeva and N. K. Vishnoi, *Faster Algorithms via Approximation
Theory*, Foundations and Trends in Theoretical Computer Science
9(2) (2013; copyright 2014), pp. 125–210, DOI 10.1561/0400000065
(author's PDF: https://sachdevasushant.github.io/pubs/fast-algos-via-approx-theory.pdf).

* Section 3, *Approximating Monomials*, Theorem 3.1 (printed
  pp.145–146) gives the random-walk Chebyshev expansion of x^s.
  Theorem 3.3 and equation (3.1) (pp.146–147) construct the
  degree-d truncation with error at most 2 exp(−d²/(2s)) on [−1,1].
* Section 8, *Simulating Random Walks*, Theorem 8.2 (pp.175–176)
  applies the same polynomial to self-adjoint contraction matrices
  and proves the operator-norm approximation. In a C*-algebra the
  actual continuous functional calculus gives the identical norm
  theorem, with no dimension or finite-matrix restriction.

The proposal formalizes this entire explicit monomial approximation
chapter and its operator-norm consequence, rather than one fixed
numerical instance. No variable coefficient operator kernels or
physical correlation bounds are assumed.

## Exact planned native definitions and theorem statements

For s,d : ℕ, index sign sequences by Fin s → Bool, let D(ε) be
the integer sum of their ±1 signs, and let T_n denote Mathlib's
first-kind polynomial `Polynomial.Chebyshev.T ℝ n` (integer n).
Define the real polynomial

    P_{s,d} = 2^(−s) · ∑_{ε : Fin s → Bool, |D(ε)| ≤ d} T_{D(ε)}.

Equivalently the coefficient of each signed index j is the actual
binomial probability at j, and the sum is finite. This definition
makes polynomial coefficients, including truncation, explicit
rather than choosing an unknown approximant by an existence
hypothesis. The proof may use the equivalent binomial sum without
enumerating 2^s terms in a computation.

Prove:
1. The complete untruncated sum (d ≥ s) equals the native
   monomial X^s as a polynomial; P_{0,d}=1.
2. P_{s,d}.natDegree ≤ d.
3. For s>0 and all x∈[-1,1],
   |P_{s,d}.eval x − x^s| ≤ 2 exp(−d²/(2s)).
   Because D takes integer values, also retain the natural
   stronger tail exponent (d+1)²/(2s) for the strict truncation.
   The defining finite sum and the original inequality are both
   included. The resulting degree bound for a given positive
   error tolerance follows without assuming an approximation.
4. For any self-adjoint contraction A in the native unital
   C*-algebra continuous functional calculus over ℝ, the same
   polynomial evaluation (actual aeval A P, or equivalently
   cfc P.eval A) satisfies
   ‖aeval A P_{s,d} − A^s‖ ≤ 2 exp(−d²/(2s)).
   In particular this is Theorem 8.2 for symmetric/Hermitian
   matrices and applies to bounded self-adjoint operators on a
   complex Hilbert space. State the spectrum hypotheses through
   the native order and norm, not a new spectral predicate.
   Preserve the degree implementation; this is a polynomial
   operator, not merely an arbitrary bounded function.

The proof is the standard source: using the signed recurrence
2 X T_n = T_{n+1}+T_{n−1}, the degree-s random walk average equals
X^s by induction splitting off its last sign. The native
Chebyshev degree and absolute-value estimates bound the remaining
tail by the probability of |D|>d. Apply Mathlib's actual
Hoeffding inequality for independent bounded centered variables
or the existing finite counting Hoeffding theorem to the two
tails. The operator estimate follows by the native CFC norm
inequality and the actual polynomial evaluation theorem.
No new abstract concentration or functional calculus is needed.

## Direct shifted positive-contraction version and locality

For a positive contraction Q (spectrum in [0,1]), the heat-bath
application requires powers Q^t, not (2Q−1)^t. Let t,d : ℕ
and use 2t symmetric signs, so D is even. Define the shifted
polynomial

    R_{t,d}(X) =
      2^(−2t) · ∑_{ε : Fin (2t) → Bool, |D(ε)/2| ≤ d}
                 T_{D(ε)/2}(2X−1).

Here D/2 is the exact integer half of an even integer; there is
no ambiguous rounding. The native composition identity
T_{2k}(z)=T_k(2z²−1), combined with the preceding untruncated
identity evaluated at z=√x, proves for t>0:

    natDegree R_{t,d} ≤ d,
    |R_{t,d}(x) − x^t| ≤ 2 exp(−(d+1)²/t),  0 ≤ x ≤ 1,
    ‖aeval Q R_{t,d} − Q^t‖ ≤ 2 exp(−(d+1)²/t).

For t=0 the polynomial equals one exactly. The strict tail
|D/2|>d implies |D|≥2(d+1), which accounts for the exponent.
This is a shifted and slightly sharpened direct consequence of
the standard monomial theorem, not an additional unrelated
headline.

For locality, polynomial evaluation genuinely uses only the
powers Q^j for j≤d. If a bounded linear operator maps successive
members V_k of an increasing family of actual linear subspaces
into V_{k+1}, any polynomial of degree at most d maps V_k into
V_{k+d}. This elementary supporting lemma states the algebraic
finite-propagation consequence (and can directly be specialized
to concrete graph-supported observables); it does not invent
a new physical locality model. In the intended finite lattice
application, actual heat-bath geometry must still verify the
one-step support assertion separately.

For the requested dyadic scale L with 8 | L and L≥8, take

    t = floor(L² / (1024 log L)),  d = L/8 − 1.

If t=0 the approximation is exact. Otherwise
(d+1)²/t ≥ 16 log L, so the actual uniform operator error
is at most 2 L^(−16) ≤ 4 L^(−12). No filter with negative
degree is postulated, and no all-even-small-L assertion is
inferred from the dyadic scale formula. This is the precise
constant and polynomial degree required in the proposed
parallel heat-bath local-filter step.

The later spectral slow-mode estimate for an actual reversible
Markov operator also requires a justified description of its
fixed space and the actual locality comparison of the two
lattices; the full Wilson H^(-1) dominance theorem, the
cross-volume D(L,b) inequality and the continuum gap do not
follow from this approximation theorem alone and are not
claimed here.

## Existing code and nonduplication

* Mathlib `RingTheory/Polynomial/Chebyshev.lean` has the native
  polynomials, recurrence, multiplication/composition identity
  and degree theorems. `Analysis/SpecialFunctions/Trigonometric/
  Chebyshev/RootsExtrema.lean` has the scalar bound on [-1,1].
  Do not define Chebyshev polynomials again.
* Mathlib `Probability/Moments/SubGaussian.lean` proves the
  Hoeffding inequality; Core `Probability/ProbabilisticPolynomials.lean`
  also has `hoeffding_count` for finite uniform product spaces.
  Reuse a suitable exact one, not a parallel tail proof.
* Mathlib `cfc_polynomial`, `norm_cfc_le` and spectral
  order/norm theorems supply the faithful algebraic operator
  functional calculus.
* `Core/OperatorTheory/ManyBody/Detectability/PolynomialFilter.lean`
  defines a **different** normalized gap-window Chebyshev
  filter for ground/excited subspaces, not a truncation approximating
  arbitrary high powers on the full spectrum. Its existing CFC
  and polynomial machinery and the native subspace APIs can
  be reused without duplicating that gap filter.
* No equivalent complete monomial Chebyshev truncation or
  exponential-in-d²/s operator-power approximation was found
  in the current Mathlib/Core source search or open pull requests.

The natural home is the existing Analysis subject for the
approximation-theory theorem and its native operator consequence.
No Statement file or existing public model is changed.

Early-feedback question: does the full explicit Sachdeva–Vishnoi
Theorem 3.1/3.3 and Theorem 8.2 approximation chapter, including
the shifted positive-contraction version with its exact constants
and actual polynomial locality, meet the Foundation criterion?
Please identify any existing native equivalent or other substantive
scope issue. There is no new physical theorem or optional
unrelated approximation chapter bundled with this proposal.
