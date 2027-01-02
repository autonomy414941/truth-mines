# Oscillation for the Ewens invariant-set probability

For which Ewens parameters $\theta$ can the limiting probability of fixing
a $k$-set have a constant asymptotic coefficient? This is the issue behind
the question on periodic factors in [Burnette, §6, p. 46](https://arxiv.org/pdf/2611.41875v1#page=46).
It specializes at $\theta=1$ to the asymptotic question in
[Green, Problem 87](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=41).

Let $p_\theta(k)$ be the probability that a multiset with independent
Poisson counts of means $\theta/j$, $1\le j\le k$, has a subset of sum $k$.
Put $b=\log 2$ and

$$
\delta(\theta)=\theta-\frac{1+\log(\theta b)}b,\qquad
A_k(\theta)=(\log k)^{3/2} k^{\delta(\theta)}p_\theta(k).
$$

**At most countably many positive parameters** can satisfy
$A_k(\theta)\to q$ for some $0<q<\infty$. Moreover, on the intermediate
interval $1/(2b)<\theta<1/b$, the sequence $A_k(\theta)$ has at least
two distinct finite limit points outside a locally finite exceptional set.
In particular, arbitrarily close to the uniform law on either side there
are intervals of parameters exhibiting oscillation.

## Scope of verification

[Statement.lean](Statement.lean) defines the Poisson model and declares
`Claim.exceptional_finite` and `Claim.exceptional_countable` with log parameter $s=\log\theta$,
proved in [Theorem.lean](Theorem.lean):

* `TruthMines.Probability.EwensOscillation.exceptional_countable` proves countability unconditionally
  for the explicit model.
* `TruthMines.Probability.EwensOscillation.exceptional_finite` bounds the exceptional set in a closed
  interval $[c,d]$ by a finite set whenever there exist $a<c$ and $b'>d$ at which $A_k(e^a)$ and
  $A_k(e^{b'})$ are bounded above in $k$.

For the application, [Burnette, (1.1), Proposition 4.17 and (2.6)](https://arxiv.org/pdf/2611.41875v1)
give the two-sided order $A_k(\theta)\asymp_\theta 1$ on the intermediate
interval. In his notation $D(\theta)+1-\theta=\delta(\theta)$.
The estimate in Proposition 4.17 is uniform in the degree $n\ge2k$.
For each fixed $k$, (2.6) lets $n\to\infty$, giving the Poisson model.
Choose the two bounding parameters strictly inside the intermediate
interval and outside the compact subinterval under consideration. The
upper bounds give the hypotheses in Lean. The lower bound excludes a
zero limit. Thus away from the finite set the bounded real sequence
has distinct liminf and limsup. These literature inputs and this
application are external to the formalization.

[Green and Sawhney, Theorem 1.1 and Remark 1](https://arxiv.org/pdf/2604.28116v1#page=3)
give a periodic equivalent at $\theta=1$ and conjecture nonconstancy.
The status of $1$ remains open. These theorems do not
establish the existence of periodic equivalents at other parameters.
The proof is independent of the two random walk measures in that paper.

## Exact model

Write $H_k=\sum_{j=1}^k 1/j$. Sample $m$ with law
$\operatorname{Pois}(\theta H_k)$, then independently sample $m$ ordered
lengths with probabilities $1/(jH_k)$. In `conditionalHit`, each sample
has weight $\prod_i 1/x_i$ divided by the sum of all such weights.
This denominator is $H_k^m$ for $k\ge1$. The test checks all subsets
of positions for a sum of $k$, so multiple representations count only
once. Mixing gives `hit`. To see the independent Poisson description,
there are $m!/\prod_j a_j!$ orders with prescribed multiplicities $a_j$.
Multiplication by the Poisson weight gives precisely
$\prod_j e^{-\theta/j}(\theta/j)^{a_j}/a_j!$.
The values at $k=0,1$ are immaterial for all limiting claims.

## Why the leading coefficient must vary generically

The key is the **integer number of cycles**. For log parameter $s$,
remove a correction with strictly positive limit by writing

$$
F_k(s)=\exp(e^s(H_k-\log k))A_k(e^s)
       =\sum_{m\ge0} c_{k,m}\exp((m-\log_2 k)s),\qquad c_{k,m}\ge0.
$$

1. [Proof/Model.lean](Proof/Model.lean) proves the identity and absolute convergence.
   Since $H_k-\log k\to\gamma$, any positive limit for $A_k$ gives a
   positive limit for $F_k$.
2. [Proof/Transform.lean](Proof/Transform.lean) extends $F_k$ to complex $s$.
   In a vertical strip, every term is bounded in modulus by the sum
   of its values at the two real endpoints. This gives a common bound
   for all $k$ as soon as the endpoint sequences are bounded. Further,

$$
F_k(s+2\pi i)=\exp(-2\pi i\log_2 k)F_k(s).
$$

3. [Proof/Compactness.lean](Proof/Compactness.lean) extracts holomorphic limits
   using a nonprincipal ultrafilter. On balls inside the strip Schwarz's
   lemma gives a common continuity estimate, so pointwise ultralimits
   are locally uniform.
4. Apply this to $k=2^j$ and $k=3\cdot2^j$. The first limit is periodic
   under the shift by $2\pi i$. The second picks up the factor
   $\exp(-2\pi i\log_2 3)\ne1$. At an exceptional parameter the two
   limits must agree and be nonzero. Infinitely many such points in a
   compact subinterval would force identical holomorphic limits by the
   identity theorem, contradicting the different shift factors.
5. Every exceptional point other than a possible first or last one
   lies in a rational closed interval strictly between two exceptional
   points. Convergence at those outer points supplies both bounds.
   The countable union of these finite sets proves the unconditional
   countability result.

## Files and verification

- [Statement.lean](Statement.lean): `module` specification defining `weight`, `conditionalHit`, `hit`, `delta`, `scaled`, `exceptional`, and the claims `Claim.exceptional_finite` and `Claim.exceptional_countable`.
- [Proof/Model.lean](Proof/Model.lean): `module` proof establishing the transform identity, harmonic correction limit, and summability.
- [Proof/Compactness.lean](Proof/Compactness.lean): `module` proof extracting holomorphic ultralimits via Schwarz's lemma.
- [Proof/Transform.lean](Proof/Transform.lean): `module` proof constructing the complex strip extension, shift phase, and proving `exceptional_finite_proof` and `exceptional_countable_proof`.
- [Theorem.lean](Theorem.lean): `module` gateway proving `exceptional_finite : Claim.exceptional_finite` and `exceptional_countable : Claim.exceptional_countable`.
- Landmark record: [landmarks/ewens-invariant-set-oscillation.json](../../../landmarks/ewens-invariant-set-oscillation.json).

To build and verify this concept from the repository root:

```bash
lake build TruthMines.Probability.EwensOscillation.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Probability/EwensOscillation/Statement.lean \
  TruthMines/Probability/EwensOscillation/Theorem.lean \
  TruthMines/Probability/EwensOscillation/Proof/Model.lean \
  TruthMines/Probability/EwensOscillation/Proof/Compactness.lean \
  TruthMines/Probability/EwensOscillation/Proof/Transform.lean
python3 tools/check_concepts.py
```
