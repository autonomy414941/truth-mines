# Classification of the fixed-coefficient conjectures (E_m): a counterexample for every m >= 4

**Target and evidence.** Merikoski--Virtanen (1992), [original paper](https://dml.cz/handle/10338.dmlcz/128332), states (E_m) for complex normal summands in every n>=m. Their positive cases are m=1,2,3. The following single family gives a counterexample for every m>=4 in dimension n=m+1. Thus these fixed-coefficient conjectures hold for every dimension **if and only if m<=3**. This is not a counterexample to the Marcus--de Oliveira determinant. The negative range is proved by [`allHigherFixedOrdersFail`](AllOrdersCounterexample.lean) in Lean. The positive cases cited here are from the literature, not newly formalized. The separately verified order-five instance in [#966](https://github.com/tomato414941/truth-mines/pull/966) proves only m=4.

## Construction

Write q=m-3 (q>=1) and u=1/q, so n=q+4. Use the four core spectra
`a=(67-34i,33-46i,39-24i,71+6i)` and `b=(8+18i,-10-20i,-6-8i,6-8i)`.
Take the same real orthogonal change of basis Q/7 in the four-core as in #966, and identity on the q additional dimensions. Let c0=-31+13i, c=q*c0. Append q copies of T to A and q copies of c-T to B. For q<=7 choose T=135-100i. For q>=8 choose T=(8-116i)+(600+230i)u. All spectra are Gaussian rational.

Use the supporting real functional f(z)=Re((-19+15i)z). Divide *all* fourth-core/matching outputs of order n-1 by the same nonzero factor q*c^(q-1) before applying f. If C is the physical four-by-four core sum, the resulting physical value is f(e4(C)+c0*e3(C))=-741619234207/2401, independent of q, by the block product and the four-core characteristic coefficients. For matchings not crossing between core and extra coordinates the same identity has the ordinary permuted core in place of C. The largest such value is -309144007, by #966.

## Exhaustion of arbitrary matchings

Represent the columns assigned to the four core A rows by p in {0,1,2,3,*}^4, with no repetition except of *. Write t for the count of stars and ignore t>q. A star means some extra column. All extra A rows have the same value T, so the actual permutation is completely accounted for. There are 24,96,72,16,1 words at t=0,1,2,3,4 respectively. Put
- Y = the list consisting of every a_i+b_{p_i} for p_i not a star and every T+b_j for a core j missing from p. It has length four, even when t>0.
- H_i=1+(a_i-T)u/c0 for each starred row i; let D=product_i H_i and D_i=product of all H_j except i.

The entire list of scalar sums consists of Y, the t values (c+a_i-T) for the starred rows, and q-t copies of c. The elementary symmetric function of order n-1 deletes exactly one entry. Expanding according to where the omission occurs, then dividing by q*c^(q-1), gives the exact polynomial
```
V_p(u) = ((1-t*u)*product(Y)+c0*e3(Y))*D
         + u*product(Y)*sum_i D_i.
```
No division by the individual eigenvalue sums is involved.

## Kernel verification

The bound is verified without interval sampling, external certificates or
unchecked computation. For q=1,...,7, the kernel checks the real bound for
every valid word with t≤q. For q≥8 put q=8+x. Clearing the expression for
`-309144007 - (-19+15i)*V_p` by the real factor `1130^4*q^13` gives a
Gaussian-integer polynomial in x. For every valid word the real part of
each coefficient is nonnegative. Since x≥0, the bound follows for all q≥8.
The polynomial is *computed* from the same matching recipe inside Lean, not
supplied as a trusted list.

- [MatchingCodes](MatchingCodes.lean) and [MatchingProduct](MatchingProduct.lean)
  prove the combinatorial compression for an arbitrary permutation.
- [FirstJet](FirstJet.lean) and [VertexModel](VertexModel.lean) identify the
  model with the coefficient of X of the actual diagonal matching polynomial.
  No individual sum is assumed nonzero.
- [AllOrdersChecks](AllOrdersChecks.lean), [DenseSound](DenseSound.lean) and
  [ClearModel](ClearModel.lean) give the arithmetic bounds and prove that their
  interpretation is precisely the positive-denominator clearing above.
- [CoreBlock](CoreBlock.lean) and [PaddedWitness](PaddedWitness.lean) use an
  actual unitary matrix, compute the two required coefficients of its physical
  core, and show that the normalized physical value does not depend on q.
- [AllOrdersCounterexample](AllOrdersCounterexample.lean) separates that
  value strictly from the convex hull of all scalar matchings. As in the
  order-five proof, the formal matrices use a common spectral factor 49 to
  clear matrix denominators; the scale of the functional is adjusted accordingly.

The unscaled strict gap is **635526600/2401** in every dimension of the
family. This proves existence in n=m+1 for every m≥4, not failure in *every*
larger dimension for each m. It makes no claim about m=n.
