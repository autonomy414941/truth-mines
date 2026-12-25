# Finite-fold Diophantine representations over totally real integer rings

[Theorem `finite_fold`](Solution.lean) (specified as `Claim.finite_fold` in [Statement.lean](Statement.lean)) fixes any totally real number field $K$,
its ring of integers $R$, and any integral basis. Every computably enumerable
relation $S\subseteq R^n$ has a polynomial $P\in R[X_1,\ldots,X_n,W_1,\ldots,W_m]$
such that for every $x\in R^n$ the set

$$
\{w\in R^m:P(x,w)=0\}
$$

is finite and is nonempty exactly when $x\in S$. This counts **all**
auxiliary variables. There is no uniform bound on the count in the statement.

[Signed coordinates](Coordinates.lean) express each basis coefficient as
the difference of two natural numbers. The hypothesis is Mathlib's
`REPred` on the full inverse image of $S$ under this map. The map is
surjective by `decode_encode`. Requiring the product of the two entries
to vanish selects a unique lift, as proved in `encode_decode`.

## What has to be added to known results

[Denef](https://doi.org/10.1090/S0002-9947-1980-0549163-X) established
ordinary Diophantine definability of the rational integers in these rings.
[Miller and Shlapentokh, Theorem 5.2](https://arxiv.org/pdf/1706.03302)
prove a finite-fold result for $R[T]$, where the polynomial variable is
available to encode computations. Here the witnesses must all lie in $R$.
Even a Diophantine definition in the ambient field, as in the recent
[work of Jaswal and Ryan](https://hexagonmath.org/pdf/2612.01489v1),
does not give a finite-fiber restriction to natural numbers in $R$.

The [single-fold theorem](../../Core/NumberTheory/SingleFold/Main.lean)
from [OpenAI Math, Family 242](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SingleFold)
provides unique witnesses over the naturals. [Cantone and Omodeo](https://arxiv.org/abs/2611.38234)
also develop height comparisons for groups of arbitrary positive rank
with coded operations. The central problem here is to impose the
natural-number condition on each variable by a polynomial **over $R$**
with finite fibers. [`FF.natural`](NaturalPolynomial.lean) solves this
without a rank restriction or a class number hypothesis.
[Transfer](Transfer.lean) then uses the natural-number theorem.

## How the natural-number restriction works

1. **Inequalities.** [PositiveForm](PositiveForm.lean) gives one positive
   definite diagonal form representing exactly the totally nonnegative
   elements of $R$. Multiplication by a unit square balances the embeddings.
   Rounding coefficients in a fixed cone leaves only finitely many
   possible remainders. The four-square theorem absorbs the resulting
   nonnegative integer coefficients. The inverse unit is absorbed into
   the variables, so the unit is never projected out as an extra witness.

2. **Height growth.** [`elliptic_test`](WeakDescent.lean) works over
   every number field on $y^2=x^3-25x$. If none of a fixed finite set
   of translations increases logarithmic height by more than $t\ge0$,
   the height is at most $(C+t)^2$. Conversely rational points attain
   height at least $a n^2-C$ with increases at most $C(n+1)$.
   [Binary descent](HeightWindow.lean) uses finiteness modulo doubling,
   obtained via [ideal classes and units](SquareClasses.lean), and the
   quadratic height construction from the single-fold proof.

3. **Integral coordinates.** The [height test](Window.lean) has input $J$
   and output $H$ in $R$. If $J\le L$ at every embedding, with $L\ge1$,
   then $1\le H\le\exp(B(1+\log L)^2)$ everywhere. If
   $J\ge\exp(B(n+1))$ everywhere then some output satisfies
   $H\ge\exp(a n^2)$ everywhere. Lower bounds on local sizes control
   unit rescaling of projective coordinates. [Primitive](Primitive.lean)
   bounds the Bézout coefficients and [Representative](Representative.lean)
   supplies bounded representatives for translated points. The resulting
   [polynomial](WindowPolynomial.lean) has finite fibers.

4. **Two Pell equations.** Choose $A_v$ large at the real place $v$ and
   small at every other place. Write $T=\sum_v A_v^2$, and use $J=T^r$.
   At a maximal distinguished embedding let $M=v(A_v)$. For each of
   $b=A_v$ and $b=4A_v$ impose
   $X^2-(b^2-1)Y^2=1$, $Y\equiv t\pmod{b-1}$, and $Y^2\le H$ everywhere.
   [Descent](PellDescent.lean) identifies $Y$ up to sign with a Pell
   sequence term. Its index is $O((\log M)^2)$ by the height test.
   A lower bound on $T$ in terms of $t$ makes the input small at every
   embedding. A [norm comparison](SmallCongruence.lean) forces the two
   indices to equal the nonnegative input $t$.

5. **Bounding the parameters.** Write $F,G$ for the two second
   coordinates. Impose $A_v^2(1+F^2)^q\le(5(1+G^2))^q$ everywhere.
   For fixed common index the [ratio bound](PellRatio.lean) now bounds
   $M$, hence every conjugate of every $A_v$. Conversely that ratio
   grows fast enough to allow powers of fixed expanding elements.
   [Scales](Scales.lean) chooses $r,q$ before fixing any lower threshold
   on $M$. [NaturalTest](NaturalTest.lean) realizes every sufficiently
   large natural input, and a fixed translation removes the threshold.

[FiniteFold](FiniteFold.lean) requires a finiteness proof at every
projection. In particular [PellPolynomial](PellPolynomial.lean) retains
the shape inequalities while eliminating the divisibility witnesses,
so that both divisors are nonzero.
