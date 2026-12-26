# The real Boolean Bohnenblust–Hille constant exceeds two

Let $B_d$ be the smallest constant for which every real Walsh
polynomial of degree at most $d$, in any number of variables, satisfies

$$
\left(\sum_S |\widehat f(S)|^{p_d}\right)^{1/p_d}
  \le B_d \|f\|_\infty, \qquad p_d=\frac{2d}{d+1}.
$$

[Statement.lean](Statement.lean) states two bounds (`Claim.degree_sixty_four` and `Claim.boolean_bohnenblust_gt_two`), proved in [Solution.lean](Solution.lean) (via [Main.lean](Main.lean)) from one construction.

* `boolean_bohnenblust_gt_two` gives $B_d>2.07$ for **every**
  $d\ge 7{,}074{,}560{,}000$. In particular the limit inferior is
  at least 2.07.
* `degree_sixty_four` gives $B_{64}>2.123$, so the constant uniform
  over all degrees is strictly greater than 2.123.

Both witnesses have between $d$ and $24d$ variables. The definition
[`Beats`](Statement.lean) directly quantifies over real coefficient arrays
with a bound at every sign vector. Boolean masks represent subsets,
`wt` counts true bits, and `chi` multiplies the indicated signs.
The transform in [Fourier.lean](Fourier.lean) uses uniform probability
measure. The proof includes Fourier inversion and Parseval.

## External benchmark

[Slote, discussion following (1)](https://arxiv.org/abs/2608.01424)
identifies the absence of a classical lower bound asymptotically above
two. [Optimization problem 26a](https://teorth.github.io/optimizationproblems/constants/26a.html)
lists 2 for the supremum over degrees, via the address functions of
[Arunachalam et al.](https://arxiv.org/abs/2405.10933).
[Koshta's cycle construction](https://github.com/DennisKoshta/c26a-bohnenblust-hille-cube-family/blob/main/WRITEUP.md)
beats the address functions at fixed degrees but still approaches two
from below. Indeed every ternary polynomial with values in
$\{0,1,-1\}$ has Fourier coefficients in $2^{-d}\mathbb Z$, which
forces its coefficient norm to be at most two by Parseval.

The new step is to leave that lattice while retaining enough mean square
for a gain even in the limit. Whether the constants are bounded uniformly
in $d$ remains open.

## Construction

1. **Start on a cycle.** [Cycle](Cycle.lean), [Expansion](Expansion.lean),
   [Disjoint](Disjoint.lean) and [Seed](Seed.lean) prove the ingredient
   from Koshta's construction directly. On $3r$ variables one obtains a
   centered ternary function of degree at most $r$, mean square
   $1-2^{-r}$, with each coefficient bounded by $2^{-r}$ in modulus.
   At each site choose either a private pair or the edge to its
   predecessor. One negative twist around the cycle rules out simultaneous
   contributions from complementary choices. Excluding the full cycle
   makes the Fourier masks distinct.
2. **Combine four copies.** For independent copies $a,b,u,v$ of
   a centered function $f$, form
   $h=(a(u+v)+b(u-v))/2$. This preserves the unit supremum bound,
   doubles the degree budget and squares the mean square. At a given
   frequency at most one of the four products contributes, since the
   copies have disjoint variables and zero mean. The largest coefficient
   is therefore at most half the square of the old bound.
   [Selector.lean](Selector.lean) iterates this three times, giving
   degree $8r$, mean square $(1-2^{-r})^8$, and coefficient bound
   $2^{-8r-7}$. Taking $r=8$ gives the finite-degree result.
3. **Repair the accumulated mean-square loss.** For the asymptotic
   construction take $r=16$. Write $q=\operatorname{sign}(h)-h$,
   using sign $+1$ at zero. Then $|h|+|q|=1$ and
   $\mathbb E|q|\le 1-\mathbb E h^2\le 1/8192$.
   Expand the product of $N=5504m$ independent copies of $h+q$
   and retain only terms using at most $m$ corrections. The resulting
   $g$ is bounded by one because the full sum of absolute values
   equals one pointwise. A correction can use all 3072 variables in
   its block, so the degree is at most $128N+2944m=707456m$.
4. **Control both errors.** Weighting terms with $j$ corrections by
   $2^j$ bounds the mean absolute value of the omitted terms by
   $2^{-m}(1+1/8192)^N\le (99/100)^m$. Thus the mean square of $g$
   is at least $1-2(99/100)^m$. In Fourier space weight the retained
   terms by $A^j$, with $A=2^{-135}$. Each coefficient is bounded by
   $A^{N-m}(1+1/8192)^N\le 2^{-742904m}$.
   See [Products](Products.lean) and [Correction](Correction.lean).
5. **Convert to the norm.** For any coefficient bound $M$,
   Parseval gives $\mathbb E g^2\le M^{2-p_d}\sum_S|\widehat g(S)|^{p_d}$.
   Take $m=\lfloor d/707456\rfloor\ge10000$.
   [Budget.lean](Budget.lean) proves
   $M^2 (207/100)^{2d}<1/2\le (\mathbb E g^2)^{d+1}$ for the stated
   $M=2^{-742904m}$, which suffices by [Norm.lean](Norm.lean).
   The explicit degree threshold is chosen for simple rational estimates.
