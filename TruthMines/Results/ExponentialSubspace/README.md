# A Subspace Theorem for exponential values

The Results entry points in `TruthMines.Results.ExponentialSubspace` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Let $E\subset\mathbf C$ be the field generated over $\mathbf Q$ by the numbers

$$
\sum_{\lambda\in S} c_\lambda e^\lambda,\qquad
S\subset\mathbf C\text{ finite},\qquad
\sum_{\lambda\in S}c_\lambda\lambda^n\in\mathbf Q
\quad(n=0,1,\ldots).
$$

The rationality condition says precisely that the corresponding sum of
exponentials in $z$ has rational Taylor coefficients at zero. It applies
to each **generator**, before taking quotients. For instance $e^q$ belongs
to $E$ for all rational $q$ by [`exp_rat_mem`](Main.lean). Taking frequencies
$i,-i$ and coefficients $1/2,1/2$ gives $\cos(1)$ by
[`symmetric_pair_mem`](Main.lean).

[**`subspace_theorem`**](Main.lean) proves the following. Let $d\ge 2$ and let
$L_1,\ldots,L_d$ be independent linear forms in $d$ variables with coefficients
in $E$. For each $\varepsilon>0$ the nonzero integer vectors satisfying

$$
\prod_{i=1}^d |L_i(x)| \le \|x\|_\infty^{-\varepsilon}
$$

lie in a finite union of proper rational linear subspaces. The same file
exposes [`IntegerProduct`](../../Core/NumberTheory/Transcendence/CurvePeriods/Geometry/Local.lean)
with empty set of finite places. The exceptional spaces may depend on the
forms and on $\varepsilon$.

## Comparison

[Chudnovsky, Fischler and Rivoal, Theorem 1](https://hexagonmath.org/pdf/2612.00136v1#page=3)
give a sharp lower bound for **one** linear form with rational Taylor
$E$-function values. Their work on subsystems motivates the choice of
stable subspace here. We work with finite exponential sums and control
the **product** of an entire basis of forms. For example, take the three
forms $x_0, x_1-e x_0, x_2-e^2 x_0$. A power saving in the product allows
the two approximation errors to be small to different extents, even
when neither reaches the one-form threshold.

The [curve-period theorem](../../Core/NumberTheory/Transcendence/Proofs/CurvePeriodSubspace.lean)
uses a different coefficient field. We use its definitions of tests and
its [optimal basis argument](../../Core/NumberTheory/Transcendence/CurvePeriods/Geometry/Greedy.lean).
The proof here requires no identification of these fields. The theorem
is Archimedean and makes no claim for general $E$-functions, arbitrary
algebraic Taylor coefficients, or finite places.

## Proof

1. **Boxes.** [Rounding](../../Core/NumberTheory/Transcendence/Shared/DiscreteLinearForms.lean) reduces the inequality for large
   $x$ to finitely many choices of integers $B,b_i\ge0$ with
   $\sum_i(b_i+1)<Bd$. For a scale $q$ tending to infinity with $\|x\|$,
   the box is $q^B|L_i(x)|\le q^{b_i}$. Round each upper bound to the
   least admissible nonnegative integer. If any exponent is zero, the
   cutoff alone pays for all the other rows, even if a form vanishes.
   Otherwise multiply the strict inequalities for the preceding integers.
   [Interpolation](../../Core/NumberTheory/Transcendence/Shared/DiscreteLinearForms.lean) spends the extra unit per row to replace
   $q$ by $t^{Rt}$ for a fixed positive integer $R$ and integral $t$.

2. **A rational system with small relative dimension loss.**
   [Clear denominators](Frequencies.lean) in the inverse matrix to get
   $a(L^{-1})_{i\ell}=u_{\ell i}(1)$ with $u_{\ell i}$ exponential sums
   having rational derivatives at zero. Let $U_D$ be the rational space
   of such functions supported on sums of these frequencies with each
   multiplicity at most $D$. It contains the constants. Its dimension
   $r_D$ is at most the grid cardinality by [interpolation](Moments.lean).
   Polynomial growth gives [a choice of $D$](Growth.lean) with
   $r_{D+1}\sum b_\ell<Bdr_D$, where the $b_\ell$ now include the slack.

   Put $V=U_D^d$ and $A=-d/dz$ componentwise. The rational rows $f_{\ell j}$
   of [the lift](Lift.lean) are the coordinates in a basis $e_j$ of
   $U_{D+1}$ of $\sum_i u_{\ell i}v_i$ for $v\in V$. Each has weight
   $b_\ell$. Put $y_x(v)=\sum_i x_i v_i(0)$. Translation back to zero gives

   $$
   y_x(v)=\sum_{\ell,j}\frac{L_\ell(x)}{a}e_j(1)
      \sum_{n\ge0}\frac{f_{\ell j}(A^n v)}{n!}.
   $$

   Each multiplier is thus bounded by a fixed constant times the
   corresponding box width. The observations $v_i(0)$ detect every
   nonzero vector after some power of $A$.

3. **Choose a stable subspace before constructing the polynomial.**
   Add weight-zero rows to span the dual. On a nonzero stable rational
   subspace let $c$ be the maximum total weight of a basis of restricted
   rows. Choose [a minimal-dimensional one](Weights.lean) with $c<Br$,
   where $r$ is its dimension. Every proper nonzero stable subspace of
   it has cost at least $B$ times its dimension. All these choices are
   independent of $x$ and $t$.

4. **Vanishing at the origin and full rank at one.** On this subspace
   choose positive $R,N,K$ with
   $Rc<rN$, $N+K+1\le RB$ and $rN+2r^2<Rc+K$.
   [Integer Siegel](../../Core/NumberTheory/Transcendence/Shared/IntegerSiegel.lean)
   and the optimal basis produce a [nonzero polynomial](Auxiliary.lean)
   $p(z)=\sum_{m\le Nt}p_m z^m/m!$ with integral coordinates of size
   $\exp(O(t))$. Each $f_j(\exp(Az)p(z))$ vanishes through order
   $Rtb_j-1$ at zero.

   Write $\mathcal D=d/dz+A$. Hermite interpolation in the distinct
   eigenvalues proves that the [span of the jets](Spectrum.lean)
   $(\mathcal D^k p)(0)$ is stable and contains the $p_m$.
   In this span take the determinant of successive derivatives
   $\mathcal D^i p$. The [leading coefficient argument](Wronskian.lean)
   proves nonvanishing after a truncated change of coordinates.
   Counting its order at zero against its degree and the cost of the
   jet span forces that span to be the whole chosen subspace.
   The same determinant has insufficient degree for a further loss
   of rank at one. Thus $(\mathcal D^k p)(1)$ for $k<Kt$
   [span the chosen subspace](ZeroEstimate.lean).

5. **Integrality.** In the series for $y_x((\mathcal D^k p)(1))$ the
   $j$th row starts at $n+k\ge Rtb_j$. The [factorial tail](Tail.lean)
   cancels the individual weight, leaving a bound
   $\exp(O(t))t^{k-RtB}$. Clearing denominators costs at most
   $\exp(O(t))t^{Nt}$, including a fixed common denominator for the
   observations. Since $N+K+1\le RB$, the resulting integers
   [vanish](Small.lean) for all large $t$. Hence $y_x$ annihilates the
   whole chosen subspace. By detection this gives [a fixed nonzero
   rational equation on $x$](Weighted.lean). Taking the union over the
   boxes and adding lines through the bounded vectors proves the result.
