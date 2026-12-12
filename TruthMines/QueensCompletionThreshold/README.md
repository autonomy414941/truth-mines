# The n-queens completion threshold

The completion threshold $\mathrm{qc}(n)$ is the largest $k<n$ for which every
placement of at most $k$ mutually nonattacking queens extends to a full placement
on an $n\times n$ board. Glock, Munhá Correia, and Sudakov ask for its asymptotic
value in [Problem 5.1](https://link.springer.com/article/10.1007/s40687-022-00335-1).
[Nielsen's Theorem 2](https://arxiv.org/abs/2606.24400) gives the upper bound
$0.216n$ for large $n$. The earlier 13-queen construction in this package
gives $\mathrm{qc}(n)<0.212n$ for $n\ge 2{,}500{,}000$.

[LowMomentCompletion.lean](LowMomentCompletion.lean) proves the stronger asymptotic bound

$$
\mathrm{qc}(n) < \frac{921}{4349}n + 356 \qquad (n\ge 4100).
$$

In particular, **$\mathrm{qc}(n)<0.21178n$ for every $n\ge 50{,}000{,}000$**.
The affine bound gives a limiting upper coefficient of $921/4349\approx 0.21177282$.
Whether the ratio converges remains open.

## A central placement that prevents completion

Write $M_m(Q)$ for the centered moment of a placement on an $m\times m$ board
with indices starting at zero. Each queen contributes the sum of its two
absolute diagonal offsets, so

$$
M_m(Q)=\sum_{(r,c)\in Q}\max(|2r-(m-1)|,|2c-(m-1)|)
=\sum_{(r,c)\in Q}\bigl(|c-r|+|r+c-(m-1)|\bigr).
$$

Shift a full placement $Q$ by $(s,s)$ into a board of size $n=2s+m$ or
$n=2s+m+1$. A completion would have to place $n-m$ more queens on
unattacked squares. Assign nonnegative weights to the lines so that every
such square receives at least one unit of weight. Since each line can
meet at most one new queen, a total weight below $n-m$ rules out completion.

The slope $33/10$ line weighting in [AsymptoticUpperBound.lean](AsymptoticUpperBound.lean)
gives a test for any full central placement. Set $D=2s+m-1$. For $m\ge1$
and $33(m-1)\le10D$, the theorem
`queensCompletionThreshold_lt_of_central_moment` gives $\mathrm{qc}(n)<m$ whenever

$$
2178(s^2+M_m(Q))+400D^2+1088 < 660D(D+m).
$$

The test includes the cost of covering an extra row and column. A smaller
moment makes the test easier to satisfy.

### Scaling a 59-queen placement

The explicit list in [LowMomentCompletion.lean](LowMomentCompletion.lean)
has moment $2190$. Lean checks the board bounds and distinctness of all
rows, columns, diagonals and anti-diagonals directly from the list.

For $k=6q+1$, replace every queen $(a,b)$ of a template $T$ of side $L$
by the $k$ squares $(ak+i,bk+(2i\bmod k))$ for $0\le i<k$.
[PolyaProductQueens.lean](PolyaProductQueens.lean) proves that a full
template gives a full product. [ProductMoment.lean](ProductMoment.lean)
proves for every nonattacking template, including partial ones,

$$
3M_{Lk}(T\otimes S_k)\le (3M_L(T)+2)k^2-2.
$$

On a block off a given main diagonal, the corresponding absolute offset
is affine and its sum scales by $k^2$. At most one occupied block lies on
each main diagonal. Their combined correction is bounded by the correction
in the previously evaluated 13-queen product, which occupies both diagonals.

For $m=59k$ the product therefore satisfies
$10443M_m\le6572m^2-6962$. This lowers the upper coefficient for $M_m/m^2$
from $320/507\approx0.631164$ to $6572/10443\approx0.629321$.
Consecutive product sizes differ by $354$. Choosing $m$ in
$[921n/4349+2,921n/4349+356)$ gives both the moment test and the claimed
affine bound. The proof uses integer arithmetic throughout the construction.

## How far the moment test can go

[MomentDual.lean](MomentDual.lean) proves a bound in the opposite direction
for every full placement $Q$ of side $m$,

$$
377m^2\le600M_m(Q)+400.
$$

This raises the asymptotic lower bound for the normalized moment from
$5/8$ to $377/600\approx0.628333$. The proof assigns piecewise linear
potentials to rows, columns and diagonals. At each square the two axis
potentials together cost at most 600 times its moment contribution plus
the two diagonal potentials. Every row and column occurs exactly once,
and each nonnegative diagonal potential occurs at most once. Summing
the resulting inequality gives the bound with error $948$. Applying it
to a product of scale $25$ and using integrality reduces the error to $400$.

The theorem `central_moment_test_barrier` allows any real slope $\alpha$
and drops the rounding cost. With the same board sizes, $n\ge3$ and $m\ge1$,
it proves

$$
\alpha^2(s^2+M_m(Q))+2D^2 < \alpha D(D+m)
\quad\Longrightarrow\quad
75(n-3m)^2<223m^2.
$$

Thus this test requires $m/n>1/(3+\sqrt{223/75})\approx0.21166997$.
This restriction applies only to the displayed test. It gives no lower
bound on $\mathrm{qc}(n)$ and leaves open other line weightings and placements.

## Lean entry points

| Module | Main declarations |
| --- | --- |
| [Basic](Basic.lean) | `queensCompletionThreshold`, `queensCompletionThreshold_lt_of_not_completable` |
| [LineWeighting](LineWeighting.lean) | `not_completable_of_line_weighting`, `five_eighths_linf_moment_lower_bound` |
| [PolyaProductQueens](PolyaProductQueens.lean) | `isFullQueensConfig_polyaProduct`, `queensLinfMoment_polyaThirteen` |
| [AsymptoticUpperBound](AsymptoticUpperBound.lean) | `queensCompletionThreshold_lt_of_central_moment`, `queensCompletionThreshold_lt_fiftyThree_over_twoHundredFifty_of_ge` |
| [ProductMoment](ProductMoment.lean) | `queensLinfMoment_polyaProduct_le` |
| [LowMomentCompletion](LowMomentCompletion.lean) | `queensCompletionThreshold_affine`, `queensCompletionThreshold_lt_of_lowMomentTemplate`, `eventually_queensCompletionThreshold_lt_of_lowMomentTemplate` |
| [MomentDual](MomentDual.lean) | `queensLinfMoment_dual_lower_bound`, `central_moment_test_barrier` |
| [Questions](Questions.lean) | Open questions on a bound below $0.20n$ and convergence of $\mathrm{qc}(n)/n$ |
