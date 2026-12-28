# Finite verification of the group score

Equation numbers refer to the [mathematical reduction](README.md).
[verify.cpp](verify.cpp) uses signed integers, including 128-bit products.
The [manifest](manifest.toml) enables overflow and undefined behavior checks
with recovery disabled, and library assertions. Acceptance uses no numerical
tolerance. Upper bounds computed by rounding are checked explicitly.

## Matching the Lean statement

[GridChecks.lean](../../TruthMines/Results/MetricVoting/GroupScores/GridChecks.lean)
gives the external specification `Tables.GridChecks` and proves that
it implies the [analytic tests](../../TruthMines/Results/MetricVoting/GroupScores/Certificate.lean).
Take $L=\lambda$, scalar mesh `m` of step $1/240$, finest size mesh `M`
of step $1/1920$, and the functions defined below. A knot is an integer
multiple of the step. An edge joins equal or adjacent knots in $[0,1]$.

| Lean field | Witness or test in the verifier |
|---|---|
| `pieces`, `density`, `fine`, `ends` | Linear interpolation, exact primitives, exterior convention |
| [`shape`](../../TruthMines/Results/MetricVoting/GroupScores/Shape.lean) | `readScore` and the endpoints and monotonicity of `small` |
| [`pairs`](../../TruthMines/Results/MetricVoting/GroupScores/QuadraticTests.lean) | `scalar` |
| [`triples`](../../TruthMines/Results/MetricVoting/GroupScores/CubicTests.lean) | `small` |
| [`boxes`](../../TruthMines/Results/MetricVoting/GroupScores/PartitionGrid.lean) | `boxes`, `Mesh`, `Cert` and `Check` |

The remaining external work is the numerical verification and this
identification of tables, scales and finite loops. The kernel proof starts
from those hypotheses. The number of polar tests exceeds 44 million,
and even one partition corner can involve millions of rank choices.

## Inputs and elementary conditions

Let $n=60$, $N=4n=240$, $V=10^{10}$. [score.txt](score.txt) contains
the following integers in order.

| Rows | Entries | Denominator |
|---|---|---|
| 1 | $\lambda,D$ | $nV,V$ respectively |
| $n+1$ | $A,W,T,X$ at $i/n$, $0\le i\le n$ | $nV$ |
| $N+1$ | $k,c,t$ at $i/N$, $0\le i\le N$ | $V$ |

Interpolate linearly and take $d=1+k+c$. Use the $e$ of §3,
with a zero value at $1/2$. For the auxiliary function `H` take the
linear interpolant of $\max(A,0)$ on the scalar mesh. Extend the linear
tables constantly outside $[0,1]$. Extend the primitives $Q,J$ by the
endpoint tangent lines, so that their derivatives are still $X,-A$.
The table $h$ constructed by `small` is constant after $1/4$. It is
linear on every interval of the finest size mesh as $240$ divides $1920$.

`readScore` verifies the bound on $\lambda$, endpoints, signs and
differences, refining the first mesh to denominator $U=NV$ for function
values. In particular $A<0$ through $1/2$ and $e=0$ thereafter. For the
implication $A(y)\ge0\Rightarrow t(x)\ge0$ on an edge, both ends are
checked whenever $A$ is nonnegative at the right endpoint. Monotonicity
of $A$ makes this sufficient, including equal arguments since $A(0)<0$.
The prefix test (9) is checked at the knots up to and including $1/5$.

[Cells.lean](../../TruthMines/Results/MetricVoting/GroupScores/Cells.lean) and
[Slopes.lean](../../TruthMines/Results/MetricVoting/GroupScores/Slopes.lean)
derive continuity, monotonicity and increment bounds from the local
formulas. For example, $A-(5/52)X$ is nondecreasing and nonpositive at 1.
Thus $X\ge(52/5)A$ throughout the unit interval. The primitives with
derivatives $X$ and $A-KX$ for $0\le K\le5/52$ are convex. This also
gives (9) between knots. The left side minus the right side is the
sum of a convex function and a term affine on each interval.

The primitives $Q,J$ use denominator $2NU$. For example, with integer
entries $X_i,Q_i$, $Q_{i+1}=Q_i+X_i+X_{i+1}$. On an interval
$(i+u)/N$, $0\le u\le1$, the numerator of $Q$ is

$$
 Q_i+2u X_i+u^2(X_{i+1}-X_i).
$$

The second file, [weights.txt](weights.txt), supplies the weights and
subdivisions used for (13) below. All other data, including $h$, are derived.

## Passing from cells to grid points

[Rounding.lean](../../TruthMines/Results/MetricVoting/GroupScores/Rounding.lean)
uses a common shift $t\in[0,1)$ at step $\delta$. Put

$$
 B_t(x)=\delta\left\lceil x/\delta-t\right\rceil.
$$

For any finite list of inputs split the shift interval at the fractional
parts of $x/\delta$. Weight each left endpoint by the length of its
subinterval. This finite mean gives $\mathbb E B_t(x)=x$. For every
pair of inputs the difference $B_t(x)-B_t(y)$ is on the grid, within
**strictly** less than $\delta$ of $x-y$, with mean $x-y$. Thus each
difference stays between the same consecutive knots, and is fixed if
itself a knot. In particular ordering and bounds at knots are preserved.

For (4) and (8) use inputs $0,q,b,b-z$.
[ScalarGrid.lean](../../TruthMines/Results/MetricVoting/GroupScores/ScalarGrid.lean)
takes the rounded $q,b$ directly and the rounded $z$ equal to
$B_t(b)-B_t(b-z)$. The new $y$ is $B_t(q)-B_t(b-z)$.
This preserves $0\le q\le b\le z\le1$ and the threshold $b\ge3/4$
when needed. Using $s=1-b$ as a loop index in (8) changes no grid.

For products use independent copies of this draw and average over
assignments of factors to copies. For a primitive $F$ of a linear
density $Z$ on an elementary interval, the polar form is

$$
 \frac{F(a)+F(b)}2-\frac{(a-b)(Z(a)-Z(b))}4.
$$

Its mean on two independent copies is $F$ at their common mean by
the trapezoid identity. This is proved in
[Interpolation.lean](../../TruthMines/Results/MetricVoting/GroupScores/Interpolation.lean).
The checks include all tuples of grid points satisfying the constraints
and differing by at most one mesh unit in every piecewise argument.
Repetitions are essential.

### Scalar inequalities (4)

`scalar` tests both degree-two differences, left minus right, on pairs.
The variables called `b,q,z` and `d,l,g` there are the two grid points.
A sentinel $z=-1$ uses the first line. By symmetry one may take the first
$b$ no larger than the second. Adjacency is enforced also for $y=q+z-b$,
using $z=1$ mathematically for the first line.

The mixed value of $Q$ at adjacent endpoints is $Q_i+X_i$ in numerator
units by the displayed quadratic above. Coincident arguments use $Q_i$.
The corresponding mixed value for $J$ is $J_i-A_i$. These are `qmix` and
`jmix`. For the multiplier terms, `one` and `two` use $b$ from one
point and the rank arguments from the other, in both orders. The two
differences use denominators $2NUV^2$ and $2NUV$ respectively. All
30,385,762 tested coefficients must be nonnegative.

### Small groups (8)

At size index $i=Ns$ put $d_i=100N+891i$. The required upper bound is
$100 i F-d_i I\le d_i h$, with zero in place of $h$ for nonleaders.
`Mix` gives the polar values of $F,I$ in units $1/(2NU)$.
`small` tests triples in lexicographic order, taking
$P_1,P_2,P_3$ of size indices $i_1,i_2,i_3$. It sums the following
three terms, cycling the indices,

$$
 100 i_1 F(P_2,P_3)-d_{i_1}I(P_2,P_3).
$$

This sum $v$ is three times the cubic polar value in numerator units.
For all triples with every $z=1$ it must be nonpositive.
There are 14,204,611 triples in total, including 114,211 of this kind.

To bound all triples by a common nondecreasing piecewise linear $h$,
write $H_i=2NU h(i/N)$. We need

$$
 2v \le \sum_{a=1}^3 d_{i_a}\sum_{b\ne a} H_{i_b}.
$$

With all size indices $i$ this is $v\le3d_i H_i$. For a triple with $j$
indices equal to $i$ and $3-j$ equal to $i-1$, $j=1,2$, the coefficients
of $H_{i-1}$ and $H_i$ are respectively

$$
 (3-j)((2-j)d_{i-1}+j d_i),\qquad
 j((3-j)d_{i-1}+(j-1)d_i).
$$

`mx` stores the maximum $v$ for each such multiset of sizes. Proceed
in increasing $i$, rounding up as necessary and keeping $H_i\ge H_{i-1}$
and $H_i\ge0$. The verifier also requires $H_0=0$ and the final height
bound of §4.

## Partition boxes (13)

Index the three sizes in nondecreasing order. For a resolution $r$
a box has $a_i\le r s_i\le a_i+1$ with integer $a_i$. Start at $r=n$
with every $0\le a_0\le a_1\le a_2<4n/5$ and $\sum a_i\le n$ in
lexicographic order. Read one entry per box in breadth-first order.

- A single `-` subdivides into boxes at $2r$ with lower indices
  $2a_i+\epsilon_i$, using masks $\sum 2^i\epsilon_i=0,\ldots,7$ in order.
  Keep all children with sorted lower indices and sum at most $2r$.
  Subdivision stops by $r=1920$.
- Otherwise read $3\cdot7+1$ integers, with denominator $10^{11}$.
  Each consecutive seven gives a constant $\alpha_i$ and three pairs
  $(\beta_{ij},\gamma_{ij})$ for $j=0,1,2$. The last number is $K$.

For the coverage test `Tables.BoxTests`, start with a vector of **lower
endpoints** $d_i$ on the finest grid, with $0\le d_i<4/5$ and
$\sum d_i\le1$. Sort, breaking ties arbitrarily. At each resolution use
$a_i=\lfloor r d_i\rfloor$. These indices stay sorted, obey the sum
constraint and descend to one of the retained children whenever the
parent splits. The terminal interval in each coordinate contains the
whole $[d_i,d_i+1/1920]$ since $r$ divides $1920$. This also handles a
sum of lower endpoints exactly one, with only one feasible size vector.

In local coordinates $u_j=r s_j-a_j$, take

$$
 w_i=\alpha_i+\sum_j ((1-u_j)\beta_{ij}+u_j\gamma_{ij}),\qquad
 L_i=\sum_j(\beta_{ij}+\gamma_{ij}).
$$

`Cert` checks nonnegativity and $\alpha_i+L_i\le K\le5/52$. The range
of $w_i$ on this box is at most $L_i$. Its dependence on sizes is affine.

For (10) extend $h$ constantly after $1/4$. `boxes` uses an affine
upper bound in $s_0$ by raising the chord over its interval enough to
cover all interior knots. It can also use the constant
$h(1-\sum a_i/r)$, since $h$ is nondecreasing. Either choice bounds
(10) on the box. In a terminal box the verifier drops the sorting
constraint and checks this same affine extra on the enlarged region.

This supplies the `fee` test of
[SizeBox.lean](../../TruthMines/Results/MetricVoting/GroupScores/SizeBox.lean).
For a chord it suffices to check scalar knots and the two ends of its
interval, since the difference with $h$ is linear between them. The
constant extension takes care of intervals beyond $1/4$.

### Geometry within a terminal box

The following argument is in
[Slot.lean](../../TruthMines/Results/MetricVoting/GroupScores/Slot.lean) and
[LayoutDraw.lean](../../TruthMines/Results/MetricVoting/GroupScores/LayoutDraw.lean).
Fix the order in (12), let $\theta_i=1-z_i$ and put
$p_i=p_i'$, $e_i=p_i+\ell_i$, $D=\sum_i\ell_i$.
At most one $\theta_i$ is positive. Split at $\rho=e_i$ for this leader
or $\rho=D$ when there is none. No residual interval straddles the split.

Use the same rounding $B=B_t$ of step $1/r$ throughout. Map prefixes by

$$
 P(u)=\begin{cases}
 B(u)&u\le \rho,\\
 B(\rho)-B(\rho-u)&u\ge \rho.
 \end{cases}
$$

The formulas agree at $\rho$. For each group use the first formula on
all its nodes if $e_i\le\rho$, the second on all its nodes otherwise.
Call this map $D_i$. Its nodes are

$$
 0,\quad p_i,\quad p_i-q_i,\quad e_i,\quad e_i+\theta_i .
$$

Differences of mapped nodes are differences of two rounded inputs. In
particular, the new $q_i$ is $D_i(p_i)-D_i(p_i-q_i)$, the new $\ell_i$
is $P(e_i)-P(p_i)$, and the new $\theta_i$ is
$D_i(e_i+\theta_i)-D_i(e_i)$. Thus $s_i,q_i+s_i,y_i$ also round
as differences. The order of $q_i$ and $p_i$ is preserved because
$D_i(0)=0$. Hence $x_i$ and $x_i+\ell_i$ round in their own intervals,
even for a tie. Every rounded argument has its original mean.

The residuals telescope to the prescribed prefixes $P(p_i)$ and the
total $P(D)$. With $\theta=\sum_i\theta_i$, the new total size is

$$
 P(D)+B(\rho+\theta)-B(\rho)=B(\rho+\theta)-B(\rho-D)\le1
$$

because $D+\theta\le1$. This last inequality is the reason for
reflecting the suffix. Each size rounds to a corner value of the box and
all rank and top length indices lie on the grid. A marked leader remains
marked even if its rounded top length vanishes.

### Interpolation for (12)

Three concave functions need upper bounds between knots. Let $R,U_0,U_1$
be concave piecewise linear majorants on the current mesh of, respectively,

$$
 -Q,\qquad J,\qquad 52J+5Q.
$$

These quadratics on each interval lie above their chords by at most
the derivative drop divided by $8r$. `cover` requires each endpoint
to dominate the original value plus this lift for both incident intervals,
and checks discrete concavity of the returned heights. Constructing them
by a rounded upper hull is merely a way to find heights passing these tests.
A majorant of $C_K$ is

$$
 \widehat C_K=(1-52K/5)U_0+(K/5)U_1.
$$

The same nonnegative coefficients combine the lift
inequalities. They give `Majorants.Tests.U` for $\widehat C_K$. For
either lift test the three pairwise adjacent arguments use at most two
knots. The largest derivative difference occurs in decreasing order
across one of the two edges incident to the evaluation knot. Discrete
concavity of $R$ gives `Mesh.Concave` by comparing successive backward
differences.

Use denominator $8r^2V$ (`unit`) for the function values in `Mesh`
and $rV$ for derivatives. Thus the lift is the integer derivative drop.
The multiplier between `unit` and $U=NV$ is integral. The fee in `h4`
uses $4\cdot\mathrm{unit}$, which equals $(r/n)^2\cdot 2NU$ and permits
exact linear interpolation at the refined grid points. The partition
comparison uses $20\cdot10^{11}\cdot\mathrm{unit}$.

[BoxInterpolation.lean](../../TruthMines/Results/MetricVoting/GroupScores/BoxInterpolation.lean)
uses the above mean of grid configurations, called vertices below. First freeze
$w=w_i$ at the point. In (12), replace $-Q(y)$ by $R(y)$ and
$C_K(x+\ell)$ by $\widehat C_K(x+\ell)$. These replacements increase the
bound. All terms are now affine or convex on the cell. In particular
$-wQ(z)-J(z)=-C_w(z)$ is convex, as are $(K-w)Q(q)$ and $-C_K(x)$.
Thus the modified expression is at most the mean of its vertex values
at frozen $w$.

The coefficient of $w$ in this modified expression is

$$
 P=A(q)-Q(q)+\lambda-T(z)-Q(z)-R(y).
$$

Since $w$ is affine in sizes, changing the frozen weight to the actual
vertex weights costs at most the absolute covariance of $w$ and $P$.
[Averages.lean](../../TruthMines/Results/MetricVoting/GroupScores/Averages.lean)
bounds variance by a quarter of the squared range by centering at the
midpoint. Applying the nonnegativity of a mean square to rescaled,
centered variables gives the covariance bound $L_i\,\mathrm{range}(P)/4$.

[Variations.lean](../../TruthMines/Results/MetricVoting/GroupScores/Variations.lean)
proves that the following bounds evaluated at **each** vertex control the
range over **all** vertices in the draw. For a table $f$, let
$\Delta(f,j)$ be the largest absolute difference from either neighbor,
clamping indices at the two ends. In the next formulas use mesh indices
for $q,y,z$. For a nonleader use

$$
 \Delta(A-Q,q)+\Delta(R,y)
$$

since $z$ is constant. For a possible leader use

$$
 \Delta(A-Q,q)+\Delta(T+Q,z)
 +\max(0,R_q-R_{q-1})+\max(0,R_z-R_{z+1}).
$$

Here extend $R$ by its first and last slopes at the two ends, so that
$R_0-R_{-1}=R_1-R_0$ and $R_r-R_{r+1}=R_{r-1}-R_r$.
Indeed $q\le y\le z$. The two incident slopes at $y$ are bounded above
by the backward slope at $q$ and below by the forward slope at $z$ by
discrete concavity. Thus the positive parts shown bound both possible
directions of variation of $R$.

For every vertex add $L_i/4$ times its range bound to its modified
expression. Because each vertex's bound controls the range over the cell,
the mean of these corrected values bounds (12) throughout. The extra is
affine. It remains to verify the strict upper inequality at grid points.

### Maximization at a size corner

`Check::optimized` maximizes over all orders and possible leaders. Once a
leader's residual length and the order are fixed, the three bottom ranks
can be maximized independently.

- For each nonleader tabulate the maximum for every prefix $p_i'$.
  For $q\le p_i'$ the terms involving $x$ depend only on $p_i'$, so use
  a prefix maximum of the other terms. For $q\ge p_i'$ use a suffix
  maximum with $x=q$.
- For a possible leader $i$ try all four choices of the subset before it.
  The other groups are nonleaders, so the prefix $p_i'$ is fixed.
  Try every $0\le\ell_i\le s_i$ in mesh units. The only terms coupling
  $q_i$ to $\ell_i$ in the corrected expression are

$$
 (K-w_i)R(q_i+\ell_i)+\widehat C_K(\max(q_i,p_i')+\ell_i).
$$

  The range bound for the leader was chosen to preserve this separation.
  By concavity of both tables, for two ranks $q'<q''$ the advantage of
  $q''$ over $q'$ is nonincreasing in $\ell_i$. The smallest maximizing
  rank is therefore nonincreasing. `maximize` scans the full rank range
  for the middle length, then recurses on both halves with the rank
  bounds implied by this monotonicity. It keeps the first rank on ties.

- Without a distinguished leader use all six orders with (10).
  With a distinguished leader use both orders for the two other groups
  whenever both lie on the same side of it. Add the common $-J(1)$ and
  require the overall maximum to be strictly negative.

This verifies `SizeBox.CornerTests`. Every order induced by an injective key
occurs among the six permutations. A grid slot has $0\le q_i\le 1-s_i$,
$0\le\ell_i\le s_i$ and $z_i=1-s_i+\ell_i$. For unmarked groups
$\ell_i=s_i$. In particular the unmarked formula can omit
$\lambda-T(1)-Q(1)$ and $J(1)-J(1)$, both zero. Its non-prefix part
in `optimized` is

$$
 w_i A(q_i)+(K-w_i)(Q(q_i)+R(q_i+s_i))
   +L_i(\Delta(A-Q,q_i)+\Delta(R,q_i+s_i))/4 .
$$

**Padding.** `BoxTests` allows fewer than three labels. Pad the vector
of lower endpoints by zeros before sorting. Freeze the dummy sizes at
zero, and restrict the affine weights to the original coordinates,
retaining their range bounds. The choice `Extra.flat 0` for these shorter
lists passes `FeeTest` since $h(0)=0$ and the cardinality is below three.
It can only decrease the tested extra. For a dummy take $q=z=1$,
$\ell=0$ and leave it unmarked. Inserting it anywhere does not change
the original prefixes. Its value in (12) is $wA(1)=w\ge0$. Both lifts
and the covariance correction at this grid point are nonnegative
additions. Thus dropping the dummy preserves strict negativity.
The weights of the remaining labels are fixed across all choices of
order, ranks and leader.

The certificate yields the following counts. Corners are counted with
multiplicity across boxes, excluding corners of total size greater than one.

| Resolution | Boxes read | Terminal corners checked |
|---:|---:|---:|
| 60 | 6,854 | 46,672 |
| 120 | 4,580 | 31,304 |
| 240 | 5,104 | 35,240 |
| 480 | 5,266 | 39,952 |
| 960 | 1,896 | 15,152 |
| 1920 | 16 | 128 |

No unchecked child or unused weight entry may remain.

## Cross-check of the maximization

The standard check also recomputes **all 46,672 terminal corners** at
$r=60$ with `Check::direct`. It loops over every possible leader, every
top length and every permutation, and maximizes each summand by scanning
every rank with the literal corrected expression. It caches identical
subproblems. Neither the prefix and suffix optimization nor the decreasing
maximizer property is used. It must agree on the exact integer maximum.
There are additional equality tests with zero charges and equal or zero
sizes, including a full unit prefix for which every rank ties.

To extend this comparison to every resolution, compile the same verifier
and append `--exhaustive`. From this directory one can run

```sh
g++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS verify.cpp -o check
./check score.txt weights.txt --exhaustive
```

This optional audit takes substantially longer than the standard run.
Both use the same integer representations, mesh majorants and inputs.
