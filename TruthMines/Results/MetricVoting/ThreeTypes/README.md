# Exact randomized metric distortion with three distinct rankings

The optimal **uniform** factor for profiles with at most three distinct
rankings is the limiting constant of [Charikar and Ramakrishnan, equation
(3) and Conjecture 1](https://arxiv.org/pdf/2111.03694). It lies in

$$2.11263537 < D_* \le 2.11263538.$$

Both the number of candidates and the number of voters are unbounded.
A ranking can occur any number of times. Voters sharing a ranking can
have different locations. The lottery sees the whole profile and must
work simultaneously for every consistent metric and every comparison
candidate. See [the definitions](Statement.lean).

[Sharp.lean](Sharp.lean) gives three equivalences with the same predicate
`TwoLevel.Family 0 D` and proves existence of a common least factor.

| Theorem | Rankings | Distances |
| --- | --- | --- |
| `sharp` | At most three | Strict consistency in genuine metrics |
| `sharp_weak` | At most three | Weak consistency in pseudometrics |
| `sharp_three` | Exactly three | Strict consistency in genuine metrics with all candidates equidistant |

The third domain already forces the full lower bound, while
[`two_rankings`](Types.lean) gives factor 2 with at most two rankings.
Thus three is the minimum number of rankings needed. Any increase in
the general lower bound would require at least four. The problem with
arbitrarily many rankings remains open. See [Cai et al., §§4–6](https://arxiv.org/pdf/2609.08259v2)
and the [unrestricted upper bound of 2.12437422673](../GroupScores/Main.lean).

**Verification.** [The lower bound](Lower.lean) is a Lean proof without
a certificate hypothesis. [The upper bound](Upper.lean) uses one
external numerical implication, [`Certificate`](Checks.lean). The
[independent checker and specification](../../../../certificates/randomized-metric-distortion-three-types/Verification.md)
cover the real frequency simplex and all nonnegative weights. The
correspondence between that integer computation and `Certificate` is
outside the kernel. Lean proves the reduction to this implication and
the analytic argument at the sharp constant.

The word “rankings” counts distinct complete orders across voters.
[Nunley’s four ranks](https://arxiv.org/abs/2612.27412) count positions
read on each ballot in a different problem, additive welfare loss with
normalized utilities.

## The exact constant

In the [two-level formula](../TwoLevel/Statement.lean) take
$x\ge y\ge z>0$, $v\ge0$, $x+y+z+v=1$. Put

$$
a=\frac{(1-x)^2+y^2+z^2}{2(1-x)},\qquad
b=\frac{(z+v)^2+z^2}{2(1-x)(z+v)},\qquad
c_0=\frac{v}{2(z+v)}.
$$

Require $a,b\ge0$, $a+b\le1$, $0\le c_0\le1$ and $a+b+c_0\ge1$.
Then $D_*$ is the supremum of

$$
1+\frac{1-x^2-y^2-z^2}{1-ax-by-(1-a-b)z}.
$$

The [earlier sharp theorem](../TwoLevel/README.md) determines the value
for a restricted family of metrics with arbitrarily many rankings.
Here the upper proof allows all distances, and the lower construction
realizes the limiting obstruction with only three orders.

## Upper bound

### Reducing all metrics to finitely many inequalities

Write $L=(D-1)/2$. For a benchmark, let $x_i$ be the distance to
candidate $i$. On ranking $v$ let $f_v(j)$ be the minimum $x_i$ from
$j$ to the end and $D_v$ the maximum drop $x_i-x_j$ for $i$ at or
before $j$. For any voter with this ranking and benchmark distance
$y$, the distance to $j$ is at most $y+f_v(j)$ and $D_v\le 2y$.
Thus it suffices to bound the mean of $f_v(j)$ under the lottery and
ranking frequencies by $L$ times the mean drop, for any nonnegative
biases $x_i$ with a zero. [Types.lean](Types.lean) applies this argument
to the original voters.

[Reduce.lean](Reduce.lean) removes unanimously dominated candidates.
A removed zero can be transferred to an undominated predecessor.
With at most two favorites, use probabilities proportional to squared
plurality shares, allowing a repeated favorite or an unused ranking.
With three distinct favorites, called leaders, let $a_v$ be their
shares. Probabilities proportional to $a_v/(1-a_v)$ suffice if the
sum of these odds times $L$ is at least one.
See [Favorites.lean](Favorites.lean) and [Small.lean](Small.lean).

Write $P_v(i)$ for the prefix through $i$ and $q_v(S)$ for the lottery
mass following every member of $S$. Write $Q(S)=\sum_v a_v q_v(S)$
and $\pi_i$ for the plurality of $i$. For each pair of rankings $v,w$
with leaders $X,Y$ and shares $\alpha,\beta$, let $d$ be the omitted
ranking, of share $\gamma$. Define

$$
Q_2=\alpha q_v+\beta q_w,\quad K=P_v(Y)\cup P_w(X),\quad
U_i=P_v(i)\cup P_w(i).
$$

[Tests.lean](Tests.lean) asks for one lottery satisfying

* $Q(\{i\})\le L(1-\pi_i)$ for each candidate,
* $(1-\gamma)p(K^c)\le L\gamma$ for each pair,
* $Q(\{i\})+Q_2(U_i)\le L(1+\gamma)$ for each nonleader $i\in K$.

The last inequality extends to every $i$ except the leader of $d$.
For $i=X,Y$ add two leader tests. For $i\notin K$, following all of
$U_i$ on either ranking implies membership in $K^c$. See
[Paired.lean](Paired.lean).

Choose a zero $i$ and a maximum $H>0$. By the unanimous deletion step
some ranking $d$ has a maximum before $i$, hence drop $H$. Give the
other two rankings drops $A\le B$. Put $\delta=\min(A,H-B)$.
The four successive bias ranges have lengths $A,B-A,\delta,H-B-\delta$.
The corresponding upper bounds on lottery mass, averaged over rankings,
are $Q(\{i\})$, $Q(\{X\})$, $Q_2(U_i)$ and $(1-\gamma)p(K^c)$.
Above $A$ the leader $X$ is in the sublevel set. Above $B$ it contains
$U_i$ and ranking $d$ contributes nothing. Above $A+B$ it contains $K$.
Pair $\delta$ units of the first range with the third range and use the
joint inequality. [Bias.lean](Bias.lean) and [Layers.lean](Layers.lean)
give the pointwise argument and the resulting mean bound.

### Keeping the whole prefix in the dual

A separating vector for failure of the tests has nonnegative weights
$x_i$ on leader singletons, $h_d$ on the unanchored pair tests and
$z_{di}$ on the joint tests. Let $u_i$ be the nonleader singleton weight
plus $\sum_d z_{di}$, $b_d=\sum_i z_{di}$ and $t=\sum_i u_i$.
Every candidate column must strictly exceed

$$
M=L\bigg(t+\sum_i ((1-a_i)x_i+a_i(b_i+h_i))\bigg).
$$

A nonleader's **slot** records the leaders before it on each order.
There are 12 or 14 possible slots, according to the order of the
leaders. Bound each joint second term on a ranking by allowing receipt
as soon as both leaders have passed. This gives the slot contribution
`income` in [Checks.lean](Checks.lean). Add the mean preceding $u$ mass
to bound the column. This gives three leader bounds. Weighting nonleader
columns by $u_i$ gives a fourth bound since mean preceding mass contributes
at most $t^2/2$. Group by slot. See [Weights.lean](Weights.lean),
[Columns.lean](Columns.lean) and [Aggregate.lean](Aggregate.lean).

The fourth bound alone loses too much. Keep the actual second term for
one pair on ranking $v$, where $Y$ is the second leader on $v$. Let
$S_i$ be the maximum, over nonleaders through $i$ in $w$, of cumulative
$u$ mass through that name in $v$. To receive from $i$ on $v$ a name
must follow this **entire** prefix on $v$. It follows $i$ on $w$ too,
so precedes $i$ on $d$. [Receipts.lean](Receipts.lean) counts these
restrictions using finite weighted intervals.

For a prefix in $w$ of mass $h$, let $J(h)$ be the sum of $\alpha S_i$
weighted by the portions of $u_i$ taken. The last portion may be partial.
If $i$ is the last positive portion, the weighted receipts within that
prefix contribute at most $\alpha h S_i-J(h)$. Indeed each contributing
source $j$ is taken in full, has weight $z_{dj}\le u_j$, and reaches
at most $S_i-S_j$ mass there.

Use $m,E,\mathrm{cap}$ from `PrefixCheck`. For $c$ equal to 0 or $1/8$
with $\alpha\le\gamma+c$ and $17\beta+3c\le7$, put
$g=(\beta+c)/2$ and $\kappa=(1-2\beta)/6$. While the prefix stays
before the second leader of $w$ and its extent on $v$ stays before
the leader of $d$, [Eligible.lean](Eligible.lean) proves

$$
J(h)\ge mh-gh^2-E,\qquad
2\alpha S_i h\ge mh+3\kappa h^2+J(h)-E.
$$

The first estimate uses the ordering on $w,d$. The second packs the
selected intervals as late as possible on $v,d$ and uses the receipt
bound. Starting at the initial quarter of the prefix,
[Recurrence.lean](Recurrence.lean) propagates a nonpositive lower bound
for $(J(h)-mh-\kappa h^2-E)/\sqrt h$ between endpoints. This gives
$J(h)+3E\ge h(m+kh)$ with $k=\kappa-(\kappa+g)/8$.

Take the first $U$ units in $w$, where $U$ is the smaller of $b_d$ and
the mass before the second leader. This minimizes the weighted sum of
$\alpha S_i$ compared with the sources of weight $z_{di}$. After the
extent crosses the last leader of $v$, each additional unit costs at
least $\mathrm{cap}$. [Cutoff.lean](Cutoff.lean) gives the lower bound
$U\min(m+kU,\mathrm{cap}-kU)-3E$ on this sum. Counting the available
recipient mass over the whole ballot gives the other side of
`PrefixCheck`. All prefix arguments allow zero weights.

### The sharp endpoint

[Feasible.lean](Feasible.lean) assembles the inequalities. At the
rational reference $L_0=0.556317685$ the [integer certificate](../../../../certificates/randomized-metric-distortion-three-types/Verification.md)
forces the reciprocal leader order and the small box `Near`. It allows
positive pair weights. After normalizing $t+\sum x_i=1$ the total pair
weight is at most $0.00032$.

Here return to the exact $L$. Let the leader weights in decreasing order
be $x,y,z$, their frequencies $C,B,A$ and their extra pair weights
$e_2,e_1,e_0$ indexed by the omitted leader. Let $t_i$ be mean nonleader
mass following leader $i$ on rankings where it is not first. Each receipt
requires passing a second leader. [Late.lean](Late.lean),
[Leaders.lean](Leaders.lean) and [Normalize.lean](Normalize.lean)
bound the effect of pair terms using these delays. The column of $z$
bounds $t_0$. With $E=(1-x^2-y^2-z^2)/2$ the combined strict inequality
implies

$$ M < E+0.2246 e_2+0.2 e_1+0.00032(t_1+t_2). $$

[Absorb.lean](Absorb.lean) derives the reverse inequality. Compare
$C,B$ with the two-level parameters $a,b$ at $x,y,z$ using the two
other leader columns, with multipliers
$s=(y-z)/(1-x-y)$ and $r=(x-z+xs)/(1-x)$. The two-level bound on $E$
then gives

$$
(1-L(r+s))(M-E)\ge
L\big((C-r(1-C))e_2+(B-sC)e_1+r t_2+s t_1\big).
$$

The coefficient on the left is positive and the box bounds suffice
term by term. [Near.lean](Near.lean) excludes a separating vector even
at the exact threshold.

## Lower bound with exactly three orders

[LocalSign.lean](LocalSign.lean) and [Localization.lean](Localization.lean)
show that every triple beating 2.11263537 in the formula is within
0.0002 in each coordinate of $(0.210942,0.201474,0.120847)$. Subtract
a quadratic penalty with a homogeneous scaling factor and check the
resulting quintic in the kernel. The center itself gives a strict
lower bound above 2.11263537 by the following construction.

Give three leaders $X,Y,Z$ weights $x,y,z$ and give a tail $T$ mass $v$.
Set $c=1-a-b$ and $M=(1-x^2-y^2-z^2)/2$. Use these orders, with
different internal permutations of the same tail.

| Share | Order |
| --- | --- |
| $a$ | $X\ T\ Z\ Y$ |
| $b$ | $Y\ T_0\ Z\ T_1\ X$ |
| $c$ | $Z\ T\ Y\ X$ |

The first two leaders have mean preceding weight $M$. Choose
$k=(M-a(x+v)-by)/(bv)$ as the target fraction of the tail before $Z$
in the second order. This equalizes the third leader too. Set
$g=bz/v$, $F=1/2+g(1-k)$. Counting pairs gives $M=ax+by+cz+vF$.
The goal is to assign scaled ranks $u,w,s$ with respective uniform
marginals on $[0,a],[0,b],[0,c]$, satisfying

$$
u+w+s+g\,\mathbf{1}_{T_1}=F,\qquad
w\le bk\text{ on }T_0,\qquad w\ge bk\text{ on }T_1.
$$

Put $r=2F-2a+(a-b)k-c$. On $T_0$ of mass $k$, use uniforms on
$[a(1-k),a],[0,bk],[r,c]$. On $T_1$ use uniforms on $[0,a(1-k)]$
and $[bk,b]$, and a mixture of uniforms on $[0,c],[0,r]$ with weights
$p,1-p$ satisfying $(1-k)(1-p)(c-r)=kr$. [Parameters.lean](Parameters.lean)
checks all interval conditions. [Layout.lean](Layout.lean) proves the
needed inequality for continuous tests.

The [mixing argument](Mix.lean) proves the required special case of
[Wang and Wang, Joint Mixability, Theorem 3.2](https://www.math.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf).
After translation, maximize the sum of test averages over lengths with
fixed sum of means, allowing the mixture on any one axis. The chord
joining the two averages on the mixed axis bounds the prefix averages
on the other axes. Subtract these prefixes. The two remaining terminal
intervals and the shorter uniform component satisfy the triangle
inequalities, so the [three-uniform construction](Triangle.lean) applies.
See [Maximum.lean](Maximum.lean) and [Chord.lean](Chord.lean).

[Sample.lean](Sample.lean), [Ramp.lean](Ramp.lean) and [Mesh.lean](Mesh.lean)
pass to finitely many sites. Approximate strict prefix indicators from
below by continuous ramps and separate the finite list of event patterns.
For every $\varepsilon>0$ this gives early mass at least $k$ and, for
**every** tail name $j$, normalized mass strictly earlier in the first
coordinate at least $u_j/a-2\varepsilon$. The other two coordinates
have the same guarantee. Break ties to make strict lists, respecting
the split at $Z$. Thus each leader column is at least $M$ and every tail
column is at least $M-2v\varepsilon$. See [ThreeLists.lean](ThreeLists.lean),
[Tally.lean](Tally.lean) and [Force.lean](Force.lean).

Finally [Witness.lean](Witness.lean) uses the [strict singleton metrics](../SingletonWitness.lean).
A strict separation at real shares survives finite voter replication.
The support can only shrink, and factor 2 covers any replication
using fewer than three rankings. Letting the mesh error tend to zero
gives [`necessary`](Lower.lean).
