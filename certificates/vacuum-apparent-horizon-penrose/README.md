# Polynomial tubes for a vacuum apparent horizon

This is the finite part of a mixed proof. The mathematical statement is
[`VacuumIntervalCertificate`](../../TruthMines/Results/VacuumApparentHorizonPenrose/IntervalQueries.lean).
It asks for two finite chains of polynomials satisfying local tests.
It does **not** assume an enclosure of the unknown solution, the existence
of a MOTS, outermostness, or an ADM mass comparison. The Lean deduction
from this premise is in [`Main.lean`](../../TruthMines/Results/VacuumApparentHorizonPenrose/Main.lean).
No proof term for the premise is supplied to the Lean kernel.

Run the full family from the repository root with

```sh
python3 -E -B -O tools/verify_certificates.py certificates/vacuum-apparent-horizon-penrose --tier all
```

The manifest checks two positive replays and three genuinely invalid changes.
The first replay uses Arb via the repository's pinned `python-flint`. The
second uses `--dyadic` and just the Python standard library. The tools share
the same equations and tests, with different arithmetic and typically
different subdivisions. Each constructs its own witness. No external data
file, binary, optimization log or decimal output is taken on trust. The
pinned source files contain all constants needed for deterministic replay.

The negative checks change the first component's final error radius to its
initial radius, lower the outer entry cap to $96/250$, or displace the seed
by $10^{-4}$ while retaining its derivatives. The checks must fail at the
affine face inequality, the mass test and the graph residual respectively.
The success of both positive computations is required independently.

## What is checked

See [`PolynomialEnclosure.lean`](../../TruthMines/Results/VacuumApparentHorizonPenrose/PolynomialEnclosure.lean)
for `Segment.Valid`, `Reaches` and `Covered`. The numeric obligations concern
the explicit field $F$ in `axRawRHS`. The [package description](../../TruthMines/Results/VacuumApparentHorizonPenrose/README.md)
gives the full equations. The five coordinates, in order, are $r,p,d,q,B$.
In `ode`, `s`, `j` and `a` implement `axSCtrl`, `axJ0` and `axA0`. In
particular $(4B^2-S^2-1)/4=-a_2-1/2$. No clamped trajectory is evaluated.

Write $x$ and $b$ for the exact starting and ending proper-distance coordinates,
$h=b-x$ for the **signed** step, and $t=x+hs$ for $0\le s\le1$. All endpoints
are signed integers divided by $10^6$. The degree-nine polynomials $P_i$
have exact dyadic coefficients. Their truncated formal ODE recurrence in
`propose` is only a way to find candidates. The remaining functions would
accept any polynomials satisfying the tests.

1. **Links.** Start with a box containing $(3/20,0,5,15,-1/2)$. From a
   previous enclosing box $Y$, choose exact upper endpoints $A_i$ strictly
   larger than $|Y_i-P_i(0)|$. This is tested in `step`. Return an enclosing
   box for $P_i(1)+[-B_i,B_i]$ using the sum of the coefficients. Its entire
   contents must fit the next initial open box. Here $B_i$ denotes a width,
   distinct from the fifth state variable $B$.
2. **Defect.** Bound $|hF_i(t,P(s))-P_i'(s)|$ by $R_i$ as explained below.
3. **Jacobian.** Enclose $P_i([0,1])+[-W_i,W_i]$ and the full step in time.
   The coordinate intervals must satisfy $r\ge7/50$ and
   $(|p|,|d|,|q|,|B|)\le(4,15,30,10)$. First-order jets with the five unit
   directions enclose each column of $J=hD_yF$. The real derivative exists
   by smoothness of the cutoff and positivity of $r$. Set $D_i$ to an upper
   bound for $J_{ii}$ and $L_{ij}$ to upper bounds for $|J_{ij}|$ off the
   diagonal. These bounds give `rowBounds` on the whole box. Keeping the
   diagonal signed allows a contracting component to shrink.
4. **Faces.** Put $U_i=R_i+\sum_{j\ne i}L_{ij}W_j$. Check
   $0<A_i,B_i\le W_i$ and both strict inequalities
   $$D_i A_i+U_i < B_i-A_i,\qquad D_i B_i+U_i < B_i-A_i.$$
   The trial value for $B_i$ is the larger of $A_i+D_iA_i+U_i$ and
   $(A_i+U_i)/(1-D_i)$ plus padding. The checks in `widths` re-evaluate the
   inequalities with the chosen exact values. If a box is enlarged, the
   Jacobian and both inequalities are recomputed.
5. **Queries.** Verify `coreBox` and `queries` for every time and every
   displacement of absolute value at most $A_i+(B_i-A_i)s$. Full-interval
   tests may instead use $W_i$. End tests use the final box. See below for
   the graph and core tests.

The two chains go from $0$ to $-3$ and $7/2$. `move` checks adjacency and
bisects rejected proposals into two closed pieces sharing a common endpoint.
Neither a failure to refine nor an indeterminate comparison can authorize an
unchecked segment. The final position is checked in each direction.
[`IntervalComparison.lean`](../../TruthMines/Results/VacuumApparentHorizonPenrose/IntervalComparison.lean)
and `PolynomialEnclosure.lean` prove the mean-value row estimate and the
first-contact argument for these affine error bounds. At first contact the
core bounds make the actual clamped derivative agree with $F$. This is what
allows the computed boxes to control the globally defined solution.

## The defect and the smooth transitions

Coefficients of a jet are divided derivatives. `shifted` computes
$\sum_{j=k}^9 {j\choose k}c_j s^{j-k}$ on the full unit interval, so its
$k$th component encloses the coefficient of $z^k$ in $P(s+z)$. With the
cutoff choices below, use the same expression $H(s)=hF(x+hs,P(s))$ at
zero and on the step. Let $H_j(0)$ be the coefficient at zero and $H_9(I)$
enclose every ninth divided derivative on the step. Taylor's theorem yields

$$R_i=\sum_{j=0}^{8}|H_{i,j}(0)-(j+1)c_{i,j+1}|+
                 \sup |H_{i,9}(I)|.$$

The verifier rounds this expression upward. It uses no assumption that the
input coefficients solve an ODE. In particular the ninth-order remainder
is a bound for the composed field on the polynomial, without an unknown
solution derivative.

`Real.smoothTransition` is zero for $t\le0$, one for $t\ge1$, and otherwise
$\tau(t)=E(t)/(E(t)+E(1-t))$ where $E(t)=\exp(-1/t)$ on $t>0$.
`regime` classifies the **whole** range of each argument. In the analytic
regime all interval denominators must stay positive. An unresolved branch
is bisected. At $0<t\le1/50$ let $u=1/t$. Then

$$0\le\tau(t)\le e^{2-u}\le e^{-48},\qquad
 \tau'(t)=\tau(t)(1-\tau(t))(u^2+(1-t)^{-2})
       \le 2504 e^{-48}.$$

Indeed $1/(1-t)\le 2$ and $u^2e^{-u}$ decreases for $u\ge50$. These bounds
extend to the constant half-line. Reflection gives the bounds for
$1-\tau(t)$ and its slope at $t\ge49/50$. The verifier checks
$e^{-48}<10^{-20}$ and $2504 e^{-48}<10^{-16}$.

For the defect fix *one evaluation point* $s_*$ and freeze each collar
cutoff at its actual value there. The resulting function agrees with the
desired field at $s_*$. Taylor's theorem applies to this smooth function
with **constant parameters** on the entire step. Both jet evaluations use
the full value intervals for those parameters, so the same bound holds for
every $s_*$. No bound on high derivatives of a cutoff crossing zero is
needed. In contrast, the state Jacobian is a derivative of the actual
field. Its collar jet uses the slope interval times the derivative of the
argument. This distinction is implemented in `cutoff`.

## Core and graph queries

The core tests are in `step`, `tube_checks` and `endpoint`. For both tail
entries, set $\sigma=1$ on the outer side and $\sigma=-1$ on the inner side.
The tested inequalities are exactly those of `CoreQueries` after replacing
a squared absolute bound by its positive square root. Both sides require

$$0.9<\sigma p<1,\quad -2.95<\sigma B<-2.25,\quad |r^4d|<0.001.$$

| Entry | Lower bound for $r$ | Upper bound for $\lvert r^3q\rvert$ | Upper bound for $2M+10^{-4}/r$ |
| --- | ---: | ---: | ---: |
| $\rho=-3$ | 2.3 | 1 | 0.4 |
| $\rho=7/2$ | 4.5 | 11 | 0.38551 |

Here $2M=r(1-p^2+r^2(q+d/3)^2/4)$. Each row tests the corrected value on
the **entire terminal box**, not a limit at infinity. The limits are handled
in Lean. On $[-0.4,3.5]$ the lower bound on $2p/r+q+\min(0,d)$ is $1/50$.
On $[-0.40962,-0.4082]$ the lower bound on $r$ is $0.39655$. Tests on a
closed interval are triggered by every segment touching it, on both sides
of a common endpoint.

The graph functions are written in the form of `localTrace` and `localRhs` in
`IntervalQueries.lean`. In the collar $[-0.411,-0.4]$ the checker establishes
$B>39/20$, so $S=36/25-14B/5$. The Lean bridge proves equality with the
original expression, including in a neighborhood needed for differentiation
in $\rho$. Let $G$ denote `localRhs`. The tests for `GraphQueries` are as
follows.

* For each intersecting interval the list `profile` stores $(a,b,c,W)$ in
  **inward** order of traversal with $a<b$ in millionths. The segment goes
  from $b$ to $a$. Thus `local_state` evaluates $P(s)+[-W,W]$ at
  $s=(b-10^6\rho)/(b-a)$. The list is checked for gaps and for coverage
  of both collar endpoints.
* `graph_bounds` clips the segments to the collar and separately covers
  the closed portion ending at $-0.407$ if needed. It divides each clipped
  interval into 32 pieces and $[-9/8,9/8]$ into 32 pieces. Each check
  includes the whole range $|v|\le1/250$. The base radius and the argument
  $1+(1-u^2)v^2/r^2$ of the square root and denominator are positive.
  These open conditions guarantee differentiability. One jet places
  $F(\rho,y)$ in the state derivative, giving $D_y G(y,u,v)[F(\rho,y)]$.
  A second holds the state fixed and gives $\partial_v G$. The trace and
  radial derivative are positive throughout the collar. On the smaller
  band $[-0.411,-0.407]$ the radial derivative differs from 1 by at most
  $3/20$ and $|\partial_v G|\le17/100$.
* `profile_error` uses 1024 closed cells covering $[0,9/8]$. Write $f_0$,
  $v_0$ and $L_0$ for `seedF`, `seedV` and `seedL`. For a cell $I$ and any
  segment that could contain $f_0(u)$, fix any error vector $e$ with
  $|e_i|\le W_i$. Define
  $$D_e(u)=G(P(s(f_0(u)))+e,u,v_0(u))-L_0(u).$$
  A first-order jet on $I$ encloses $D_e'$ with **constant** $e$. For the
  chosen midpoint $c$, the bound $D_e(c)+(I-c)D_e'(I)$ covers every
  $D_e(u)$ by the mean value theorem. The cell endpoints are dyadic.
  Both evaluations use the full error box. For each queried state choose
  its actual displacement as $e$, with no derivative assumption on the
  displacement of the true trajectory. If the seed leaves the segment on
  part of $I$, this formula just evaluates the polynomial extension there,
  still checking positive denominators. Pairs are skipped only on proven
  disjointness. The resulting absolute bound is at most $1/1500000$.

These inclusions give `Segment.Valid.query` for free box variables. The
two induction proofs `Reaches.sound` and `Covered.sound`, followed by
`VacuumIntervalCertificate.sound`, supply all the statements about the
actual trajectory. In particular, no comparison of a numerical sample
with a claimed MOTS substitutes for solving the boundary value problem.

## Arithmetic and trust boundary

The Arb path uses 160-bit real balls and jets up to order nine. Upper
endpoints and midpoints used as exact data are dyadics. Each strict test
requires separation of the enclosing balls. The other path, in `dyadic.py`,
represents endpoints as integer multiples of $2^{-192}$. It converts only
integers and rational strings, rounds lower endpoints down and upper
endpoints up, and refuses inversion of any interval meeting zero. Products
use all four endpoints. Square roots use the integer square root of the
scaled radicand with one extra unit on the upper side.

For $e^{-p}$, $p\ge192$ gives the interval $[0,2^{-192}]$ since $e>2$.
For smaller $p\ge0$ reduce by powers of two to $x\in[0,1/8]$. Evaluate
the degree-40 Taylor polynomial for $e^{-x}$ by interval Horner arithmetic,
add one unit of error in each direction, then square back. The file checks
$2^{192}\le 8^{41}41!$, which suffices by Taylor's remainder theorem since
$e^{-x}\le1$. The endpoint order follows monotonicity of the exponential.
For jets use the convolution product, solve the reciprocal coefficients
from $ab=1$, and use $b'=a'b$ for $b=\exp(a)$. Square roots of jets are
only needed at first order, with strictly positive constant term.

Lean checks the geometric and analytic reduction and the propagation of
the bounds. The executable obligations rely on the translations of the
explicit formulas, the interval arithmetic and jet algorithms, the elementary
Taylor and mean value estimates above, Python and its runtime. Running with
two arithmetic backends helps detect arithmetic errors. Both paths share
the same high-level translation and subdivision logic, which remain subject
to review. To guard against formula-translation slips across `axRawRHS`,
`localRhs`, `localTrace` and `seed`, `spot_check_rational_points()` in
`verify.py` and the matching kernel-checked `example` at the end of
`IntervalQueries.lean` evaluate both implementations at exact rational points
spanning the central, outer-tail and inner graph-collar regimes:

| Expression | Rational evaluation point | Exact value (Lean kernel & `verify.py`) |
| --- | --- | --- |
| `axRawRHS` / `ode` | $\rho=0$, $y=(3/20,0,5,15,-1/2)$ | $(0,\,215/24,\,-50,\,50/3,\,-5)$ |
| `axRawRHS` / `ode` | $\rho=1$, $y=(2,1/2,1,3,-5/2)$ | $(1/2,\,-484669/10000,\,-16929/5000,\,-837/125,\,-27579/10000)$ |
| `axRawRHS` / `ode` | $\rho=-2/5$, $y=(2/5,-1/2,2,4,5/2)$ | $(-1/2,\,-1235349/50000,\,16929/500,\,27909/500,\,-27579/2000)$ |
| `localRhs`, `localTrace` / `graph` | $y=(2/5,-1/2,2,4,5/2)$, $u=4/5$, $v=1/2$ | $(-5816851/2500000,\,-4535601/781250)$ |
| `(seedF, seedV, seedL)` / `seed` | $u=1/2$ | $(-26149543541/64000000000,\,-21316651/16000000000,\,-20348671/32000000000)$ |

The printed values are diagnostics. The decision uses the interval
inequalities and never compares rounded display strings.
