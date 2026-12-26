# A two-stage converse for the binary adder

For two sets of binary words of length $n$ whose coordinatewise integer
sums are all distinct, the main result is

$$
\ln(|A||B|) \le 1.025793168\, n.
$$

[Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves this for arbitrary nonempty finite
message types and also proves that the zero-error sum capacity is at most
**1.479906718 bits per use**. The latter uses the supremum of finite rates
from [IntegerAdder](../IntegerAdder/Statement.lean) with zero interior
symbols. The previous upper bound I found is 1.480063425539 in
[Yu, Theorem 1.2](https://arxiv.org/pdf/2609.33625#page=2). The exact
capacity remains open.

Yu's converse tracks the disagreement frequency in a sequence of
projections. Here we retain the **signed** disagreement as well. A
partition sum with a separate real field in each coordinate controls the
cost of a common bias after reflection. This supplies a second estimate
on every rectangle of a shorter trajectory. All estimates below use
natural logarithms.

## One path

For a message pair $z$ with words $X,Y$, write

$$
G(z)=\sum_i [X_i\ne Y_i],\qquad
F(z)=\sum_i(2b_i(X_i-Y_i)-b_i^2),\qquad
S(t)=\sum_z e^{tG(z)+w(t)F(z)}.
$$

The fields $b_i$ are arbitrary fixed real numbers. We aim for
$\ln S(t)\le nA(t)$. The proof uses a bound

$$
\ln S(t)\le n a(t)+D(t)(\ln S)'(t),\qquad D(t)\ge0.
$$

If $A\ge a+D A'$ and the required estimate holds at the right endpoint,
then $\phi=\ln S-nA$ satisfies $\phi\le D\phi'$ and cannot have a positive
maximum. This works even if the maximum is at the left endpoint.
[Comparison.lean](Comparison.lean) implements the argument in a rescaled
variable $x$ with $p=1-e^{-t}$ affine in $x$.

### What the independent inputs need to satisfy

Fix $t$ and put $r=w-Dw'$. Suppose that for **any** decodable pair of
codebooks on **any** set of coordinates, any fields and any independent
law on the input messages, there is a real score $H$ such that

$$
\mathbb E H\ge\mathbb E[rF-\lambda G],\qquad
\sum_z e^{H(z)}\le \prod_i e^{B+(r^2/C-r)b_i^2}.
$$

This is the predicate `Line` in [Binary.lean](Binary.lean).
Independence is between users. Neither user needs independent letters.

For the first path, on one coordinate let $g=\Pr(X_i\ne Y_i)$,
$d=\mathbb E(X_i-Y_i)$ and $y=1-\mathbb E(X_i+Y_i)$. Independence gives
$y^2=1-2g+d^2$. Define

$$
u(y)=\sum_{j=0}^5\frac{y^{2j+1}}{2j+1},\qquad
P(s)=\sum_{j=0}^5\frac{s^{j+1}}{(j+1)(2j+1)}.
$$

[Tangent.lean](Tangent.lean) proves
$2u(y)y-2\ln\cosh u(y)\ge P(y^2)\ge C y^2-K$
where $C=P'(R)$ and $K=RC-P(R)$ for $R\ge0$. For the first inequality,
differentiate $(1-y)e^{2u(y)}/(1+y)$ to show $\tanh u(y)\le y$ for
$y\ge0$, then differentiate the desired difference. The second follows
by expanding the tangent remainder.

The three log probabilities proportional to $(e^{2u},2,e^{-2u})$
have expectation at least
$C(1-2g+d^2)-K-2\ln2+g\ln2$.
Take $B=2\ln2-C+K$, $\lambda=2C-\ln2$, with upward rounding of
both constants. Add $B+(r^2/C-r)b_i^2$ to each log probability and
complete the square in $d$. This gives the required mean. The
exponential bound follows by summing over all possible outputs using
injectivity. See [Scores.lean](Scores.lean).

### Mark expansion and scalar budget

Let $\beta=e^t-1$. Expand $e^{tG}$ by marking any subset of the
disagreements, with factor $\beta$ at each mark, and recording its
orientation. The total joint weight of pattern $m$ and pair $z$ is

$$
J(m,z)=[z\text{ matches }m]\ \beta^{|m|}e^{wF(z)}.
$$

Its marginal at $z$ is the summand in $S$, and the weighted mean number
of marks given $z$ is $pG(z)$. Given a pattern of positive mass, the
two messages are independent since the orientations impose separate
restrictions and the field weight factors. Deleting the marked coordinates
preserves injectivity on this rectangle.

Use the independent score on the free coordinates, add
$rF_{\rm fixed}-\nu |m|$ and subtract $wF$ to obtain a score $H_m$. Its conditional
mean is at least that of $(r-w)F-\lambda G+(\lambda-\nu)|m|$.
The bound on $\sum_z J(m,z)e^{H_m(z)}$ factors over coordinates with
the following entries for a field $b$.

| Mark | Factor |
| --- | --- |
| Absent | $e^{B+(r^2/C-r)b^2}$ |
| Signed disagreement $\pm 1$ | $\beta e^{r(\pm2b-b^2)-\nu}$ |

Choose $q=(1-R)/2$, $2e^{-\nu}\le e^B q$,
$D=(1-p)\lambda+p\nu$ and $a=B+\ln(1+\beta q)$.
The entries sum to at most $e^a$ provided

$$
e^{r^2 b^2/C}+\beta q\cosh(2rb)\le (1+\beta q)e^{rb^2}.
$$

[Budget.lean](Budget.lean) proves this for $1\le C\le3/2$ and
$0\le r\le C(1+\beta q)/(1+2\beta q C)$. It uses
$\cosh v\le e^s(1+v^2/2-s)$ for $v^2/6\le s\le v^2/2$,
at $s=r^2 b^2/C$, and $1+u\le e^u$.

Summing over marks gives $\sum J e^{H_m}\le e^{na}$. Jensen's
inequality for $J/S$ bounds the mean score by $na-\ln S$.
The conditional mean estimate bounds it below by the tilted mean of
$(r-w)F-DG$, exactly $-D(\ln S)'$. This proves the differential
estimate in [Estimate.lean](Estimate.lean).

## Joining the paths

Write $V=A-t$. For the first path take $p$ from $0.11$ to $0.565$.
At its right endpoint $w=0$, so $S\le(2+e^t)^n$ by injectivity.
[First.lean](First.lean) proves the bound at the left endpoint with

$$
t_0=-\ln(0.89),\quad w_0=0.356199960,\quad V_0=0.967651779.
$$

For the second path take $p$ from zero to $0.11$, with $w=r=0$.
Its terminal estimate follows from the first with all fields zero.
To obtain the independent score, complement the second word. Equal
sums in this new pair would give equal sums for the original pair by
swapping the second messages. Apply the first estimate in this orientation
with each field equal to the expected signed disagreement there, namely
$-y$. Use the exponent of the summand as score after subtracting
$n(t_0+w_0)$. Its exponential sum is bounded by $e^{n(V_0-w_0)}$, and
its mean per coordinate is

$$
-t_0 g+w_0(y^2-1)\ \ge\ -(t_0+2w_0)g.
$$

Thus we can use $B=V_0-w_0$ and an upper bound on $\lambda=t_0+2w_0$.
See [Reflection.lean](Reflection.lean). Propagation now reaches $p=0$,
where $S=|A||B|$.

## Exact checks

[Trajectories.lean](Trajectories.lean) gives rational polynomials for
$V,w,R$ on each rescaled interval $0\le x\le1$.
[Controls.lean](Controls.lean) translates polynomial signs into the required
bounds, including $A\ge a+DA'$ and the upper bound on $r$. Logarithms
are enclosed using [Logarithms.lean](Logarithms.lean).
[Polynomial.lean](Polynomial.lean) proves that nonnegative coefficients
after substituting $x=z/(1+z)$ and clearing denominators suffice for a
nonnegative polynomial on the whole interval, including the endpoint by
continuity. [Certificate.lean](Certificate.lean) checks the integer
coefficients by kernel reduction. No numerical optimizer or floating
point evaluation is used in verification.
