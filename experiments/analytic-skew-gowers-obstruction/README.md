# Gowers uniformity does not control analytic skew-rotation orbits

Write `e(t) = exp(2πit)`. There is a fixed real-analytic, distal, zero-entropy skew rotation
on the two-torus,
$$
T(x,y)=(x+\alpha,y+h(x)),
\qquad v(n)=e\bigl(\operatorname{pr}_2 T^n(0,0)\bigr),
$$
with the following properties.

1. For every $0<\theta<1$ there is a sequence $w(n)\in\{-1,1\}$ such that for every
   fixed integer $s\ge2$,
   $$
   \sup_{X^\theta\le H\le X}\|w\|_{U^s((X,X+H])}
      \ll_{\theta,s} X^{-\theta/2^{s+2}}.
   $$
   Along a sequence of windows $I_j=(X_j,X_j+\lceil X_j^\theta\rceil]$,
   $\mathbb E_{I_j}wv\to 1/2$.
2. There is also a sign sequence $w$ with $\|w\|_{U^s([1,N])}\ll_s N^{-1/2^{s+2}}$
   for every fixed $s\ge2$. For this weight the averages
   $N^{-1}\sum_{n=1}^N w(n) e(\operatorname{pr}_2 T^n z)$ diverge on a
   dense $G_\delta$ subset of the two-torus containing the forward orbit
   of $(0,0)$.
   They converge to zero almost everywhere for every invariant probability
   measure.
3. On the windows in part 1, let $d\ge0$ be fixed and $s=\max(2,d+1)$.
   Every sum $p(n)=\sum_\ell c_\ell e(P_\ell(n))$ of real polynomial phases of
   degree at most $d$ with summable coefficients satisfying
   $\mathbb E_{I_j}|p-v|\le 1/2$ has
   $\sum_\ell |c_\ell|\gg_{\theta,d}|I_j|^{1/2^{s+2}}$.

All interval endpoints are integers unless specified otherwise. The signs in the
theorem are constructed without any multiplicativity assumption. The result
separates growing-window Gowers uniformity at every fixed order from
disjointness for a single analytic, distal system.

## Interval norms

For an interval $I$ of $H$ integers, let $C_s(I)$ count all integer tuples
$(n,h_1,\dots,h_s)$ with $n+\omega\cdot h\in I$ for every
$\omega\in\{0,1\}^s$. Use the normalization
$$
\|f\|_{U^s(I)}^{2^s}=\frac1{C_s(I)}
\sum_{n,h:\,n+\omega\cdot h\in I\;\forall\omega}
\prod_\omega \mathcal C^{|\omega|} f(n+\omega\cdot h),
$$
where $\mathcal C$ denotes conjugation. This is the usual cyclic-group norm
of the zero extension divided by the corresponding norm of $1_I$.
Indeed, embed the translated interval in a cyclic group of order $4H+1$.
Every parallel edge in a surviving cyclic cube corresponds to an integer
difference in $[-H+1,H-1]$ with the same residue, so the parallel differences
are equal and the cube lifts uniquely. The upper bound on the cube count
follows by choosing $n\in I$ and $|h_i|<H$. Restricting $n$ to the lower half
of $I$ and the nonnegative $h_i$ to at most $\lfloor H/(4s)\rfloor$ gives the
matching lower bound $C_s(I)\asymp_s H^{s+1}$ (with $H=1$ immediate).

We use the triangle inequality, conjugation invariance, and
$\|f\|_{U^s(I)}\le\|f\|_\infty$. Monotonicity of the cyclic-group norms from
$U^1$ up, applied to the zero extension, gives
$|\mathbb E_I f|\le 5\|f\|_{U^s(I)}$. A twist by $e(P)$ of degree less than $s$
leaves the norm unchanged, since its signed exponent sum on each integer cube
vanishes. A function supported on an interval $J$ contained in both $I$ and
$I'$ has the same cube numerator in the two ambient intervals. Only the
normalization changes.

## The skew rotation and its resonances

Take $\alpha=[0;16,a_2,\ldots]$ with convergent denominators $q_0=1$, $q_1=16$
and $a_{j+1}=\lceil 2^{q_j}/q_j\rceil$. Then
$q_{j+1}=a_{j+1}q_j+q_{j-1}\sim 2^{q_j}$. Set
$$
b_j=2^{-q_j/2},\qquad h(x)=\sum_{j\ge1}b_j\cos(2\pi q_j x).
$$
The series converges normally in the strip $|\operatorname{Im}x|<\log 2/(4\pi)$.
Points with distinct base coordinates stay separated by the base rotation.
Points in the same fiber retain their fiber distance. This proves distality.
For the entropy, partition the torus into rectangles of horizontal width at
most $\varepsilon/[2m(1+\operatorname{Lip}h)]$ and vertical width at most
$\varepsilon/2$. Each rectangle has orbit diameter at most $\varepsilon$
over the first $m$ iterates, by the Lipschitz bound on the cocycle sums.
The number of rectangles is $O_h(m\varepsilon^{-2})$.

Let $p_j/q_j$ be the convergents, $\delta_j=q_j\alpha-p_j$, and
$R_j=|\delta_j|^{-1}$. The convergent error bounds give
$q_{j+1}<R_j<q_{j+1}+q_j$. Summing the geometric series gives
$$
v(n)=e\Bigl(\sum_i B_i(n)\Bigr),
\qquad B_i(n)=b_i\operatorname{Re}\frac{e(n\delta_i)-1}{e(\delta_i)-1}.
$$
Write $B_j(t)=W_j(t)-W_j(0)$, where
$$
W_j(t)=A_j\cos(\phi_j+2\pi\delta_j t),
\quad A_j=\frac{b_j}{|e(\delta_j)-1|}\asymp R_j^{1/2},
\quad \phi_j=\arg\frac1{e(\delta_j)-1}.
$$

Fix $c=1/1000$. For part 1 choose an integer
$X_j=(cR_j)^{1/\theta}+O(R_j)$ at or to the right of $(cR_j)^{1/\theta}$ such
that $\phi_j+2\pi\delta_j X_j$ is within $2\pi/R_j$ of $\pi/4$ modulo $2\pi$.
A real interval of length $R_j$ contains a full turn, and rounding up moves
the argument by at most $2\pi/R_j$. Put $H_j=\lceil X_j^\theta\rceil\sim cR_j$.
For part 2 use the same full-turn rule to choose $R_j\le X_j\le 2R_j+2$ and
put $H_j=\lfloor cR_j\rfloor$. In either case, discard finitely many $j$ so that
$H_j>0$ and the argument, on a single lift, is in $[\pi/6,\pi/3]$ throughout
$[X_j,X_j+H_j+j+1]$, since $j/R_j\to0$. On this real interval each derivative $W_j^{(m)}$
has constant sign and magnitude comparable to $A_j H_j^{-m}$, with
constants depending on $m$. The intervals $I_j=(X_j,X_j+H_j]$ are disjoint
and successive starts and lengths have ratios tending to infinity.

## Uniformity throughout each resonant window

For every subinterval $J\subset I_j$, every nonzero integer $k$, and
every integer $s\ge2$, we prove
$$
\|1_J v^k\|_{U^s(I_j)}\ll_{\theta,k,s} H_j^{-1/2^{s+2}}. \tag{1}
$$
In the prefix construction the constant needs only $k$ and $s$.

First write $H=H_j$ and consider $1_J e(kW_j)$. Cubes with a zero shift
number $O_s(H^s)$. For any other shift vector, the allowed base points form
an integer interval. Put $g(t)=k\Delta_{h_1}\cdots\Delta_{h_s}W_j(t)$,
where $\Delta_h F(t)=F(t+h)-F(t)$. The sign relating $g$ to the signed
cube exponent depends only on $s$ and does not affect the estimate. For
$t$ in the real span of the allowed base points,
$$
g'(t)=k\Bigl(\prod_i h_i\Bigr)
\int_{[0,1]^s} W_j^{(s+1)}(t+u\cdot h)\,du .
$$
All integral arguments are between the extreme cube vertices. The analogous
formula for $g''$ shows that $g'$ is monotone. Its absolute value is comparable
to $|k|A_jH^{-s-1}\prod_i |h_i|$ and at most $O_{k,s}(A_j/H)<1/2$
for sufficiently large $j$.

For such a phase with $|g'|\ge a>0$, the sum of $e(g(n))$ on its integer
interval is $O(a^{-1})$. To see this, set $d_n=g(n+1)-g(n)$ between consecutive
points. The $d_n$ are monotone, have constant sign, and $a\le |d_n|<1/2$.
Summation by parts using
$e(g(n))=(e(g(n+1))-e(g(n)))/(e(d_n)-1)$ proves the bound. In fact
$1/(e(d)-1)=-1/2-(i/2)\cot(\pi d)$ has size and total variation
$O(a^{-1})$ along these increments. A singleton contributes at most one.

Summing over nonzero shift vectors using $\sum_{m=1}^H m^{-1}\ll\log(2H)$
and then dividing by $C_s(I_j)$ gives
$$
\|1_J e(kW_j)\|_{U^s(I_j)}^{2^s}
\ll_{k,s} H^{-1}+A_j^{-1}(\log(2H))^s. \tag{2}
$$

For each $i<j$, $e(kB_i(n))=G_{i,k}(n\delta_i)$ where
$G_{i,k}(u)=e(kb_i\operatorname{Re}[(e(u)-1)/(e(\delta_i)-1)])$.
Its Fourier coefficients have sum of absolute values $O(1+|k|A_i)$,
by Cauchy–Schwarz with weights $1+\ell^2$ and Parseval for $G_{i,k}$ and
its derivative. The products of the Fourier series give linear phases in $n$
with total absolute coefficient sum at most
$$
\exp\bigl(O_k(j+\textstyle\sum_{i<j}q_i)\bigr)=H^{o(1)} .
$$
Here $\log H\asymp q_j$ and $q_j$ grows exponentially in $q_{j-1}$.
The triangle inequality and the linear twist invariance combine this loss
with (2). The remaining terms satisfy
$|\sum_{i>j}B_i(n)|\le (X_j+H_j+j)\sum_{i>j}b_i$ for integer
$n\in[X_j,X_j+H_j+j]$. The prefactor is polynomially bounded in $H$.
Since $q_{j+1}\asymp H$ and the $q_i$ are distinct integers, the geometric
tail makes the estimate smaller than every power $H^{-D}$.
The bound $A_j\asymp H^{1/2}$ in (2) now gives
$H^{-1/2^{s+1}+o(1)}$ for the norm, which implies (1). The argument also proves (1) with
$v(n+a)$ in place of $v(n)$ uniformly for integers $0\le a\le j$,
using the extended real interval for the derivative and tail estimates.
The factors from the older frequencies are linear phases in $n+a$,
so their absolute Fourier coefficient sums are unchanged.

Taking $J=I_j$, $k=-1$, and $s=\max(2,d+1)$ in (1), and using the mean
bound after twisting by $e(P)$, gives
$|\mathbb E_{I_j}\overline v e(P)|\ll_{\theta,d}H_j^{-1/2^{s+2}}$
uniformly for degree at most $d$. An approximation in part 3 has
$|\mathbb E_{I_j}\overline v p|\ge 1/2$. Absolute summability therefore
gives part 3.

## From resonances to one sign sequence

Put $\eta_s=1/2^{s+2}$. For the short-window construction define $m(n)$
to be $\operatorname{Re}v(n)$ on the chosen $I_j$ and zero elsewhere.
On each $I_j$,
$$
\mathbb E_{I_j}m v
=\tfrac12(1+\mathbb E_{I_j}v^2)\longrightarrow \tfrac12
$$
by (1) with $k=2$. For the short-window construction, any sufficiently late
interval $I=(X,X+H]$ with $X^\theta\le H\le X$ intersects at most one $I_j$.
Indeed, when $I_j$ intersects $I$, their starts differ by at most a factor
of two for large $j$, since $H_j=o(X_j)$, and the start ratios tend to
infinity. In that case $H_j\asymp X^\theta$ and $H\gg H_j$. Use (1)
for $k=1,-1$ on $J=I\cap I_j$ and transfer the cube numerator to $I$.
This gives $\|m\|_{U^s(I)}\ll_{\theta,s}X^{-\theta\eta_s}$.

For the prefix construction define $m(n)=\operatorname{Re}v(n+a_j)$ on
$I_j$ and zero elsewhere, where $a_j$ is the exponent of $2$ in $j$.
Each nonnegative integer occurs infinitely often and $a_j\le j$.
Apply (1) for the translated $v$ and transfer cube numerators on the pieces
$I_j\cap[1,N]$. The triangle inequality gives
$$
\|m\|_{U^s([1,N])}
\ll_s N^{-(s+1)/2^s}
\sum_{j:X_j<N} H_j^{(s+1)/2^s-\eta_s}
\ll_s N^{-\eta_s}.
$$
The lengths grow at least geometrically after finitely many terms, and
$H_j\ll N$ when $X_j<N$. For $N_j=X_j+H_j$,
$\liminf_j H_j/N_j\ge c/(2+c)$ and the total length of the previous support
is $o(H_j)$. For every fixed nonnegative integer $a$ we have
$$
\liminf_{j:\,a_j=a}\operatorname{Re}
   \mathbb E_{[1,N_j]} m(n)v(n+a)\ge c/10.
$$
The current block contributes $(H_j/N_j)(1+o(1))/2$ in real part and the
earlier blocks contribute $o(1)$. At the gaps, with $N=X_j$, we have
$\mathbb E_{[1,X_j]}mv(\cdot+a)\to0$ since the earlier support has length
$o(X_j)$.

Now take independent signs $w(n)$ with means $m(n)$ and let $\xi=w-m$.
On an interval $I$ of length $H$, the nonnegative statistic
$Q=\|\xi\|_{U^s(I)}^{2^s}$ has expectation $O_s(H^{-1})$. A cube with
distinct vertices has expectation zero by independence and centering.
A prescribed equality between two distinct vertex positions determines
one shift from the remaining shifts, leaving $O_s(H^s)$ such cubes.
Changing one sign changes $Q$ by $O_s(H^{-1})$, since a specified vertex
belongs to $O_s(H^s)$ cubes and each product has absolute value at most
$2^{2^s}$. By bounded differences, for large $H$,
$$
\mathbb P(Q>H^{-1/4})\le \exp(-c_s H^{1/2})
$$
for some $c_s>0$. This follows by revealing the signs in order and applying
Hoeffding's exponential bound to the conditional expectation martingale,
whose conditional ranges have lengths $O_s(H^{-1})$.

There are at most $X$ allowed lengths for each short-interval start $X$,
and $H\ge X^\theta$. The displayed bounds are summable over these intervals,
and separately over the prefixes. Consequently almost surely the norm
of $\xi$ is $O_s(H^{-\eta_s})$ throughout the corresponding family,
by Borel–Cantelli. The same argument for the real and imaginary parts of
$\mathbb E_I \xi v$, with individual changes bounded by $2/H$,
gives $\mathbb E_I \xi v\to0$ along the selected $I_j$ in part 1 and
the selected prefixes at $N_j$ and $X_j$ in part 2 for each fixed translate
$v(\cdot+a)$. In the latter case the same probability estimate holds for the
translated bounded test. The countable intersection over orders and translates
still has probability one. Adding $m$ gives the norm and correlation claims
at the specified points. The normalized $U^1$ bound follows from the $U^2$
bound by cyclic norm monotonicity and the interval normalization.

## Divergence on a dense set of points

The forward orbit of $(0,0)$ is dense. On $I_j$ in the prefix construction,
the orbit average of each character $e(\ell x+ky)$ tends to zero for
$(\ell,k)\ne(0,0)$. When $k\ne0$, use the mean bound in order two, linear twist
invariance and (1). When $k=0$, the average is a geometric sum along the
irrational rotation in the base. Trigonometric approximation gives convergence
of these orbit measures to Haar probability, so every open set meets the orbit.

Let $A_N(z)=N^{-1}\sum_{n=1}^N w(n)e(\operatorname{pr}_2 T^nz)$ for the
prefix weight. For every $L\ge1$, the two open sets
$$
\bigcup_{N\ge L}\{z:\operatorname{Re}A_N(z)>c/20\},
\qquad
\bigcup_{N\ge L}\{z:|A_N(z)|<c/40\}
$$
contain the forward orbit by the preceding estimates. The intersection over
$L$ of both open sets is a dense $G_\delta$ by Baire's theorem. The averages
diverge there.

For any invariant probability measure $\nu$, the spectral theorem for
the Koopman operator bounds $\|A_N\|_{L^2(\nu)}$ by the supremum over $\beta$
of $|\mathbb E_{[1,N]} w(n)e(n\beta)|$. Order-two uniformity gives
$O(N^{-1/16})$ uniformly in $\beta$. Chebyshev and Borel–Cantelli give
almost-everywhere convergence to zero along $N=m^{16}$, since the squared
bounds are summable. As successive values of $m^{16}$ have ratio tending to
one, boundedness of the summands gives convergence on the full sequence.
Thus the dense divergence set has measure zero for every invariant
probability measure.

## Prior work and scope

Wang's Theorem 1.1 proves ordinary Möbius disjointness for every analytic
skew rotation of this form, including the system constructed here.
[Wang, Möbius disjointness for analytic skew products, v2](https://arxiv.org/pdf/1509.03183v2)

El Abdalaoui's Theorem 1 gives sequences orthogonal to every fixed
polynomial phase that still correlate with zero-entropy dynamics. The
present result controls the interval Gowers norms of a sign sequence at
every fixed order, fixes an analytic skew rotation as the test system,
and quantifies the cost of fixed-degree phase approximation.
[El Abdalaoui, Oscillating sequences, Gowers norms and Sarnak's conjecture, v3](https://arxiv.org/pdf/1704.07243v3)

Brokering Pinilla and Krause prove almost-sure convergence for weights
with suitable logarithmic decay (Proposition 1.3), and almost-sure divergence
for some systems at slower decay (Theorem 1.4). The prefix example here has
power decay and is of the first kind for invariant measures. Its divergence
is topological, on a dense $G_\delta$ set that is null for every invariant
probability measure.
[Brokering Pinilla and Krause, v1](https://arxiv.org/html/2611.41380v1)

Matomäki, Pandey, Pliego, Teräväinen and Wang prove short-interval Möbius
cancellation against bounded-complexity polynomial nilsequences and against
fixed-degree polynomial phases in Theorem 1.2 and Corollary 1.3. The
separation here concerns what growing-window uniformity alone supplies for
bounded weights. He, Liu and Ma's Theorem 1.1 proves short-interval Möbius
disjointness for an infinite-torus Furstenberg flow with a closely related
continued-fraction regime, using arithmetic estimates on the Möbius function.
[Matomäki et al., v1](https://arxiv.org/html/2610.09567v1)
[He, Liu and Ma, v1](https://arxiv.org/html/2604.16840v1)

## Replay

Run `python3 -E -B -O verify.py` for exact finite checks of cube lifting,
normalization transfer, polynomial twists, collision counts for independent
signs, and the geometric-sum identity. Use `--control wrap`,
`--control phase-degree`, and `--control conjugation` individually for
deliberate failures. The proof above gives the infinite and asymptotic
claims.
