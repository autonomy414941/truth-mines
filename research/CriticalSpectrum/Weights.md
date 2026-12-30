# Character weights, capping and addition

We construct phases increasing in $s$, with a nearly constant
slope of bounded size throughout any prescribed compact
subinterval of $0<y<\infty$. They grow much more rapidly
on the ends before capping. The precise location of the two
changes of slope matters. We need both uniform estimates on
individual characters and an inequality for their sums.

## 1. Choice of scales

Let $0<d<M$ be the bounds in the first line of
[One-sided (3)](../OneSided/README.md). Choose $a,b$ in the
spectral test also with $4a<d$ and $b/4>M$, and $4a<b/4$.
Other smallness and largeness conditions on $a,b$ in
[Estimates](Estimates.md) are independent of the weight.
Choose $L$ arbitrarily large, $0<\delta<1$ sufficiently small
and $H$ sufficiently large, in this order. Use a width
$\omega=c_1\delta/H$ with a fixed small absolute $c_1>0$.
We will have
$$
 e^\omega(\delta/L)^2<a/4,\qquad
 e^{-\omega}(H/L)^2>4b .                                         \tag{9}
$$
There is in addition a scale $0<\alpha\le1$, which will be
raised to one. All estimates on the linear operators are to be
uniform in $\alpha$.

For a cap position $B$ define $X_B(s)=x=e^{s/2}$ up to $B$
and continue by
$$
     (\log X'_B)'=g_B,\qquad 0<g_B\le 1/2 .
$$
As in [One-sided, First](../OneSided/First.md), take $g_B=1/2$
up to $B$ and a translated smooth taper to a fixed positive
multiple of $e^{B-s}$ for $s>B+1$. Thus $|g_B^{(i)}|\le C g_B$
for $i\le2$, and for $s,B$ sufficiently large
$g_B\ge(1+2M_0)\rho$ with $M_0$ of
[One-sided, Forms (4)](../OneSided/Forms.md).
In particular $0<X'_B\le X_B/2$ by differentiating the
difference, $X_B\le x$, and $X'_B$ is nondecreasing and
bounded for each $B$. Allow also $B=\infty$, with $X_\infty=x$.

Use the **same function** at $\log v$ and $s$. For every
character, including the trivial one, set
$$
  C_j=L X_B(\log v),\qquad
  G^0_j(s)=\alpha\max(\delta X_B(s),\min(C_j,H X_B(s))) .          \tag{10}
$$
Take $C_j=0$ when $v=0$. Write $\nu=\delta/(4H)$.
For each fixed cap, scale and $s$,
$$
                G^0_{i+j}\le (1-\nu)(G^0_i+G^0_j).                \tag{11}
$$
In fact $f(v)=X_B(\log v)$ is increasing with
$f(v)/\sqrt{v}$ nonincreasing. For $v\ge w>0$ this gives
$$
  f(v+w)-f(v)\le(\sqrt{1+w/v}-1)f(v)
                               \le(\sqrt{2}-1) f(w).
$$
Use $v_{i+j}\le v_i+v_j$. Clipping to the common interval
in (10) preserves the upper bound by the larger clipped
value plus $(\sqrt{2}-1)$ times the smaller. If the smaller
already reaches the upper limit the bound is immediate.
It holds also for zero frequencies. Since the smaller is
at least $\delta/H$ times the larger, (11) follows.

For $v>0$ write $s_-,s_+$ for the unique solutions
$$
        H X_B(s_-)=C_j=\delta X_B(s_+).
$$
Then $s_+-s_-\ge2\log(H/\delta)$. By $X'_B/X_B\le1/2$,
$$
 \begin{array}{ll}
    s\le s_-+\omega:& y\ge e^{-\omega}(H/L)^2,\\
    s\ge s_+-\omega:& y\le e^\omega(\delta/L)^2 .
 \end{array}                                                       \tag{12}
$$
In particular the constant part still covers the full test
interval even when $\log v$ and $s$ are far beyond a finite
cap. Capping only the radial variable could lose this property.

## 2. Smoothing the changes of slope

For $N\ge1$ let $f_N(t)$ be a smooth nondecreasing step
from zero on $t\le-1$ to one on $t\ge1$, with
$$
 |f_N'|\le C,\qquad
   N|f_N^{(k)}|\le C(1+N f_N)^{1+k/4}\qquad (1\le k\le 3).        \tag{13}
$$
One choice uses
$$
     q_N(t)=\frac{(\sqrt{t^2+N^{-1/4}}+t)^4}{16}
$$
on $[-1/2,1/3]$. Multiply by a smooth nondecreasing cutoff
rising from zero to one on $[-1,-1/2]$, and blend to one
with a smooth nondecreasing step on $[1/3,1/2]$. Here $q_N\le1$
through the blend and is bounded below positively there.
For the central formula,
$N q_N=(\sqrt{t^2+N^{-1/4}}-t)^{-4}/16$.
Its $k$th derivative costs at most $C_k$ times itself times
$(t^2+N^{-1/4})^{-k/2}$, by logarithmic differentiation.
Since $\sqrt{t^2+N^{-1/4}}-t\le2\sqrt{t^2+N^{-1/4}}$ this
suffices. On the left cutoff $Nq_N$ and these derivatives
are bounded, while $q_N'$ is uniformly bounded throughout
the central formula. This proves (13).

Let $G_j$ be the integral from $-\infty$ of the following
nonnegative derivative, with the two steps on disjoint
transition intervals
$$
 \begin{split}
   G'_j={}&\alpha H X'_B(s) f_{N_-}((s_- -s)/\omega)
             +\alpha\delta X'_B(s) f_{N_+}((s-s_+)/\omega),\\
   N_-={}&\max(1,\alpha H X'_B(s_-)),\qquad
   N_+=\max(1,\alpha\delta X'_B(s_+)).
 \end{split}                                                       \tag{14}
$$
For $v=0$ simply take $G_j=\alpha\delta X_B$.
Away from the two transitions this derivative agrees with
that of (10). We have
$$
             |G_j-G^0_j|\le(\nu/100)G^0_j .                      \tag{15}
$$
Indeed the integrated errors are each at most $C\omega\alpha C_j$
by $X'_B\le X_B/2$. Where an error has started, $G^0_j$ is
at least $e^{-\omega/2}\alpha C_j$. Take $c_1$ small enough,
independently of all the other choices.

## 3. The full phase

Use a fixed $k_0>4+4M_0$. Put
$$
 \begin{split}
   \Phi_j(s)&=G_j(s)+J(s+k_0\rho)+\int_0^s h_j(t)\,dt,\qquad
   l=\Phi'_j,\\
   h_j(s)&=\frac{1}{1+e^{s_+-s}}\quad(v>0),\qquad h_j=0\quad(v=0).
 \end{split}                                                       \tag{16}
$$
Take $J$ sufficiently large after fixing $\delta,L,H,\omega$.
The extra integral belongs to $[0,s]$ for $s\ge0$, even for
arbitrarily small positive $v$. With $\kappa=\nu/4$ we have
on $s\ge1$, for $1\le\lambda\le1+\nu/8$ and
$\lambda\alpha\le1$,
$$
    \Phi_{i+j,B,\lambda\alpha}
      \ \le\ (1-\kappa)
         (\Phi_{i,\infty,\alpha}+\Phi_{j,\infty,\alpha}).         \tag{17}
$$
It holds also for the same finite cap on both sides with
$\lambda=1$. Indeed (10) at finite cap is bounded by its
uncapped version, by monotonicity in both arguments.
Apply (11) and (15), using
$(1+\nu/100)(1+\nu/8)(1-\nu)\le(1-\kappa)(1-\nu/100)$.
For the common term and extra integral use
$J(s+k_0\rho)+s\le 2(1-\kappa)J(s+k_0\rho)$.
Repeated application, using the same-cap inequality on
subsequent sums, gives the same factor $1-\kappa$ against
the sum of any number $\ge2$ of phases. Intermediate sums
may be trivial characters.

For $s$ sufficiently large, the slope and its derivatives obey
$$
  J/2\le l\le 2J+H x,\qquad
  |l^{(k)}|\le C_\omega l^{1+k/4}\quad (1\le k\le3).              \tag{18}
$$
This follows from (13) and the comparability of $X'_B$ on each
transition to its value at the center. The constants can be
chosen independently of $J$ once it is large. In particular
$|l'|/l^2$ is uniformly small for large $J$. On $a/4\le y\le4b$
the slope is at most $2J$ by (9) and (12).

Call $s\le s_-+\omega$ the high-frequency region, empty if
$v=0$. There $|l'|\le C H x/\omega$ for $x\ge J$, by the
uniform first-derivative bound of (13). Elsewhere
$$
       l\le 2J+\delta x,\qquad l'\ge(1+M_0)\rho l .               \tag{19}
$$
For the second assertion, the common derivative contributes
$J k_0\rho$ to $l'$, enough for the common slope and $h_j$,
and $G''_j\ge g_B G'_j$ on this part. The remaining bounds
needed there are
$$
 \begin{array}{ll}
   |s-s_+|\le\omega:& l'\ge c>0,\\
   |s-s_+|>\omega:& |l''|+|l'''|\le C l'.
 \end{array}                                                       \tag{20}
$$
The first follows from $h'_j$ alone, the second from
$|h_j^{(k)}|\le C h'_j$ for $1\le k\le3$ and the derivative
bounds on $g_B$. Use only the second bound for $v=0$.
At finite $B$, all slopes are bounded by a common constant
depending on $B$, by (14). All phases vary continuously with
finite $B$ for each character and converge pointwise to their
uncapped values. Indeed for fixed $v>0$ the two centers and
all relevant values of (14) eventually coincide with their
uncapped versions on any fixed $s$ interval.
