# The first positive rate

Use [Forms](Forms.md). We obtain
$$
 X(\alpha)=\|e^{2\alpha x-2s}U\|_{s\ge s_r}<\infty                  \tag{9}
$$
for a fixed $\alpha>0$ which may be small. Here $U$ is the triple
minus its torus mean. Take $v_0\ge1$ so (3) in the statement
holds for $v\ge v_0$. The $(m,n)$ form a full lattice of the plane,
and $m$ never vanishes on a nontrivial character. In particular
$|m|\ge m_0>0$ for $v<v_0$. Those modes always satisfy (7) without
a band term at sufficiently large $s$ for the common capped weights
below. Indeed in (5) with $\sigma=1$ the $\chi^2$ term dominates
$1+v+l^2$, since $l^2\le \alpha^2 e^s$. We now discuss $v\ge v_0$.

## 1. Common weight and the two signs

Choose $0<\alpha\le1$ so small that $10\alpha^2<p$.
Use a large cap position $B$ (above $s_2$), with the common
slope and phase
$$
 \begin{split}
   l_0=\alpha x,\quad \Phi_0=2\alpha x &\quad (s\le B),\\
   l_0'/l_0=g_B(s),\quad\Phi_0'=l_0 &\quad(s>B).
 \end{split}
$$
Take $g_B=1/2$ up to $B$, tapering on a fixed translated interval
to a positive constant times $e^{B-s}$ thereafter, smoothly
with $0<g_B\le1/2$ and $|g_B^{(i)}|\le C_i g_B$ through order
two. The slope is increasing, eventually bounded for each $B$.
We have
$$
       l_0\le\alpha x,\quad \Phi_0\le2\alpha x,\quad
       g_B\ge (1+2M_0)\rho
$$
on the tail under study for large $s_r,B$. The rate floor can
be made arbitrarily large by increasing $s_r$ before varying $B$.

For $mn\ge0$ take $l=l_0,\ \sigma=M_0\rho$.
In (4) the mixed term is nonnegative while
$(l^2)'-\sigma l^2\ge g_B l^2$ in (6).
Here $\mathcal E\le C g_B l^2$, absorbed together with $C_0 l\rho$.
Thus (7) holds with $B_j=0$. In particular there is no lower
bound on $|m|$ in this sector.

For $P\ge p$ take $l=l_0,\ \sigma=3/2$. The mixed term in (5)
is $Px^2$. Since $l'\ge0$ and $\mathcal E\le C l^2$, after
reserving the mass in (7) and increasing the rate floor, at least
the following remains inside the coefficient paired with $2l$:
$$
              b\rho v^2+\tfrac12 P x^2-B_0(1+v) .                \tag{10}
$$
Thus one can take $B_j=C v$ just where
$$
          P\le D,\qquad d_1\le y\le M,\qquad
          d_1=p/(4B_0),\qquad M\ge 1+2B_0/b .                     \tag{11}
$$
Indeed divide (10) by $x^2$ for the test $b y^2+P/2-2B_0 y$.
Take $B_0$ positive, $D$ sufficiently large independent of $p$,
and increase $M$ if needed. The last term of (8) on (11) is
summable in squared norm over the characters, uniformly in $B$.
Here $x\le \sqrt{v/d_1}$, so take $a>2\alpha/\sqrt{d_1}+1$
in (3) of the statement with lower cutoff $d\le d_1$.
The interval of $s$ has bounded length and $l\le C\sqrt v$.
There are boundedly many lattice points per unit interval of
$v\ge1$ with $P\in(0,D]$, since $|m|\le D$.

## 2. When the adverse product is very small

For $0<P<p$ take $\sigma=M_0\rho$. Write $u=|\chi|$
in this calculation, so $u'=u$. Fix $J>0$ large and then $R_0'$
large compared to $J/b_0$, all independent of the character.
Use
$$
       f=\frac{J u v}{(1+u/(R_0'v))^2},
       \qquad l=(l_0^2+f)^{1/2},\qquad
       \Phi(s)=\Phi_0(s)+\int_0^s(l-l_0)\,dt .                     \tag{12}
$$
The lower endpoint $0$ merely normalizes the weight. Set
$z=u/(R_0'v)$. Then $f'/f=(1-z)/(1+z)$, and $|f^{(i)}|\le C_i f$
through order three. In particular $l$ has the required relative
bounds and a bounded tail for each fixed mode and cap. In
(4) and (6), the dangerous terms after division by $2l$ reduce to
$$
             b_0 u^2-2(1-\sigma)u v+f'-\sigma f .
$$
These dominate $c(u^2+f)$ at large $s$. For $z\le1/3$ use
$f'\ge f/2$ and $f\ge9J u v/16$, for example with $J=32$
and $\sigma\le1/8$. For $z\ge1/3$ use $f\le Juv$ and
$u^2\ge(R_0'/3)uv$. The base slope contributes at least
$g_B l_0^2$ as above. With $T_0=g_B l_0^2+f$ we have
$$
     |l^{(i)}|\le C T_0/l\quad(1\le i\le3),\qquad
       \rho l^2\le C T_0,\qquad \mathcal E\le C T_0 .
$$
Differentiate the square in (12), using $T_0\le l^2$.
The cost in (6) and $C_0 l\rho$ are absorbed by increasing
the rate floor. This proves (7) with no band term.

The price of (12) in the exponent is
$$
  0\le\Phi-\Phi_0 \le\int_0^s\sqrt f\,dt
       \le C_2 \min(\sqrt{uv},v)
       = C_2\, h_j(s),\qquad h_j(s)=\min(x\sqrt P,v).               \tag{13}
$$
For the first bound integrate $\sqrt{Juv}$ and for the second
integrate on the whole positive $z$ axis with $dt=dz/z$.
The last integral is $\pi\sqrt{J R_0'}\,v$. In particular
$\Phi(s_2)$ and $l(s_2)$ are uniformly bounded on these characters
for fixed $s_2$, even though there is no bound on $v$.

## 3. Summing with the actual source

Use (8) with $\Phi=\Phi_0$ except on the sector of §2. With the
smaller common weight on the left, put
$$
         X_B=\|e^{\Phi_0-2s} U\|_{s\ge s_r},\qquad
         W(s)=\|e^{-2t} U(t)\|_{t\ge s}.
$$
$X_B$ is finite for each $B$ by flatness. In addition $W(s)$
decays faster than every $e^{-N s}$, and
$e^{\Phi_0(s)}W(s)\le X_B$. By
[Dense, Projection (2)](../Dense/Projection.md),
$$
               \left(\sum_j F_j^2\right)^{1/2}
                            \le C e^{Ls}W(s)^{3/2}.                \tag{14}
$$
On the sector of §2 there is a second estimate
$$
                F_j(s)\le C e^{Ls}e^{-a h_j(s)/2}.                 \tag{15}
$$
Indeed the projected nonlinear remainder is equal to the
negative of the linearization at the mean applied to $U_j$,
by (1) there. All coefficient costs at fixed derivative order
are at most $C e^{Ls}$. For the derivatives of $U_j$ itself,
use the bound on $U_j$ from (3) of the statement on $[s,s+1]$
and monotonicity of $h_j$. All fixed high Sobolev norms there
are uniformly bounded by smoothness and torus averaging with
unit modulus. Interpolation with those norms gives the factor
$1/2$ in the exponent, including a Sobolev trace to the cut at
$s$. We may always take the maximum of finitely many constants
$L$. This proves (15). Equivalently one could assume (15)
directly for this first step.

At the mild cost of a smaller power of $W$, (14) and (15)
combine even in the infinite sum. For example the $F_j$ are
also bounded by $C_N e^{Ls}(1+v)^{-N}$ for every fixed $N$
by smoothness and differentiation along $K$. Raise (14) for
one term to power $5/6$, (15) to power $1/12$ and the last
bound with $N=36$ to power $1/12$. Thus for $a>24C_2$, by (13)
$$
       \left(\sum_{0<P<p,\ v\ge v_0} e^{2(\Phi-\Phi_0)}
                            F_j^2\right)^{1/2}
                       \le C e^{Ls} W(s)^{5/4}.                    \tag{16}
$$
The sum of $(1+v)^{-6}$ here is finite. This derivation keeps
(14) before using any angular bound and avoids requiring a
uniform exponential estimate on products of Fourier series.

Combining (8), (11), (14) and (16) bounds $X_B$ by a constant
plus $C\|e^{\Phi_0+Ls} W(s)^{5/4}\|_{s\ge s_r}$, increasing
constants since $W$ is bounded. The latter term above a sufficiently
large fixed $s_3$ is at most $X_B/2$ by flatness. On the remaining
fixed strip use $\Phi_0\le2\alpha x$. This proves a uniform bound
on $X_B$. Letting $B\to\infty$ by Fatou's lemma proves (9).
The favorable and $P>D$ sectors needed no spectral estimates on
the metric in this proof.
