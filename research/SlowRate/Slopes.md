# A slowly varying coefficient and two sign tests

Use (O4)–(O8) of [One-sided, Forms](../OneSided/Forms.md),
with $\chi=m x^2$, and use the thresholds of
[Dense, Improvement](../Dense/Improvement.md).
The comparison coefficients in this file are unrelated to
the geometric constant $c$.

## 1. Parameters

Fix $A_*>1$ sufficiently large for the threshold (1) in
Dense, Improvement. Take $D$ large compared with
$1+A_*^2+B_0^2/b$ where $B_0,b>0$ are from (O5). Use
$$
    R_0=4^{\gamma_0},\quad
    0<\epsilon<1/(100R_0),\qquad \kappa=1/(10R_0).                \tag{3}
$$
Choose $\epsilon$ in terms of $\gamma_0$ alone.

Fix small $\eta>0$ in terms of $c_2$ and take a sufficiently
large cylinder start $s_r$, to be increased before it is fixed.
Let $\alpha=\eta s_r^{-a}$. First use the family
$$
       c_t(s)=\alpha(1+s/t)^{-\gamma_0},
                  \qquad t\ge s_r,\quad s\ge0 .                    \tag{4}
$$
Also allow constant coefficients $c_t(s)=\lambda$ with
$\alpha\le\lambda\le2 A_*$. Throughout,
$$
     c_t(s)\ge 2^{-\gamma_0}\eta s_r^{\gamma_0-a}s^{-\gamma_0}
                                     \qquad(s\ge s_r).
                                                                    \tag{5}
$$
Write $c_t$ simply as $c_*$ in the calculations below. The
base slope $c_* x$ has a uniform lower bound tending to infinity
as $s_r\to\infty$. Its first three derivatives relative to
the slope are bounded, and $|c_*'|\le\gamma_0 c_*/(s+t)$ for (4).

## 2. Freeze according to the stationary frequency

For every character, including the trivial one, set
$r_j=\log(1+1/|m|)$ with $r_j=\infty$ if $m=0$.
Use a fixed nonnegative smooth even kernel $\varphi$ of
integral one supported in $[-1,1]$. Put
$$
 \begin{split}
   k_j(s)&=\int_{-1}^1\varphi(u)
              \max\{(s+1+u)/3,\min(s+1+u,3r_j/4)\}\,du,\\
   g_j(s)&=c_*(k_j(s)),\qquad
   \Psi_j(s)=2c_*(0)+\int_0^s g_j(\sigma)e^{\sigma/2}\,d\sigma .
 \end{split}
$$
Thus $(s+1)/3\le k_j(s)\le s+1$ for $s\ge0$.
The $k_j$ are nondecreasing, with derivatives of every fixed
positive order bounded uniformly by convolution and the
Lipschitz bound before convolution. For $s\ge s_r$ the
use of $s+1$ in (5) changes the lower constant by at most
a fixed factor. On $s\ge0$,
$$
 \begin{split}
   c_*(s+1)&\le g_j(s)\le R_0 c_*(s+1),\\
   |g_j^{(k)}|&\le C g_j/(t+s)\quad (1\le k\le3)
                    \qquad\text{for (4)},\\
   2g_j x&\le\Psi_j\le (2+o(1)) g_j x
                      \qquad(s_r\to\infty).
 \end{split}                                                       \tag{6}
$$
The last inequalities follow from monotonicity and integration
of $(2g_j x)'\ge (1-C/t)g_j x$, using
$c_*(0)\le(1+C/t)g_j(0)$ for (4). For a constant coefficient
there is equality in the phase bounds. In particular
the $\Psi_j$ have ratio at most $R_0$ to each other by
integration of the first line.

There is a uniform strict addition inequality
$$
         (1+\epsilon)\Psi_{i+j}
               \le (1-\kappa)(\Psi_i+\Psi_j).
                                                                    \tag{A}
$$
Indeed if $\max(|m_i|,|m_j|)=|m_i|$, then $r_{i+j}\ge r_i-\log 2$
for $|m_i|>0$. The clipped argument is nondecreasing and
$3/4$-Lipschitz in $r$, so $k_{i+j}\ge k_i-1$.
Thus $g_{i+j}\le(1+C/t)g_i$ for (4), also trivially if
both frequencies vanish or if $c_*$ is constant.
Integrate to get $\Psi_{i+j}\le(1+\epsilon)\Psi_i$
for sufficiently large $s_r$. Now use
$(1+\epsilon)^2\le(1-\kappa)(1+1/R_0)$ and
$\Psi_j\ge\Psi_i/R_0$. In particular even when the
nonstationary frequencies $n_i,n_j$ almost cancel, the
estimate depends only on the triangle inequality for $m$.
Iterating (A) gives $(1-\kappa)$ against a sum of any
number at least two of the $\Psi_i$, allowing zero partial sums.

Use $l_j=q g_j x$ and $\Phi_j=q\Psi_j$. Take $q=1$ except
possibly for characters in the product range of (2) with
$v\ge v_0$ sufficiently large. For these put
$$
          z=\log(v/M)-2,\qquad
          w=2\log v+(5+4\gamma_0)\log\log v+C_3 .
$$
We have $r_j=\log v+O(1+\log\log v)$ since $|m|=P/v$,
so $k_j=3r_j/4$ throughout $[z,w]$ for large $v_0$.
This includes the entire interval $dP\le y\le M$.
For $s\ge w$ we may use
$$
                   \chi^2\gg 1+v+|\chi| v+x^2                     \tag{7}
$$
with any needed fixed factor by taking $v_0$ large. Indeed
$\chi^2/x^2=P^2 e^s/v^2$ and $|\chi|/v=P e^s/v^2$.
With $h=c_*(3r_j/4)$ use
$$
       q=\begin{cases}
           1+\epsilon & 2P\le (1+\epsilon)h^2,\\
           1 & 2P>(1+\epsilon)h^2.
       \end{cases}                                                 \tag{8}
$$
The choice need not vary continuously with $t$. The
$\Psi_j$ do vary continuously. Throughout $s\le w$ we have
$g_j\ge h$, and throughout $[z,w]$ equality holds.
The slope derivatives through order three are bounded by
$C l_j$ and $(l_j^2)'\ge (1-o(1))l_j^2$ uniformly.
The constants in the estimates can depend on $\gamma_0$.

## 3. The sign estimates

Our objective is (O7) with zero error except possibly
$B_j=C v$ on the band in (2), and even there only for
$q=1$ in (8). The phases on this band when the error is
needed satisfy
$$
          \Phi_j\le C_4\sqrt{v},\qquad l_j\le C_4\sqrt{v} .          \tag{9}
$$
Here the constants in this section may depend on $\epsilon$.
In (O6), the $|RV|^2$ coefficient is at least $l_j^2$ for
large $s_r$. The cost $\mathcal E$ is $O(l_j^2)$ with constants
independent of $t,s_r$. We describe the mass after division
by $2l_j$, reserving the other positive terms of (O7).

* If $mn\ge0$ use (O4) with $\sigma=M_0\rho$. We have
  $(l_j^2)'\ge(1-o(1))l_j^2$, with the small error tending
  uniformly to zero as $s_r$ increases. This pays all costs.
  For $mn<0$ and $v<v_0$ use (O5) with $\sigma=3/2$. The
  lattice gives a positive lower bound for $|m|$ and the
  $\chi^2$ term pays all losses at large $s_r$. For $P>D$
  with $v\ge v_0$ use the same multiplier. The term
  $P x^2+b\rho v^2$ pays $B_0(1+v)$ and $O(l_j^2)$ by
  the choice of $D$, since $v=y x^2$ and $\rho v^2=y^2 x^2$.
* For $v\ge v_0$ and $0<P<c_1(\log v)^{-2\gamma_0}$
  use the slope with $q=1$ and (O4). Take $v_0$ so $P<1$.
  Use (7) for $s\ge s_\chi=2\log v+2\log(1/P)+C_5$, with
  $C_5$ sufficiently large. For $s_r\le s\le s_\chi$,
  $P s^{2\gamma_0}$ is uniformly bounded since
  $P(\log v)^{2\gamma_0}<c_1$ and $P\log^{2\gamma_0}(1/P)$ is bounded.
  Hence (5) gives $2P=o(1)g_j^2$ as $s_r\to\infty$, uniformly
  on this region. The term $(l_j^2)'$ pays the loss
  $2(1-\sigma)P x^2$ with room to spare. This is the use of
  $a<\gamma_0$, and it prevents a circular choice of $v_0$
  after fixing $\alpha$.
* Use (O4) for $q=1+\epsilon$ in (8). Up to $w$ we have
  $l_j^2\ge(1+\epsilon)^2 h^2 x^2\ge(1+\epsilon)2P x^2$.
  Thus $(l_j^2)'\ge(1-o(1))l_j^2$ again suffices.
  From $w$ use (7).
* Use (O5) with $\sigma=3/2$ for $q=1$ in (8).
  Again (7) suffices from $w$. Where $y\ge M$ the surplus
  $b y^2 x^2$ suffices for all losses by choosing $M$ large
  independently of $\epsilon$, since $l_j\le4 A_* x$.
  Where $y<M$ and $s\le w$ we have $l_j=h x$ and the
  available mass before lower costs is
  $$
         P x^2+(l_j^2)'-\tfrac32 l_j^2
              =(P-h^2/2)x^2\ge\frac{\epsilon}{1+\epsilon}P x^2 .
  $$
  It dominates the lower slope costs $O(l_j)$ and the
  reservation for (O7). It also pays $B_0(1+v)$ if
  $y\le d_\epsilon P$ with sufficiently small $d_\epsilon$.
  Elsewhere allow $B_j=C v$ for now, using
  $d_\epsilon P\le y\le M$. Since $g_j=h\le\sqrt{2P}$
  there, (6) gives (9) with this $d_\epsilon$.

## 4. Uniform choice

Take $d=d_\epsilon$ with $dD<M$, and $A>C_4+2$.
The choices of $D,M,d,A$ depend only on the angular data,
the Dense threshold and $\gamma_0$, by choosing the margins
in (3) in terms of $\gamma_0$. In particular they are made
before selecting $\eta,s_r,t$. Set $v_0$ sufficiently large
for (2), (6)–(7) and the other requirements of §3, and finally
take $s_r$ sufficiently large with fixed $\eta$. All estimates
are uniform in $t\ge s_r$ and the indicated constant rates.
For a fixed $\lambda$ in place of (4) we can in fact use the
same construction with $q=1$ or $1+\epsilon$ throughout each
character, multiplying the constant slope coefficient $\lambda$
by $q$ where (8) is used.
