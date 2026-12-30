# From the spectral gap to the projected estimate

Use condition (2). Write (O4), (O5), (O6), (O8) for
[One-sided, Forms](../OneSided/Forms.md), and use $c_0>0$ in
place of $b$ in (O5) to distinguish it from the upper endpoint
of the spectral interval. The constants in those angular
estimates can be used on a compact positive speed interval
by using its left end to define the reference field. Constants
from the higher coefficients can affect how far down the
collar one starts. The leading constants in (O4), (O5)
require only the limiting and first data as there.

For a given phase of [Weights](Weights.md) of finite cap let
$\mathcal P_\Phi=e^\Phi\mathcal P e^{-\Phi}$,
$R=\partial_s+Y$ for the full averaged operator. Use $u$ for
the weighted test section. We prove, with any needed fixed
$K_1$, that
$$
    K_1\int \rho^2\big(
        |Ru|^2+|\nabla u|^2+(1+l^2+\chi^2)|u|^2\big)
                                 \le\|\mathcal P_\Phi u\|^2 .      \tag{21}
$$
Use the fixed density in (3) and initially take compact support
in $s>s_r$. The lower end $s_r$ can be increased throughout,
and take $B\ge s_r$. In eventual applications to a single
character, smooth flatness of the original field permits the
infinite cylinder by cutoff, since the slope is bounded for
fixed cap and all coefficients grow at most exponentially.

## 1. Both ends

For $mn\ge0$ use (O4) with $\sigma=M_0\rho$, for $mn<0$
use (O5) with $\sigma=3/2$. These choices are fixed throughout
the radius interval on a given character. The identity (O6)
continues to hold without any relative slope derivative
assumptions on compact support. The coefficient of $|Ru|^2$
is at least $l^2$ by (18). We claim the resulting estimate
$$
 \int l\left(l|Ru|^2+\rho|\nabla u|^2+
                       (\chi^2+\rho l^2)|u|^2\right)
                        \le C\|\mathcal P_\Phi u\|^2              \tag{22}
$$
on the entire cylinder, with one restriction on the support.
For characters with $p\le P\le D$ and $v\ge v_0$ use (22)
only for support in $y\le2a$ or $y\ge b/2$ or their union.
Take $v_0$ large enough that $0<P<p$ is impossible when
$v\ge v_0$, by (1). The choices below can further increase $v_0$.

In the high-frequency region of (12), both angular bounds
retain a positive multiple of $\rho v^2$ by
$v\|u\|_M\le C(\|\nabla u\|_M+\|u\|_M)$, at a cost at most
$C(1+v)$, still keeping positive multiples of $\rho$ times
the gradient square and of $\chi^2$. The terms involving
$\chi n$ have favorable sign with the specified choices.
After division by $2l$ in (O6), the possible losses are at most
$$
   C\left(1+v+l^2+l|l'|+\mathcal E/l\right)
                 \le C'\left(1+v+H^2 x^2/\omega\right).
$$
Indeed (18) gives $\mathcal E/l\le C_\omega l^{3/2}\le l^2$
for sufficiently large $J$, and we have the stronger estimate
$|l'|\le C Hx/\omega$ here. The last constant $C'$ can be
taken independent of $H$ and $\omega$. Use $\rho v^2=y^2 x^2$,
$v=y x^2$ and $y\ge e^{-\omega}(H/L)^2$. With $L,\delta,c_1$
fixed, $H^4/L^4$ dominates $H^2/\omega=H^3/(c_1\delta)$ as
$H$ increases. Thus we can pay these losses with room for
the mass in (22).

Elsewhere, in the case $mn\ge0$, (19) gives
$(l^2)'-\sigma l^2\ge l l'$ and $l'\ge(1+M_0)\rho l$.
The error $\mathcal E$ is absorbed by a small multiple of
$l^2 l'$ when $J$ is sufficiently large. To see this, (18)
gives $(l')^2\le C_\omega l^{5/4}l'$. On the lower
transition (20) gives $l'\ge c$ and (18) controls the
remaining derivative costs there by $C_\omega l^{7/4}$,
apart from $O(\rho^2 l^2)$ which is absorbed directly.
Off this transition use (20) and $\rho l\le l'$.
The $C_0\rho$ cost in (O4) is harmless. This proves (22)
for the favorable sign with no lower bound on $|m|$.

For $P>0$ outside the high-frequency region we have $l'\ge0$
and $l\le2J+\delta x$. Again $\mathcal E/l\le l^2$ with
large $J$. If $v<v_0$, the lattice and density give a positive
lower bound on $|m|$ and $\chi^2$ dominates $1+v+l^2$ by
large $s_r$. Otherwise $P\ge p$. Making $\delta^2$ sufficiently
small in terms of $p$ and then taking $s_r$ large, the net
mass available after the desired reservations, divided by
$2l x^2$, is at least
$$
                        c_0 y^2+P/2-2B_0 y
$$
by (O5). This is nonnegative for $P>D$ with large $D$, and
for $p\le P\le D$ when $y\le 2a$ or $y\ge b/2$, for small
$a$ and large $b$. This proves (22). It implies (21) with
arbitrarily large $K_1$ on the same supports by increasing
$s_r$.

## 2. The spectral interval

Only $p\le P\le D$ and $v\ge v_0$ remain. On $I_v$ the phase
varies by at most $2J\log(b/a)$, independent of the character,
cap and scale. By (6) and (2) this gives
$$
   \|u\|=o(1)\|\mathcal P_\Phi u\|
$$
uniformly for support interior to $I_v$ as $v\to\infty$.
Indeed subtract a constant from the phase and use the
self-adjoint bound on $e^{-\Phi}u$. On this interval,
$\chi,l$ are bounded and (5) gives also
$$
   \|\rho R u\|+\|\rho\nabla u\|
                    =o(1)\|\mathcal P_\Phi u\| .                  \tag{23}
$$
In detail, $E_v(u)^2$ is at most a fixed constant times
$\|\mathcal P_\Phi u\|\,\|u\|+v\|u\|^2$, using
$\operatorname{Re}\langle\mathcal P_\Phi u,u\rangle
=\langle\mathcal P u,u\rangle-\|l u\|^2$ and (5).
Here $\|Ru\|\le C E_v(u)$ and
$\rho\le b/v$, so even the gradient costs only
$C E_v(u)/\sqrt{v}$.

## 3. Cutoffs

Take $a,b$ so that
$$
               -A_0+b_0 y+2P/y\ge c>0
               \quad (y\in [a/2,3a]\cup [b/3,2b])
$$
for $P\ge p$ with the constants of
[Critical spin](../CriticalSpin/README.md).
Then $\mathcal Q-l^2\ge c' v$ on both these intervals for the
remaining characters and large $v_0$. Use the lower bound in
[Angular §3](../CriticalSpin/Angular.md), uniform there since
$y$ stays in a fixed compact positive interval, and (9), (12).
Let $\theta_{\mathrm{in}},\theta_{\mathrm{out}}$ be a smooth partition of
squared sum one subordinate to the spectral and outer regions,
with derivatives supported in $[a,2a]$ and $[b/2,b]$.
We must absorb errors bounded in squared norm by
$$
        C_J\int_{\mathrm{overlaps}}(|Ru|^2+|u|^2)
$$
from $[\mathcal P_\Phi,\theta]=-2\theta'R-\theta''+2l\theta'$.

Use a cutoff $\zeta$ equal to one on the overlaps, supported
in the two enlarged intervals above. In the real pairing
of $\mathcal P_\Phi u$ with $\zeta^2 u$, the symmetric part
gives $\|R(\zeta u)\|^2+\langle(\mathcal Q-l^2)\zeta u,
\zeta u\rangle-\|\zeta' u\|^2$.
The skew part contributes $-2\int l\zeta\zeta'|u|^2$.
All cutoff derivatives are bounded. Therefore, for any
$\epsilon>0$ the squared commutator cost is at most
$$
       \epsilon\|\mathcal P_\Phi u\|^2+
                         C_{\epsilon,J}\|u\|_{\mathrm{enlarged}}^2 .   \tag{24}
$$
On the enlarged intervals (22) controls arbitrarily large
multiples of the mass of $\theta_{\mathrm{out}}u$ for large $v_0$,
since $\rho v^2\gtrsim v$ there. The spectral estimate does
the same for $\theta_{\mathrm{in}}u$ by increasing $v_0$.
Apply the two estimates to these fields and sum, retaining
both this large mass and twice the requested constant in (21)
with room for the squared triangle inequality. The sum of
squared localized $R$ derivatives dominates $|Ru|^2$.
Use (24) first with fixed small $\epsilon$ and then take
$v_0$ sufficiently large. This proves (21) without support
restrictions. In particular a diverging spectral gap with
no polynomial lower bound suffices.

## 4. Return to the metric

Use [Critical spin, Joining §2](../CriticalSpin/Joining.md)
with (21) in place of (31) there. The required large lower
bound on $l$ and small bound on $|l'|/l^2$ follow from (18).
This is the reason for controlling the derivatives in (13)
even in regions with ample mass. The radial constraints on
the full fixed-$r$ domain, then the fixed lower cutoff, give
for each nontrivial character
$$
  \|e^{\Phi_j-2s} U_j\|_{s\ge s_r}\le C\left(
      (1+\sup_{[s_r,s_2]}l)e^{\Phi_j(s_2)}D_j
                  +\|e^{\Phi_j}F_j\|_{s\ge s_r}\right),            \tag{25}
$$
where $s_2-s_r$ is fixed. The strip norms $D_j$ and the
source $F_j$ are those of
[Dense, Projection](../Dense/Projection.md).
The constants are uniform in the character, finite cap and
scale, also for increasing $s_r$ with $B\ge s_r$.
The thresholds on $D,a,b$ were independent of the weight
parameters. The choices of large $J$, then $v_0$, then $s_r$
are allowed to depend on those parameters and the solution.
