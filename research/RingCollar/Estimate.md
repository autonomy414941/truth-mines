# A second-order multiplier and a single band of characters

All operators and $w=e^{-\sigma}$ are as in [Operator](Operator.md). The constants below are uniform at sufficiently large $\sigma$ and sufficiently small fixed upper bound $\varepsilon$ on the second-jet difference. Use real parts in complex pairings.

## 1. The cut estimate

There are constants $M_0,b_0>0$ such that
$$
 \begin{aligned}
  \langle(M_0w^2\mathcal Q-C)v,v\rangle_M
    \ge{}& b_0\left(w^2\|\nabla v\|_M^2+\|Hv\|_M^2\right)
       -C_0 w^2\|v\|_M^2\\
        &-C_0\sum_{j\in\mathcal B(\sigma)}|\chi_j n_j|\|v_j\|_M^2 .
 \end{aligned}                                                     \tag{18}
$$
Here $C=[R,\mathcal Q]$, and the band $\mathcal B$ is (1) of the [statement](README.md), with constants determined below.

By (17) it suffices first to work with $M_0w^2 Q_0-Q_0'$. On a character, using (4), (9) and (10) of [Coordinates](Coordinates.md), the contribution from $-Q_0'$ as a scalar multiplying the squared norm is
$$
      -V'n^2-2C_1'nm-C_2'm^2
        = (2v_0+O(w))w^2 n^2
          + (2+O(w))\chi n+(2+O(w))\chi^2,\qquad v_0>0.           \tag{19}
$$
Indeed $V=v_0 w^2+O(w^3)$ with $v_0>0$, and the smooth Laurent remainders allow differentiation by $\sigma$. The term $M_S V_0$ is constant in $\sigma$. The angular elliptic part of $Q_*$ bounds $c_0\|\nabla v\|_M^2-C_1^*\|v\|_M^2$ from below for some $c_0>0$. The $Z^2$ term costs at most $C(n^2+m^2)\|v\|_M^2$. The mixed first derivative with $M_S$ costs at most
$$
      C |m|\|v\|_M(\|\nabla v\|_M+\|v\|_M).
$$
Absorb this by half the elliptic bound and a multiple of $(1+m^2)\|v\|_M^2$. Use $|m|=cw|\chi|$ and bound the scalar coefficients in $Q_0$ from (13). Consequently the addition of $M_0 w^2 Q_0$ leaves at least
$$
 c_2 M_0 w^2 \|\nabla v\|_M^2 +
 \left[c_3 w^2 n^2+c_3\chi^2+\kappa(\sigma)\chi n-C_2^* w^2\right]\|v\|_M^2,
                 \qquad 1\le\kappa(\sigma)\le3,                   \tag{20}
$$
with positive constants, by first choosing $M_0>0$ small, then taking $\sigma$ large. In particular the negative directions of $q_*$ are paid for by the second-order term in (19). The errors (17) are absorbed using a sufficiently small $\varepsilon$.

If $\chi n\ge0$ the mixed contribution is favorable. For opposite signs it is absorbed by at most half the remaining positive scalar terms if $|\chi|<d_0w^2|n|$ or $|\chi|>D_0|n|$, with $d_0>0$ small and $D_0$ large. This proves (18) by orthogonality. The constants and the sign test do not require a uniform gap for the action of $S$.

## 2. Weighted estimate

Use $v=e^\Phi z$ for a tensor $z$ supported in the large-$\sigma$ interval of full cuts and flat at infinity. In the following inequalities integrate over the whole cylinder there, extending by zero at the lower end. The conjugated operator is $L+A$ with
$$
 L=-R^2+\mathcal Q-\ell^2,\qquad A=2\ell R+\ell' .
$$
It has respectively symmetric and skew parts for $d\sigma\,d\mu_*$. Use (1) and (2) of [Critical, Estimate](../Critical/Estimate.md) with $p=M_0w^2\ell$. To recall the calculation, the cross term is
$$
   4\int\ell'|Rv|^2+\int (4\ell^2\ell'-\ell''')|v|^2
                        -2\langle\ell C v,v\rangle .
$$
Add $2\langle Lv,pv\rangle$ to the lower bound paying $\frac12\|Lv\|^2+2\|pv\|^2$. The added term equals
$$
    2\int p|Rv|^2+2\langle p\mathcal Qv,v\rangle
                     -\int(2p\ell^2+p'')|v|^2 .
$$
Use also $\|Av\|^2\ge 2\|\ell Rv\|^2-\|\ell' v\|^2$. Since $\ell'=\tau w$, $\ell\ge\tau/2$, $|\ell'''|\le\tau w$ and $|p''|\le C\tau w^2$, the leading positive mass $4\ell^2\ell'$ dominates all mass costs including those in (18) at large $\sigma$ and $\tau$. Thus
$$
 \tau^2\|Rv\|^2+\int\tau\big(w^2|\nabla v|^2+|Hv|^2+
                                       \tau^2 w |v|^2\big)
 \le C\|e^\Phi\mathcal P z\|^2+
           C\tau\int \sum_{j\in\mathcal B(\sigma)}
                         |\chi_j n_j|\|v_j\|_M^2\,d\sigma.          \tag{21}
$$
All integrations follow by first truncating the flat end. The weight has fixed bounded slope at each fixed $\tau$, so the truncation errors vanish by flatness.

Choose $z=\eta y$, with $\eta(\sigma)$ supported on the full cuts where (21) holds and equal to one above a slightly larger fixed threshold. Terms from its derivatives are bounded by $C e^{C_3\tau}$ in (21). By (11)–(12) of Operator the squared operator term is bounded by $C I_\tau^2+C e^{C_3\tau}$, increasing constants. On the region where $\eta=1$, the squared quantity $I_\tau$ costs at most
$$
      C\int w^2\left(|Rv|^2+|\nabla v|^2+|Hv|^2+\tau^2|v|^2\right),
$$
using $R=D+Y$ and the first-order descriptions there. This is absorbed in (21) for large $\tau$. The remaining fixed region costs $C e^{C_3\tau}$. With changed constants we conclude
$$
 \tau^2\|Rv\|^2+\tau^3\|w^{1/2}v\|^2+X_\tau^2
 \le C e^{C_3\tau}+ C\tau\int\sum_{j\in\mathcal B(\sigma)}
                       |\chi_j n_j|\|v_j\|_M^2\,d\sigma .            \tag{22}
$$
The $X_\tau$ bound comes from (11)–(12) using the other terms retained during absorption.

## 3. Consequences

If $b_{\rm test}=0$ on the tail, (22) immediately gives $X_\tau^2\le C e^{C_4\tau}$. The same is true if $y$ vanishes on the tail. Taking $\tau$ large on any fixed compact interval at which $2\varphi>C_4$ proves vanishing of $\mathcal U$ there. Thus the metric is torus invariant at $u=0$ for all small $r$ and, by stationarity, also independent of $u$. This proves the first spectral assertion. [Rates](Rates.md) treats nonzero right sides.

When $\partial_u$ is already Killing, so is $S=T-\partial_u$ on the collar. Every component of $y$ has $m=0$, and (1) of the statement excludes all such components. Hence the argument gives the full two-torus even at periodic slope. For the comparison in the statement both metrics now have $\partial_u$ and $K$ as actual symmetries and have identical full jets. Apply [smooth comparison](../Conic/README.md) taking **$K$ itself** for the common section symmetry there. The strict angular inequality on its annihilator follows from $c\Gamma>0$. This proves equality on a smaller collar. In these arguments the explicit ring supplied the reference coordinates and the first coefficients, with no assertion that an arbitrary jet of either metric has an analytic realization.
