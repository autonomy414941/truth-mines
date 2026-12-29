# Linearization and the common source

Keep the notation of the [statement](README.md). A bar denotes the full torus average, not a projection to finitely many frequencies. All fields are represented on the cut at $u=0$. Reconstruct the $u$ dependence by the negative $S$ flow. The triple $U=(b,w,f)$ is the given metric triple minus its average. It is flat and smooth, also in the original radial coordinate. The averaged triple makes a smooth Gaussian null metric close to zero radius, since the cut block stays positive definite. It has the same Taylor jets. Angular derivatives below are for a fixed invariant connection, extended to all tensor slots. Use $s=-\log(r/\Gamma)$, $D=\partial_s$, $\rho=e^{-s}$.

## 1. Ricci source

Write $\mathcal R(\gamma,h,F)$ for the four blocks $r^2R_{rr},2r R_{ra},2R_{ru},R_{ab}$. Differentiate at the average, giving a linear operator $\mathcal L$. It commutes with the section torus. Taylor expansion using the exact formulas in [Radial](../Critical/Radial.md) gives
$$
   0=\mathcal R(\bar\gamma,\bar h,\bar F)+\mathcal L U+\mathcal N .
$$
The first term is invariant and $\mathcal L U$ has zero average. Thus, on each nontrivial character,
$$
                         \mathcal L U_j=-\mathcal N_j . \tag{1}
$$
No equation for $\mathcal R(\bar\gamma,\bar h,\bar F)$ has been assumed. In particular (1) uses no gauge on the orbit space of the torus.

The remainder is a sum of products of at least two derivatives of orders zero to two of $U$, times coefficients with at most a fixed power of $1/\rho$ growth through every required finite order. This follows from the integral Taylor formula on the segment of triples, whose cut metrics are uniformly positive. Radial powers in the formulas and $\partial_u=-\mathcal L_S$ cost at most powers of $e^s$ at fixed derivative orders. Consequently for any fixed integer $k$ and constant $N$ there are $C,L$ such that
$$
 F(s):=e^{Ns}\Big(\sum_{i=0}^k\|\mathcal D^i\mathcal N(s)\|_M^2\Big)^{1/2}
 \le C e^{Ls} W(s)^{3/2},\qquad
 W(s)=\left(\int_s^\infty e^{-4t}\|U(t)\|_M^2\,dt\right)^{1/2}. \tag{2}
$$
Here $\mathcal D$ lists $D$ and the fixed angular covariant derivatives at fixed $s$. To see this, estimate the supremum on the cut of every needed derivative of $U$ by
$$
     C_P(h^{-d}e^{2(s+1)} W(s)+h^P),\qquad 0<h\le h_0\le 1/2 ,
$$
with $d$ the maximum required derivative order plus half the cylinder dimension. Taylor approximation on the scale $h$ and the finite-dimensional polynomial norm on a ball with $s+h<t<s+2h$ give this estimate as in [Products](../WeakFace/Products.md). It uses uniform bounds on fixed high derivatives. Take $h=W(s)^{1/(4d)}$ and $P\ge3d$ near infinity. Where $W=0$ all derivatives vanish. This proves (2). In particular $W$ decays faster than every exponential in $s$.

## 2. Linear estimates with a source

Fix a character and use [Critical, Radial](../Critical/Radial.md) with the **averaged coefficients**. Use its weighted norm $\|\cdot\|$ on $r<R_0$, $l=\Phi'$, $l_{\min}$ sufficiently large and $|l^{(i)}|\le C_i l$ through order three. For now use weights of eventually bounded slope. The constants $C_i$ will be absolute. Put $y_j=e^{-s/2} b_j$ and let $N_j$ denote $N$ of that radial estimate applied to $b_j$. With $\mathcal P$ formed from the averaged coefficients as in its §4, there is a fixed $k$ and $N$ such that
$$
  \|e^\Phi \mathcal P y_j\|_{L^2}+
  \|r w_j\|+\|r f_j\|
       \le C N_j+C\|e^\Phi F_j\|_{L^2(s_r,\infty)} , \tag{3}
$$
where $s_r$ is the **minimum** of $-\log R_0+\log\Gamma$ and
$$
        F_j(s)=e^{Ns}\Big(\sum_{i=0}^k
                       \|\mathcal D^i\mathcal N_j(s)\|_M^2\Big)^{1/2}.
$$
In particular $\sum_j F_j^2\le F^2$ by the invariant connection and norm.

Here is the source bookkeeping for (3). Linearize the exact radial identities before using the equations. The changes of coefficients in products are their ordinary first derivatives at the average, with no quadratic terms in the unknown. All estimates in Radial use only boundedness, vanishing orders, algebraic identities and the differences of the four Ricci blocks. In particular they do not set an undifferentiated Ricci coefficient of the background to zero. In (3) of Radial the changes are as follows.

* $(E-1)t$ has an extra zeroth order multiple of the $rr$ source. The subtraction of the leading $M b_j$ is unaffected. Use up to two angular derivatives of the source and $H$ once for the time estimate.
* The trace identity is unchanged. The equation for the corrected one-form $P$ adds the $ra$ source, needed through one angular derivative. The identity for $w_j$ is unchanged.
* The corrected scalar transport for $\delta J+\operatorname{div}_{\bar\gamma} w_j$ adds the $ru$ source with no derivative. The time correction uses $H t$ as before. The relation defining $f_j$ is unchanged.
* The angular equation gains just its $ab$ source. The radial integral of a source is controlled by (2) of Radial, including after multiplication by $r$. Fixed-$r$ angular derivatives may be replaced by $\mathcal D$ derivatives with bounded coefficients, and any singular factors by increasing $N$.

These steps prove (3), for example with $k=3$ and sufficiently large $N$. No derivative ever falls on a character-dependent weight except in the estimates with $l$ and its derivatives. No uniform bound in $j$ on $\mathcal L_S$ is used. All fixed constants on the right of (3) may depend on the solution.

## 3. Converting an angular estimate to a bound for the metric

Let $\chi=e^s m_j$ and use $R=D+Y$ as in Radial. Suppose the weight on this character gives
$$
 \int l\left(|R v|^2+\chi^2|v|^2+
                  \rho|\nabla v|^2+l |v|^2\right)
       \le C\|e^\Phi \mathcal P y\|_{L^2}^2,\qquad v=e^\Phi y, \tag{4}
$$
on the whole cut cylinder for fields supported at large $s$ and flat at infinity. Choose $s_2>s_1$ above the maximum of $-\log R_0+\log\Gamma$ and above the lower threshold of (4). Apply (4) to $y=\eta y_j$, with the fixed cutoff of [Critical, Estimate §3](../Critical/Estimate.md#3-the-cutoff-and-both-conclusions). Use (3) on the fixed-$r$ region. Above $s_2$, $N_j^2$ costs at most a fixed constant times the integrals of
$$
       \rho^2\left(|Rv|^2+\chi^2|v|^2+|\nabla v|^2+l^2|v|^2\right),
$$
since $H$ acts by $i\chi$ and $Y-H$ involves a bounded first derivative and $O(\rho)H$. This is absorbed by shrinking $R_0$ and taking $s_2$ large. The weaker mass $l^2$ on the left of (4) suffices. All cutoffs and the constants can be chosen for all the weights used in a given application. We conclude from (3)–(4)
$$
 \| e^{\Phi-2s} U_j\|_{L^2(s\ge s_r)}
    \le C\left((1+l(s_2)) e^{\Phi(s_2)} D_j+
                     \|e^\Phi F_j\|_{L^2(s\ge s_r)}\right) . \tag{5}
$$
The factors $r e^{-s/2}$ for $w_j,f_j$ dominate a constant times $e^{-2s}$. The $D_j$ may be taken to be fixed norms through two derivatives of $U_j$ on $s_r\le s\le s_2$, so $\sum D_j^2<\infty$. They include the whole of the bounded region even where it extends below the fixed-$r$ domain. For this step $l$ is nondecreasing and $\Phi$ increasing. All constants in (5) are independent of the character and of the weight parameter once (4) is uniform.
