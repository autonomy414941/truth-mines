# Weighted control of the mean and the leading polarizations

Use (4)–(13) of [Gauge](Gauge.md) and [Collar](Collar.md). All norms and integrals are on $D_*$, using smooth fixed invariant positive norms and density unless specified. A small coefficient $\eta=o(1)$ can vary between lines. In particular $\|a\|_\infty+\|r\|_\infty\le\eta$. Smooth coefficients of the reference are bounded in each required norm throughout.

## 1. A weighted mean estimate

We claim
$$
                \int |D a|^2 |r|^2=o(E^2).                       \tag{14}
$$
Here and below $o(E^2)$ means a bound by $\eta E^2$, including zero when $E=0$. Only the interior needs proof by Collar §2. Choose an invariant cutoff $\chi$ equal to one on that interior and compactly supported in $D_*$. Put
$$
  W=\chi^2 P(|r|^2),\qquad
  M^2=\int W|Da|^2,\qquad
  |D W|\le C\sqrt W\,B,\qquad \|B\|_2\le C E .
$$
The derivative inequality follows by Cauchy–Schwarz on each torus average, with $B$ a constant times $(P(|D r|^2+|r|^2))^{1/2}$. The connection and the positive norm can be chosen compatible. We have $\sqrt W\le\eta$ and $\|\sqrt W\|_2\le L$.

Apply (9) to $a$ by averaging the vacuum equations for $g_1$. Use $D_0 a$ of order zero and $(\mathcal D+C)a=0$. As in Collar §1 the equations in order $z,v,u,q$ have diagonal spatial Laplacian, with $D_iD_j(u-z)$ still present for $q$. Test the respective equations against the corresponding component of $W a$ and integrate by parts. The following are details of the error estimates.

* All linear terms of order at most one cost at most $C\eta(EM+E^2)$. Indeed $\|a\|_\infty\le\eta$ and $\int\sqrt W\,|Da|\sqrt W\le M L$. Differentiating $W$ in the principal part costs at most $C\eta M E$. The finite-rank terms with any fixed number of derivatives are bounded pointwise by $\eta$.
* For the nonlinear terms use $H=a+r$. The tests are invariant, so averaging need not be written on the remainder. The $W$-weighted derivative norm of $H$ is at most $M+\eta E$. After integrating by parts once in all $O(|H|) D^2 H$ terms, a derivative on the smooth coefficient of $D^2H$ costs $O(|DH|+|H|)$. A derivative on the test gives $O(W|Da|+\eta\sqrt W B)$. Together with (10) this bounds the nonlinear contributions by $C\eta(M^2+E^2)$. No unweighted derivative estimate for $a$ has been used.
* Thus the sum of the weighted squared derivative norms of $z,v,u$ is at most $C\eta(M^2+E^2)$, using stationary spatial ellipticity. The remaining mixed second derivatives in the $q$ equation cost, after integration by parts, at most $C\sqrt\eta(M^2+E^2)$ by this bound and the same $DW$ estimate.

It follows that $M^2\le C\sqrt\eta(M^2+E^2)$, proving (14). In the compact gauge, writing $a_c=b-g_0$, (13) and the smooth collar bounds consequently give
$$
                        \||Da_c||h|\|_2=o(E).                    \tag{15}
$$

One unweighted fact will also be useful. If $E\to0$, then $\|Da\|_{2,\mathrm{loc}}\to0$. Use the same argument with $W=\chi^2$ instead. Now $\sqrt W$ and $B$ have bounded norms and the weighted derivative norm of $H$ is at most $M+E$. Terms with $D W$ have the factor $\|a\|_\infty$, so $M^2\le o(1)(M^2+1+E^2)$ as required.

## 2. The compact error disappears

For every sequence with Hölder distance tending to zero and $E>0$ we have
$$
                              L/E\longrightarrow0 .             \tag{16}
$$
Otherwise on a subsequence $E\le C L$ and hence $E\to0$, since $r$ tends uniformly to zero. Then $r/E$ converges on a subsequence weakly in $H^1$ and strongly in $L^2$ to a nonzero stationary tensor $d_*$ obeying $(\mathcal D+C)d_*=0$.

This tensor is linearized vacuum. For detail, subtract the equation evaluated at $g_0+a$ from that at $g_1$ and project to $1-P$. The subtracted invariant Ricci tensor drops out. In local divergence form relative to fixed coordinates, the nonlinear remainder is a derivative of a smooth coefficient vanishing at zero times the first derivative of the change, plus smooth coefficients of products of first derivatives, lower quadratic terms and smooth higher terms. After subtraction the flux in this remainder has size
$$
                  O\big((|a|+|r|)|Dr|+|r||Da|+(|a|+|r|)|r|\big).
$$
In the remaining products of two derivatives the bound is
$$
                      C\big(|Dr|^2+|Da||Dr|+|r||Da|^2\big).
$$
Lower terms allow replacing $|Da|,|Dr|$ by $|Da|+|a|,|Dr|+|r|$ respectively. The first display is $o(E)$ in $L^2$ by (14). The second is $o(E)$ in $L^1_{\mathrm{loc}}$ by (14), $E\to0$ and the unweighted interior fact. Projection against a fixed interior test only enlarges its support by the compact torus. This proves the assertion distributionally.

On the collar of (12), $w/E$ is bounded in $H^2$ with zero Dirichlet data on $\partial D_*$. The pullback subtraction there gives $d_*=\mathcal L_{w_*}g_0$ for its weak limit $w_*$. Cut this field to zero away from the collar and subtract the resulting Lie derivative to get a compactly supported linearized vacuum tensor in $D_*$. The [compact action argument](../LocalCharges/Extensions.md#2-a-compact-spatial-action-instead-of-a-product-sweep) gives a Lie derivative with field zero on a collar. Its hypotheses hold since (1) provides a timelike reference Killing field near every point by freezing $\alpha$, the projected flow of $X$ lies in the torus, and the boundary generates the fundamental group. In the product alternative use [the product proof](../LocalCharges/Linear.md#1-a-distributional-gauge-lemma) instead. In both arguments only the **reference** is analytic in appropriate local coordinates. Adding back the subtracted field shows $d_*=\mathcal L_Zg_0$ on $D_*$ with stationary $Z\in H^2$ and zero boundary values. Now (7) gives $Z=0$, a contradiction. This proves (16) uniformly, with the corresponding inequality automatic if $E=0$.

## 3. Equations tested against the difference

For any fixed smooth invariant bundle map $A$ contracting the components in question we have
$$
            \int (A h)\cdot\operatorname{Ric}'_{g_0} h=o(E^2),
                \qquad
            \int (A h)\cdot\operatorname{Ein}'_{g_0} h=o(E^2).     \tag{17}
$$
In fact in the compact gauge subtract the equation at $b=g_0+a_c$ from that at $b+h$. The invariant curvature at $b$ pairs to zero. Use the two remainder bounds of §2 for $a_c,h$. Differentiating the test costs $O(E)$ in $L^2$, so the flux part is small by (15). In the second bound the term $|Da_c||Dh|$ is now multiplied by $|h|$ and costs $o(E^2)$ by (15), and the term $|h|^2|Da_c|^2$ obeys the same estimate. No unweighted bound on $Da_c$ is required here even if $E$ is large. For coefficient choices $A$ built from $b$ rather than $g_0$, a derivative on $A$ costs at most $C(1+|Da_c|)$, so (15) still suffices.

Write $u,v,q,z$ for the components of **$h$** as in (5). In the compact gauge $\|s\|_2+\|d\|_2=O(L)=o(E)$ by (8), (13), (16) and boundedness of $C$. We obtain
$$
  \|u\|_{H^1}+\|v\|_{H^1}+\|z\|_{H^1}
        +\|D_i q_{ij}\|_2=o(E),\qquad
         \int A^{ij,kl}D^a q_{ij}D_a q_{kl}=o(E^2)              \tag{18}
$$
for fixed smooth invariant coefficients. The index $a$ is raised with $g_0$.

In fact test the first equation of (9) by $z$ using (17), and integrate by parts. This gives $\|D_i z\|_2^2=o(E^2)$ since the divergence term after integration by parts costs $C E\|d\|_2$. Fixed lower-order terms cost $C E L$. By stationary ellipticity this controls $D_0 z$ as well, so $D_i v_i=o(E)$ in $L^2$. Testing the next equation by $v$ gives $\|D_i v\|_2^2=o(E^2)$, since all derivatives of $s,d,D_i v_i$ can be put on the test. The third equation tested by $u$ gives the corresponding estimate for $u$. Finally test the last equation against $A q$ and integrate by parts. All second derivatives except the wave term have a factor already controlled to first order. This proves (18). Frames or partitions need not themselves be invariant when writing an invariant contraction. The estimates apply globally to the split tensors.
