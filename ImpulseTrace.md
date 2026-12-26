# The forced curvature impulse inside a nearly rigid sphere

Use the ball, normalization, light-cone reference and notation (1)–(10) of CapConcentration.md. All estimates in this note except the last assertion of §1 use the embedded inward collar with prescribed comparisons there. We need neither the lower bound for $H$ nor bounds on the interior outside the collar. We improve the dependence on the shear discrepancy, prove a local lower bound for total variation and identify the **signed** curvature impulse for sequences at the sharp energy scale. SharpCap.md realizes the bounds on complete smooth vacuum data. The reference rigidity alone does not give these rates.

## 1. Dependence on the size of the discrepancy

Use $h\in(0,1]$ for depth in this note and $d,\delta$ as in CapConcentration.md (2). Put
$$
 Z_h=\left\|\int_0^h |W|_T\,dt\right\|_{L^2(S^2)} .
$$
There are constants depending only on the sphere and collar bounds such that if $\delta\le1$,
$$
                     d\le C\big(\sqrt{\delta/h}+Z_h\big).            \tag{1}
$$
Consequently, for a large fixed $A$, if $d>0$ and the collar exists with the prescribed bounds through
$h=A\delta/d^2\le1$, then
$$
    Z_h\ge c d,\qquad
    \int_0^h\!\!\int_S |W|_T^2\,dA_{g_t}\,dt\ge c\,d^4/\delta,
    \qquad \sup |W|_T\ge c\,d^3/\delta .                            \tag{2}
$$
Here and below the area measure $dA_{g_t}$ refers to the inward parallel surfaces. The zero defect case is excluded by rigidity. By increasing $A$ one imposes $\delta\le1$ automatically here since $d$ is uniformly bounded.

Indeed put $D=\|\mathcal A(0)\|_{H^{-1}}$ with the resolvent convention of (11) there. Test the same identity at a good depth against $P=(1+\nabla_\sigma^*\nabla_\sigma)^{-1}\mathcal A(0)$. Now keep
$$
       \|P\|_{H^1}=D,\qquad \|P\|_{H^2}\le C,\qquad
       \|P\|_\infty\le C\sqrt D ,
$$
the last by interpolation to $H^{3/2}$ on the two-sphere. Split the last term there into $\mathcal A(0)-\mathcal A(t)$ and its product with $\Psi-I$. The latter is bounded by $C Z_h\sqrt\delta$ in $L^1$. The integrated derivative term costs $CD\sqrt\delta$ by (8) there. This gives
$$
 D^2\le CD\big(\sqrt{\delta/h}+Z_h\big)+C\sqrt D\,Z_h\sqrt\delta .
$$
If $D\le\delta$ the claim follows directly from $d\le CD$. Otherwise divide by $D$ to prove (1). Cauchy–Schwarz and metric comparison give (2).

There is also a version without a collar. Fix just (1) of CapConcentration.md including the lower bound on $H$. If $0<\delta\le c_0 d^2$, some minimizing inward normal segment of length at most $A\delta/d^2$ has
$$
                 \int (|W|_T+|k|^2)\,dt\ge c d .                    \tag{3}
$$
Use the short normal argument of §4 there with $b=A\delta/d^2$ and threshold $cd$ in place of $\eta$, taking $c$ small since $d$ is bounded. Failure gives a collar to $b/2$ with fixed comparisons and $Z_{b/2}\le Ccd$. Choose $A$ sufficiently large, $c$ sufficiently small, then $c_0$ small to ensure $b\le b_0$. This contradicts (1).

## 2. Localized total variation without an energy bound

Let $\mathcal A(t)$ be the matrix one-form of the spacetime spin connection in the transported reference frame, with $\partial_t\mathcal A=\mathcal F$ the radial-angular spin curvature. Use the spherical norm on the angular index and the real Hilbert–Schmidt norm on the matrices in this frame. In particular
$$
                  |\mathcal F(t,x)|\le C|W|_T(t,x).
$$
Consider any sequence with uniform comparisons, $\delta\to0$ and collar depths $0<h\le1$ with $\delta/h\to0$. Suppose $\mathcal A(0)\rightharpoonup^*\mathcal A_*$ in $L^\infty(S^2)$ in the markings. Such a subsequence always exists. For every continuous nonnegative $\chi$,
$$
 \liminf\int_{S^2}\chi\int_0^h|\mathcal F(t,x)|\,dt\,dA_\sigma
                  \ \ge\ \int_{S^2}\chi|\mathcal A_*|\,dA_\sigma.     \tag{4}
$$
If $d$ is bounded below the limit is nonzero, by compactness into $H^{-1}$ and (9) of CapConcentration.md. Thus a nonzero mismatch forces total variation on the corresponding part of the sphere. No equiintegrability or pointwise bound on the curvature is assumed.

To prove this use the metric projection $\Pi_\eta$ in the real matrix space onto the closed ball of radius $\eta\in(0,1)$ centered at $I$, and put $U=\Pi_\eta(\Psi)$. At any differentiability point let $P_\eta=D\Pi_\eta(\Psi)$. It has norm at most $\min(1,\eta/|\Psi-I|)$, with the bound interpreted as one at the center. At equality of the radii take the inner derivative. The chain rule holds almost everywhere, since the radial derivative of $|\Psi-I|$ in angular directions vanishes almost everywhere on its level set. For any matrix-valued one-form $V$,
$$
                   |P_\eta[V\Psi]|\le(1+\eta)|V|.
$$
This follows from the operator norm bound $|\Psi|_{\rm op}\le1+|\Psi-I|$. In particular this estimate costs no factor equal to the Hilbert–Schmidt norm of the identity. At any depth, (8) there gives
$$
 \|U-I\|_2\le C\sqrt\delta,\quad
 \|\mathcal A(0)-P_\eta[\mathcal A(0)\Psi]\|_1
                                \le C(\sqrt\delta+\delta/\eta^2) .
$$
Use the $L^\infty$ bound on $\mathcal A(0)$, splitting at $|\Psi-I|=\eta$. Now at a depth with $\|d_S\Psi+\mathcal A(t)\Psi\|_2\le C\sqrt{\delta/h}$ write
$$
 \begin{split}
 \mathcal A(0)={}&\mathcal A(0)-P_\eta[\mathcal A(0)\Psi]
             -d_S U+P_\eta[d_S\Psi+\mathcal A(t)\Psi]\\
             &+P_\eta[(\mathcal A(0)-\mathcal A(t))\Psi].
 \end{split}
$$
For every smooth matrix one-form $Q$ this gives
$$
 \begin{split}
 |\langle Q,\mathcal A(0)\rangle|
     &\le C\|Q\|_{C^1}(\sqrt{\delta/h}+\delta/\eta^2)\\
     &\quad +(1+\eta)\int_{S^2}|Q|\int_0^h|\mathcal F|\,dt\,dA_\sigma .
 \end{split}                                                        \tag{5}
$$
For smooth $\chi\ge0$ take $|Q|\le\chi$, pass to the limit, then let $\eta$ decrease and take the supremum. Smooth tests $\chi$ times smooth forms in the unit ball suffice by approximation in $L^1(|\mathcal A_*|dA_\sigma)$, using smooth approximation of continuous tests followed by constant rescaling. Continuous nonnegative weights follow by approximation from below. This proves (4).

For a quantitative variant, test (5) with a suitable element of a **fixed finite** set of smooth unit tests when $d\ge d_*>0$. Such tests give a uniform positive lower bound for at least one pairing by compactness of the bounded set of $\mathcal A(0)$ in $H^{-1}$ after closure, restricted to norm at least $d_*/C$. Thus even at $h=A(d_*)\delta$ one has $\int_{\rm collar}|W|_T\,d\mu_g\ge c(d_*)>0$, after increasing $A$ and reducing the defect threshold. Unlike the energy bound, this conclusion rules out arbitrarily small curvature mass hidden under very high peaks.

## 3. Signed trace and polarization

Suppose also that $h\to0$ and
$$
                 \delta\int_{\rm collar}|W|_T^2\,d\mu_g\le C_1 .
                                                                    \tag{6}
$$
At the same sequence of scales as in §2 one has the distributional convergence
$$
           \int_0^h (1-t/h)\mathcal F(t,\cdot)\,dt
                              \longrightarrow -\mathcal A_* .         \tag{7}
$$
In fact the error after adding $\mathcal A(0)$ is bounded on $C^1$ unit tests by $C(\sqrt{\delta/h}+\sqrt h)$. The same statement without the weight holds with the upper endpoint replaced by some $t_h\in[h/2,h]$. For the unweighted integrals the error tends to zero in relative measure of the terminal depth in $[h/2,h]$.

Indeed (8) and (10) of CapConcentration.md give
$$
 \begin{split}
 \| \mathcal A(t)(\Psi-I)\|_1
        &\le C\sqrt\delta\big(1+\sqrt h\,\|W\|_{L^2_T}\big),\\
 \mathcal A(t)&=(d_S\Psi+\mathcal A(t)\Psi)
                     -d_S(\Psi-I)-\mathcal A(t)(\Psi-I).
 \end{split}
$$
The first line is $O(\sqrt\delta+\sqrt h)$ by (6). The average of the $L^2$ norm of the first term of the second line is $O(\sqrt{\delta/h})$ by (8) there. The differentiated error is small on the tests by integration by parts. Use $\mathcal A(t)=\mathcal A(0)+\int_0^t\mathcal F$, then average in $t$ and apply Fubini. Averaging norms on the last half gives the terminal assertions by Markov's inequality. This argument works as soon as $\delta h\int_{\rm collar}|W|_T^2\to0$, with the corresponding error in the first line.

Through the fixed Lie algebra identification in (9) there the conclusion gives the signed radial-angular curvature of the **spacetime vector connection**. If the reference coefficients converge strongly in $C^1$ and the shape differences weakly, evaluate (7) on either limiting reference null vector and project tangentially. The answers are the negatives of the corresponding shape differences. For the round incoming datum with $B_-=-I$, $\omega=0$, $B_+=I+\sigma^{-1}N/2$, the two answers are zero and $-\sigma^{-1}N/2$. Thus (7) retains the polarization and sign. It uses the prescribed transport and an inward parameter. It is not a claim of convergence of the entire spacetime curvature without averaging or in arbitrary gauges.
