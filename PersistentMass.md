# Mass at a contracting null end with persistent shear

**Paper theorem for audit.** We prove existence of a nonnegative extended limit of the ordinary Hawking mass on smooth contracting vacuum cones. The angular geometry may deteriorate by a small inverse power of the area radius. In particular when the normalized shear is square integrable in logarithmic time with values in $W^{1,p}$, $p>2$, existence of a **finite** nonnegative limit needs no separate bound on the angular metric. We also give trapped and untrapped cut tests for intermittent intervals of small shear. These tests use stronger angular control but allow infinite total squared shear.

Use the geometry of TipMass.md §§1–2 throughout, **without** its estimates (1). In particular the ambient spacetime is the smooth four-dimensional vacuum MGHD of smooth complete data on $\mathbb R^3$. A smooth embedded achronal future inward spherical sheet from a smooth ball on a spacelike Cauchy slice exists for $0\le s<\infty$. Its generator $L$ has $Ls=1$ and expansion $-2$. The metric of each cut is $e^{-2s}q_s$. Write $Q_s=q_s^{-1}$, $dA=dA_{q_s}$ independent of $s$, $\mathcal A=\int_S dA$, $D$ for the trace-free part of the mixed null shape, $\alpha=\mathrm{tr}(D^2)/2\ge0$, and
$$
 A_s(x)=\int_0^s\alpha(t,x)\,dt,\qquad B_s=e^{-s-A_s}.
$$
The torsion is $\omega$ in $\nabla_X L=(-I+D)X+\omega(X)L$, and $z$ is $e^{-2s}$ times half the conjugate expansion in the normalization $\mathbf g(L,\underline L)=-2$. We use the Gauss curvature $K_s$ of $q_s$, and write $\sharp_s$ for raising by $Q_s$. Norms unless marked otherwise refer to a fixed smooth metric and marking on the entrance sphere. Let $2<p<\infty$,
$$
 d_s=\|D(s)\|_{W^{1,p}},\qquad
 N(a)=\left(\int_a^{a+1} d_t^2\,dt\right)^{1/2},\qquad
 c_{\mathcal A}=\frac1{4\pi}\sqrt{\frac{\mathcal A}{16\pi}} .
$$

## 1. Mass theorem

Assume for some $0\le k<1/7$ and finite $C,H$ that
$$
       \|q_s\|_{W^{1,p}}+N(s)\le C e^{ks},\qquad
             \sup_{s,x}\int_s^{s+1}\alpha(t,x)\,dt\le H .          \tag{1}
$$
Here and below no bounds along the transverse null hypersurfaces are assumed. In $k=0$ the second bound follows from the first.

**Theorem 1.** There is a nonnegative finite measure $\lambda$ on the marked sphere with
$$
     -B_s z(s)\,dA\longrightarrow\lambda
                     \qquad\text{strongly in }W^{-1,r}
                       \text{ for some }r>2 .                      \tag{2}
$$
One can take $r=p$ if $k=0$ or if $W=0$ in the following alternatives. Set
$$
 W=\omega(0)-\int_0^\infty e^{-2t}
         (d\alpha+\mathrm{div}_{q_t}D)(t)\,dt\quad\text{in }L^p .
$$
The ordinary Hawking mass
$$
                 m_H(s)=c_{\mathcal A} e^{-s}\int_S(K_s-z(s))\,dA
$$
always tends to a limit in $[0,+\infty]$. More precisely the following hold.

* If $W=0$, then
$$
 \begin{split}
 &\big\|e^{-s}(K_s-z(s))\,dA-e^{A_s}\lambda\big\|_{W^{-1,p}}
                                      \le C' e^{-(1-7k)s},\\
 &\lim m_H(s)=c_{\mathcal A}\int_S e^{A_\infty}\,d\lambda,\qquad
                                A_\infty=\lim_s A_s .              \tag{3}
 \end{split}
$$
This includes the possibility $A_\infty=+\infty$, with the ordinary extended integral convention. In this case of zero $W$, the mass function differs from a nondecreasing function by an error of total variation $O(e^{-(1-7k)s})$ on $[s,\infty)$.
* If $W\ne0$, then for a.e. label with $W(x)\ne0$,
$$
 A_s(x)-(3-k)s\longrightarrow+\infty .
$$
For all sufficiently large $s$ one has $m_H(s)\ge c e^{(3-k)s}$ with $c>0$. In particular finite limiting mass requires $W=0$ and is then equivalent to integrability of $e^{A_\infty}$ against $\lambda$.

If $\int_0^\infty d_s^2\,ds<\infty$, then (1) holds for **every** $0<k<1/7$. In this case $W=0$, $A_\infty\in W^{1,p}$, and $e^{-s}(K_s-z(s))\,dA$ tends strongly in $W^{-1,p}$ to the finite measure $e^{A_\infty}\lambda$.

This is an end estimate at vanishing area, with no sign assumptions on the conjugate expansion and no assumed Hawking mass monotonicity. For background and comparisons with null mass and formation results see TipMass.md and IncomingTrapping.md. The exponent $1/7$ comes from first-derivative estimates below. No optimality is claimed.

## 2. Weighted spinors and a growth contradiction

We include details since a signed unweighted leading-mode comparison need not work for persistent shear. In the conventions of TipMass.md (6), (8) one has
$$
 \begin{aligned}
  q_s'&=2q_sD,\quad
     \omega'=2\omega-d\alpha-\mathrm{div}_{q_s}D,\\
  (B_s z)'&=B_s\big(-K_s+\mathrm{div}\,\omega^{\sharp_s}
                                                  +|\omega|_{q_s}^2\big),\\
  \int_S z|\varphi|^2\,dA
        &\le\int_S|(\mathscr D_{q_s}+
                    \tfrac12 T\!\cdot\!\omega^{\sharp_s}\!\cdot)\varphi|^2\,dA .
 \end{aligned}                                                       \tag{4}
$$
Divergence of vectors uses $dA$. The last line holds for arbitrary smooth negative-chirality surface spinors on every interior cut and the Clifford term without the factor $1/2$ acts with norm $|\omega|_{q_s}$. The bounded side and vacuum enter through this one-sided elliptic inequality as proved in IncomingTrapping.md §§2–3. Only two-dimensional tests will vary.

The fixed area determinant in dimension two gives $\|Q_s\|_{W^{1,p}}\le C_1 e^{ks}$ by cofactors. Both $q_s,Q_s$ thus satisfy the same bound in the uniform norm. Write $h(s)=1+s$. The following estimates follow from the coordinate formulas and the surface Sobolev product rules:
$$
 \begin{aligned}
  \|\Gamma(q_s)\|_p&\le C_1 e^{2ks},&
  \|K_s\|_{W^{-1,p}}&\le C_1 e^{5ks},\\
  \|\mathrm{div}_{q_s}D\|_p&\le C_1 e^{2ks}d_s,&
  \|\alpha(s)\|_{W^{1,p}}&\le C_1 d_s^2,\\
  \|d A_s\|_p&\le C_1 h(s)e^{2ks},&
  \|B_s\|_{W^{1,p}}&\le C_1 h(s)e^{-(1-2k)s}.
 \end{aligned}                                                       \tag{5}
$$
In (5), $d A_s$ with a subscript is the spatial differential of the scalar accumulated shear, distinct from the area element $dA$. The curvature terms have types $Q\,\partial\Gamma$ and $Q\,\Gamma\Gamma$. Integrating once by parts costs at most one derivative of $Q$ and a smooth area weight. We use $L^{p/2}\subset W^{-1,p}$ and the $W^{1,p}$ multiplier bound on $W^{-1,p}$ as in TipMass.md §3. The covector divergence of the mixed operator is $\nabla_j D^j{}_i$. The last line sums unit intervals. All constants may depend on the fixed bounds and initial fields.

The one-form equation gives
$$
 \omega(s)=e^{2s}W+w_s,\qquad
 w_s=\int_s^\infty e^{-2(t-s)}
       (d\alpha+\mathrm{div}_{q_t}D)(t)\,dt,\qquad
                  \|w_s\|_p\le C_2 e^{3ks}.                        \tag{6}
$$
Indeed the unweighted integrand has $L^1_t L^p_x$ norm $O(e^{3ka})$ on $[a,a+1]$. In particular the expressions defining $W,w_s$ converge. Set
$$
 F(s)=\int_S B_s|\omega(s)|_{q_s}^2\,dA,\quad
 X(s)=\int_0^s F(t)\,dt,\quad U(s)=\int_S B_s z(s)\,dA .
$$
Then $F(s)\le C_3 e^{(3+k)s}$. For every small fixed $\epsilon>0$, (4) gives
$$
 \begin{split}
 U'(s)&\ge (1-\epsilon)F(s)-C_\epsilon h(s)^2e^{-(1-7k)s},\\
 U(s)&\le (1/4+\epsilon)F(s)+C_\epsilon h(s)^2e^{-(1-7k)s}.
 \end{split}                                                         \tag{7}
$$
For the first line estimate the curvature by (5). Integrate the divergence by parts and bound its absolute contribution by $\epsilon F+C_\epsilon\int B_s|d A_s|_{q_s}^2\,dA$.

For the second line choose real smooth cutoffs $f_j$ supported in coordinate patches with $\sum_j f_j^2=1$. In each patch take a local negative-chirality unit vector of constant spin components in an oriented orthonormal frame, multiplied by $f_j\sqrt{B_s}$. The squared sum of Dirac norms in $L^2$ is bounded by $C h(s)^2 e^{-(1-7k)s}$. Indeed for the frame with first member $\partial_1/\sqrt{q_{11}}$, the only tangential connection one-form has components up to sign
$$
               \frac{\sqrt{\det q}}{q_{11}}\Gamma^2_{i1}.
$$
They have coordinate $L^p$ norm $O(e^{3ks})$. Contracting a one-form in $q_s$ costs at most $C e^{ks/2}$. The normal symbols are parallel for the product connection. The derivative of the scalar weight costs $\sqrt{B_s}|d A_s|/2$, controlled by (5). This proves the claimed Dirac norm bound. Use the last line of (4) and Young's inequality for the cross term to get (7).

Integrating the first line and comparing with the second gives $X\le \rho X'+C_4$ for $\rho=(1/4+\epsilon)/(1-\epsilon)$. Take $\epsilon$ so small that $\rho^{-1}>3+k$. If $X$ ever exceeds $C_4$ the difference grows at least as an exponential of rate $\rho^{-1}$, contradicting the upper estimate on $F$. Thus
$$
              \int_0^\infty F(s)\,ds<\infty .                      \tag{8}
$$
In particular by (6) and $\int B_s|w_s|_{q_s}^2\,dA=O(e^{-(1-7k)s})$,
$$
       \int_S |W(x)|^2\int_0^\infty
                    e^{(3-k)s-A_s(x)}\,ds\,dA(x)<\infty .          \tag{9}
$$
Here $|W|$ uses the reference metric. For each label with finite inner integral, monotonicity of $A_s$ bounds the integrand at $s$ by a constant times its integral on $[s-1,s]$. This proves the claimed pointwise assertion.

## 3. A strong limit at negative regularity

We first prove absolute integrability in $W^{-1,r}$ for the terms
$$
                     B_t(K_t-\mathrm{div}\,\omega^{\sharp_t}).      \tag{10}
$$
The curvature follows from (5) even for $r=p$. For the divergence, put $V_t=B_t\omega^{\sharp_t}$. In the fixed norms,
$$
 \|V_t\|_2\le C e^{-(1-k)t/2} F(t)^{1/2},\qquad
                   \|V_t\|_p\le C e^{(1+k)t}.
$$
In the first estimate use $|Q_t\omega|^2\le C e^{kt}|\omega|_{q_t}^2$. Choose $\theta<1$ sufficiently close to one that
$$
  \frac1r=\frac\theta2+\frac{1-\theta}{p},\qquad
        -\theta(1-k)/2+(1-\theta)(1+k)+2k<0 .
$$
This is possible since $k<1/7$. Interpolation, (8) and Hölder in time give $\int h(t)e^{2kt}\|V_t\|_r\,dt<\infty$. Now
$$
          B_t\mathrm{div}\,\omega^{\sharp_t}
                           =\mathrm{div}\,V_t+d A_t\cdot V_t .
$$
The product on the right is in $W^{-1,r}$ by $L^p L^r\subset W^{-1,r}$, using the two-dimensional embedding for the dual test space. This proves the claim.

If $W=0$, use (6) directly to take $r=p$ in (10). The same is true for $k=0$ even if $W\ne0$. Indeed in this case $A_s/s$, $s\ge1$, is equibounded in $W^{1,p}$ and hence equicontinuous. On the closed support of $|W|^2dA$, for every $\epsilon>0$,
$$
                         A_s\ge (3-\epsilon)s
$$
for all sufficiently large $s$, uniformly. Otherwise a uniformly convergent subsequence of $A_s/s$ has a limit strictly below 3 somewhere on this support and hence on a set of positive $|W|^2dA$ measure, contradicting (9). Thus $\|B_s e^{2s}W\|_p\le C_\epsilon e^{-(2-\epsilon)s}$, and the remainder in (6) gives $\|V_s\|_p=O(e^{-s})$.

Integrating the scalar equation in (4) now gives
$$
 -B_s z(s)=T_s-P_s,\qquad
 T_s=-z(0)+\int_0^s B_t(K_t-\mathrm{div}\,\omega^{\sharp_t})\,dt,\quad
 P_s=\int_0^s B_t|\omega|_{q_t}^2\,dt .
$$
Here functions are identified with densities by $dA$. The first term converges strongly in $W^{-1,r}$ to $T_\infty$, the second increases to $P_\infty$ in $L^1$ by (8). The distributional limit $\lambda=T_\infty-P_\infty$ is nonnegative. In fact, take a sequence with $F(s)\to0$ in (8) and repeat the second inequality of (7) with an additional fixed smooth scalar $f$ multiplying every spinor. The right side tends to zero and gives $\langle\lambda,f^2\rangle\ge0$. Test smooth square roots after adding a positive constant tending to zero to get positivity on all nonnegative tests. Hence $\lambda$ is a finite measure and $0\le P_\infty\le T_\infty$ as measures.

For completeness this order bound implies strong convergence of $P_s$ in $W^{-1,r}$. Positive measures dominated by $T_\infty$ have norm bounded by its norm, by testing absolute values in $W^{1,r'}$ (or smooth approximations of the absolute value). The tails $P_\infty-P_j$ converge weakly to zero by this bound, reflexivity and distributional convergence. By the convex combination lemma of Mazur there are finite convex combinations of arbitrarily small norm. Every later nonnegative tail is bounded above by each such combination once its time exceeds the largest index used. The same norm comparison proves strong convergence for all real times. This gives (2).

## 4. Removing the weight and estimating variation

Put $b_{st}=e^{A_s-A_t}$ for $t\ge s$. Thus $0<b_{st}\le1$ and
$$
            \|d b_{st}\|_p\le C(1+t-s)e^{2kt}.
$$
For each fixed $s$ multiplication of the limiting formula by $e^{s+A_s}$ is legitimate and gives
$$
 z(s)=-e^{s+A_s}\lambda+
       \int_s^\infty e^{s-t}b_{st}
       \big(K_t-\mathrm{div}\,\omega^{\sharp_t}
                                     -|\omega|_{q_t}^2\big)\,dt .    \tag{11}
$$
All terms represent distributions. The nonnegative square in the integral separately gives a finite measure for each $s$ by (8).

Suppose first $W=0$. The integral in (11), denoted by $R_s$, has $W^{-1,p}$ norm at most $C e^{7ks}$. For the curvature term use (5) and the multiplier bound $C(1+t-s)e^{2kt}$. The divergence costs $C e^{4kt}$ before multiplication by $b_{st}$, by (6). The square itself costs $C e^{7kt}$ in $L^{p/2}$ and uses just $|b_{st}|\le1$. Integration proves the bound since $7k<1$. This proves (3), by Gauss–Bonnet and monotone convergence of $e^{A_s}$ in the measure integral.

Here are details for the variation claim. With $J(s)=\int(K_s-R_s)\,dA$ one has
$$
            (e^{-s}J(s))'=-e^{-s}
                  \left(\langle R_s,\alpha(s)\rangle+
                                 \int_S|\omega|_{q_s}^2\,dA\right).       \tag{12}
$$
This follows either from (4) or by differentiation of $R_s=z(s)+e^{s+A_s}\lambda$, using Gauss–Bonnet. The square term already has the desired tail. An estimate of the other term by the product of separate norms would waste powers. Instead write
$$
 K_t-\mathrm{div}\,\omega^{\sharp_t}-|\omega|_{q_t}^2
                  =\mathrm{div}\,U_t^*+V_t^*,\qquad
      \|U_t^*\|_p\le C e^{4kt},\quad \|V_t^*\|_{p/2}\le C e^{7kt}.
$$
Use the coordinate divergence representation in (5), summing with a smooth partition of unity. In particular the divergence part of curvature involves only $Q\Gamma$ before differentiation. For fixed $s\le t$ and at each label,
$$
 \begin{aligned}
 \int_s^t \alpha(u)b_{ut}\,du&=1-b_{st}\le1,\\
 \int_s^t |d(\alpha(u)b_{ut})|\,du
                &\le 2\int_s^t|d\alpha(u)|\,du .
 \end{aligned}
$$
The second line follows from the first and $|d b_{ut}|\le b_{ut}\int_u^t|d\alpha(v)|\,dv$. Hence, taking absolute values after spatial integration by parts in (11),
$$
 \begin{split}
 \int_s^\infty e^{-u}|\langle R_u,\alpha(u)\rangle|\,du
    &\le C\int_s^\infty e^{-t}\left(\|V_t^*\|_{p/2}
              +\|U_t^*\|_p\int_s^t\|d\alpha(v)\|_p\,dv\right)dt\\
    &\le C' e^{-(1-7k)s}.
 \end{split}
$$
The nonnegative majorants justify the integral exchanges. Equation (12) proves the claimed error variation for $c_{\mathcal A}e^{-s}J(s)$.

If $W\ne0$, test (11) with one. The leading measure in $-z$ is nonnegative. After integrating the divergence by parts use Young's inequality with $d b_{st}=-b_{st}d(A_t-A_s)$, keeping half the square. The error from the divergence is bounded at time $t$ by
$$
          C\int b_{st}|d(A_t-A_s)|_{q_t}^2\,dA
                        \le C(1+t-s)^2e^{5kt}.
$$
The curvature costs at most $C(1+t-s)e^{7kt}$. Consequently
$$
 \frac{m_H(s)}{c_{\mathcal A}}\ge
       \frac12\int_s^{s+1} e^{-t}\int b_{st}|\omega(t)|_{q_t}^2\,dA\,dt
                                            -C e^{-(1-7k)s}.
$$
On that interval $b_{st}\ge e^{-H}$. By (6), $\|\omega(t)\|_2\ge e^{2t}\|W\|_2/2$ for all large $t$. The least eigenvalue of $Q_t$ in the fixed metric is at least $c e^{-kt}$. This proves the divergence rate in Theorem 1.

Finally if the full time integral of $d_s^2$ is finite, the $W^{1,p}$ algebra estimate for $q'=2qD$ gives
$$
 \|q_s\|_{W^{1,p}}\le C\exp\!\left(C\int_0^s d_t\,dt\right)
                            \le C e^{C'\sqrt{s}} .
$$
The bounds on $\alpha$ and $A_\infty$ follow from $\|\alpha\|_{W^{1,p}}\le C d_s^2$. Thus (1) holds with arbitrarily small positive $k$ and (9) forces $W=0$. The exponentials $e^{A_s}$ converge in $W^{1,p}$, so (3) gives the final norm limit. This proves Theorem 1.

## 5. Trapping on intermittent intervals

**Theorem 2.** Assume (1) with $k=0$ and $W=0$. The latter follows for example from finite limiting mass or from $\liminf_s A_s(x)/s<3$ for a.e. label. There exist $B,L<\infty$, $\eta>0$ and $a_0<\infty$ with the following properties. For a block $[a,c]$ starting at $a\ge a_0$ use the smallness test
$$
              \int_a^c(d_t+d_t^2)\,dt+
                      \int_c^{c+L}d_t^2\,dt\le\eta .              \tag{13}
$$
If $c=a+B$ and the test holds, the open block contains a smooth strictly future trapped graph cut when the limiting mass is positive (including infinite), and a smooth cut with strictly positive conjugate expansion when the limiting mass is zero. In the zero case **no** weakly trapped smooth graph takes values in any block satisfying (13), of any length.

In particular suppose just (1) with $k=0$ and $N(a)\to0$. Then $W=0$. Positive limiting mass is equivalent both to strict trapped graph cuts in every sufficiently late window of some fixed width and to arbitrarily late weakly trapped graph cuts of bounded oscillation. Zero limiting mass implies
$$
 \begin{split}
 &\|\omega(s)\|_p+\|K_s-z(s)\|_{W^{-1,p}}\to0,\qquad
 e^s|m_H(s)|\le C\left(\sup_{a\ge s} N(a)\right)^2 .
 \end{split}                                                       \tag{14}
$$
No summability of the right side is asserted.

### 5.1. Absolute errors on one block

Here are the changes to the graph proof of TipMass.md §§5–8. We supply the estimates since the mass measure on a block may now have arbitrarily large norm. Constants below are uniform for $k=0$, $W=0$. In particular $q_s$ stays uniformly positive by the determinant, and $\omega=w_s$ is bounded in $L^p$. Write $\|\cdot\|_{p,*}$ for the $L^p$ norm of the spatial function given by the time supremum of the fixed norm on $[a,c]$. Let $b_s=e^{A_a-A_s}$. On (13) with $0<\eta\le1$,
$$
 \begin{split}
 \sup_{[a,c]}\big(\|q_s-q_a\|_{W^{1,p}}+\|b_s-1\|_\infty\big)
          +\|db_s\|_{p,*}
          +\left\|\int_a^s(\mathrm{div}_{q_t}D)^{\sharp_t}\,dt\right\|_{p,*}
                    &\le C\eta,\\
 \|\omega\|_{p,*}&\le C(\eta+\sqrt{\eta}+e^{-2L}) .
 \end{split}                                                       \tag{15}
$$
The first line follows by integration exactly as in (16) of that note. For the second split the future integral (6) at $c$ and $c+L$. Up to $c$ the kernel is bounded by one and the time integral of the spatial norms is at most $C\eta$. On $[c,c+L]$ the kernel is bounded by $e^{-2(t-c)}$, and Cauchy–Schwarz on the linear term gives $C\sqrt\eta$ while the quadratic term costs $C\eta$. The rest is at most $C e^{-2L}$ by the uniform unit bounds. These pointwise-in-label majorants justify placing the supremum inside the norm.

With $R_s$ as in §4 we claim
$$
                   \|R_c-K_c\|_{W^{-1,p}}\le\epsilon(L,\eta),        \tag{16}
$$
where the right side can be made arbitrarily small by first taking $L$ large and then $\eta$ small. In (11) the part of the integral with $t-c>L/2$ costs at most $C\int_{L/2}^\infty (1+r)e^{-r}\,dr$ in that norm, including the corresponding part of the integral of $K_c$. On $[c,c+L/2]$, $\|\omega(t)\|_p\le C(\sqrt\eta+\eta+e^{-L})$ by (6). Also $b_{ct}-1$ has $W^{1,p}$ norm $O(\eta)$, and
$$
       \|K_t-K_c\|_{W^{-1,p}}\le C\int_c^t d_u\,du
                                           \le C\sqrt{L\eta}
$$
by TipMass.md (11). These estimates prove (16). In what follows $\epsilon(L,\eta)$ may increase by sums and fixed multiples of errors with this same smallness property.

Choose two smooth nonnegative densities $M_1,M_2$ relative to $dA$ approximating $\lambda,(e^{A_a}-1)\lambda$ respectively, each within $e^{-2c}$ in $W^{-1,p}$. These products and approximations are legitimate since $A_a$ is smooth and (2) holds with $r=p$. Use nonnegative local convolutions as in TipMass.md §5 and take both zero when $\lambda=0$. Then
$$
 \|M_1\|_{W^{-1,p}}\le C,\quad \int M_1\,dA=\lambda(S)+O(e^{-2c}),\qquad
 \|b_c z(c)+e^c(M_1+M_2)-K_a\|_{W^{-1,p}}
                     \le\epsilon(L,\eta)+C e^{-c}.                 \tag{17}
$$
Indeed $b_c e^{A_c}=e^{A_a}$ exactly and (15) controls the change in curvature by the same variation formula. There is **no** estimate of the size of $M_2$ in (17) and none is needed.

### 5.2. Solving the graph inequality

For a graph $s=u(x)$ let $y[u]$ be half the conjugate expansion. Set $M=M_1+M_2$. Propagate the last error in (17) backwards in the equation for $b_s z(s)$. Precisely, use the fixed Poisson decomposition of that error and of $K_a$ into mean plus divergence and the fields $F_t,G_t,Z_t,r_t$ of TipMass.md §5, with (15)–(17) in place of its (16)–(18). The estimates there use only the bounds just proved and the exponential kernels with $L^1$ norm at most one. They give
$$
 b_s z(s)=-e^s M+K_a+\mathrm{div}\,Z_s+r_s,\quad
 \|Z\|_{p,*}+\|\partial_s Z\|_{p,*}+\|r\|_{p/2,*}
                                   \le\epsilon(L,\eta)+C e^{-a}.
$$
In particular $\partial_s Z_s=Z_s-F_s$. Since $b'_s=-\alpha b_s$ and $Q'_s=-2D Q_s$, the exact graph identity (19)–(20) of that note becomes
$$
 \begin{aligned}
 b_u e^{-2u}y[u]&=-e^u(M_1+M_2)+K_a+\mathrm{div}\,Z_u+r_u+L_u u,\\
 L_u v&=\mathrm{div}(\mathcal B_u\,dv)+\mathcal C_u\cdot dv,\\
 \mathcal B_s&=b_s Q_s,\qquad
 \mathcal C_s=2b_s\omega^{\sharp_s}-Q_s db_s-\partial_s Z_s .
 \end{aligned}                                                       \tag{18}
$$
All coefficients are evaluated at the value alone of $u$, with the outside divergences taken after composition. For every continuous $u$ with values in the block, $\|\mathcal B_u-Q_a\|_\infty+\|\mathcal C_u\|_p\le\epsilon(L,\eta)+Ce^{-a}$.

When $\lambda(S)>0$ take $\sigma=(4\pi+2\mathcal A)/\int M_1\,dA$, and otherwise take $\sigma=0$. By (17) this parameter is uniformly bounded on all late blocks. Denote by $\Pi$ the zero-mean projection. As in TipMass.md §7 solve for a zero-mean $v$
$$
         \Pi L_u v=\Pi(\sigma M_1-K_a-\mathrm{div}\,Z_u-r_u).
$$
The inverse estimate for $\Delta_{q_a}$ there applies because of the uniform $W^{1,p}$ and ellipticity bounds. The small perturbation estimate from (18) and the bound for $M_1$ give $\|v\|_{W^{1,p}}+\|v\|_\infty\le C_0$, independent of the block length. The additive constant on the right after dropping $\Pi$ equals
$$
             \mathcal A^{-1}\left(4\pi-\sigma\int M_1\,dA
                          +\int(r_u+\mathcal C_u\cdot dv)\,dA\right).
$$
Choose $L$ large, $\eta$ small and $a_0$ large so that this is at most $-1$ in the positive case and at least $2\pi/\mathcal A$ in the zero case. Take $B>2C_0+2$. On blocks of this length satisfying (13), the map $u\mapsto a+B/2+v$ has a smooth fixed point by the compactness, continuity and bootstrap proof in TipMass.md §7. The right side of (18) reduces there to the additive constant plus
$$
                         (\sigma-e^u)M_1-e^u M_2 .
$$
This gives the two strict signs for sufficiently late blocks. Crucially only the **fixed** part of the mass measure was used in the projected equation.

If $\lambda=0$ the adjoint proof of TipMass.md §8 applies on any block satisfying (13). In detail the same contraction gives $\rho$ with mean one solving $\mathrm{div}(\mathcal B_u d\rho-\rho\mathcal C_u)=0$ with $\|\rho-1\|_{W^{1,p}}\le C(\epsilon(L,\eta)+e^{-a})$. For small errors $\rho>0$ and the pairing of (18) with $\rho$ is $4\pi+O(\epsilon(L,\eta)+e^{-a})>0$ by integration by parts. Thus no weakly trapped graph exists on that block.

Finally $N(a)\to0$ implies $A_s/s\to0$ uniformly by summing unit intervals, so $W=0$ by (9). Every fixed length block eventually meets (13). The criterion follows. In the zero case (6) gives $\|\omega(s)\|_p\le C\sup_{a\ge s}N(a)$ at late times, and (16) gives $K_s-z(s)\to0$ in $W^{-1,p}$. The mass estimate in (14) follows by integrating (12) to infinity, since $R_s=z(s)$ is uniformly bounded in $W^{-1,p}$ and the integral of $\|\alpha(t)\|_{W^{1,p}}$ on each future unit is bounded by $C(\sup_{a\ge s}N(a))^2$. This proves Theorem 2.

The two theorems do not equate a zero mass limit with regularity. They allow a singular measure and permit divergent shear, yet require a smooth sheet and quantitative control of its angular geometry. In particular an arbitrary compact trace of a terminal chronological past has not been shown to admit this description.
