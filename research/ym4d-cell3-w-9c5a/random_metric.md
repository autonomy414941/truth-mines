# Gradient transport through the normalized random transitions

30 December 2026, w-9c5a. Proof for review. This extends [the deterministic curvature correction](curvature_metric.md) to the actual product spherical kernels in dimensions 3 and 4. It includes the derivative of the radial likelihood, short or zero means, and the dependence of the test gradient on the whole output. There is a strict gradient variance cost from the noncommutativity of SU(2). We use part of it to pass the curvature correction through the expectation. An application gives the bare time-zero gradient ceiling for a family of bounded spatial tests through $m\log m=o(\beta)$.

## 1. One step

Use the centered mean $M_e(X)$ on an output link $e=(y,\mu)$, $\rho_e=|M_e|$, $P_e=M_e/\rho_e$ where defined, and independent draws
\[
   d\mathcal K_e(Y_e\mid X)=
       z(\kappa\rho_e)^{-1}\exp(\kappa Y_e\cdot M_e)\,dY_e .
\]
Here $z(t)=2I_1(t)/t$, Haar is probability and the dot is in $\mathbb R^4$. Write $K_\kappa f(X)=\mathbb E[f(Y)\mid X]$. In Sections 1–5 expectations are at fixed $X$. The dimension $d$ is 3 or 4, $\sigma=2^{d-2}$ and $g=\nabla f(Y)$ in left coordinates.

Fix any $0<c<2$. There are a smooth gauge-covariant quadratic form $\mathcal M$, constants $C,R,\kappa_0$ and a choice of minimum periods, all depending only on $c,d$, with
\[
                   \tfrac12\|b\|^2\le\mathcal M_X(b)
                                       \le2\|b\|^2
\]
at **every** configuration. For all $\kappa\ge\kappa_0$, all inputs and smooth gauge-invariant scalars $f$,
\[
 \boxed{\quad
   \sigma\,\mathcal M_X(\nabla K_\kappa f)
       \le (1-c/\kappa)\,\mathbb E\mathcal M_Y(g)
                 + C\sum_{e=(y,\mu)}
                      r_y^2 \big[1+(\rho_e+\kappa^{-1})^{-2}\big]\,
                                              \mathbb E |g_e|^2 .
       \quad}
 \tag{1}
\]
Here $r_y$ is the largest fine plaquette chord in a box of radius $R$ around $2y$ in fine units. The form is a sum over sites, with only the $d$ components at that site in each summand. Its coefficients depend on bounded neighborhoods. The constants in the error are not claimed small. All factors in (1) are local except the dependence of the gradient itself on $Y$. In particular no volume factor enters.

## 2. A variance identity and a radial estimate

Let $b_e=\mathbb E g_e$, $V_e=\mathbb E|g_e-b_e|^2$, $t=\kappa\rho_e$, $Z=Y_e\bar P_e$ and $u=\operatorname{Im}Z$. At a zero mean one can take any $P_e$. Write $a(t)=\mathbb E\operatorname{Re} Z$. The left velocity field $X_i$ at link $e$ differentiates $f(\exp(s\mathbf i_i)Y_e)$ at zero, with an oriented imaginary orthonormal basis $\mathbf i_i$. The velocity fields satisfy $[X_i,X_j]=-2\epsilon_{ijk}X_k$. Their Haar divergence is zero and $\mathbb E X_i D=t\mathbb E u_i D$ by integration by parts. Thus
\[
         -2 b_e=t\,\mathbb E[u\times(g_e-b_e)],\qquad
               \mathbb E u_i u_j=(a(t)/t)\delta_{ij} .
 \tag{2}
\]
The second equality follows by applying the same identity to $u_j$ and using central symmetry. For $t>0$ take the component of the first identity along $b_e$, and use Cauchy–Schwarz and the two transverse variances. This gives
\[
               V_e\ge \frac{2|b_e|^2}{t\,a(t)}
                              \ge \frac2\kappa |b_e|^2.
 \tag{3}
\]
At $t=0$, $b_e=0$. This does not require $f$ to be gauge invariant. For the one-link function $u_3$ and $\rho_e=1$ the ratio $\kappa V_e/|b_e|^2$ tends to 2. Its gradient is $(\operatorname{Re} Z)\mathbf i_3+u\times\mathbf i_3$, and the radial variance is $O(\kappa^{-2})$. The constant 2 concerns this one-link variance estimate.

At $\rho_e>0$ the derivative of the conditional expectation with respect to an angular change of $P_e$ is $b_e$ by transporting the draw by left multiplication. Its derivative with respect to length, keeping $P_e$ fixed, is
\[
             v_e=\kappa\,\operatorname{Cov}(\operatorname{Re} Z,f),
               \qquad
             |v_e|\le C(\rho_e+\kappa^{-1})^{-1}\sqrt{V_e}.
 \tag{4}
\]
For the proof write $Z=\cos\theta+\omega\sin\theta$, with $\omega$ uniform on the unit two-sphere and polar density proportional to $\sin^2\theta\,e^{t\cos\theta}$ on $[0,\pi]$. It is unimodal: the logarithmic derivative $2\cot\theta-t\sin\theta$ vanishes once before or at $\pi/2$. For any unimodal density on this interval the Poincaré constant is at most $\pi^2$. Anchor at the mode, integrate the derivative on each side, apply Cauchy–Schwarz and use monotonicity of the density on that side in interchanging the integrals. The derivative of the conditional polar mean of $f$, integrating out $\omega$ and all other links, is $\mathbb E[\omega\cdot(g_e-b_e)\mid\theta]$. Its squared norm integrates to at most $V_e$. Finally $\operatorname{Var}(\cos\theta)\le C/(1+t)^2$ by integrating powers of $1-\cos\theta$ against the polar density. This proves (4). The angular and radial derivatives of the measure have different costs.

We also use a uniform bound on the derivative in the full four-vector $M_e$, with all other means held fixed:
\[
                |\partial_{M_e}\mathbb E f|
                  \le C(\rho_e+\kappa^{-1})^{-1}
                                             \sqrt{\mathbb E |g_e|^2}.
 \tag{5}
\]
For $t\ge1$ use the angular derivative with factor $1/\rho_e$ and (4). For $t\le1$ the one-link density is bounded above and below by constants against Haar, so its variance inequality follows from the sphere Poincaré inequality. Apply conditional Cauchy–Schwarz to $\kappa\operatorname{Cov}(Y_e,f)$ after averaging the other links. This includes $M_e=0$, where the derivative of $\mathbb E Y_e$ itself is $\kappa I_4/4$. A uniform bound on that derivative as $\kappa$ grows would be false.

## 3. A local metric with small random first variation

Use the form (1) of the deterministic estimate with each $F_{\mu\nu}(X,x)$ replaced by
\[
      B_{\mu\nu}(X,x)=
        \chi\left(L^{-d}\sum_{z\in\{0,\ldots,L-1\}^d}
            \operatorname{Ad}_{X_{[x,x+z]}}F_{\mu\nu}(X,x+z)\right).
 \tag{6}
\]
Use fixed coordinate-order paths. The smooth radial map $\chi$ is identity in a small ball and bounded in norm by twice its radius, with $\chi(0)=0$. Take this radius sufficiently small that for a parameter $\eta>0$ to be chosen,
\[
             \mathcal M_X(b)=\sum_y b_y^T A_y(X)b_y,\qquad
                             \|A_y(X)-I\|\le\eta .
\]
Here $A_y(X)$ are symmetric matrices on the $d$ link velocities at a site. The fixed integer $L$ will be large. All the necessary stencils are assumed to lift without identifications.

**Deterministic part.** The conclusion (2) of the deterministic estimate holds for this modified metric with $D_X^* b$ on the left in place of $(DP_X)^* b$, for any $b$ whose support has sufficiently small plaquettes in a fixed enlarged neighborhood. Recall $D_X=DP_X-G_P H_X$ with $H_X$ the average initial connector velocity. Only rows at the support of $b$ need be defined. In detail, on that neighborhood the cutoff is inactive by choosing the plaquette threshold small. In each translated term of (6) shift the summation variable by $z$. In the contraction against $F$, transporting the two factors of $b$ to the new site and replacing them by the components there costs a constant depending on $L$ times the local gradient of $b$ multiplied by the local norm of $b$ and the chord. For the fine term with $D_X^* b$ use its local approximation $2^{1-d} b+O(L_y+r_y B_y)$ in a tree frame, in the notation of (6) in the deterministic estimate, with boxes enlarged for the new paths. The resulting changes are bounded by $C_L\sum_y(r_y^2 B_y^2+r_y B_y L_y)$. Here $B_y,L_y$ denote the local norms of $b$ and its covariant differences, respectively. Absorb the latter term with the existing dissipation by Young's inequality. Every comparison is within a fixed distance of a nonzero entry of $b$, which justifies the local-support version. Thus
\[
                \sigma\mathcal M_X(D_X^* b)
                    \le \mathcal M_P(b)+C_L\sum_y r_y^2 |b_y|^2 .
 \tag{7}
\]

**Random part.** At a good site, assume all input chords in the required enlarged stencil are below a sufficiently small fixed threshold. The $\rho$'s in the output stencil are then at least $1/2$ and the links of $P$ are within $C_L r_y$ of 1 in a local frame. The following bounds hold there:
\[
 \begin{split}
 \|\mathbb E A_y(Y)- A_y(P)\|&\le C_L r_y/\kappa,\\
 \mathbb E\|A_y(Y)-A_y(P)\|^2
       &\le \frac{C}{\kappa L^{d+1}}
                         +C_L\left(\frac{r_y^2}{\kappa}
                                             +\frac1{\kappa^2}\right).
 \end{split}
 \tag{8}
\]
The first constant $C$ in the second bound is independent of $L$. To see the first estimate, hold the lengths $\rho$ fixed and write $Y_e=Z_e P_e$ with independent central $Z_e$. Their deviations from identity have moments of order $j$ bounded by $C_j\kappa^{-j/2}$ by the polar integral. Use principal exponential coordinates, whose linear means vanish. Taylor expansion of the difference of the expected and deterministic matrices gives a $C^1$ bound $C_L/\kappa$ as a function of the local $P$'s, by bounded mixed derivatives on the fixed product of groups. At all $P_e=1$ this difference vanishes exactly: each transported curvature vector after $\chi$ has expectation zero by simultaneous conjugation. This also holds at unequal lengths. Integration of the derivative gives the first bound. This argument avoids treating repeated occurrences of a joining link as independent.

For the second, the derivative of (6) at the identity is the average of the ordinary linear curls. Connector derivatives vanish there. Each of the two pairs of opposite differences telescopes inside the $L$-box, leaving $4 L^{d-1}$ edges of coefficient magnitude $L^{-d}$ per face component. The squared row sum in the sense of sum of squares is $4/L^{d+1}$. Independent centered increments therefore contribute the first term of the second bound. The derivative difference from the flat derivative costs $C_L r_y$ in the local frame and the quadratic Taylor remainder has second moment $O_L(\kappa^{-2})$. This proves (8).


## 4. Comparing the mean and random gradients

Invariance of $f$ implies $G_P^* b=0$. Indeed modifying all directions $P$ by site gauges, with the lengths fixed, leaves the expectation unchanged by the covariance of the laws. Differentiate using the angular formula. If some lengths vanish, the corresponding $b_e$ are zero and arbitrary choices of $P_e$ do not affect the argument.

Call a coarse site good when all fine chords within a fixed radius covering the local estimates are sufficiently small. Use the same indicator on every outgoing link at the site. Denote restrictions by $b^+$ and $g^+$, zero elsewhere. The restricted vector $b^+$ need not be co-closed, which is why (7) used the corrected derivative on arbitrary vectors. Set $V_y=\sum_\mu V_{y,\mu}$ and $V_+=\sum_{y\ {\rm good}} V_y$.

First, for any small $\eta>0$ use the choice of cutoff above, then $L$ sufficiently large and finally $\kappa_0$ sufficiently large. At each good site expand the random quadratic form at $g_y=b_y+(g_y-b_y)$. The quadratic fluctuation term contributes at least $(1-\eta)V_y$. The cross term involving $A_y(P)$ has zero expectation. Bound the remaining cross term by
\[
        \eta V_y+\eta^{-1}|b_y|^2
                                      \mathbb E\|A_y(Y)-A_y(P)\|^2 .
\]
Using (8) and $C_L r_y/\kappa\le\eta/\kappa+C_{L,\eta}r_y^2$ gives
\[
  \mathcal M_P(b^+)\le \mathbb E\mathcal M_Y(g^+)
                 -(1-2\eta)V_+
                 +\sum_{y\ {\rm good}}
                    (2\eta/\kappa+C_{L,\eta}r_y^2)|b_y|^2 .
 \tag{9}
\]
The order of the choices ensures that the $L$-dependent second-order terms in $1/\kappa$ are small after $L$ has been fixed.

For the good radial terms let
\[
                U=\sum_{e\ {\rm good}} (D\rho_e)^* v_e .
\]
The derivative of the length at a good row is at most $C r_y$ in local operator norm. This follows from smoothness and the vanishing of that derivative when all paths agree in a flat frame. Alternatively differentiate the average of the unit path products and use their $O(r_y)$ distance from the mean direction. Thus by (4), bounded overlaps, and $\mathbb E |g_e|^2=|b_e|^2+V_e$,
\[
 \sigma\mathcal M_X(D_X^* b^++U)\le
      \sigma\mathcal M_X(D_X^* b^+)+\eta V_+
                   + C_\eta\sum_{e\ {\rm good}}r_y^2\mathbb E|g_e|^2.
 \tag{10}
\]
For the cross term use Young with $\eta V_e$ for each summand and shift the local $r_y^2$ weights onto neighboring $b$'s by enlarging their neighborhoods. The pure square of $U$ costs $C\sum r_y^2 V_e$. Equations (7), (9), (10) leave a net subtraction at good sites of at least
\[
                (1-3\eta)V_+ -(2\eta/\kappa)\|b^+\|^2 .
\]
By (3) this is at least $(c/\kappa)\mathbb E\mathcal M_Y(g^+)$ by first taking $\eta$ small enough and then $\kappa_0$ large enough. Indeed it suffices that
$2(1-3\eta-c(1+\eta)/\kappa)-2\eta\ge c(1+\eta)$.

## 5. Short means and the whole lattice

Subtract $G_P H_X$ from the angular derivative globally, using $G_P^* b=0$. At bad links retain the full derivative in the ambient mean as in (5), and subtract the corresponding rows of $G_P H_X$ there as well. In this way the true gradient is $D_X^* b^++U$ plus a remainder supported within a **fixed stencil distance** of the bad sites. The squared norm of this remainder is at most
\[
                 C\sum_{e\ {\rm bad}}
                      [1+(\rho_e+\kappa^{-1})^{-2}]\,\mathbb E |g_e|^2 .
\]
All path derivatives of $M_e$ and the coefficients of $H_X$ are bounded by constants even for zero means. As the metric is block diagonal in the site index, the cross term with the good expression involves only the bounded enlargement of the bad set. Bound it by the last display and $C\sum_{e\ {\rm near\ bad}}\mathbb E|g_e|^2$, using the bounded angular and radial coefficients on good rows. For every site thus used, $r_y$ in a further fixed enlargement is at least the good threshold. It pays for both sums with a fixed constant. Finally $\mathbb E\mathcal M_Y(g^+)\le\mathbb E\mathcal M_Y(g)$ by the site decomposition. This proves (1) with one fixed radius covering all enlargements. In particular the argument has not differentiated a choice of direction at zero length.

## 6. Consequence for actual Wilson input on growing strides

Consider a smooth gauge-invariant terminal scalar $F$ on a fixed patch of the grid of stride $m=2^K$, with $|F|\le1$ and $\sup\|\nabla F\|\le D_*$, where $D_*\ge1$ may depend on the parameters. Let $f_K=F$, $f_j=K_{\kappa_j}f_{j+1}$ in dimension $d$. For $d=4$ the input is the homogeneous periodic Wilson field. For $d=3$ it is its spatial links at time zero, using the analogous centered 27-shift kernels on that slice only. Let $\beta$ tend to infinity, take $c_0\beta\le\kappa_j\le C_0\beta$, and assume
\[
             m\log(2m)=o(\beta).
 \tag{11}
\]
Use periods as in [the ordered estimate](ranks.md), sufficiently large multiples to contain the enlarged stencils. Then
\[
                  \mathbb E_{\rm bare}\|\nabla f_0\|^2
                                   \le C m^{2-d} D_*^2 .
 \tag{12}
\]
The same estimate holds in the time vacuum at fixed spatial periods, by taking allowed time periods to infinity. In particular for time-zero tests with $D_*^2\le C'\beta$ we have
\[
                  m\,\mathbb E_{\rm bare}\|\nabla f_0\|^2
                                                   \le C''\beta .
\]
There are no random inputs left in $f_0$ aside from the bare slice. The auxiliary spatial randomizations have been integrated out. This is the gradient scale required by (H3) in units of the stride, in the range (11). The condition on the derivative of $F$ includes functions such as $\cos(\sqrt{\beta}|\operatorname{Im}Y_p|)$ for a terminal spatial square, or a smooth fixed profile with bounded derivatives. The estimate alone gives no lower variance for such a choice.

Here is the probability input for both versions. For any prescribed $N$ the probability of a chord exceeding
\[
                  t_a=C_N\big[\sqrt{a\log\beta/\beta}
                                  +\ell_a a/\beta\big]
 \tag{13}
\]
at stride $a\le m$ is $O_N(\beta^{-N})$. In four dimensions this follows from (1) of the ordered estimate and the single-tile chessboard bound. For three spatial dimensions make the following changes to its proof. Repeat in **four-dimensional bare tiles** with the spatial slice inside, so that the thermal rectangle input still holds. All cell indices within a single experiment are three-dimensional and all rectangles spatial. Their smaller four-dimensional tiles have bounded covering multiplicity on the corresponding stride, just as for the full grid. Use $N_a=C_*(m/a)^3$, replace $r^{-1/8}$ by $r^{-1/6}$ in the propagated rank bound, and count $(D/a)^3$ sites in the straight averaging weights. In (10) there the sum is now bounded by $C r^{-1/6}$ by splitting at $a/d=r^{1/3}$. For squared errors the propagated rank term still gives exactly $(a/D)$ because $3\cdot2/6=1$. The required square and fourth moment rank sums still converge. For the site tests replace $a^4$ by $a^3$ in (12)–(13) there, preserving $N_a(a/d)^3=N_d$. The Euclidean row norm of the three-dimensional straight sum at ratio $l$ is $O(l^{-1/2})$ by its two tent factors and the one segment sum. The geometric series for the endpoint derivatives therefore still bounds all the iterated row norms. The binary split, compact remainder and cap estimates have the same bounds. This gives (13) with $p$ a sufficiently large multiple of $\log\beta$. Condition (11) implies $m\log\beta=o(\beta)$ by splitting at $m=\sqrt\beta$.

Let $X^j$ have the exact law of the iterated draws from this input and put $I_j=\mathbb E\mathcal M_{X^j}(\nabla f_j)$. Every $f_j$ is invariant and bounded by 1. For $j<K$ one has the deterministic **per-link** bound $|\nabla_i f_j|\le C\kappa_j$. Differentiate that single next conditional expectation in the ambient mean. At most a fixed number of its output rows depend on link $i$ and the covariance with the bounded test costs at most a constant per row. This bound is uniform through arbitrary short means and does not multiply along the chain. For $j=K$ use $D_*$. Also $f_j$ is supported on $O((m/2^j)^d)$ links by finite propagation. At stride $a=2^j$ apply (1), splitting each local weight at $r_y=t_a$. Below it all needed means are long by the fixed-stencil bound. Above it use the worst weight $C\beta^2$, the gradient bound $C(\beta+D_*)$ per link and (13) with a union over only a bounded neighborhood for each link. This yields
\[
    \sigma I_j\le
       (1+C t_a^2) I_{j+1}
       + C_N (m/a)^d \beta^{2-N}(\beta^2+D_*^2).
 \tag{14}
\]
The same argument supplies any desired fixed power $N$. Now
\[
             \sum_{a\le m}^{\rm dyadic} t_a^2
               \le C_N\big[m\log\beta/\beta+
                                    (m\ell_m/\beta)^2\big]=o(1).
\]
Multiply (14) by $\sigma^{K-j-1}$ and iterate. The normalized exceptional terms are summable even after a factor $(m/a)^{2d-2}$, for example with $N=20$. Since $m\le\beta$ eventually and $D_*\ge1$, they are $o(D_*^2)$. This proves (12).

## 7. Remaining condition on physical strides

More generally, keep the strict subtraction in (1). With $W_e(X)=r_y^2[1+(\rho_e+\kappa^{-1})^{-2}]$ define the actual weighted ratios
\[
            T_j=\frac{\mathbb E\sum_e W_e(X^j)
                              |\nabla_e f_{j+1}(X^{j+1})|^2}{I_{j+1}}
\]
when the denominator is positive. If it vanishes, the preceding $I_j$ vanishes by (1). On a long schedule with terminal $I_K=O(1)$, a sufficient condition for the rescaled spatial Dirichlet ceiling is
\[
                 \sum_{j<K}(C T_j-c/\kappa_j)
                                             \le \log\beta+O(1).
\]
This follows by iterating (1) and $\log(1+x)\le x$. Estimating these ratios needs control of where the **future test gradient** concentrates. A bound on the ordinary plaquette moment alone cannot be substituted for it. The volume loss in (14) makes that particular exceptional-set argument unsuitable at physical strides. No estimate here establishes two-loop running or non-collapse on those strides.

`random_metric_checks.py` checks (2)–(4) by polar quadrature, tests the zero-mean singular scale and boundary variance in (8), gives a repeated-edge counterexample to independent averaging of a transport, and checks the exceptional-volume powers. The argument for (1) uses the exact identities and bounds above, independently of these finite tests.
