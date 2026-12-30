# A quartic obstruction at two loops and every fixed order on flat torons

30 December 2026, w-9c5a. Proof for review. This extends the [Gaussian discrepancy](toron.md) to every fixed truncation of the **single bare saddle** on the periodic four-dimensional SU(2) Wilson lattice with normalized, centered 81-shift transitions. The test uses the analytic dependence of the loop coefficients on the precision of the last step. We do not assume that expansion to be uniform in the number of steps. The conclusion concerns an attempt to obtain such uniformity.

## 1. The test and its scope

Use a fixed cubic terminal side $L\ge8$, $N=L^4$, stride $m=2^K$ with $K\ge1$. Take the two flat terminal fields $V(0)=1$ and $V(t)$ equal to $\exp(\mathbf i t)$ in direction 1, identity otherwise. Keep $Lt\notin\pi\mathbb Z$ fixed. Use $B$ for the bare inverse coupling, $\lambda_j=\kappa_j/B$ for the ratios of transition precisions to $B$, and set
\[
     v=1/\lambda_{K-1},\qquad x=v/B=1/\kappa_{K-1}.
\]
For fixed $K,L$ and **fixed positive ratios**, let $D_r(t;v)$ denote the coefficient in the large common stiffness expansion
\[
      -\log\frac{I_K(V(t))}{I_K(V(0))}
      \ \sim\ G_K(t;v)+\sum_{r\ge1} B^{-r}D_r(t;v).
 \tag{1}
\]
The coefficients also depend on the earlier ratios. Here $G_K$ is the one-loop difference of the toron calculation, and $D_1$ is the two-loop difference. Both classical actions vanish. For clarity, the coefficients can be defined with a dummy parameter $b\to\infty$ replacing $B$ in the bare action and all $b\lambda_j$ in the kernels. Evaluate them only afterwards at the desired ratio list.

**Theorem 1.** Each $D_r$ is rational in $v$. At fixed earlier ratios and depth,
\[
   D_r(t;v)=\frac{(-1)^r\,{\rm cum}_r(P)}{r!\,N^r}\,v^{2r}
                    +O_{K,L,t,\boldsymbol\lambda_{<},r}(v^{2r-1})
                   \qquad(v\to\infty),
 \tag{2}
\]
where $P=2\sum_{\mu<\nu}|g_\mu\times g_\nu|^2$ for four independent standard three-dimensional real Gaussians. All cumulants are positive. In particular
\[
      D_1=-72 v^2/N+O(v),\qquad D_2=2160 v^4/N^2+O(v^3).
 \tag{3}
\]
The degree and pole bounds below are uniform in depth. **The errors in (2)–(3) have no such bound here.**

**Theorem 2.** Take any sequence of depths and $B\to\infty$, with earlier precisions satisfying $c_0\le\kappa_j\le C_0 B$. They may depend arbitrarily on $B,K$ subject to these bounds, but keep them unchanged when varying the final precision. For a fixed integer $J\ge1$ put
\[
 \mathcal D_J(x)=\sum_{r=1}^J B^{-r}D_r(t;Bx),\qquad
 \mathcal R_J(x)=-\log\frac{I_K(V(t))}{I_K(V(0))}
                       -G_K(t;Bx)-\mathcal D_J(x),
 \quad d_J=4J+3J(18N-12).
 \tag{4}
\]
Use any compact interval $[a,b]\subset(0,\infty)$ of positive length for $x$.

* At **any $d_J+1$ distinct fixed points** of the interval, the maximum of $|\mathcal R_J|$ is at least $c B^J$ for large $B$. The constant may depend on the points. Moreover, outside at most $d_J$ exceptional fixed values of $x$ in the interval,
\[
                 \limsup_{B\to\infty} B^{-J}|\mathcal R_J(x)|>0 .
 \tag{5}
\]
There is a single subsequence working for all $J$ and all $x$ outside a countable set, with a positive lower bound depending on $x,J$. This also holds for sequences converging to those $x$.
* At **every** point of the interval, including a prescribed physical final precision, one has
\[
        \max_{0\le h\le d_J}|\partial_x^h\mathcal R_J(x)|
                                                   \ge c B^J
 \tag{6}
\]
for all sufficiently large $B$, with the same $c$ on the interval.

This rules out uniform accuracy of any fixed loop truncation in a neighborhood of the physical final precision when only that precision is varied. It also rules out a bounded analytic error with a common complex neighborhood there. There is no assumption of a small last precision in absolute units. The interval can lie near any fixed positive inverse precision. The test includes a schedule with $B\asymp K$ and with the earlier precisions given by the running two-loop input. Unlike the one-loop result, (5) by itself allows an exceptional **value** at an individually specified precision. A pointwise claim without that caveat would require additional estimates. The obstruction leaves open a running extraction, an explicit integral over the harmonic modes and a change of perturbative variables.

## 2. Separating the soft directions

At each flat saddle fix the internal block trees as in Section 2 of the [toron calculation](toron.md). In local real variables on the free links let $\mathcal E_0$ be the bare Wilson cost with unit coefficient plus all transition costs with their ratios **except the last one**. Let $\mathcal L$ be the last cost with unit coefficient, so the full classical function is
\[
                        \mathcal E_0+v^{-1}\mathcal L.
\]
Both are nonnegative, analytic near the saddle and stationary there. The uniqueness modulo internal gauges and the positive full constrained Hessian follow from the flat path argument of the toron calculation. Thus for fixed parameters Laplace expansion exists to any order. The Bessel amplitudes are smooth with the usual complete large-argument expansion near this saddle, since every mean length there is one. Outside a neighborhood the exponential cost is strictly positive on the compact quotient and the normalized amplitudes grow at most polynomially in the common stiffness. This also treats the zero-mean locus without expanding there.

Write $H_0=\mathcal E_0''(0)$ and $\mathcal L''(0)=Z^*Z$, where $Z$ takes the final input tangent to the last output mean direction. A vector in $\ker H_0$ has covariantly closed bare links, and its successive outputs must equal the angular derivatives of the preceding means up to the last input. Its image by $Z$ is in the space $E$ of covariantly closed **terminal** links. Indeed in a flat frame on the cover all closed tangents are gradients, and the path sums telescope to differences at retained roots, even for the centered connectors. $Z$ is injective there by positivity of the full constrained Hessian.

The image is all of $E$. To see its structure, untwist on the cover in the neutral and two charged sectors. At each nonzero shifted momentum a closed tangent is a gradient, by $h_\mu X_\nu=h_\nu X_\mu$ with $h_\mu=e^{i p_\mu}-1$. At zero momentum all four directions are possible. Hence $E$ is the orthogonal sum of covariant gradients and the constant one-forms in the invariant color space of the holonomy. For $V(0)$ the real dimension is $3N-3+12=3N+9$. For $V(t)$ it is $3N-1+4=3N+3$. Gradients lift by any fine extension of the site potential at retained roots. Constant harmonic components $u_\mu$ lift by $u_\mu/m$ on the bare grid. The lifted closed tangent and its successive images can be restored to the internal tree slices by internal gradients, leaving $Z$ unchanged. This proves surjectivity. In particular all three color directions of the constant modes occur at the trivial field. At a noncentral holonomy only the commuting color occurs.

Let $R:E\to\ker H_0$ invert this map and choose the linear complement $\mathcal W=\{w:\Pi_E Z w=0\}$, where $\Pi_E$ is orthogonal projection. Write the variables as $R s+w$, $s\in E$. On the complement let $H=H_0|_{\mathcal W}$ denote the positive restricted form and $J_0=Z|_{\mathcal W}:\mathcal W\to E^\perp$. The quadratic cost becomes
\[
             \frac1{2v}|s|^2+\frac12 w^*(H+v^{-1}J_0^*J_0)w.
 \tag{7}
\]
Define $C=J_0 H^{-1}J_0^*$ on $E^\perp$. The hard covariance in (7) is
\[
      H^{-1}-H^{-1}J_0^*(vI+C)^{-1}J_0 H^{-1}.
 \tag{8}
\]
Its entries have common monic denominator $\det(vI+C)$ of degree $\dim E^\perp$, are bounded at infinity for fixed parameters, and have poles only on the nonpositive real axis.


We need the uniform bound
\[
                          0\le C\le C_{L,t,c_0}\, B I\qquad (B\ge1)
 \tag{9}
\]
under the assumptions of Theorem 2. The Schur precision on $E^\perp$ after adding the last variance $v$ is $(vI+C)^{-1}$ by (7) with a variable terminal link on its right side. On these nonzero transverse momenta the inverse is also given by compressing the diagonal covariance in (6) of [the flat calculation](jets.md) to the orthogonal complement of gradients. For the two flat fields use the appropriate momentum shifts. Removing the final $v I$ leaves the bare term and the earlier noises. Every nonzero shifted momentum is bounded away from zero by a fixed positive constant depending on $L,t$. The bare term there is bounded uniformly in depth by the alias formula, and the earlier terms are bounded by
$C\sum_{\ell\ge1}4^{-\ell}B/c_0$ by the straight noise estimate in (9) of the toron calculation. The momentum-zero blocks are wholly inside $E$. This proves (9).

## 3. Quartic energy after hard minimization

The following reduction accounts for an important cancellation with diagrams containing two cubic vertices. Minimize $\mathcal E_0(Rs+w)$ in $w$ locally at fixed $s$, writing the analytic solution as $w_*(s)=O(|s|^2)$. The hard block $H$ is invertible. Use a further analytic coordinate change with identity linear part in $w$ at the origin, independent of $v$, to get
\[
               \mathcal E_0=U(s)+\tfrac12 w^*H w,
                    \qquad U(s)=\mathcal E_0(Rs+w_*(s)).
 \tag{10}
\]
For instance write the second-order Taylor integral in $w-w_*$ at fixed $s$ and take the positive square root relative to $H$. The full Gaussian part (7) is unchanged by this transformation. As $U\ge0$ and the Hessian vanishes on the soft directions, $U$ starts in degree at least four.

Write $s=d\varphi+u$ with $u$ the constant harmonic vector in the invariant color space, where the sign of the gradient is immaterial. **The quartic term of $U$ is**
\[
                           U_4(s)=2N\sum_{\mu<\nu}|u_\mu\times u_\nu|^2.
 \tag{11}
\]
Here $u$ is measured as a link value, so its squared norm in the terminal vector space is $N\sum|u_\mu|^2$.

For the upper bound, start with bare constant commuting background links and multiply them by $\exp(\epsilon u_\mu/m)$ in direction $\mu$. Apply a gauge realizing the extended gradient at first order. Set each earlier output equal to the direction of the preceding centered mean. Restore the internal trees smoothly, carrying the corresponding vertex changes across the finer grids. This history has tangent $R s$, by the characterization in Section 2. All earlier transition costs vanish identically. At noncentral holonomy the constant increments commute and the bare cost vanishes too. At the identity the bare plaquette log has quadratic coefficient $2u_\mu\times u_\nu/m^2$ by the quaternion commutator. Thus its fourth-order cost summed on $m^4N$ sites is the right side of (11). The soft coordinate of this path is $\epsilon s+O(\epsilon^2)$, which gives the desired upper bound on the quartic in (10).

For the matching lower bound at the identity take any smooth path with the specified tangent, including the minimizing one. Gauge away the bare first-order gradient by a smooth periodic vertex rotation. The harmonic part left on bare links is precisely $u_\mu/m$, as follows also by summing closed tangents around the period and telescoping at every step. Now the coefficient of order two in the log plaquette is $2u_\mu\times u_\nu/m^2$ plus a difference curl of the second-order link field. The latter has mean zero by periodicity, separately in each orientation and color. The sum of squares is minimized at zero such curl. The earlier transition costs are nonnegative. This proves the matching lower bound. At a noncentral holonomy the earlier upper bound of zero suffices. In particular simply evaluating the raw fourth derivative on a linear tree lift need not give (11).

## 4. Power counting and poles

For Laplace expansion in the dummy stiffness let $\epsilon=b^{-1/2}$, and rescale both $s,w$ in the new coordinates by $\epsilon$. Use (7) as Gaussian part. The negative log of the remaining integrand, dropping field-independent normalizations, is a formal series with the following terms.

1. The homogeneous degree $l\ge4$ term of $U$ comes with $\epsilon^{l-2}$. Its expectation power count in $v$ is at most $l/2\le l-2$, with equality only for $l=4$. Each pair of soft variables costs one power of $v$, and a hard pair is bounded at infinity by (8).
2. The last classical cost in the new coordinates, beyond its quadratic term, gives degree $l\ge3$ with factor $\epsilon^{l-2}/v$. The power count is at most $l/2-1=(l-2)/2$.
3. The log Jacobians, including the tree chart and (10), and the leading Bessel amplitudes have homogeneous degree $l\ge1$ with factor $\epsilon^l$. Higher Bessel corrections have degree $l\ge0$ with factor $\epsilon^{l+2a}$ for $a\ge1$ and at most $v^a$ from the final step. This follows by expanding the logarithm of the positive radial normalization at $b\lambda_j\rho$ with $\rho=1$ at the saddle. In particular the leading field-dependent term uses $\log\rho$, independently of the ratio. The count here is at most half the order in $\epsilon$.

These assertions are about each coefficient, with finitely many Wick contractions per order. The transformation (10) introduces no $v$ in any Jacobian. Soft and hard Gaussian variables are independent. Odd total orders vanish by parity. Taking the log of the normalized expectation uses products with the same additive order counts. At order $\epsilon^{2r}$ we have at most $2r$ inverse powers of $v$ from the classical vertices and at most $3r$ hard pairs since the total degree is at most $6r$. Thus a common denominator for the coefficient difference is
\[
                v^{2r}\det(vI+C_0)^{3r}\det(vI+C_t)^{3r},
 \tag{12}
\]
where $C_0,C_t$ denote (8)'s matrices for the two backgrounds. The numerator degree is bounded by the degree of (12) plus $2r$.

Only the $r$ copies of (11) can contribute a power $v^{2r}$. The harmonic link values for the trivial field are $\sqrt{v/N}\,g_\mu$. Thus $U_4$ has law $v^2 P/N$. The logarithm extracts its connected cumulant with the sign of $-\log\mathbb E e^{-zP}$ at $z=\epsilon^2 v^2/N$. At the noncentral field (11) vanishes. Subtracting the trivial-field action proves (2), including its sign, once we check the cumulants.


## 5. No loss at a higher connected order

Let $T=\sum_\mu|g_\mu|^2\sim\chi^2_{12}$. Then $P=T^2Y$ with $Y\ge0$ independent of $T$ by radial symmetry. For $M_n=\mathbb E P^n$, $a_n=M_n/n!$, set $\rho_n=a_n/a_{n-1}$ for $n\ge1$. We have
\[
        \rho_n=4(4n+18+20/n)\,
                       \frac{\mathbb E Y^n}{\mathbb E Y^{n-1}}.
 \tag{13}
\]
The angular ratios are nondecreasing by Cauchy–Schwarz. The radial factors, dropping the common 4, start with $42,36,110/3,39,42$, increasing from index two onward. Hence $\rho_n\ge\max_{i<n}\rho_i$ for $n\ge5$. For $2\le n\le4$ we have $\rho_n\ge(6/7)\max_{i<n}\rho_i$.

Set $b_n=\operatorname{cum}_n(P)/(n-1)!$. The formal logarithmic derivative gives $n a_n=\sum_{i=1}^n b_i a_{n-i}$. This identity does not require convergence of the moment series. Starting with $b_1=a_1>0$, positivity at earlier indices gives
\[
    b_n\ge n a_n-(\max_{i<n}\rho_i)
                   \sum_{j=1}^{n-1} b_j a_{n-1-j}
          =\big(n\rho_n-(n-1)\max_{i<n}\rho_i\big)a_{n-1}>0 .
\]
The last inequality uses the two bounds after (13). In particular $M_n/n\le \operatorname{cum}_n(P)\le M_n$ for $n\ge5$. Direct Wick contraction gives $M_1=72$, $M_2=9504$. Indeed each squared cross product has mean 6 and second moment 120 by conditioning on one vector, and two distinct such products have joint moment 60 if they share a vector and 36 otherwise. There are 12 unordered sharing pairs and 3 disjoint pairs. This gives $\operatorname{cum}_2(P)=4320$ and proves (3).

One can see the rate of divergence of the leading connected sector. Write $W=\sum_\mu g_\mu g_\mu^*$, so $P=(\operatorname{tr}W)^2-\operatorname{tr}(W^2)$. The essential supremum of $Y$ is $2/3$, attained in the support when $W$ is a positive scalar matrix. Hence $(\mathbb E Y^n)^{1/n}\to2/3$. Using $\mathbb E T^{2n}=4^n (2n+5)!/5!$ and the cumulant bounds gives
\[
             \lim_{n\to\infty}
          \left(\frac{{\rm cum}_n(P)}{(n!)^2}\right)^{1/n}
                               =\frac{32}{3}.
 \tag{14}
\]
This concerns the largest power of $v$ at each order. It is not a large-order estimate on the complete coefficients at fixed $v$.

## 6. Uniform obstruction without a uniform asymptotic expansion

The degrees in (12) allow a conclusion along the physical sequence, even when all lower Laurent coefficients in (2) depend on the earlier ratios. Put
\[
    Q_J(x)=x^{2J}\prod_{\sigma\in\{0,t\}}
                 \det(x I+C_\sigma/B)^{3J},
       \qquad P_J(x)=Q_J(x)\, B^{-J}\mathcal D_J(x).
 \tag{15}
\]
By (9) the monic $Q_J$ and all its derivatives are bounded on any fixed compact interval as above, with constants independent of $B,K$. It is strictly positive there. By (2) and (12), $P_J$ is a polynomial of degree exactly $d_J$ with **fixed leading coefficient**
\[
                             \frac{(-1)^J {\rm cum}_J(P)}{J!\,N^J}.
 \tag{16}
\]
Indeed only $r=J$ reaches that degree, and $B^{-J-r}(Bx)^{2r}$ has the necessary cancellation at $r=J$. The two complementary dimensions are $9N-9$ and $9N-3$. No bound on the other coefficients of $P_J$ has been used.

The exact log ratio on the compact interval is bounded with all derivatives of any fixed order in $x$, uniformly in depth. For example each final log kernel and each derivative has a uniform bound on the compact interval, since $|M|\le1$ and the Bessel normalizer is smooth and positive even at mean zero. There are $4N$ factors. The previous distribution is a probability independent of $x$, and the product likelihood has a uniform strictly positive lower bound. The Gaussian difference $G_K$ is $O(1+\log B)$ uniformly by (4) and (8)–(10) of [the toron calculation](toron.md). Its derivatives of positive fixed order are bounded too. To see this last claim directly, integrate (7) and include the normalized last Gaussian density. The $v$-dependent part in each negative log is $\tfrac12\log\det(vI+C_\sigma)$ up to constants independent of $v$. Differentiate $\log(x+\zeta/B)$ for the nonnegative eigenvalues $\zeta$ of $C_\sigma$.

The leading coefficient (16) is a fixed linear combination of the evaluations at any $d_J+1$ distinct points by polynomial interpolation. Their maximum is therefore bounded away from zero. By (15) and the preceding estimates this proves the fixed-probe assertion of Theorem 2. For (6) take $d_J$ derivatives of (15) and use the product rule, the uniform derivative bounds on $Q_J$ and (16). The exact and Gaussian pieces remain negligible after division by $B^J$.

Finally normalize the coefficient vector of $P_J$ by its largest absolute entry. This divisor is bounded **below** by (16) in absolute value. Along a subsequence the normalized polynomial converges coefficientwise to a nonzero polynomial of degree at most $d_J$. Off its real zero set the original absolute value has positive lower limit along that subsequence, also along any convergent choice of probes with such limit. Apply (15) again. A diagonal subsequence for all integers $J\ge1$ proves the simultaneous assertion. This proves Theorem 2.

## 7. Reproducible checks and counterexamples

`loops_checks.py` carries out the following tests.

* It compares (7)–(8) with direct inversion on the 49 free link coordinates per color of one step, at trivial, axially shifted and oblique momenta. The finite poles agree with the transverse alias covariance before the added final noise.
* On a periodic $2^4$ bare block it computes the full polarized quartic on the harmonic modes, first on the tree lift, then after projecting out the hard curl range. The expectations are 288 and 72. Omitting the subtraction of 216 would give the wrong two-loop coefficient. This tiny block tests the local algebra. The proof above uses ordinary larger periodic tori.
* A two-step nonlinear SU(2) test uses a random vertex gradient as well as constant link perturbations, restoring the directions of the actual 81-shift means at both steps. The scaled action agrees with (11), and it vanishes for the commuting foil at noncentral holonomy.
* Independent exact rational integration of the ordered eigenvalue spacings of the Gaussian Gram matrix checks the first 36 cumulants. In particular the factorial-normalized moment ratios initially **decrease**, so assuming full log convexity in the cumulant proof would fail.
* The polynomial test deliberately tunes an exceptional point in a rational example. The value vanishes at that point, while interpolation and derivatives both recover the same nonzero leading coefficient. It illustrates the qualification after (6). It does not assert the existence of a similarly tuned cancellation in the Wilson coefficients.

The large terms identified here occur at **fixed terminal volume** in the winding sector. They are different from the [infinite-volume extra flux logarithm](soft_flux.md). They do not by themselves determine the universal second beta coefficient or the nonperturbative physical gap.
