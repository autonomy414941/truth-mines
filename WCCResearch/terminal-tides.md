# Rotation and the endpoint index form on an endless null generator

**Research argument for audit, 29 December 2026.** This note gives tests along a necessary family of rays for the compact terminal-past obstruction. They work at either a finite or an infinite affine end. The last section realizes the thresholds by local Ricci-flat metrics. They are tests of generation, with no claim that a spacetime passing them is asymptotically flat or has complete future null infinity.

References for comparison are [Elbistan, Zhang, Gibbons and Horvathy, *Lukash plane waves, revisited*](https://arxiv.org/abs/2008.07801v4), especially (II.7) and §§IV–V, the logarithmic transformation and transverse system in [arXiv:2306.06516v3, §5](https://arxiv.org/abs/2306.06516v3), and the scalar inequalities of [Gesztesy, Littlejohn, Michael and Pang, arXiv:2003.12894v2, §§1–3](https://arxiv.org/abs/2003.12894v2). In particular the constant-profile characteristic roots and scalar Hardy and Rellich constants are classical. Here the question is nonnegativity of the **two-component index form** under a variable tidal field, with an extra condition on the point exponential when a supporting surface is present.

## 1. Normalization and translation limits

Use [terminal-directions.md](terminal-directions.md), §6. The affine parameter is $t$, the end is $\ell$, the positive scale is $r=\ell-t$ at a finite end and $r=t$ at an infinite end, and $dt=r\,ds$. Thus $s$ increases to infinity in both conventions. The trace-free screen tidal matrix is $\mathcal R$, in the convention $\ddot A+\mathcal R A=0$. Use
$$
     B(b)=\begin{pmatrix}b_1&b_2\\b_2&-b_1\end{pmatrix},\qquad
     Q=r^2\mathcal R=B(q),\qquad S=Y'Y^{-1}=mI+B(b),\qquad
     Y=A/\sqrt r .
$$
The point Jacobi tensor $A$ starts at zero with derivative $I$. The equations and bounds are
$$
   m'=\tfrac14-m^2-|b|^2,\quad q=-b'-2mb,\quad
   -\tfrac12\le m(s)\le\tfrac12\coth(s/2),\quad
   \sup_{a\ge1}\int_a^{a+1}|b|^2\,ds<\infty.                         \tag{1}
$$
They require only absence of conjugate points to the start through each proper prefix of the ray, and the vacuum trace equation. Surface support gives in addition $\|Y^{-1}(s)\|\to0$ by Proposition 4 of the companion note.

For every real two-vector test $X\in C_c^\infty((0,\infty))$,
$$
       I_Q[X]=\int (|X'|^2+|X|^2/4-X^T QX)\,ds
                =\int|X'-SX|^2\,ds\ge0 .                            \tag{2}
$$
Indeed $S'+S^2=I/4-Q$. Equivalently (2) is the affine index form on the variation $\sqrt r X$, with the endpoint term gone. Below, **nonnegative on a tail** means (2)'s inequality on all tests supported after some finite $s_0$. Exclusion means there is a negative test arbitrarily far out.

**Lemma 1.** From every sequence of translations $s_i\to+\infty$ one can extract a subsequence with limits on the entire real line, in the following senses on compact intervals. Constant orthogonal frame changes are also allowed at each $i$. Suppressing the translations in the notation,
$$
 \begin{gathered}
    m_i\to m_\infty\text{ in }L^p_{\rm loc}\ (1\le p<\infty),\qquad
    b_i\rightharpoonup b_\infty\text{ in }L^2_{\rm loc},\\
    |b_i|^2\,ds\rightharpoonup |b_\infty|^2\,ds+\nu,\qquad
    q_i\rightharpoonup q_\infty \text{ in }H^{-1}_{\rm loc},\\
    m_\infty'+m_\infty^2+|b_\infty|^2+\nu=1/4,\qquad
    q_\infty=-b_\infty'-2m_\infty b_\infty ,
 \end{gathered}                                                     \tag{3}
$$
where $\nu$ is a nonnegative Radon measure. In particular
$$
           I_{Q_\infty}[X]=\int|X'-S_\infty X|^2\,ds+
                                   \int|X|^2\,d\nu                  \tag{4}
$$
for every compactly supported smooth test on the line, with distributional pairing on the left.

*Proof.* Equations (1) bound the total variation and supremum of $m_i$ and the $L^2$ norm of $b_i$ on each fixed interval. Apply one-dimensional BV compactness, weak $L^2$ compactness and weak measure compactness diagonally. Lower semicontinuity with a nonnegative continuous weight gives $\nu\ge0$. The product $m_i b_i$ is bounded in $L^2$ and converges distributionally by strong times weak convergence, giving (3). Since $B(b)^2=|b|^2 I$, the additional term in (4) is scalar even for anisotropic concentration. Integration by parts in the distributional equation proves (4). If $\nu=0$, then $b_i\to b_\infty$ strongly in $L^2_{\rm loc}$ by comparing the weighted norms. The equation for $m_i$ then gives $W^{1,1}_{\rm loc}$ and locally uniform convergence of $m_i$.

In particular, a candidate leading profile may be ruled out by **one** negative full-line test even if one has only distributional convergence on a subsequence of log-scale translates. There was no pointwise bound on the rescaled curvature in Lemma 1.

## 2. A rotating projection test with no asymptotic hypothesis

For a smooth angle $\theta$ set $\omega=\theta'$, $e=(\cos 2\theta,\sin 2\theta)$ and $e^\perp=(-\sin 2\theta,\cos 2\theta)$. Use $u=b\cdot e$ and $v=b\cdot e^\perp$. For every constant $k\ge1$, (1) gives the pointwise identity
$$
 \begin{aligned}
     q\cdot e&=\tfrac k4+\omega^2/k-(km+u)'-D,\\
     D&=(k-1)(m^2+u^2)+(m+u)^2+k(v-\omega/k)^2,\\
     kD-(km+u)^2&=(k^2-1)u^2+k^2(v-\omega/k)^2.                     \tag{5}
 \end{aligned}
$$
For real smooth compactly supported $f$ write $E=\int(f'^2+f^2/4)$ and $V=\int\omega^2 f^2$. Integrate (5) against $f^2$ and use $2ff'(km+u)\le D f^2+k f'^2$. Varying the constant phase of the angle gives
$$
 \left|\int (q_1+iq_2)e^{-2i\theta} f^2\,ds\right|
 \ \le\ \inf_{k\ge1}(k E+V/k)=
       \begin{cases} E+V,&V\le E,\\ 2\sqrt{EV},&V\ge E .\end{cases}    \tag{6}
$$
For example, take cutoffs of height one which taper over bounded intervals at the ends of intervals of length $L\to\infty$, with bounded derivatives. If the weighted root mean square of $\omega$ tends to $w$, the limsup of the absolute weighted mean on the left is at most
$$
      \Lambda(w)=
         \begin{cases}1/4+w^2,&0\le w\le1/2,\\ w,&w\ge1/2 .\end{cases}       \tag{7}
$$
We keep the cutoffs. Sharp unsmoothed interval averages need not obey the same bound without endpoint control. If the projected real means saturate (7), take $k=\max(1,2w)$ in (5). The derivative term after integration costs $O(1)$ by (1) on the two ramps, so the weighted mean of $D$ tends to zero. This gives a constraint on the shears even for a variable rotation rate.

## 3. Constant logarithmic rotation and critical limits

Write $O(\theta)$ for counterclockwise rotation, $J_0=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$, $H=\operatorname{diag}(1,-1)$. For $w,a\ge0$, consider
$$
              Q(s)=a\, O(ws)H O(ws)^T .                              \tag{8}
$$
Reflections and constant frame rotations handle both signs of angular velocity and all phases.

**Theorem 2.** The full-line form of (8) is nonnegative exactly for $a\le\Lambda(w)$. If (8) at equality is a translation limit as in Lemma 1, then $\nu=0$, $S_i\to S_\infty$ strongly in $L^2_{\rm loc}$, and $D_\infty=O(ws)^T S_\infty O(ws)$ has the following possibilities:
$$
 \begin{array}{ll}
 0\le w<1/2:&
 D_\infty=\begin{pmatrix}0&w\\w&h\end{pmatrix},\quad
 c^2=1/2-2w^2,\quad c>0,\quad
 h\in\{c,-c,c\tanh(c(s-s_*))\},\\[3pt]
 w\ge1/2:& D_\infty=\begin{pmatrix}0&1/2\\1/2&0\end{pmatrix}.
 \end{array}                                                         \tag{9}
$$

*Proof of the threshold.* In rotating variables $X=O(ws)(u,v)^T$ put $a_0=1/4+w^2$. For $a=a_0$ integration of the mixed term gives
$$
       I_Q=\int\left[(1-2w^2/a_0)u'^2+v'^2+
                        2a_0(v-wu'/a_0)^2\right]ds .                 \tag{10}
$$
This is nonnegative for $w\le1/2$. For $w\ge1/2$ put $D_*=\left(\begin{smallmatrix}0&1/2\\1/2&0\end{smallmatrix}\right)$ and $S_*=O(ws)D_* O(ws)^T$. Direct differentiation gives $S_*'+S_*^2=I/4-w O(ws)H O(ws)^T$, proving nonnegativity at $a=w$. Convexity with the free form gives sufficiency for all smaller $a$.

For necessity one may directly use the Fourier symbol in rotating variables. At frequency $\xi$ its eigenvalues are
$$
             \xi^2+1/4+w^2\ \pm\sqrt{a^2+4w^2\xi^2}.                \tag{11}
$$
The determinant is $(\xi^2+1/4-w^2)^2+w^2-a^2$. Its minimum on $\xi^2\ge0$ is negative for $a>\Lambda(w)$. Smooth wide cutoffs of the corresponding complex mode give a negative compact test, and one real or imaginary part does also. Translating it in rotating variables gives the same exclusion on any tail. For profiles of forced rays the necessity also follows from (6).

*Proof at equality.* For $w\le1/2$ use $\Psi=O(ws)(1,0)^T$. For cutoffs $\chi_L$ equal to one on $[-L,L]$ and zero outside $[-2L,2L]$ with derivative bounded by $C/L$, (10) gives $I_Q[\chi_L\Psi]=O(1/L)$. Equation (4) thus forces both $\nu=0$ and $S_\infty\Psi=\Psi'$ everywhere in the almost-everywhere sense. This yields the displayed first column in (9). The remaining component satisfies $h'+h^2=1/2-2w^2$ on the line by the Riccati equation. It is locally absolutely continuous and then smooth. The entire solutions are precisely those listed, with only $h=0$ at $w=1/2$.

For $w>1/2$ the columns of
$$
                F=O(ws)\exp((D_*-wJ_0)s)
$$
solve $F'=S_* F$. Both $F$ and $F^{-1}$ are bounded since $(D_*-wJ_0)^2=-(w^2-1/4)I$. In the exact factorization using $S_*$ each cutoff column costs $O(1/L)$. Using (4) for the same two columns forces $\nu=0$ and $S_\infty=S_*$. Lemma 1 gives strong convergence throughout. This proves Theorem 2.

**Corollary 3 (selection by surface support).** Suppose the generator is supported as in Proposition 4 of the companion note, and
$$
 O(wT)^T Q(T+\cdot) O(wT)
     \ \longrightarrow\ \Lambda(w) O(w\,\cdot)H O(w\,\cdot)^T
          \quad\text{in distributions as }T\to\infty .               \tag{12}
$$
Then the rotating matrices $O(ws)^T S(s) O(ws)$ converge in $L^2$ on moving unit intervals to the constant matrix in (9) with $h=c$ in the low-rate case. Moreover,
$$
 \lim_{s\to\infty}\frac{\log\sigma_{\min}(Y)}s=0,\qquad
 \lim_{s\to\infty}\frac{\log\sigma_{\max}(Y)}s=
        \begin{cases} c,&w<1/2,\\0,&w\ge1/2.\end{cases}             \tag{13}
$$
In the first limit the numerator does grow to infinity.

*Proof.* For $w\ge1/2$ the limit in (9) is unique. For $w<1/2$, write $z=2m$. Every sequence of translates has a subsequence on which $z$ converges locally uniformly to a solution of $h'=c^2-h^2$ in (9). Thus $\operatorname{dist}(z(s),[-c,c])\to0$ and $z(s+1)-\Phi(z(s))\to0$ where $\Phi$ is the time-one flow of this scalar equation, defined on a neighborhood of the interval. It is increasing, strictly above the identity on $(-c,c)$. For any interior threshold $\alpha$, sufficiently late integer iterates above $\alpha$ remain above $\alpha$, since $\Phi(\alpha)>\alpha$. Hence the integer sequence has a limit, which must be a fixed point. The continuous parameter has the same limit by subsequence compactness and uniqueness of the limiting scalar flow. The value $-c$ would force $|\det Y|\to0$ by $(\log|\det Y|)'=z$, impossible by (10) of the companion note. This proves selection and the asserted convergence.

For detail on the exponents, in rotating coordinates $Z=O(ws)^T Y$ the transfer through each late unit interval converges to $\exp(D-wJ_0)$, where $D$ is the limiting rotating matrix. This follows from the $L^1$ error bound and Gronwall, with uniformly bounded transfers and inverses on fractional intervals. For $w\ge1/2$ the limit and inverse have spectral radius one. In a fixed adapted Euclidean norm both have norm at most $1+\epsilon$ for any given $\epsilon>0$, by conjugating a rotation or scaling the single nilpotent entry at $w=1/2$. For $w<1/2$ the limiting transfer in an eigenbasis is $\operatorname{diag}(1,e^c)$. Its sufficiently small perturbations preserve the cone $|v_1|\le |v_2|$, expanding the second coordinate there by at least $e^c-\epsilon$, and have norm at most $e^c+\epsilon$. Starting with a vector mapping into this cone at a fixed late time gives the lower bound for the largest singular exponent. The determinant gives the other exponent. Sending $\epsilon$ to zero proves (13).

## 4. The next terms for rotating amplitudes

Let $Q(s)=(\Lambda(w)+h(s))O(ws)H O(ws)^T$ on a tail. For positive and sufficiently large $s$, use
$$
  L_1(s)=\log s,\quad L_{j+1}=\log L_j,\quad
  P_j=L_1\cdots L_j,\quad p_j=P_j^{-2},\quad
  H_n=\sum_{j=0}^n p_j,\quad P_0=p_0=1,\quad H_{-1}=0 .
$$
Each assertion uses only finitely many logarithms.

**Theorem 4 (sharp tail tests).** For each fixed $n\ge0$ define the following finite sums $M_n$:
$$
\begin{array}{lll}
 0\le w<1/2:&
 C_w=\dfrac{1/4-w^2}{4(1/4+w^2)},& M_n=C_w H_n/s^2,\\[4pt]
 w>1/2:& C_w=\dfrac{w^2-1/4}{2w},& M_n=C_w H_n/s^2,\\[4pt]
 w=1/2:&& M_n=s^{-4}\left(\dfrac9{16}+
                               \dfrac58\sum_{j=1}^n p_j\right).
\end{array}                                                         \tag{14}
$$
Write $M_{-1}=0$ and $d_n=M_n-M_{n-1}$. Suppose
$$
               h=M_{n-1}+\gamma d_n+o(d_n) .                         \tag{15}
$$
If $\gamma>1$, generation is excluded by negative index on every tail. If $\gamma<1$, the index is nonnegative on a sufficiently late tail. It is also nonnegative when $h=M_n+o(d_{n+1})$, in particular for the exact finite sum. At $\gamma=1$ an arbitrary $o(d_n)$ remainder alone decides neither way, as is seen by taking the next coefficient on the two sides of one. No derivative control of the remainder is required. These are thresholds for the index, with no sufficiency claim for the nonlinear terminal-past problem.

### Scalar test identities

For $f$ compactly supported far enough to the right, the elementary change $f=\sqrt s\,g(\log s)$ gives
$$
       \int \left(f'^2-\frac{f^2}{4s^2}\right) ds=\int g'^2\,dL_1 .
$$
Iteration gives the inequality $\int f'^2\ge\int H_n f^2/(4s^2)$ and tests at the sharp coefficient
$$
    f(s)=\sqrt{sP_n(s)}\,\psi(L_{n+1}(s)-A),\quad
    \int \frac{p_n f^2}{s^2}\,ds=\int\psi^2,\quad
    \int \left(f'^2-\frac{H_n f^2}{4s^2}\right)ds=\int\psi'^2.         \tag{16}
$$
Use a fixed nonzero smooth compactly supported $\psi$ with $\int\psi'^2/\int\psi^2$ as small as desired by dilation, then send $A\to\infty$. For fixed $\psi,n$, the chain rule gives $|f^{(j)}|\le C_j\sqrt{sP_n}s^{-j}$ for $0\le j\le 3$ on the late support. In particular terms bounded in density by $C P_n/s^2$ have integrals tending to zero, even though individual terms at earlier logarithmic orders in (16) need not stay bounded.

### Low rate

For $w<1/2$ add $-h(u^2-v^2)$ to the integrand in (10). The coefficient of $u'^2$ is $4C_w$. For a positive leading term of $h$ nonnegativity follows immediately from (16) whenever $h\le M_j$ eventually for some $j$. This covers the subcritical and exact cases with such a leading term, using $j=n+1$ as necessary. If $n=0$ and $\gamma\le0$, the negative part of $h$ is $O(s^{-2})$. Bound $v^2\le2(v-wu'/a_0)^2+2(w/a_0)^2 u'^2$. Far out, the negative term is absorbed by the square and an arbitrarily small part of $4C_w u'^2$. The positive part of $h$ is $o(s^{-2})$ or zero, so ordinary Hardy finishes. Conversely take $u=f$ in (16), $v=w f'/a_0$. The terms $v'^2$ and $hv^2$ have vanishing integrals. The remaining energy equals
$$
       4C_w\int\psi'^2-(\gamma-1)C_w\int\psi^2+o(1),
$$
which is negative for a suitable $\psi$ when $\gamma>1$.

### High rate

For $w>1/2$ put $\lambda=w+1/2$, $\mu=w-1/2$, $\kappa=\sqrt{\lambda\mu}$, $R=O(-\kappa s)$ and $G=\operatorname{diag}(\sqrt\lambda,\sqrt\mu)$. Then $D_*-wJ_0=G(-\kappa J_0)G^{-1}$. Write $X=O(ws)GRy$. The exact critical factorization gives
$$
  I_Q=\int\left[y'^T W y'-h y^T V y\right]ds,\quad
  W=R^T\operatorname{diag}(\lambda,\mu)R,\quad
  V=R^T\operatorname{diag}(\lambda,-\mu)R.                            \tag{17}
$$
Over a period, $\langle W^{-1}\rangle=I/\beta$, $\beta=\kappa^2/w=2C_w$, and $\langle V\rangle=I/2$. Both $W$ and its inverse are bounded for each fixed $w>1/2$.

For sufficiency let $h_0$ be the explicit part of (15), or $M_n$ in the extra equality case. Set
$$
   b=\beta(\log\sqrt{sP_{n+1}})',\qquad
   B=b I-b^2 U-h_0 Z,\qquad U'=W^{-1}-I/\beta,\quad Z'=V-I/2,
$$
with bounded periodic symmetric primitives. Iteration of the scalar ground state identity, or direct differentiation, gives $-b'-b^2/\beta=\beta H_{n+1}/(4s^2)$. Completing the square against $W^{-1}B y$ leaves the potential
$$
 \begin{split}
   -B'-B W^{-1}B-hV
      &=\left(\frac{\beta H_{n+1}}{4s^2}-\frac{h_0}{2}\right)I
                                +O(s^{-3})-(h-h_0)V .               \tag{18}
 \end{split}
$$
Indeed $b=O(s^{-1})$, $b'=O(s^{-2})$, $h_0'=O(s^{-3})$, and the two primitive derivatives cancel the oscillatory terms. The scalar term is bounded below by a positive multiple of $d_n$ for $\gamma<1$, or $d_{n+1}/2$ in the extra equality case. This dominates both errors. In particular the sign-changing matrix $V$ creates no monotonicity assumption on $h$.

For necessity take a fixed unit vector $e$ and
$$
        y=f e+P f'e,\qquad P'=\beta W^{-1}-I
$$
with a bounded periodic primitive. Then $y'=\beta W^{-1} f'e+P f''e$. In the energy the leading coefficient of $f'^2$ is $\beta^2 e^T W^{-1} e$, with mean $\beta$. The potential at leading order is $h_0 f^2 e^T V e$, with matrix mean $I/2$. Replacing these periodic coefficients by their means costs $o(1)$ by integration by parts with bounded periodic primitives, since $|(f'^2)'|+|(h_0 f^2)'|\le C P_n/s^2$. Terms containing $f'f''$, $f''^2$, $h_0ff'$ or $h_0 f'^2$ also have vanishing integrals by (16). The $o(d_n)$ remainder paired with $f^2$ is $o(1)$ by the normalization there, and the terms with $f'$ are smaller. Thus the index is
$$
          \beta\int\psi'^2-(\gamma-1)(C_w/2)\int\psi^2+o(1).
$$
This proves the asserted threshold. In particular, taking the uncorrected trial $y=fe$ would generally give the wrong kinetic constant.

### Transition rate

At $w=1/2$ the index is exactly
$$
              \int\left[(u'-v)^2+v'^2-h(u^2-v^2)\right]ds.          \tag{19}
$$
For a lower bound, $h=O(s^{-4})$. Use the Hardy inequality for $v$ through order $n+2$. For large $s$, writing $a=H_{n+2}/(4s^2)-C/s^4>0$ gives
$$
  (u'-v)^2+a v^2\ge \frac{a}{1+a}u'^2
        \ge\frac{H_n+p_{n+1}/2}{4s^2}\,u'^2 .
$$
Put $z=\log s$, $u=s^{3/2}g(z)$ and $H_*=H_n+p_{n+1}/2$. The last kinetic integral becomes $\int H_*(g'+3g/2)^2\,dz/4$. Integrating the mixed term by parts and using that $H_*$ decreases gives at least
$$
         \int\left(\frac{g'^2}{4}+\frac9{16}H_*g^2\right)dz .
$$
The scalar Hardy inequality in $z$ supplies $\sum_{j=1}^{n+1}p_j(s) g^2/16$ under the integral from the derivative term. The potential is $-\int s^4 h g^2 dz$. This proves the claimed bound through order $n$ with a positive multiple of $p_{n+1}$ to spare.

For sharpness take $v=u'$. Then
$$
            \int u''^2 ds=\int(g''^2+\tfrac52 g'^2+\tfrac9{16}g^2)\,dz .
$$
The extra term $\int h u'^2 ds$ is bounded in absolute value by $C\int e^{-2z}(g'^2+g^2)dz$. At order zero choose a sufficiently wide fixed smooth cutoff $g$ and translate it far out. At order $n\ge1$ take the test (16) in $z$ at order $n-1$. The $g''^2$ integral and the exponentially weighted error tend to zero. Since $p_j(s)=p_{j-1}(z)/z^2$ for $j\ge1$, the surviving index equals
$$
         \tfrac52\int\psi'^2-(\gamma-1)\tfrac58\int\psi^2+o(1).
$$
This proves Theorem 4. The change in the scale from $s^{-2}$ to $s^{-4}$ at the transition agrees with the quartic zero of the determinant in (11).

## 5. Vacuum models and the scope of the test

On a strip $U_0<U<0$ use a Brinkmann plane wave with $x\in\mathbb R^2$,
$$
      \mathbf g=-2\,dU\,dV+|dx|^2-x^T\mathcal R(U)x\,dU^2,\qquad
      \mathcal R(U)=(-U)^{-2} Q(-\log(-U)).
$$
Choose $U_0$ close enough to zero for the prescribed smooth tail. The only possible Ricci component is $\mathrm{Ric}_{UU}=\operatorname{tr}\mathcal R=0$. The center $x=0,V=0$ is an affine null geodesic with parameter $U$. The transverse geodesic equation in this parameter is $x''+\mathcal R x=0$, where here the derivatives are in $U$. For the time orientation with $U$ strictly increasing on timelike curves, a timelike shortcut between two center points exists exactly when a transverse curve with zero endpoints has
$$
                  \int (|x'|^2-x^T\mathcal R x)\,dU<0 .
$$
Indeed twice the derivative of $V$ must be strictly greater than the integrand. Conversely add a positive constant to that integrand to achieve zero total change of $V$ and integrate. Piecewise smooth tests with zero endpoints and compactly supported smooth tests have the same negativity criterion by $H^1_0$ approximation on finite intervals. Changing $x=\sqrt{-U}\,X$ gives (2). Thus nonnegativity is precisely tail achronality in this model.

One can also realize **smooth support** on a shorter strip whenever the form is nonnegative. Start a point Jacobi tensor $A_*$ at any interior $U_*$ with zero value and derivative $I$. There can be no zero of its determinant later. Otherwise a nonzero Jacobi field with zero endpoints, extended by zero both ways, has zero form on a larger compact interval. Nonnegativity and polarization make it a weak solution there, impossible by its nonzero derivative at the first endpoint. Hence $P=A_*' A_*^{-1}$ is symmetric on $U_*<U<0$ and satisfies $P'+P^2=-\mathcal R$. Set
$$
                W=V-\tfrac12 x^T P(U)x .
$$
Then $\mathbf g^{-1}(dW,dW)=0$, and along any future timelike curve parametrized by $U$,
$$
                        2W'>|x'-P x|^2 .
$$
The sheet $W=0$ is smooth achronal, ruled by null curves including the center. A cut $U=U_1>U_*$ on it is spacelike. Locally it lies on the spacelike hypersurface $U+W=U_1$, since $dU+dW$ has squared norm $-2$. No timelike signal from its $W\ge0$ side can reach the center ray to the future of the cut, and the edge itself generates that ray. This proves sharpness with actual local support, even at the orders in (14). These strips impose no global Cauchy or spatial-infinity conditions. In particular they provide no counterexample on the vacuum data manifold.

## 6. Constraint-data consequence

On the open failure patch of [finite-locality.md](finite-locality.md), Theorem 4, one has the uniformly positive three-dimensional content family in [terminal-directions.md](terminal-directions.md), Theorem 2, and its residual companion property, Theorem 3. Every one of those generators satisfies (1)–(6) and the point-exponential condition. A large enclosing sphere need not lie in the hypothesized trapping-free region, but gives a finite-end family by the initial expansion sign. Inside a general smaller collar either affine possibility must be admitted. All translation profiles at the critical rates obey (9), with (13) when (12) holds, and none of the forbidden expansions (15) is possible there. These assertions are stable requirements on the **whole relation** in the sense of those two theorems. The expansions themselves have not been shown stable or generic.

A remaining problem is to obtain from the Einstein evolution of freely perturbed local data either a strict trapped surface in the specified region, or a violation of a necessary condition on enough of the ray relation to contradict the content or covering bounds. Divergence of a curvature variation norm somewhere on a terminal past does not supply such a violation. Neither the similarity exclusions nor this one-dimensional index test imply that every remaining incomplete ray is hidden from future null infinity.
