# The square-root test XV. Sharp Schur form for a stationary shell and failure of the amplitude mean up to power .9285

Following XIII. This time the local estimate contains **no choice of how to split edge charges and no weight**. The target is the scalar mean itself. The new result includes the sharp constants for the square power at the linear level.

## 1. The sharp linear shell problem

On the central four-cube let x be the vector of the 24 linear curvatures with their positive orientations. On each of the eight neighboring cubes let \(y_i\) be the analogous vector. Write \(u=\|x\|/2,\ v_i=\|y_i\|/2\). Assume the Maxwell equations on the 32 central links and exact linear curvatures on the entire patch. Then
\[
  \sum_i v_i^2\ \ge\ \tfrac14\left(8\|x_0\|^2+
           \tfrac{152}{11}\|x_1\|^2+\tfrac{104}{5}\|x_2\|^2\right).            \tag{1}
\]
Here \(x_k\) is degree k in the two transverse Walsh bits of each plane. Equality is possible for **every** closed x. By contrast \(\sum_i v_i\ge8u\) follows by the triangle inequality, since \(\sum_i y_i=8x\) by the componentwise harmonic equation. Indeed on each central plaquette d of the link equation vanishes and the four neighboring three-dimensional cubes give all needed Bianchi identities. Neither argument charges action outside the shell.

Here is also the exact solution for arbitrary positive weights on the neighbors. All formulas apply color by color. Write G for cellular curl on \(E_0\), d for the same incidence on one three-cube, \(R_i,P_i\) for restriction from the center to facet i on links and faces, respectively, with \(dR_i=P_iG\). In the linear theory gauge the normal links from the center to the outer vertices to zero. The change in the 12 tangential links of facet i is \(a_i\), equivalently the mixed faces with outward then tangential orientation. Thus
\[
 \sum_i R_i^t a_i=G^t x,\quad
 4v_i^2=\|P_i x\|^2+\|a_i\|^2+\|P_i x+d a_i\|^2 .
\]
This describes every extension subject to the equations on the central links. In particular there is no additional compatibility constraint on the opposite tangential data. The outside facets have disjoint added vertices.

Put \(T=(1+d^t d)^{-1}\) and
\[
 \begin{split}
 J_i&=R_i^t T R_i,\quad B_i=P_i^t(2-dT d^t)P_i,\\
 L&=G^t+\sum_i R_i^t T d^t P_i,\qquad
 H=(\sum_i J_i/w_i)^{-1}.
 \end{split}
\]
The inverse exists because the facet links cover the central links. Then
\[
 \min \ 4\sum_i w_i v_i^2=x^t A(w)x,\qquad
 A(w)=\sum_i w_i B_i+L^t H L,\quad
 a_i=T(R_i H Lx/w_i-d^tP_i x).                                               \tag{2}
\]
This follows by completing the strictly positive quadratic, imposing the linear constraint with multiplier \(H Lx\). In (1) the excess above the minimum is exactly \(\frac14\sum_i\|(1+d^td)^{1/2}(a_i-a_i^{\rm opt})\|^2\).

For unit weights form O on the 24 faces. Its planes are separate. Within a plane its entry at transverse Hamming distance r is
\[
                   \tfrac14[8+\tfrac{152}{11}(2-2r)+\tfrac{104}{5}(-1)^r].
\]
The short rational matrix certificate below gives \(G^t(A(1)-O)G=0\), and the respective multiplicities on the 17 closed dimensions are 6,8,3. For the latter, O preserves closedness since differences in a direction remove one Walsh bit and the three contributions to each component have the same input degree. This proves (1) on the image of G, which is precisely the closed space by cube contractibility.

## 2. A signed mode that obstructs powers near one

A possible discrete substitute for the continuum subharmonicity of the square root of the Maxwell magnitude is the estimate
\[
                 \sum_{i=1}^8 v_i^p \ \ge\ 8 u^p .                            \tag{3}
\]
For \(p=1/2\) this would pay the entire radial term of the square-root test in the linear limit. It fails, **even allowing power .9285**. To check the numbers use coordinates 0 through 3. Set
\[
 x_{01}=3-6b_2,\quad x_{02}=-3+6b_1,\quad x_{12}=-17+12b_0,
\]
where b is the corner bit, and set the other planes to zero. This is a closed field. Use the optimizer in (2) with the following weights, in order by axis with the lower facet first:
\[
        (1849,36812,31881,31881,31881,31881,10445,10445).
\]
The eight \(v_i/u\) are approximately \(4.797048,.296434,.339274\) (the latter four times), and \(.958046\) twice. The rigorous sums of their p-th powers are in the following intervals.

| p | sum |
|---|---|
|.5|(7.02215,7.02216)|
|.9285|(7.99976,7.99977)|
|.9286|(8.00023,8.00024)|
|1|(8.36666,8.36667)|

The sum is convex in p, equals 8 at zero, and thus is strictly less than 8 throughout \(0<p\le.9285\). No claim of optimal exponent is made. A useful test for improving this is that for \(0<p<2\), (3) on all linear patches is equivalent to
\[
       A(w)\big|_{\operatorname{im}G}\ \succeq\ 8 I
       \quad\text{as a quadratic form whenever}\quad
       \frac18\sum_i w_i^{-p/(2-p)}=1.
\]
Indeed minimizing the normalized weighted quadratic mean of \(v_i\) yields their p-mean squared by Hölder, using a limit at zero.

## 3. Exact stationary equations with extra shells

Consequently for \(0<p\le.9285\), any fixed B, **even**
\[
              \sum_i v_i^p \ge 8 u^p-B u^{p+1}                               \tag{4}
\]
fails for the actual Wilson sines, with arbitrarily small total action and any given finite number of extra stationary shells. Start with the tangent just constructed. The finite parameter family in XIII §3 realizes it as the first variation of an analytic family of exact stationary inputs, since the differential is onto the linear patch space. Equivalently one may first exponentiate the single-color potential and adjust the central links by \(O(t^3)\) for parameter t. The Jacobian in those links is \(G_{\rm full}^t G_{\rm full}\) restricted to \(E_0\), positive definite since a compactly supported zero-curl cochain there must be a gradient supported from \(V_{-1}\). One may also insert a second-color constant 03 curvature at order \(t^2\) before this correction. The pure first-color quadratic force vanishes, and this addition still leaves force \(O(t^3)\), but the marked plaquettes no longer commute.

Now apply XIII to keep the entire shell while extending to \(E_R\), even for any \(R=o(t^{-1/6})\). The resulting compact perturbations of identity have action tending to zero. The leading negative difference in (4) is of size \(t^p\), greater in absolute value than the allowance \(O(t^{p+1})\). This rules out an estimate at one prescribed anchor by imposing additional equations alone. It leaves open cancellation **between** anchors in a combined estimate. In particular there is no globally stationary counterexample here.

## 4. Certificate

The optimization that suggested the weights is not needed. Run this script with python-flint and assertions. It verifies the 32 by 32 rational matrix identity, checks closure and stationarity, solves the rationally weighted problem, checks its value and encloses the powers.
