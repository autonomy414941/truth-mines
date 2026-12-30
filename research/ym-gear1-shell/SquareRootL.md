# The square-root test L. Fundamental radial currents, an arbitrary-order cubic spline inequality, and a quantitative angular condition on every nonflat saddle

We use XLIX with the constant test but **both** first-order equations. The radial current of the squared chord splits exactly into two pieces. A bound on one local four-by-four matrix then excludes a range of stationary fields without topology or a Bianchi error term. The spline entropy bound used here, with only the shorter difference, holds at **every order** by midpoint subdivision. We do not claim the two-difference estimate of [the half mesh](halfmesh-chiral-m067161-stationary-gap.md) follows from this proof.

## 1. Statement

On the full unit lattice in four dimensions suppose
\[
 \sum_p(1-\Re P_p)\le12\pi^2/11,\qquad |1-P_p|\le m\le1/3
\]
for a stationary SU(2) Wilson field. We use **chord** caps throughout. Form the number s in (4) from its corner data and the chosen cap m. The field is flat in each of the following cases.

| m | sufficient upper bound on s | spline order |
|---:|---:|---:|
| .1001 | 0 | 6 |
| .0953 | .1 | 6 |
| .0905 | .15 | 7 |
| .0849 | .2 | 7 |
| .0784 | .25 | 8 |
| .0724 | .3 | 8 |
| .068 | .334 | 8 |
| .066 | .35 | 9 |
| .0602 | .4 | 9 |
| .0494 | .5 | 10 |
| .0403 | .6 | 12 |
| .0265 | .8 | 16 |
| .01747 | 1 (automatic) | 20 |

The last entry gives an independent small-field check, not an improvement on the strongest reported all-sector range. The purpose of the larger entries is to force a numerical **lower bound** on the mixing of two radial maps for any counterexample, including when the field has zero topological charge. We make no assumption on the relative masses of the two chiral fields.

## 2. The local maps

Use \(z=x+\sigma/4\) on the half mesh, with measure \(1/16\) per point, denoting summation by \(\int_z\). Use the 24 slots of XLIX, three per group, with the same \(G,W,{\cal H}\). Set
\[
 h=h(z)=\left(\sum_{i<j}\ell_{ij}^2\right)^{1/2},\qquad
 N^2=\int_z h^2,\quad J=\int_z h^3,\quad
 {\sf D}=\int_z |G|^2,\quad P=1-{\cal H}^*{\cal H}/3.
\]
Here P is the orthogonal projection onto the zero group sums. The field equations and fundamental Jacobi give \(PG=G\) exactly. By XLIX (2) at constant weight and the triangle and quartic estimates,
\[
 {\sf D}\le (8/\sqrt6)(1+m/2)J,\qquad N^2=2S_{\rm def}\le24\pi^2/11 .             \tag{1}
\]
In detail for the six lengths l at a single corner, let L be the symmetric zero-diagonal matrix with entries \(l_{ij}\). Its four eigenvalues have sum zero and squared norm \(2h^2\). The sum of their cubes is at most \(4 h^3/\sqrt6\) by a two-value Lagrange multiplier calculation (the values are roots of one quadratic, with multiplicities \(1+3\) or \(2+2\)). This is six times the sum of the four triangle products. For the quartic, partition the six faces into three opposing pairs of complementary index sets. All cross pairs are adjacent. Thus the unordered sum of products of two adjacent squared chords is at most \(h^4/3\). The two terms of the price are bounded by \(8 h^3/\sqrt6\) and \(2h^4/3\), giving (1) since \(h\le\sqrt6 m\). If \({\sf D}=0\), all translates have the same plaquette chord for each orientation, by the transverse norms and the positive-real sine branch in plane. Finite action gives flatness.

In an edge slot replace W by
\[
 W'_l=\omega_l W_l,\qquad
 \omega_l=1/(1-(e_l+e'_l)/2),
\]
where \(e_l=y_{ij},\ e'_l=F_i y_{ij}\) as in XLIX. Elsewhere \(W'=W\). For a general slot vector Z put
\[
 \begin{split}
 a_i(Z)&=\sigma_i\sum_{\rm transverse\ in\ i} W'_l\cdot Z_l,\qquad
 b_i(Z)=\sigma_i\sum_{\rm in\ plane\ in\ i} W'_l\cdot Z_l,\\
 (RZ)_i&=(a_i(Z)+b_i(Z))/h,\qquad
 (TZ)_i=\sigma_i(a_i(Z)-b_i(Z))/h .
 \end{split}                                                                  \tag{2}
\]
Use zero at \(h=0\). Each map has four rows. Let
\[
 K_m=\frac23\left(1+\frac m2+\frac{m^2}{8}+
                         (1-m^2/2)^{-2}-1\right).
\]
Then at **every** corner, on arbitrary fields,
\[
                  \|RP\|^2,\ \|TP\|^2\le K_m.                                 \tag{3}
\]
The number in the table is the root mean square
\[
        s=\left(\frac1{{\sf D}}\int_z
              |G|^2\,\frac{\|RPT^*\|_{\rm op}^2}{K_m^2}\right)^{1/2}\le1 ,      \tag{4}
\]
taken zero for \({\sf D}=0\). It is a gauge-invariant measurement of the local cross matrix, weighted by the actual derivative energy.

To prove (3) write \(w=(1-m^2/2)^{-1}\), so \(1\le\omega_l\le w\). Test adjoints on a unit four-vector v. Put \(d_i=\sum_j l_{ij}^2,\ A=\sum_i v_i^2d_i/h^2\) with \(l_{ii}=0\). The diagonal terms of the projected square are at most \((2/3)(1+(w^2-1)A)\). For an off-diagonal pair i,j, the unmodified edge and triple terms combine by XLIX (3) to \(\tau(x^k)-y_i y_j\) for each remaining k. The change of the edge product has size at most \((w^2-1)l_{ik}l_{jk}\). For T, the change of signs on the edge terms occurs twice in each product, and the outer signs have modulus one. The total additional upper bound from all off-diagonal pairs is
\[
 \frac23(m+m^2/4+w^2-1) B,\qquad
 B=h^{-2}\sum_k\sum_{i<j}|v_i v_j|l_{ik}l_{jk}.
\]
For each k apply the pair-product bound on three numbers, giving \(B\le A\). Also \(2B+A=\|L|v|\|^2/h^2\le3/2\), since L has trace zero and squared Frobenius norm \(2h^2\). Thus \(B\le\min(A,3/4-A/2)\). Since \(w^2-1\le m+m^2/4\) in the indicated range, the combined bound is largest at \(A=1/2\). This proves (3). No constraint on the triple real products entered this step.

## 3. Exact current for the squared amplitude

Let \(r=RG,\ t=TG\), and \(z'=z+e_i/2\) with \(e_i\) now the coordinate vector. We have
\[
 h(z')^2-h(z)^2=
    \tfrac12 h(z)(r_i+t_i)(z)+\tfrac12 h(z')(r_i-t_i)(z').                       \tag{5}
\]
For \(\sigma_i=1\) the edge is of type \(S_i\). Only transverse faces change, and the sum of the two endpoint terms is
\(\sum (A_i+R_i)\cdot B_i\)
in the common normal gauge of XLIX, giving the difference of the squared chords. For \(\sigma_i=-1\) the edge is of type \(F_i\), so only in-plane faces change. Then \(G\) is preserved and the sign gives \(-\omega (X+Y)\cdot(X-Y)\) in each changed slot. This equals exactly the difference of the squared chords by \(e(2-e)\) for the sine square. When h is zero the incident W's are all zero, so the product rule is still valid.

Define
\[
 {\cal E}_1(h)=\int_z\sum_i (h(z')+h(z))(h(z')-h(z))^2 .
\]
Dividing (5) squared by \(h(z')+h(z)\) and applying weighted Cauchy gives
\[
               {\cal E}_1(h)\le\tfrac12\int_z h(|r|^2+|t|^2).                  \tag{6}
\]
This uses both orientations and includes no inverse amplitude at a zero.

## 4. A short entropy inequality at every spline order

Let \(B_n\) be the centered cardinal spline, the n-fold convolution of the indicator of \([-1/2,1/2]\), and let
\[
       f(y)^2=\sum_z h(z)^2\prod_{j=1}^4 B_n(2(y_j-z_j)).
\]
The weights sum to one and \(\|f\|_2=N\). For **all integers \(n\ge2\)**,
\[
                   J-\int_{\mathbb R^4} f^3\le(n/16)\,{\cal E}_1(h).            \tag{7}
\]
Here is a proof. First work on one integer line with data \(H_i=h_i^2\). Use the convex edge cost
\[
 E(a,b)=(a-b)(\sqrt a-\sqrt b)
        = \int_0^1\frac{(a-b)^2}{2\sqrt{ta+(1-t)b}}\,dt .
\]
For convexity, the quadratic-over-linear function \(d^2/s\) is convex and nonincreasing in positive s, so putting a concave square root in its denominator preserves convexity. Include zeros by continuity. Write \({\cal E}=\sum E(H_i,H_{i+1})\). The midpoint loss satisfies
\[
       (a^{3/2}+b^{3/2})/2-((a+b)/2)^{3/2}\le(3/16)E(a,b).
\]
Use the tangent lower bound for \(u^{3/2}\) at \(u=((\sqrt a+\sqrt b)/2)^2\).

Subdivide the line by inserting arithmetic midpoints of H. The **unscaled** edge sum becomes exactly \({\cal E}/2\), since the two increments in H are equal and the square-root increments telescope. The loss of the sum of \(H^{3/2}\), now giving the refined lattice half weights, is at most \(3{\cal E}/32\). Next apply \(n-2\) adjacent arithmetic averages on the refined line. Each loses at most \(3{\cal E}/64\), since convexity keeps the unscaled edge sum at most \({\cal E}/2\). This level therefore costs at most \(3n{\cal E}/64\), and the **weighted** edge sum is at most a quarter of its old value. Repeat. The geometric sum is \(n{\cal E}/16\).

For the limit, the normalized subdivision mask is the law of n independent fair bits summed and centered, since the midpoint insertion alone has the two-bit mask. After p levels the mass originally at one point has spread by the law of the sum of n independent centered uniform binary fractions with p bits. As a step density on intervals of length \(2^{-p}\) this tends uniformly to \(B_n\). Indeed adding a uniform cell to one fraction makes it continuous uniform. Convolving with a second discrete fraction gives the triangular spline up to \(O(2^{-p})\) by interval counting. Couple the remaining fractions with continuous uniforms within \(2^{-p}\) and use the Lipschitz bound on the triangle. This proves convergence for finite data, and truncation gives the general result. Half-grid shifts produced by centered masks do not change the integral.

Apply this interpolation in each axis. The loss on a later axis is controlled by its original edge sum by convexity of E and mass preservation of all earlier interpolations. Rescale the mesh to \(1/2\). This proves (7) without a Gram matrix. The statement does not give the separate entropy discounts obtainable from longer edges.

## 5. The derivative and final constants

Let \(n\ge3,\ p(t)=B_n(t),\ p_\pm(t)=B_{n-1}(t\mp1/2)\), and put
\[
     k_n=\int\frac{(p_++p_-)^2}{4p},\qquad
     l_n=\int\frac{(p_+-p_-)^2}{4p}
\]
with the integrals on the support. Then
\[
             \|\nabla f\|_2^2\le\int_z(k_n|r|^2+l_n|t|^2).                     \tag{8}
\]
Indeed differentiate \(f^2\) in direction i using \(B_n'=p_- -p_+\). Pair neighboring contributions by (5). After dividing by \(2f\), the result is a sum with the original product weights multiplied by \(h/f\) and
\[
        \frac{p_++p_-}{2p}r_i+\frac{p_+-p_-}{2p}t_i
\]
at argument \(2(y_i-z_i)\), since the forward difference is attached to the kernel at \(z+e_i/4\). Apply Cauchy with the product weights, then integrate. The mixed kernel integral is zero by parity. One may first replace f by \(\sqrt{f^2+\epsilon^2}-\epsilon\), use the same upper bound and pass by lower semicontinuity. All sums are finite locally.

Use the continuum cubic Gagliardo–Nirenberg upper constant .074184 from Lane–Emden III (3), including its independent radial shooting check. Equations (1), (6)–(8) imply
\[
 {\sf D}\le (1+m/2)\int_z(a|r|^2+b|t|^2),\qquad
 a=g k_n+nm/4,\quad b=g l_n+nm/4,\quad
 g=\frac{16\pi}{\sqrt{11}}\cdot .074184.
\]
For each corner put \(s_z=\|RPT^*\|/K_m\). The squared norm of the stacked map with rows \(\sqrt a RP,\sqrt b TP\) is at most
\[
       \tfrac12 K_m\big(a+b+\sqrt{(a-b)^2+4ab s_z^2}\big).
\]
This follows by comparing its product with its transpose on two four-vectors, using (3) and the exact off-diagonal norm. Apply \(PG=G\) and Jensen in the probability \(|G|^2/{\sf D}\) with the half-mesh measure. A nonflat field requires
\[
               1\le (1+m/2)K_m
                       \frac{a+b+\sqrt{(a-b)^2+4ab s^2}}2 .                    \tag{9}
\]
This proves the result by the rational inequalities in katospline.py.

For explicit checking on each subinterval of the unit knots, take the Bernstein coefficients in degree \(n-1\) of p and of \(p_+\pm p_-\), using degree elevation on the latter. On the interior unit intervals the former coefficients are positive by direct test. Convexity of the quadratic-over-linear function bounds the integral by the interval length times the mean of the coefficientwise quotients, with the factor \(1/4\). On the two end intervals integrate the monomial quotient exactly. The final comparison uses the positive diagonal and determinant conditions of the two-by-two bound. Run with standard Python. The upper bound for \(\pi\) is via the Machin identity and alternating series.

The scale of D and the nonzero conditional rows above depend on the **fundamental** Jacobi equation and the sine-to-chord correction at both endpoints. Replacing G by unrestricted gradients would invalidate (3) as an estimate of \(RG,TG\) on those gradients. We have no argument forcing the small values of s on the remaining interval. The second script shortflux.py beside sharpforce.py and jacobiedge.py checks (5) on 1536 signed half edges by fractions.
