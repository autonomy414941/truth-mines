# The square-root test XIII. Extending every small stationary patch through polynomially many stationary shells

Following the cube obstruction, VI, X and XII. This addresses the exact equations, including the noncommutative Gauss constraints. In particular any strict leading-order obstruction on one shell that uses **only the data on that shell** can be extended to a very deep stationary neighborhood while making the total action small.

## 1. Statement

On the unit lattice in four dimensions put \(\lambda(x)=\operatorname{dist}_1(x,[0,1]^4)\), also for real x. Use vertices \(V_n=\{\lambda\le n\}\) and all positive links \(E_n\) with both ends in \(V_n\), empty for negative subscripts. The input is **all links of \(E_n\)**, with exact Wilson equations on \(E_{n-1}\). For n=1 these are 192 given links subject to 32 link equations. A link equation means that the imaginary parts of all six unit quaternion plaquettes based along that link sum to zero. Use \(S=\sum_p(1-\operatorname{Re}P_p)\), one orientation.

**Theorem.** Fix \(n\ge0\), and write \(D=2n+4\). Suppose in some gauge the input has \(\max|U_e-1|\le t\). There are \(c_n>0\), \(C_n<\infty\) such that, for every integer \(R\ge n+2\) with \(tR^D\le c_n\), the input extends exactly to a compactly supported perturbation of identity, stationary on **all** \(E_R\), with
\[
       \max_p|1-P_p|\le C_n t R^{D-2},\qquad S\le C_n t^2 R^{2D}.                \tag{1}
\]
The gauge on the input can be undone at the end. One could use the maximum chord on the internal faces for t up to a factor depending on n. Indeed a spanning tree gauge reduces each link to a fixed loop in the complex. Every loop contracts by coordinate projections onto [0,1], then to the origin, using only internal squares (collapse the outermost coordinate layers first). In particular, \(R=o(t^{-1/6})\) is allowed for one prescribed shell with total action tending to zero.

The constants here are local near identity. This does not extend the **fixed** finite-amplitude examples arbitrarily far under the action budget, or produce any counterexample on the full lattice. A proof that sums over the moving outer shell, uses its action, or works directly at infinity has different quantifiers.

## 2. Linear interpolation with sharp degree

Use ordinary cellular difference d, its counting-measure adjoint \(\delta\) and the positive componentwise Laplacian \(L=d\delta+\delta d\). The last identity with the scalar neighbor Laplacian follows by commuting the translations. A linear patch a on \(E_n\) is subject to \(\delta d a=0\) on \(E_{n-1}\).

**Lemma.** It is the restriction, up to vertex gradients, of \(\delta H\) for a componentwise harmonic polynomial two-form H of total degree at most D. The degree bound \(D-2\) on the resulting curvature is best possible.

Here are details of the support and interpolation arguments. They matter because global polynomial solutions need not a priori give all the tangent directions.

* Let b on \(E_n\), continued by zero, annihilate the proposed restrictions and gradients. Thus \(\delta b=0\). For a plane ij, write \(f=(db)_{ij}\) at the lower corner x. It is supported where
\[
                 |x_i|+|x_j|+\sum_{k\ne i,j}\lambda_k(x_k)\le n+1,
 \qquad \lambda_k(s)=\max(0,-s,s-1).                                        \tag{2}
\]
Indeed the corresponding height for a link in direction i is \(|x_i|+\sum_{k\ne i}\lambda_k(x_k)\), at most n in \(E_n\).
* In a coordinate transverse to ij sweep f down from its top occupied layer above 1, and up from below 0. Eliminate one layer at a time by subtracting L of a function one step nearer to \(\{0,1\}\), using the off-diagonal coefficient \(-1\). Transverse shifts in the other three variables cost at most the step just saved. Thus \(f=Lk_{ij}+g\) with compact k and g supported on layers 0 and 1 still satisfying (2).
* Arbitrary values of g on each such layer can be interpolated there by a polynomial of degree at most \(2n+3\) in three variables. In the two tangential coordinates order knots \(0,1,-1,2,-2,\ldots\), and in the remaining transverse coordinate \(0,1,-1,2,-2,\ldots\) as well. Indices starting at zero are at most \(2|s|\) and \(2\lambda_k(s)+1\), respectively. The tensor Newton products indexed by triples of sum at most \(2n+3\) give a triangular evaluation matrix with nonzero diagonal on that lower set. The two layer polynomials extend to a harmonic polynomial of degree at most \(2n+4\). Start by linear interpolation in the sweep coordinate. Cancel the remaining Laplacian by taking a second antidifference in that coordinate with zero data at 0,1. Repeat for the transverse Laplacian of the correction. Each repetition reduces the degree in the other variables by two, so the process terminates without increasing the total degree bound.
* Test against that harmonic polynomial in component ij. The assumption gives zero, and summation by parts kills \(Lk_{ij}\). Hence \(\sum g^2=0\). Combining all planes, \(Lk=db\). Commuting d and \(\delta\) with L and using injectivity of L on compact cochains gives \(dk=0,\ \delta k=b\).
* In fact k vanishes at every face with center c satisfying \(\lambda(c)\ge n\). Take an affine functional \(\ell(x)=\sum_l [s_l(x_l-1/2)-|s_l|/2]\), \(s_l\in\{0,\pm1\}\), attaining \(\lambda(c)\), with at least one nonzero \(s_l\). If \(\lambda(c)=0\) one can use a transverse integral coordinate. For such l evaluate \(Lk=db\) at the face shifted by \(s_l e_l\). All four bounding edges have midpoint height at least \(n+1/2\) in this functional, outside \(E_n\). Every term other than k at c is at height at least n and strictly farther in the signed l direction. Backward induction from infinity gives zero on this half-space.
* For n=0 this already gives b=0. Otherwise write \(k=dw\) with w compact. For instance sum \(k_{0i}\) along axis zero from minus infinity up to but excluding the present layer, setting \(w_0=0\). Closedness gives the other components of dw. At plus infinity w stabilizes to a compact closed one-form on the transverse three-lattice. Integrate it by paths to a potential vanishing at infinity (outside a box the complement is connected) and subtract the gradient of this potential times a step cutoff in coordinate zero, i.e. apply d to the product.
* Modify w by another compact gradient so it is supported on \(E_{n-1}\). For vertices of level at least n take the potential to be minus the sum of w along any outward coordinate ray. It is independent of the axis, by a quadrant of squares of center level at least n and compact support. For an edge with both ends there, choose a common outward transverse axis and use the strip between the rays. For level \(n-1\) define the potential by any link out to level n. The two outward edges for different choices bound an outward square with center level n, so the values agree. This accounts for all edges outside \(E_{n-1}\). Interior values can be zero.
* Consequently \(b=\delta dw'\) for \(w'\) supported on \(E_{n-1}\), so it annihilates every linear patch. The reverse inclusion follows from \(\delta d\delta H=0\). This proves the lemma's spanning claim by finite dimensional duality.

For optimality put \(q=2n+1\). Test the 23 curvature at \(x_2=x_3=0\) by \(\partial_0^q\partial_1\) at \((-n,0,0,0)\), using forward differences. All these faces are in the patch. This kills every polynomial of degree less than \(q+1=D-2\). But take only \(a_3\) nonzero, independent of coordinate 3, harmonic in the other three variables with values \(0,x_0^q x_1\) on \(x_2=0,1\). This gives \(q!\) in the test.

## 3. Exact moving equations

Use time coordinate zero, temporal gauge \(U_0=1\), and also \(U_1(0,x)=1\) on the initial spatial slice. At the linear level any polynomial potential of degree at most \(D-1\) can be put in this gauge by two polynomial antidifferences, the second time independent. This costs no degree on links. Use spatial index \(i=1,2,3\), time s, and define
\[
 e_i(s,x)=\operatorname{Im}[U_i(s+1,x)U_i(s,x)^{-1}],\quad
 T(e)=\sqrt{1-|e|^2}+e .
\]
Let \(F_i(U)\) be the sum of the four **spatial** imaginary parts based along i. If \(M_{ij}=\operatorname{Im}P_{ij}\) for the positively directed path i then j, this is
\[
 F_i(x)=\sum_{j\ne i}\big[M_{ij}(x)-
             \operatorname{Ad}_{U_j(x-e_j^{\rm ax})^{-1}} M_{ij}(x-e_j^{\rm ax})\big],
\]
where \(e_j^{\rm ax}\) denotes the spatial coordinate vector. The other two plaquettes supply \(e_i(s-1)-e_i(s)\). Thus
\[
 e(s)=e(s-1)+F(U(s)),\qquad U_i(s+1)=T(e_i(s))U_i(s).                         \tag{3}
\]
Gauss at s requires \(\delta_{U(s)}e(s)=0\), outgoing minus transported incoming. The spatial force has zero covariant divergence by gauge invariance. Also \(e_i(s)\) is fixed under the adjoint action of \(T(e_i(s))\). Thus the divergence of e at either end of the update is identical, and Gauss propagates both ways.

Choose polynomial initial data A for the spatial potential at 0, and B for the linear electric difference from 0 to 1, of degrees at most \(D-1,D-2\), taken from the gauged polynomial Maxwell fields of §2. Use small parameters linearly in A and B. Set, at time zero,
\[
 U_i=(1+A_i)/\sqrt{1+|A_i|^2},\qquad e_j=(1+|A_j|^2) B_j\ (j=2,3).
\]
Use \(e_1=B_1\) at \(x_1=0\). Elsewhere solve Gauss by one discrete antidifference in direction 1. This is an **ordinary polynomial** computation. Indeed \(A_1=0\), and both each outgoing \(e_j\) and transported incoming \((1-A_j)B_j(1+A_j)\) at the preceding site are polynomial. To first order this gives exactly the chosen B. From \(U(0),e(0)\) run (3) forward and backward in their respective orders. Differentiation gives the original polynomial Maxwell solution in this gauge, by uniqueness of the linear recurrence.

For a fixed finite patch these operations are real analytic at zero. To see why local surjectivity follows even with the gauge identities among the input equations, let P be the Jacobian there of the equations at identity. It is the restriction of \(\delta d\) to the indicated rows. Select \(\operatorname{rank}P\) independent scalar equations. Their common zero set near identity is a manifold with tangent \(\ker P\). Add arbitrary vertex gauge parameters on the input vertices to the restrictions of (3). Section 2 says the differential spans this entire tangent. Restrict the parameters to a complement of its kernel. The inverse function theorem **on the selected manifold** now covers every small stationary input, with parameters bounded by \(C_n t\). In particular no independence assumption on the other equations was used. The parameters can be chosen using only this fixed finite computation. The same recurrence on any larger box gives identical inner data.

## 4. Quantitative analytic propagation

The usual exponential-in-distance bound for unrestricted Cauchy data would lose (1). Here is why no such loss occurs. Write \(h=1/R,\ z=h x,\ \alpha=t R^D\). Use the sum of absolute values of coefficients weighted by \(\rho^{|\nu|}\) for power series in the three variables z at zero, summing also over components and quaternion entries. Use a fixed large initial \(\rho_0\), to be set independently of h. Products satisfy the algebra bound.

At time zero
\[
 \mathcal N_\rho =
 \|(U-1)/h\|_\rho + \|(P^{\mathrm{sp}}-1)/h^2\|_\rho+\|e/h^2\|_\rho
 \ \le C_{n,\rho_0}\alpha \quad(\rho\le\rho_0),
\]
where the plaquettes are spatial. Indeed \(A=O(\alpha h),\ B=O(\alpha h^2)\) on any such fixed polydisc by their degrees. Positive roots and reciprocals are taken by their convergent power series. Linear link terms in a plaquette have a difference, gaining h (use a larger fixed initial disc for this estimate). Similarly the source for the first component of Gauss is polynomial of bounded degree and \(O(\alpha h^3)\), by cancellation of the unshifted linear terms. A polynomial antidifference with zero data on \(z_1=0\) costs \(O(1/h)\) on bounded degrees. This follows by applying the difference divided by h in the monomial basis, triangular with nonzero constant diagonal between positive powers and their derivatives and bounded other entries.

For a single substep (either link update at fixed e, or force update at fixed U) lower the radius from \(\rho\) to \(\rho'=\rho-Kh>0\). For any scalar series v,
\[
 \|v(\cdot\pm h e_j^{\rm ax})\|_{\rho'}\le\|v\|_\rho,\qquad
 \|v(\cdot\pm h e_j^{\rm ax})-v\|_{\rho'}
 \le\|v\|_{\rho'+h}-\|v\|_{\rho'}
 \le K^{-1}(\|v\|_\rho-\|v\|_{\rho'}).
\]
The last inequality is convexity for \(K\ge1\). For \(\mathcal N_\rho\le1/4\) the new norm at \(\rho'\) is at most
\[
 \mathcal N_{\rho'}+
 \frac{C}{K}(\mathcal N_\rho-\mathcal N_{\rho'})
 +Ch\mathcal N_\rho,                                                        \tag{4}
\]
with absolute C. For the force update the only terms without a spare h are first differences of the scaled imaginary spatial plaquettes. Transport errors have a factor \(U-1\). For a link update put \(V_i=T(e_i)^{\pm1}\). The spatial plaquette becomes exactly
\[
 V_i\,(\operatorname{Ad}_{U_i} V_j^{+i})\, P_{ij}\,
       (\operatorname{Ad}_{U_j}V_i^{+j})^{-1} V_j^{-1}.
\]
Thus after subtracting the old plaquette and dividing by \(h^2\) the only terms without a spare h are the signed curl of \(e/h^2\). The root corrections are quadratic in e. All other products contain either a link deviation times e or at least two factors of order \(h^2\), with a uniform majorant by the power series algebra bound. The scaled link change itself is \(O(h\mathcal N_\rho)\). This proves (4) in both directions, using quaternion conjugation for unit inverses.

Choose \(K>C\). Each substep grows the norm by at most \(1+Ch\). One may take, for example, \(\rho_0=20+20K\), running out to \(|s|\le 5R\) in both directions. The initial threshold on \(\alpha\) can be reduced by a fixed factor so the small-norm hypothesis holds throughout. In particular we have real unit link values with
\[
           |U_i-1|\le C_n h\alpha,\qquad |P-1|\le C_n h^2\alpha
\]
throughout a box of radius \(4R\), including temporal plaquettes by (3). This proof uses convergent series for the *spatial* variables, not analyticity in an increasing number of boundary links.

Finally taper \(\log U_i\) with a scalar cutoff equal to one on the box of radius \(2R+1\), zero at radius \(4R-1\) and beyond, with nearest differences \(O(h)\). Use identity outside, then apply the required vertex gauge extended by identity. The linear curl of the logarithm before tapering is \(O(h^2\alpha)\) by the plaquette bound and the quadratic product error. The cutoff preserves this order, including its differences times the logarithm. Thus every plaquette has the required bound and summing \(O(R^4)\) squared chords proves (1). The cutoff leaves the tested faces intact.

## 5. Checks

The companion patchdegree.py uses exact integer incidences, tests the vanishing equations and the last mixed difference, and uses modular ranks as lower bounds with the proved dimension upper bound. In one color the gradient dimension is \(|V_n|-1\), and the rank of the core equations is \(|E_{n-1}|-|V_{n-2}|\). For the latter, any dependency w extended by zero has zero curl by testing against itself. It is a compact gradient, with potential zero outside \(V_{n-2}\) by paths to infinity. The reverse inclusion holds as well.

| n | vertices, edges, faces | core rank | ranks attained on curvatures as degree of H rises from 2 through D |
|---|---|---|---|
|0|16,32,24|0|6,14,17|
|1|80,192,168|32|6,22,49,73,81|
|2|240,640,624|176|6,22,52,100,162,210,225|

The script patchprop.py takes noncommuting polynomial data in the two axial gauges, solves Gauss, and checks all six contributions independently on 756 links surrounding the initial slice. Interval residuals contain zero with absolute upper below \(10^{-24}\), the sample peak sine is below .000154, and the commutator norm at the marked pair exceeds \(10^{-10}\). It uses shell192.py from VI. Both scripts use python-flint. The recurrences and the local inverse theorem, not residual tests, prove the extension.
