# The square-root test XIX. A local obstruction for every smooth gauge-invariant squared amplitude with a chiral quadratic term

The special fields of XVIII suggested averaging transported curvatures at different vertices before taking a norm. Here is a general obstruction including those transports, arbitrary fixed finite Wilson loops, and nonlinear corrections. The proof uses a linear combination of five pairs of Maxwell gradients. It is important to include the commutator of the moving transport path with the covariant Laplacian.

## 1. Theorem

Let \(\Phi_x\) be any translates of a real gauge-invariant function of finitely many lattice links, \(C^3\) and nonnegative near the identity and zero there. Define its **constant-curvature quadratic term** by the coefficient of \(t^2\) on links with potential t times any infinitesimal potential of constant two-form F, with values in the imaginary quaternions. This is a well-defined nonnegative quadratic form on F by linearized gauge invariance. Suppose it

1. vanishes on all constant self-dual F, and
2. is nonzero on at least one constant anti-self-dual F.

No rotational symmetry, averaging rule, or range bound other than finite range is imposed. Put \(h_x=\sqrt{\Phi_x}\) and let L be the positive unweighted lattice Laplacian.

**For every** finite nonempty set of anchors H, finite set of required Wilson equations, \(p>0\) and \(K<\infty\), there exist noncommuting SU(2) fields with arbitrarily small positive full Wilson action, stationary exactly at all required links and throughout any prescribed finite neighborhood of H, such that
\[
                       h_x>0,\qquad Lh^p(x)>K h_x^{p+1}
                             \quad(x\in H).                                    \tag{1}
\]
The fields can be chosen equal to the identity off a finite set with \(R_-<R_+\) for the two original 16-sign chiral masses. Reflection interchanges the roles. Here the field may depend on \(\Phi\). The conclusion also holds for a prescribed finite list of powers with the **same** \(\Phi\).

This rules out the corresponding **upper** comparison for any such single scalar amplitude by a proof on any fixed number of stationary layers. It does not rule out global control, mixed right sides, amplitudes already seeing both chiralities at quadratic order, or a proof using a lower bound on the peak inside the tested patch.

## 2. Reduction to finite paths

Fix a root x. Work in a box containing all the input links, root and connecting paths. Gauge on a tree to identity. The remaining links are rooted loops. Each loop is a product of conjugated positive elementary plaquettes and their inverses, by contracting the path with elementary square moves and backtracks in the box. For each occurrence let \(z_\alpha\) be the imaginary part of the positive plaquette in plane ab at \(x+r\), transported back to x along its prescribed path P. Orientation inverses are handled in the product, with the positive root for the real part near identity. All these lists translate with x.

Thus \(\Phi_x=\phi(z)\) with \(\phi\) rotation invariant in the common color space, \(C^3\) and nonnegative even for **independent** small z. Indeed the same reconstruction assigns unit links to all the non-tree edges for such z. The reconstructed links need not reproduce the independent z, which is immaterial.

Up to a remainder \(o(|z|^3)\) we have
\[
                   \phi(z)=|Tz+Q(z,z)|^2+o(|z|^3),                            \tag{2}
\]
with a real matrix T acting on the list, tensored with identity on color, and Q equivariant and bilinear. The positive semidefinite quadratic term has this factorization by rotation invariance. The cubic polynomial vanishes on the kernel of T by nonnegativity on both sides of zero. In coordinates adapted to this kernel, each cubic monomial therefore has a linear factor from Tz. Write the cubic as \(2\langle Tz,Q(z,z)\rangle\) and average Q over rotations. Equivariant bilinear maps are sums of cross products of the input vectors. This last assertion follows from the invariant alternating three-tensor in dimension three, or from rotations by half and quarter turns on the axes.

For any scalar constant two-form F write \(T[F]\) for applying T to the sampled list \(F_{ab}\). The hypotheses translate to T annihilating the three constant self-dual forms and retaining at least one of the three anti-self-dual ones. Rotate coordinates by an even signed permutation if necessary so that
\[
                     c=T[E^-]\ne0,\qquad E^-_{03}=1,\quad E^-_{12}=-1           \tag{3}
\]
with the other independent entries zero.

## 3. The transported second coefficient

Use affine Maxwell tangents F as in XVIII §2. Exact analytic Wilson solutions realizing these tangents exist on any prescribed finite box, including all paths, neighbors and plaquette equations needed below, by XIII §3. Explicitly, integrate the continuous polynomial radial potential on lattice links. Affine face integrals are midpoint values, and discrete divergence is the exact derivative. Gauge to temporal and initial axial gauge, solve initial Gauss by summation, and iterate the analytic Wilson electric update in both directions. The linearized update is the given Maxwell solution. All expansions below concern that fixed finite box.

Let \(s_{ab}(F;y)\) be the order \(t^2\) term of \(L_A V_{ab}(y,+)\) for positive face signs. It is the alternating color product given by XVII (1) and XVIII §3. In detail, for each i outside ab and \(s=\pm1\) use cyclic triple i,a,b with signs \(s,1,1\). Let p,q,h be the three near values of F with sign products in cyclic planes ab,bi,ia at the corresponding signed face centers. Let P',Q',J' be their far counterparts moved by the signed missing unit step. Then
\[
 s_{ab}=-\sum_{i,s}
  \big(J'\times p+p\times q+q\times J'+Q'\times h+P'\times Q'+h\times P'\big).
\]
The coefficient of \(t^2\) of \(L_A z_\alpha\) is exactly
\[
 \boxed{\quad
 S_\alpha(F;x)=s_{ab}(F;x+r)
          -4\sum_{i,k}\int_P F_{ki}(x+y)\times\partial_k F_{ab}\,dy_i .
 \quad}                                                                         \tag{4}
\]
Here P runs from 0 to r in lattice steps. The zero and first order terms vanish. To see (4), commute \(L_A\) past the ordered shifts with transports. For one positive i step, \([L_A,T_i^+]=-\sum_{k,\epsilon}[T_k^\epsilon,T_i^+]\). At order two each summand before the minus sign gives twice
\[
  \epsilon F_{ki}(x+e_i/2+\epsilon e_k/2)
       \times F_{ab}(x+e_i+\epsilon e_k+\text{remaining shift}+(e_a+e_b)/2).
\]
This follows by expanding the adjoint action of their relative plaquette on the first-order input. Summing the terms involving \(\partial_k F_{ki}\) gives zero by divergence. The other terms give the midpoint integral in (4), exact by affinity. The negative step works with reversed oriented integration. Sum over steps. There is no commutator contribution from the second-order part of the links.

For the moment take self-dual F. Its affine part at the list of centers is denoted by \(w_\alpha(x)=F_{ab}(x+r+(e_a+e_b)/2)\). Thus \(X=Tw(x)\) is independent of x. For \(Z=Tz+Q(z,z)\) we obtain
\[
 Z=tX+O(t^2),\qquad L_A Z=t^2 Y+O(t^3),\qquad
                Y=TS(F;x)+L Q(w,w).
\]
The same formulas apply on adding a constant anti-self-dual term. For \(X\ne0\),
\[
     \lim_{t\downarrow0}\frac{Lh^p(x)}{h_x^{p+1}}
                     =p\,\frac{\langle X,Y\rangle}{|X|^3}.                     \tag{5}
\]
Indeed the ordinary Laplacian on the second coefficient of Z differs from its covariant version at this order only by infinitesimal rotations of X, orthogonal to X. Taylor expansion of (2) gives (5) even if the scalar h is not smooth at zero.

## 4. Integer identities on eight gradients

Use a scalar self-dual form with entries \(f=(F_{01},F_{02},F_{03})=(F_{23},F_{31},F_{12})\). Let \(G_0,\ldots,G_7\) be the homogeneous linear solutions with spatial derivative matrices \((\partial_j f_k)_{j,k=1}^3\) the elementary matrices in row order omitting 33, subtracting the 33 matrix on each diagonal choice. Set \(\partial_0 f=\operatorname{curl} f\). These are exactly a basis of the trace-free spatial data and give all homogeneous linear self-dual Maxwell fields. For a vector v write \(G_v\) for the linear combination. Denote by \(E^+\) the constant self-dual form with \(f=(1,0,0)\).

For scalar Maxwell forms g,h write \(S(g,h)\) for the C-color component of (4) on \(g A+h B\), with \(A\times B=C\), and similarly for any alternating bilinear expression. Write \([g]_\alpha=g_{ab}(r+(e_a+e_b)/2)\) including the shift for linear forms. We use the following three identities at x=0.

* For constant self-dual inputs the output S is a constant self-dual form.
* For the operator J with columns given as the successive lists in R in the script,
\[
 S(G_v,E^+)=4[G_{Jv}],\qquad (J^2+1)(J^2+9)=0.                                \tag{6}
\]
  The first equality is of **whole lists**, with no chiral projection.
* Let D act on an alternating pairing by the following five terms, writing \(ij\) for the arguments \(G_i,G_j\):
\[
                      D=-01-3(03)-3(14)-34+67.
\]
  Then simultaneously
\[
 D S=6[E^-],\qquad
 D\!\left(\sum_k(\partial_k g_{ab}\partial_k h_{cd}
                   -\partial_k h_{ab}\partial_k g_{cd})\right)=0              \tag{7}
\]
  for every pair of planes, with the sum over k understood on the entire difference.

These are short finite integer identities. Here are full verification details for reducing all paths to the finite check. In (6) the current in (4) is constant, and both sides are affine in r. Evaluate at 0 and the four unit vectors. For (7) the combined current is linear, with a symmetric coefficient matrix in the indices of integration and displacement, checked on all pairs of unit directions. It is therefore a gradient. Replace its integral on any P by the straight segment midpoint rule. Both sides are now polynomials of degree at most two, determined by the preceding five points and \(e_i+e_j\ (i\le j)\). The combined values of **four times** the source on 01,02,03,12,13,23 are respectively
\[
                               0,0,24,-24,0,0
\]
on each of those points. The second part of (7) kills the Laplacian of **every** bilinear cross correction in (2), since \(L(fg)=-2\sum_k\partial_k f\,\partial_k g\) on affine functions. The first script carries out the substitution, with no rounding. The second checks the signs independently on actual link products and off-shell forces through order two.

## 5. Two exhaustive cases

Let \(U v=T[G_v]\), where the shift in the brackets is that of §4.

**Case \(U\ne0\).** By (6) there is a v with \(Uv\ne0\) and \(J^2 v=-\lambda^2 v\) for \(\lambda=1\) or 3. Use
\[
                        F=d G_v A-d G_{Jv} B+E^+ C .
\]
Here \(d>0\) will tend to zero after the limit in (5). We have \(X=d(Uv\, A-UJv\, B)\). The AB components of Y are
\[
                      4d(\lambda^2 Uv\, A-UJv\, B).
\]
Indeed (6) handles the mixed terms with the constant. Changing the anchor just adds constant self-dual inputs to the slopes, whose constant-constant sources T kills. The quadratic correction has zero Laplacian on a constant times an affine function. The remaining C component is orthogonal to X. Thus (5) tends to positive infinity like \(1/d\), uniformly on H.

**Case \(U=0\).** First use only pairs \(F=G_i A+G_j B\). Their Y is in color C and independent of the anchor x. To see this, changing x adds constants to the gradients. By (6), and the same identity in the other two constant directions by cyclic spatial permutation, all gradient-constant contributions belong to the sampled self-dual gradient space which T kills. Constant-constant terms also vanish after T. The quadratic correction has constant Laplacian. Equation (7) gives \(D Y=6c\, C\). At least one of the five pairs therefore has nonzero \(\langle c\, C,Y\rangle\). Reverse the color order if needed to make it positive. For this pair add \(e E^- C\) for small \(e>0\). Now \(X=e c\, C\). The extra terms of Y have no C component by the cross products. Hence (5) tends to positive infinity like \(1/e^2\).

The tangents involve independent colors at some faces. Their transported plaquettes fail to commute for all sufficiently small t by their leading commutator. In each case choose the auxiliary small parameter first and t second. Use a finite collar and extend the remaining links by identity. As in XVIII §5, a distant reflected copy balances the two masses, then a distant three-link Abelian perturbation contributes \((2\sin^2 t-\sin t\sin(2t))/8>0\) to \(R_+-R_-\). This preserves all local data, gives \(O(t^2)\) total action, and proves (1).

In particular, smooth local corrections to a chiral squared amplitude cannot prove a one-sided scalar Poisson bound by finite-shell stationarity alone. This theorem concerns that intermediate inequality. It leaves the combined global square-root energy problem open.

Both checks run under Python 3, including with optimization enabled.
