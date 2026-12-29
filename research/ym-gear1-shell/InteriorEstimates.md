# The square-root test XIV. Matching necessity of the stationary extension exponent by interior estimates

A converse to XIII on the worst patch. Applies to arbitrary extensions, with no symmetry, gauge or exterior regularity assumption. The small-energy condition below is for the **sharp order of extension**, not a new estimate of the threshold in the full stationary action problem.

## 1. Statement

Use XIII's \(V_n,E_n\), forward covariant differences \(D_i=T_i-1\) with \(T_i v(x)=\operatorname{Ad}_{U_i(x)}v(x+e_i)\), and \(f_{ij}=\operatorname{Im}P_{ij}\) based at x starting with i then j. Use the Euclidean norm in color. Write
\[
 Q_n(U)=\left|D_0^{2n+1}D_1 f_{23}(-n,0,0,0)\right| .
\]
This gauge-invariant quantity uses only \(E_n\). Each link for transport, as well as each of the marked faces, stays in the patch.

**Theorem.** Suppose the Wilson equations hold on \(E_R,\ R\ge n+2\), and \(a^2=\sum_{p\subset V_{R+1}}|1-P_p|^2\) with \(a\le 1/100\). Then
\[
             Q_n(U)\le C_n a R^{-(2n+4)} .                                  \tag{1}
\]
There are small noncommuting analytic input patches \(U(t)=1+O_n(t)\) stationary on \(E_{n-1}\) with \(Q_n(U(t))\ge(2n+1)!\,t/2\) for small positive t. Hence, up to constants depending only on n, their minimum extension action for stationarity on \(E_R\) is
\[
                      t^2 R^{4n+8}\qquad (tR^{2n+4}\le c_n).                \tag{2}
\]
For larger R any extension has action at least a constant times \(\min(1,t^2 R^{4n+8})\). In (2) one may take the infimum over extensions on \(V_{R+1}\) or on the entire lattice, charging all action but imposing the equations on \(E_R\) only. For a fixed sufficiently small action budget the largest universal radius for a prescribed one-shell input of size at most t is thus of order \(t^{-1/6}\). This concerns the entire one-shell input. The radius may be larger for special data or when the outer links of that shell are free.

The proof below also gives \(O_k(a/R^{2+k})\) on every ordered covariant difference of order k of the curvature in an interior box, uniformly at small energy.

## 2. Local equation for the curvature

Let \(d_A=\sum\epsilon_i D_i\), \(\delta_A=\sum\iota_i D_i^*\), \(L_A=\sum D_i^*D_i\), where \(\epsilon_i\) is exterior multiplication, \(\iota_i\) contraction, \(D_i^*=T_i^{-1}-1\). Wilson stationarity is exactly \(\delta_A f=0\), with all incoming terms transported. On the interior
\[
 L_A f=\delta_A d_A f-\sum_{i\ne j}\epsilon_i\iota_j[D_i,D_j^*] f .          \tag{3}
\]
This follows from the exterior algebra anticommutator. For a triple, \(d_A f\) is the oriented sum of its six sines, with the three opposite faces transported along one link each. They come from a product-one hexagon with appropriate signs as in V §3. Consequently its norm is at most \(\sqrt3/2\) times the sum of the six squared chords. Also it is an equivariant convergent series of degree **at least two** in these transported sines in the small-field region. Indeed expand the imaginary part of the product, use the positive square root for the real parts and move all terms beyond the linear ones to the other side. The commutator of shifts on different axes, including inverse shifts, has the form of a transported value multiplied by an adjoint plaquette minus identity. This factor has norm at most twice the sine and is analytic with zero constant term in a suitably signed and shifted curvature.

Put \(u(x)=\max_{i<j}|f_{ij}(x)|\). If the chords are at most \(1/100\), then with the ordinary positive lattice Laplacian L,
\[
 Lu(x)\le \max_{i<j}|(L_A f)_{ij}(x)|
       \le 30\max_{|y-x|_\infty\le1}u(y)^2.                                  \tag{4}
\]
Take the maximizing component at x and use the triangle inequality for the first inequality. There are four commutator terms per component, each bounded by twice the squared maximum. The four triples in the divergence cost at most \(4\cdot6(\sqrt3/2)(20000/19999)\) times the same square. The latter rational factor bounds chord squared divided by sine squared.

## 3. A scalar interior bound with explicit constants

In a finite box B let \(d(x)\) be the lattice sup distance to its complement and \(M=\max_B d(x)^2 u(x)\). Assume (4) where the unit neighborhood is in B and \(\|u\|_{\ell^2(B)}\le a\le.01\). Then
\[
                              M\le256 a .                                   \tag{5}
\]
Indeed take a maximizing point, and write d for its distance. If \(d<16\) this is immediate. Run continuous-time simple random walk at total rate one from this point, stopping at time s or upon going farther than \(d/4\) in sup distance. At and before stopping and at neighbors of sites strictly before stopping the upper on u is \((16/11)^2 M/d^2\). Exit has probability at most \(16s/d^2\) by the stopped squared displacement martingale. The unrestricted transition density \(p_s\) satisfies
\[
 \|p_s\|_2^2=p_{2s}(0)\le
 \int_{\mathbb R^4} e^{-s|p|^2/\pi^2}\frac{dp}{(2\pi)^4}=\frac{\pi^2}{16s^2},
\]
by \(1-\cos p_i\ge2p_i^2/\pi^2\) in the Fourier box. The nonexit term is bounded by the free kernel against the zero extension. The generator is \(-L/8\), so (4) and the stopped expectation give
\[
  M\le\frac{\pi d^2}{4s}a+\frac{s}{d^2}(34+17M)M .
\]
Here \(16(16/11)^2<34,\ (30/8)(16/11)^4<17\). Choose \(s=d^2/[2(34+17M)]\) to obtain \(M\le\pi(34+17M)a\), proving (5).

## 4. Higher interior differences

We give the details to avoid assuming unproved smooth gauge control in the small-energy box. Fix k and work on nested concentric boxes of radii comparable to R, starting strictly inside \(V_R\) with, for example, radius \(\lfloor R/8\rfloor\). Every shrinkage below may cost a fixed fraction of R depending on k. It suffices to prove the assertion for R larger than a k-dependent constant. Otherwise use the finitely many shifts and orthogonality. Let \(u_j\) be the maximum norm of all ordered j-fold differences, allowing both \(D_i\) and \(D_i^*\), on f. Inductively obtain
\[
 \|u_j\|_2\le C_j a R^{-j},\qquad
 \|u_j\|_\infty\le C_j a R^{-2-j}.                                           \tag{6}
\]
For \(j=0\) these are the energy hypothesis and (5).

Here is the differentiated equation needed for the induction. With the sup bounds for orders less than j, for each particular difference w of order j one has
\[
 |L_A w(x)|\le C_j\left(a R^{-2}
          \max_{|y-x|_\infty\le c_j}u_j(y)+a^2 R^{-4-j}\right).               \tag{7}
\]
For order zero use (4)'s bound on \(L_A f\) with (5). To verify (7), expand (3) into analytic products of transported f, counting \(\delta_A\) here as a bounded combination of shifts. Each term starts with at least two factors. Assign to each factor weight 2 plus its order of difference. For \(L_A w\) at order j the products have weight at least \(4+j\), at least two factors, and orders at most j. Indeed a new difference distributes over products by the exact shifted product rule, since transport is an algebra automorphism. Move it past transport words to the factors. The extra commutator of two shifts introduces at least one more curvature factor, gaining two units of weight. In commuting the new difference past \(L_A\), the error is a sum of commutators of shifts on the old w and has at least the required weight as well. These arguments hold for the power series by absolute convergence. More explicitly the original scalar roots have absolutely convergent series at a larger radius than .01. At each of the fixed number of differentiations the choices of factors cost at most a polynomial in the original length, and commutator insertions have the same convergent majorant. Transport word lengths per factor increase by bounded amounts. For unused extra factors of order zero one can retain the .01 bound after spending the required weight. Terms containing an order-j factor have at least one additional factor of size \(O_j(a/R^2)\). The others cost \(O_j(a^2 R^{-4-j})\). This proves (7).

Assuming (6) through \(j-1\), apply a cutoff to each order-\((j-1)\) field v. For a scalar cutoff \(\chi\) with differences \(O(1/R)\), the identity on each link with transported values A,B at the endpoints is
\[
 \langle B-A,\chi_y^2 B-\chi_x^2 A\rangle
 =|\chi_y B-\chi_x A|^2-(\chi_y-\chi_x)^2\langle B,A\rangle.
\]
Pair the equation for v with \(\chi^2 v\). By (7) at the preceding order, the force is \(O_j(a^2R^{-3-j})\) in sup norm. Thus over \(O(R^4)\) sites the pairing costs \(O_j(a^3 R^{-2j})\), and the cutoff error is \(O_j(a^2 R^{-2j})\). This gives the first estimate of (6) at j, including inverse directions by shrinking once more.

For the second estimate maximize \(d^2u_j\) on this smaller box with maximum N. If \(d\le4(c_j+1)\) use the new square norm directly. Otherwise repeat the stopped walk with \(s=\gamma_j d^2\). Until exit, the extra neighborhood of (7) stays at distance at least \(d/2\) from the complement. The scalar inequality is as in the first part of (4). Therefore
\[
 N\le C_j\gamma_j^{-1}a R^{-j}
   +C_j\gamma_j\big[(1+a d^2/R^2)N+a^2 d^4 R^{-4-j}\big].
\]
Choose a sufficiently small fixed \(\gamma_j>0\), absorb, and shrink the box. This completes the induction. In particular (6) gives (1) at \(j=2n+2\).

## 5. Sharpness and checks

Use the harmonic example of XIII §2, in one color, and add in a second color a constant 01 curvature by a linear potential. These are polynomial Maxwell data. Run XIII §3 on the fixed patch with parameter t. Since f vanishes at zero, the linear term of the covariant difference in (1) is the ordinary mixed difference of the first variation, of magnitude \((2n+1)!\). The marked 23 and 01 plaquettes at a common vertex with nonzero first-color value do not commute for sufficiently small t. This gives the claimed inputs. If \(a>.01\) there is already an absolute action cost. Otherwise (1) provides the lower in (2). The upper is XIII (1).

The companion uses interval arithmetic for 672 off-shell covariant Hodge identities (retaining \(d_A\delta_A f\)) and 448 six-face checks, and rational arithmetic for the constants. It requires shell192.py and python-flint. The local estimates place no upper restriction on the size of the discarded exterior. They leave open the essential large-action case of a globally stationary field in the middle window.
