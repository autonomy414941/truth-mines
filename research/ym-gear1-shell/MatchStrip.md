# The signed replica estimate XX. Fewer than four Fisher zeros per site in the full strip through .644

On **every even** four-dimensional Wilson SU(2) torus of side \(n\ge4\), writing \(V=n^4\), we prove
\[
 \boxed{\quad
  \#\{\zeta:Z_n(\zeta)=0,\ |\Im\zeta|\le .644\}<4V .
 \quad}                                                                      \tag{1}
\]
Count multiplicities, without restriction on the real part. In the open right half-plane the bound is therefore **strictly less than \(2V\)**. This is the relevant arithmetic threshold in XV for a coprime pair with at least one even member. The width now covers the positive-real-part portion of the two-loop domain of XII. Width here means half-width in complex bare \(b=4/g^2\). This is a bound on all zeros, not an assertion of a zero-free strip or a count small compared with n. It is independent of the open-pin inputs to XIX.

We use product Haar probability and
\(Z_n(z)=\int\exp(z\sum_p\Re U_p)\)
with normalized fundamental trace. In 4D U(1) we verify (1) with .549 in place of .644 by the same calculation. These two certified lower limits on the admissible width need not be sharp. A specific difference from five dimensions is explained below.

## 1. Retain the modulus on the outer lines

For \(x,y\in\mathbb R\) write \(U(x,y)=\log Z_n(x)-\log|Z_n(x+iy)|\). This is nonnegative, with locally integrable logarithmic singularities. For \(h>0\),
\[
  \pi\sum_\zeta(h-|\Im\zeta|)_+
       +\int_{\mathbb R} U(x,h)\,dx\ \le\ 6Vh^2 .                             \tag{2}
\]
Indeed, with \(\ell(x)=\log Z_n(x)\), the distributional Laplacian of U is \(\ell''-2\pi\sum_\zeta\delta_\zeta\), counting multiplicities. Test against \(\chi(x/T)(h-|y|)_+\) with a nonnegative smooth compact cutoff equal to one near zero and at most one. The y derivative of the tent at zero contributes nothing, and its two outer jumps give twice the displayed integral in the limit. Smooth the tent first. Convolution against a local logarithmic singularity gives the indicated line integral even at a zero on a line, by continuity of the integral of a logarithm against a smooth x cutoff. The x derivative term tends to zero since tilting toward either endpoint of the bounded action range makes U tend uniformly to zero there for bounded y. Now use Fatou and \(\int\ell''\le12V\), by the \(6V\) faces. This proves (2).

The center transformation multiplying each positive link in direction i by \((-1)^{\sum_{j<i}x_j}\) changes the sign of every plaquette and is periodic for even n. Thus \(Z_n\) is even, and U is even in x. We take \(h=6/5\) and prove
\[
  \frac1V\int_0^3 U(x,h)\,dx\ >
     \begin{cases}.829&{\rm SU}(2),\\ .230&{\rm U}(1).\end{cases}             \tag{3}
\]
For \(r=.644,.549\) respectively, \(6h^2-2\cdot(\text{right side})<4\pi(h-r)\). The contribution of each zero counted in (1) to (2) is at least \(\pi(h-r)\). This proves (1), and reflection proves the right-half-plane assertion.

## 2. One integrated link per face

Use the matching of the sixteen parity classes
\[
 (0,1),(2,6),(3,11),(4,12),(5,7),(8,10),(9,13),(14,15)
\]
as in XIX. Select all links joining matched classes, without breaking the lines. There are V such links. Each face contains exactly one of them.

Write \(q=1\) for SU(2), \(q=0\) for U(1). For a uniform unit vector on \(S^{2q+1}\), the transform of its first coordinate is
\[
     c(z)=\sum_{j\ge0}\frac{(z^2/4)^j}{j!(j+q)!}.
\]
The formula follows by the even moments on the sphere. Integrating a selected link gives \(c(z S_e)\), where \(S_e\) is the norm of the sum of its six oriented three-link staples. For SU(2) this uses the real inner product on the four quaternion coordinates. The three-link paths are mutually link-disjoint for a given e, and consist only of unselected links. Under product Haar on the unselected links each \(S_e\) has the law of the norm S of a sum of six independent uniform sphere vectors. They need not be jointly independent. Each unselected link enters at most six such functions because it lies in six plaquettes.

Also \(Z_n(x)\ge c(x)^{6V}\) for \(x\ge0\). For clarity, slice in one direction. On the probability measure of a spatial slice the transfer kernel divided by its independent kinetic link means is the product of normalized Wilson convolutions with gauge projection. As a positive kernel in quadratic form order it dominates the constant kernel 1. Indeed the kinetic convolution has nonnegative character eigenvalues (the nonnegative modified Bessel coefficients), acts by one on constants and commutes with the gauge projection. The positive order persists after changing the measure by congruence. Taking the n-th power trace therefore costs at least one. Restoring the link means and the spatial partition to the n-th power proves the bound by induction on dimension. Equivalently this argument uses the ordinary positive time transfer separately along successive axes.

For an integer \(m\ge3\) let \(p=3/m\). Taking moduli **after** integrating the selected links, apply Hölder with the real integrand to power \(1-p\). In the remaining integral use the product-space Hölder inequality with exponent six at every selected link. This follows by successively integrating each unselected variable using at most six factors and filling unused exponents by ones. We get
\[
 \begin{split}
 |Z_n(x+ih)|&\le Z_n(x)^{1-p}\,M_m(x)^{pV/6},\\
 M_m(x)&=\mathbf E \frac{|c((x+ih)S)|^{2m}}{c(xS)^{2m-6}},\\
 U(x,h)/V&\ge \frac{36\log c(x)-\log M_m(x)}{2m}.                             \tag{4}
 \end{split}
\]
The \(m=3\) case uses the product inequality directly. The power of the denominator is important when the real tilt is large.

The same binary matching is impossible on the five-cube. No two matched edges can meet at a vertex, since they would share a square. Covering the 80 squares once requires 20 matched edges, whereas there can be at most 16. More generally at a lattice vertex all selected incident links must be collinear, allowing at most one link per site in the total count. Covering ten plaquettes per site with eight per link is impossible. This fails to extend the particular proof. It is not a disproof of a five-dimensional strip estimate.

## 3. Certifying the one-dimensional integral by moments

Partition \([0,3]\) into sixty intervals \([u/L,(u+1)/L]\) of length \(1/L,\ L=20\), with m constant on each as in matchstrip.py. Use the midpoint value for the mean of \(\log c(x)\) from below by convexity. For the other term bound the mean of \(\log M_m\) from above by the log of the mean of \(M_m\).

Here are details of the upper enclosure. Use the Bernstein basis in \(T=S^2/36\) and \(v=Lx-u\) with degrees \(N=192,\ K=64\), including the binomial factors. Truncate both series for \(c((x+ih)S),c(xS)\) after \(J=32\), and call the corresponding coefficients \(D_{i,l},A_{i,l}\). Every real A is at least one. The terms omitted on the complex side sum in modulus to less than \(\epsilon=10^{-10}\) for SU(2) or \(10^{-8}\) for U(1), since \(9(3^2+h^2)<94\) and the first-omitted tail ratio is below \(1/10\). Use the real truncation as a lower bound.

The function \(F(X,Y)=X^{2m}/Y^{2m-6}\) on \(X\ge0,Y>0\) is convex. It is the sixth power of the nonnegative perspective \(Y(X/Y)^{m/3}\). It increases in X and is nonincreasing in Y. Therefore the interval mean of \(M_m\) is at most
\[
       \frac1{K+1}\sum_{l=0}^K\sum_{i=0}^N w_i
                    F(|D_{i,l}|+\epsilon,A_{i,l}),\qquad
       w_i=\binom Ni\mathbf E[T^i(1-T)^{N-i}].                                \tag{5}
\]
Indeed use the triangle inequality, then Jensen on the basis weights and integrate. No approximation of the probability density at small S is needed.

The j-th contribution to \(D_{i,l}\) is
\[
 \frac{9^j\binom i j}{j!(j+q)!\binom N j\binom K{2j} L^{2j}}
 \sum_{r=0}^{2j}\binom l r\binom{K-l}{2j-r}
             (u+24i_{\mathbb C})^{2j-r}(u+1+24i_{\mathbb C})^r .
\]
Here \(i_{\mathbb C}^2=-1\), and deleting both imaginary terms gives the real version. This is just the Bernstein formula for a power of a linear function, with degree elevation. For the w's start the moments of \(S^{2k}\) for one vector at one, and append a new independent vector by the recursion
\[
   m'_k=\sum_{a=0}^k
      \frac{k!(k+q)!}{a!(a+q)!(k-a)!(k-a+q)!}\,m_a .
\]
This follows by multiplying the transforms \(\mathbf E c(zS)\) and \(c(z)\), by rotational symmetry. Iterate five times and expand the binomial defining w. The program checks positivity and total mass in integers.

## 4. Arithmetic

Run matchstrip.py by standard Python, then run it again with --circle. The lower bounds in (3), before final truncation, are respectively
\[
         829715570372757/10^{15},\qquad 230435840747869/10^{15}.
\]
The integer coefficient tables use a common denominator and Pascal increments in i. The complex magnitude in (5) rounds both components and the square root upward. A rounds downward, and all scaled multiplications in the remaining power round upward. For logs reduce to \([1,2)\) and use \(2\operatorname{atanh}((x-1)/(x+1))\). The twenty positive odd powers through 39 use scale \(10^{15}\). The discarded tail is below one unit. For a reduced argument \(z\le1/3\) and its downward rounding \(z_0\), the error in each stored odd power is at most four units, by induction using \(z^2\le1/9\) and \(z^2-z_0^2\le2/(3\cdot10^{15})\). The total allowance of 1000 units per reduced log covers the term divisions as well. A negative interval lower estimate may be replaced by zero because \(U\ge0\).

The only use of reality of the original action in (2) is as a bounded random variable. The improvement (3) uses the actual Wilson geometry and the tilted single-link law. A zero of the finite partition function in the strip is fully compatible with this theorem.
