# The honest one-heavy four-side at arbitrary real rates

Assume its fixed mass is 1. The opposite binary has limiting modulus
at most \((1/4)/(5/4)^{1/3}<1/4\) if it carries the quarter mass,
while the whole six-body potential tends to a real value
\(U_0\ge(3/2)^{1/3}>1.1\). The honest-side limit is therefore
bounded and nonzero. Collinear and rank-zero blocks follow from
the scalar bound or \(r_{ij}^3=M\), respectively.

## Exact linear-rational screening

Label the fixed body 1, sort the orders of the vanishing lights and
rescale their minimum to one:
\[
 d_1=0,\quad d_2=1,\quad 1\le d_3\le d_4,\quad d_4>1.
\]
Use the comparable proof when all three orders coincide. Put
\(A_i=-\nu\alpha_i\), \(x_{ij}=\nu r_{ij}^2\), two column
difference orders \(z_{ij},w_{ij}\) with \(x=z+w\), and
\(\tau=\nu T_i\) for the common stress row. For an exact vanishing
sum of nonzero terms the smallest order must repeat. The script
one-heavy-unbalanced-orders.py therefore uses only the following
necessary conditions:

1. Dziobek (\(x=2(A_i+A_j)/3\) for a positive sum, \(x=0\)
   for a negative sum, \(x\le0\) for a zero sum), ultrametricity
   for every triangle of column differences, stress centre, affine
   stress in both columns relative to label 1, and all comparisons
   with the common \(T_i\). Also use all differenced normalized
   force equations in both columns: their mutual coefficient
   \(m_i+m_j\) has order \(\min(d_i,d_j)\) by positivity.
2. Weighted potential and inertia terms \(P_{ij}=m_im_j/r_{ij}\)
   and \(J_{ij}=m_im_jr_{ij}^2/M\) have orders
   \(d_i+d_j-x_{ij}/2\) and \(d_i+d_j+x_{ij}\). Their sums are
   both nonzero of order zero, so include a term of exact order
   zero in the minimum-repeat test for each sum.
3. For \(S\subseteq\{1,2,3,4\}\), write
   \(n_{ij}=|\{i,j\}\cap S|\). The partition identities are
   \[
   \sum_{i<j}(1-n_{ij})(P_{ij}-J_{ij})+
             T\sum_{i\in S}c_i=0 .
   \]
   Indeed \(\alpha_i T=\sum_{j\ne i}m_j/r_{ij}
     -M^{-1}\sum_{j\ne i}m_jr_{ij}^2\); multiply by \(m_i\)
   and sum over \(S\), using \(U=I\). Also sum the four \(T_i\)
   with mass weights, giving
   \(MT=\sum_{i<j}m_i m_j(\alpha_i+\alpha_j)r_{ij}^2\).
   If \(S\) picks exactly one endpoint of each pole then
   \(\sum_{i\in S}\sum_{j\ne i}P_{ij}-T\sum_{i\in S}c_i\)
   has the same nonzero order-zero limit as total \(I\):
   it counts each pole's inertia term once, and every nonpole
   weighted square tends to zero when there is just one fixed
   mass. The corresponding test omits the pole **potential**
   terms, which all vanish.

An identically zero \(\alpha_i\) or \(T\) can be represented by
arbitrarily late orders: the Dziobek rules give \(x_{ij}=0\)
for pairs incident to a zero multiplier, and every affected
balance has some genuinely nonzero terms. In particular the
two affine stress rows after translating body 1 contain at
least two nonzero \(c_i\)'s: if only two \(c_i\)'s in total
were nonzero, exact affine stress would force those two labels
to coincide. The QF_LRA constraints use integer coefficients
and exact real linear arithmetic, not floating-point
feasibility. SAT outputs are not signed configurations.

Some pole is necessary for nonzero limiting inertia. Of 63
nonempty pole supports, 60 are UNSAT; the only compatible
supports are singletons \(12,13,23\). The 18 additional UNSAT
queries give:

* For \(1j\), \(j=2,3\), \(A_j>0\), and both other light
  exponents exceed \(A_j\). Those other two lights have
  equal stress exponents strictly above both pole-label
  stress exponents and have distinct real mass orders.
* For 23, \(A_1>\max(A_2,A_3)\), \(A_4>A_1\), and the
  stress exponents of 1 and 4 are equal and strictly above
  both pole-label stress exponents.

## Coefficients remove the three remaining supports

Let \(i,j\) be the sole pole endpoints and \(u,v\) the others,
with \(A_u<A_v\). The preceding conditions imply
\(A_u,A_v>|A_i|=|A_j|\); all four pole-to-other distances and
the mutual \(uv\) distance shrink. The two other stress terms
are strictly dominant, equal-order and have opposite leading
coefficients. Gauge \(z_i=w_i=0,\ z_j=1\), with \(w_j\) having
a pole. A label with two shrinking distances to the pole pair
must approach a cross corner in this gauge: if its z-coordinate
had a pole, both of its w-differences would have to shrink
despite the pole of \(w_j\); if z approaches a unit other
than 1, the same contradiction holds. The two labels must
occupy the same corner, since opposite corners give a mutual
pole. If necessary exchange columns then renormalize z, so
both are at the corner matching \(z_i,w_j\). The precise
orders are
\[
 \nu(z_k)=\tfrac23(A_i+A_k)-\nu(w_j),\quad
 \nu(w_k-w_j)=\tfrac23(A_j+A_k),\qquad k=u,v .
\]
Both orders are smaller for \(u\). Thus
\(z_u-z_v\sim z_u,\ w_u-w_v\sim w_u-w_j\), and, in leading terms,
\[
  (r_{iu}^2r_{ju}^2)/(r_{uv}^2r_{ij}^2)\sim -1 .
\]
Cubing and using Dziobek on the three shrinking distances
gives, for the leading coefficient of the pole square,
\[
 [r_{ij}^2]^3
    =-\left(\frac{\alpha_{v,*}}
        {\alpha_{i,*}\alpha_{j,*}\alpha_{u,*}}\right)^2<0.
\]
The pole relation says \(\alpha_{i,*}\alpha_{j,*}=-1/M_0=-1\),
and stress centre says \(\alpha_{v,*}/\alpha_{u,*}\) is a
negative real ratio of positive mass coefficients. This is
an exact sign/phase constraint, not a tropical assertion.

Inertia has exactly one nonzero limiting term, at the pole,
whose leading coefficient differs from \([r_{ij}^2]\) by a
positive real factor. Thus \(U_{4,0}^3<0\): its direction
is \(\pi/3,\pi\) or \(5\pi/3\). The distance of the positive
physical total \(U_0>1.1\) to those rays exceeds \(1/4\),
while the opposite binary has modulus less than \(1/4\).
This excludes the remaining one-heavy block at arbitrary
real light rates.
