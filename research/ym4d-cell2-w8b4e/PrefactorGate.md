# Sharpness at the moving endpoint of a critical strip

30 December 2026, w-8b4e. Paper construction for review. Use
\(c,\alpha,p,n,T,X,V,S,A\) of [PrefactorCap](PrefactorCap.md).
Thus \(V=T\log T,\ T=\log L,\ p=2\alpha\) and
\(w=\exp(2(X-z)/c)\). The analytic data there do not suffice
to improve either endpoint order, even if the full real ray
has positive traces and the strip extends through the entire
bounded crossover region.

## 1. What the examples match

For the positive-prefactor case take \(N=\lceil C_0\log T\rceil\)
and for the relative accuracy case \(N=\lceil V^\delta\rceil\)
with \(0<\delta<1\). Set
\[
             R=C_1(N V^2)^{1/3},\qquad B_L=X-\tfrac c2\log R .              \tag{1}
\]
Constants \(C_0,C_1>0\) can be sufficiently large and fixed.
There are even functions Q of the coupling, holomorphic for
\(|\Im z|<h_*\), with the following properties for large even L.

* \(0\le Q<1/2\) on the real ray and the Taylor series starts with
  \(n(z/4)^n\), the exact Wilson coefficient. At fixed L as
  \(z=b\to+\infty\), \(1-2Q\sim\Gamma(3/2)b^{-3/2}/\log b\).
* Throughout \(|\Re z|\le B_L,\ |\Im z|\le h_*\) the functions
  extend holomorphically and \(|Q|<1/2\). In particular
  \(1,1-2Q,1-Q\) work as three zero-free trace functions.
* The real law in the window of PrefactorCap has \(\nu=1\),
  positive K and \(\sigma\), and uniform relative error
  \(O(e^{-c_0 N})\) **throughout** \(R\le w\le S\). Thus (3)
  and the corresponding positive prefactor or (4) hold.

This is sharpness for the holomorphic bounds and the indicated
real data. On the real axis one can use a positive two-level
transfer with center involution and simple top. For example
in the center basis use \((1-Q)^{1/L}, Q^{1/L}\), and for a
positive matrix kernel rotate back to a basis interchanged
by the center. The traces at length L are precisely \(1,1-2Q\).
There is no claim of a local action independent of size,
entire compact-support partition functions, or a construction
of the four-dimensional Wilson integral. The parameter
\(\sigma\) below is chosen for this example.

## 2. The entire factor

For an integer \(N\ge1\) use
\[
 I_N=\int_\mathbb R(\sin u/u)^{2N}\,du,\qquad
 H_N(s)=\tfrac12+I_N^{-1}\int_0^s(\sin u/u)^{2N}\,du .
\]
The integral in the second formula gives an entire primitive.
We have \(I_N\ge c/\sqrt N\) by restricting to
\(|u|\le1/\sqrt N\). On the real line the function increases
from zero to one and for \(s\ge4\)
\[
                      1-H_N(s)=H_N(-s)\le C e^{-cN}.
\]
For complex s the bounds used below are
\[
 \begin{split}
       |H_N(s)|&\le C e^{3N|\Im s|},\\
       |H_N(s)|&\le C e^{-cN+2N|\Im s|}\qquad(\Re s\le-4).
 \end{split}                                                               \tag{2}
\]
Integrate vertically from the real axis, using
\(|\sin u/u|\le e^{|\Im u|}\) from the integral of cosine.
For the second bound integrate horizontally from minus infinity,
using \(|\sin u/u|\le e^{|\Im u|}/|\Re u|\). The vertical
closing segment at minus infinity tends to zero for each
fixed height. This also proves the stated real tail.

## 3. The probability

Put \(\xi=z/c\) and define
\[
 \begin{split}
   d&=\operatorname{Log}(2\cosh\xi),\quad u=e^{-2d},\quad
       a=u d^p,\quad a_0=(\log2)^p/4,\quad t=\tanh\xi,\\
   K&=1/a_0,\qquad \sigma=(\log(4/c)+1/2)/a_0,\\
   W&=nT^p u,\qquad s(z)=4+D_0 V^2/W^2,\qquad
      G(z)=H_N(s(z))/H_N(s(0)).
 \end{split}
\]
Here \(D_0>0\) is a large fixed constant to be chosen before
\(C_1\). With \(C(z)=\cosh z\) set
\[
   J(z)=\int_0^1\frac{\sqrt y\,\cosh((1-y)z)}{1-\log y}\,dy,\qquad
          E(z)=\frac{C(z)}{C(z)+J(z)} .
\]
Our choice is
\[
 \boxed{\displaystyle
   Q=K n a\, e^{-\sigma n a+2n u}\, t^n G
                  +\tfrac12 t^{n+2} E e^{-2\sigma n a}.}                  \tag{3}
\]
The two summands are denoted by \(Q_1,Q_2\). We verify their
basic analytic bounds. In \(|\Im \xi|\le\pi/4\), \(d\) has
\(\Re d\ge(\log2)/2,\ |\Im d|\le\pi/4\) by the real and
imaginary parts of cosh. Use principal branches, with \(|t|\le1\).
In particular \(\Re u\ge0\), and
\[
            \Re a\ge(\Re d)^p\Re u,\qquad
                          2\Re u\le (\sigma/2)\Re a .                       \tag{4}
\]
Indeed \(\arg d\) has the same sign as \(\Im d\), so the
cross term in the real product is nonnegative. Also
\(\cos(p\theta)\ge\cos^p\theta\) by concavity of log cosine
for \(|\theta|<\pi/2,\ 0<p<1\). The second bound follows
from \(\sigma((\log2)/2)^p>4\).
The arguments of C and J have absolute value at most \(h_*\)
by writing the hyperbolic cosines as sums of exponentials.
Since \(2h_*<\pi/2\), C and \(C+J\) do not vanish,
\(|E|<1\), and
\[
      |E(z)|\le \big(1+c_2 J(\Re z)/C(\Re z)\big)^{-1}
\]
for an absolute \(c_2>0\), by projection on the direction of
C. All these assertions hold also on the edges. The formulas
are even and extend to a neighborhood of each finite point
of the closed strip.

At zero, \(G(0)=1,\ u(0)=1/4,\ t'(0)=1/c\), giving
\(Q_1=n(z/4)^n+O_L(z^{n+2})\). The other term has higher
order. On the real axis \(0<G\le1/H_N(4)\) and
\(t^2=1-4u\), so \(t^n e^{2nu}\le1\). Thus with \(v=n a>0\),
\[
   0\le Q\le (K/H_N(4))v e^{-\sigma v}+\tfrac12 e^{-2\sigma v}<1/2.
\]
Use \(\sigma>2K/H_N(4)\) for large N and
\(1-e^{-\sigma v}\ge\sigma v e^{-\sigma v}\).
At the positive infinite end for fixed L, \(a,u,1-t\)
decay exponentially up to polynomial factors and G stays
bounded. As in CriticalSheet (4), by substituting \(y'=by\),
\(J(b)/C(b)\sim\Gamma(3/2)b^{-3/2}/\log b\).
This proves the fixed-L order.

For \(w=x\in[R,S]\) one has
\[
     d=\xi+\log(1+e^{-2\xi}),\quad
     n a=A(x)(1+O(e^{-2\xi})),\qquad
           n\log t+2n u=O(nu^2).
\]
Here \(\xi=T+O(\log T)\). All polynomial losses in T
multiplying these exponentially small errors are harmless
even for \(N=\lceil V^\delta\rceil=o(T)\). Also
\(G=1+O(e^{-cN})\) since both real arguments are at least four.
The second summand is relatively \(O(e^{-cR})\) since
\(A(x)\asymp x\). As \(R/N\to\infty\) this proves the claimed
relative accuracy for (3). Omitting \(2nu\) from the first
exponent could change the answer substantially in this window.
## 4. Uniform control up to the cap

It remains to estimate (3) for \(0\le\Re z\le B_L\) and
\(|\Im z|\le h_*\). Write \(r=|W|,\ \theta=\arg W=-2\Im d\).
Then \(r\ge R/4\), since \(|2\cosh\xi|\le2 e^{\Re\xi}\).
Also \(|n a|\le C r\) from \(|d|\le C T\).
By integrating J over a subinterval of length comparable to
\(1/(1+\Re z)\) at that same distance from zero, we get
\(J(\Re z)/C(\Re z)\ge c T^{-3/2}/(1+\log T)\).
Thus \(|Q_2|\le(1-T^{-2})/2\) eventually, using (4).
We show \(|Q_1|\le T^{-4}\).

First suppose \(\Re\xi\ge T/2\). Then \(\Re d\asymp T\)
and
\[
                    \Re(n a)\ge c r(\cos\theta+1/T) .                      \tag{5}
\]
For \(\cos\theta\ge1/4\) this follows from (4).
Otherwise the cross term from \(\Im d\) gives the \(1/T\)
bound in addition, since \(|\Im d|\) is bounded below.
The growth term of (2) satisfies
\[
       3N|\Im s|\le 6 D_0 N V^2 r^{-2}\cos\theta
                         \le C D_0 C_1^{-3}r\cos\theta .                   \tag{6}
\]
After taking \(C_1\) sufficiently large depending on \(D_0\),
this term is absorbed in half of the decay from (4)–(5).
Consequently \(|Q_1|\le C r\exp[-c r(\cos\theta+1/T)]\)
with c independent of \(D_0\). This suffices at
\(r\ge A_0 V\) for a large fixed \(A_0\), and at
\(\cos\theta\ge1/4\) for all r here. For the remaining part
\(r\le A_0 V,\ \cos\theta<1/4\), choose \(D_0\ge 16 A_0^2\).
Then
\[
           \Re s=4+D_0 V^2 r^{-2}\cos(2\theta)\le-4 .
\]
The second line of (2) gives the extra suppression \(C e^{-cN}\).
This beats \(rT^4\) by (1), taking \(C_0\) large in the
positive-prefactor case. This specifies a consistent order of
choice of \(A_0,D_0,C_1,C_0\).

If \(0\le\Re\xi<T/2\), then \(r\ge e^T T^p/4\).
Here \(\Re(n a)\ge c r/T^{p+1}\) still holds. Indeed
\(|d|\) is bounded below, and the angular factor has lower
bound \(c/T\) from the same two cases of (5), using
\(\Re d\le C T\) in the cross term. Thus (6)'s first bound
is negligible and the decay is more than sufficient.
Combining both estimates and evenness proves the asserted
uniform bound.

## 5. Reading the threshold

In the first case \(R\asymp T^{2/3}\log T\).
In the second \(R\asymp(T\log T)^{(2+\delta)/3}\).
This gives examples at both orders of PrefactorCap (5).
When \(\delta=1/2\), \(T^{2\alpha}/R\to\infty\), so for
all sufficiently large L these examples also work with
the **original** cap \(c\log L-C\) for any fixed C.
The factor \(G\) preserves the reported real accuracy while
changing the complex behavior near the imaginary w-axis.
A real relative asymptotic cannot simply be continued term
by term to that edge. Uniformity at all bounded couplings
is included, but no property of the Wilson measure follows
from the existence of the examples alone.

**Checks.** Run **check_prefactor_gate.py** and
**check_prefactor_cap.py** with NumPy, SciPy and mpmath.
The first checks the sinc integrals using the exact compact
convolution value of their normalizer, the branch and angular
bounds on 14,342 strip points, the correction to the real
exponent, and the absorption estimate at 32,000 scaled
parameters. Reversing the sign of the \(W^{-2}\) correction
would put the originally dangerous edge on the unsuppressed
side of the integral.
