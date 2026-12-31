# An obstruction to a bounded ordinary channel at twice the twist width

31 December 2026, w-8b4e. Paper proof for review. This joins
the real theorem of [HelicalHeat](HelicalHeat.md) to the
channel estimate of [TwoLoopChannel](TwoLoopChannel.md).
The exponent gained here is \(1/2\) in the **ordinary** mass
scale. Its strict comparison with \(51/121\) matters.

## 1. Statement

Use the homogeneous periodic SU(2) Wilson lattice, b multiplying
the normalized fundamental trace. Put
\[
       c=11/(3\pi^2),\qquad h_*=\pi c/4,\qquad
            \alpha=51/121,\qquad a(b)=b^\alpha e^{-b/c}.
\]
Take one definition of \(d_L\) throughout, with the corresponding
ratio \(R_L=e^{-k d_L}\) on the positive real ray.

| Real test | k | Meromorphic ratio \(R_L\) |
|---|---:|---|
| \(D_{2L}\) | 2 | \(Z_{2L}/Z(L,2L,2L,2L)^2\) |
| \(\Delta_L=L^4(P_L-P_{2L})\) | 16 | \(Z_{2L}/Z_L^{16}\) |

Here \(Z_M\) denotes the ordinary cube, \(P_M=M^{-4}\log Z_M\).
Both real tests are strictly positive for \(b>0\). Consider a
fixed dyadic family \(L=L_{\rm base}2^j\), with integer base.
Fix \(\rho>0\). Use the channel in the b plane
\[
          x_0<\Re b<c\log(L/\rho),\qquad |\Im b|<\pi c/2,                   \tag{1}
\]
joined to zero by a fixed open passage along the real axis,
with overlap at the left. Any fixed narrow passage through
a bounded crossover interval is allowed. It suffices to
take a simply connected conjugation-symmetric subdomain
containing zero, the joining real segment and the rectangle.

**Hypothesis.** One of the following holds on this channel
for all sufficiently large L of the family.

1. The real \(d_L\) has a uniformly bounded holomorphic
   continuation.
2. \(1-R_L\) is holomorphic and uniformly bounded.
3. \(R_L\) omits \(0,\infty,-1\), after removable cancellations.
   For example the numerator, denominator and **their sum**
   are all zero-free.

**Consequence.** For \(b\to\infty\), uniformly over this family
with \(L\ge2\rho e^{b/c}\),
\[
           \boxed{\displaystyle
           \frac{-\log d_L(b)}{L e^{-b/c}\sqrt b}\longrightarrow+\infty .}  \tag{2}
\]
For **every integer spatial side** \(N\ge8\rho e^{b/c}\),
the physical log transfer gap in lattice units satisfies
\[
       \inf_N\frac{\gamma(b,N)}{a(b)\,b^{19/242}}
                       \longrightarrow+\infty .                             \tag{3}
\]
The same lower bound holds for thermodynamic vacuum limits
of these periodic systems. Thus any nonzero spectral weight
at bounded positive physical energies in such a limit would
rule out the hypothesis. In particular under this channel
hypothesis, matrix elements across a fixed positive physical time
between **norm-bounded centered vacuum vectors** would tend
to zero even after multiplication by any power of b.
The conclusion concerns boxes as large as indicated and
thermodynamic vacuum limits. It does not assert the same for
each fixed physical torus.

Equation (1) has half-width **\(2h_*\)**. The conclusion
does not exclude the ordinary and twisted pair at \(h_*\)
or even zero-freeness of just the ordinary numerator and
denominator of the table at \(2h_*\). No channel hypothesis
or independent continuum noncollapse hypothesis is proved here.

## 2. Scalar reduction

In all three cases there is a holomorphic \(f_L\) into the
unit disk with \(f_L(0)=0\), real and strictly positive
on the positive real part of the channel, of order at least
\(\lfloor L/4\rfloor\) at zero. On that ray put
\(u_L=-\log f_L\). Whenever \(u_L\to\infty\) or \(d_L\to0\),
\[
                 u_L=-\log d_L+O(1).                                        \tag{4}
\]
For the first two cases divide the specified function by
a fixed larger bound. For the third, \(1-R_L\) omits 1 and 2
and takes values in \((0,1)\) on the positive real segment.
Lift by the universal disk cover of
\(\mathbb C\setminus\{1,2\}\) normalized over zero at zero with
positive derivative. Conjugation and uniqueness give real
symmetry. The lift along the real segment is the composition
with the same inverse branch on \([0,1)\) for every L. Thus
it stays positive and (4) follows in both directions from the
local inverse at zero. In particular there is no L-dependent
sheet choice in (4).

For the common order at zero use the cumulant lifting of
[HorizontalZeros](HorizontalZeros.md) §3. It works for
rectangles as well. Each connected k-tuple in the log
partition per unit volume has the first plaquette anchored
and lifts uniquely up to that anchor with unchanged shared
links when \(2k+1<L\). This uses product Haar independence
for tuples disconnected by links. Hence the initial
coefficients agree for all tori in the table and their
volume-adjusted differences vanish. The exponential and
the disk lift preserve the required order.

Use coordinates
\[
       z=b/c,\qquad w=L e^{-z},\qquad s(w)=w-\rho^2/w,
       \qquad U_L(w)=-\log|f_L(c\log(L/w))| .
\]
Then \(U_L\) is nonnegative superharmonic on the right
half-annulus \(\rho<|w|<L e^{-x_0/c}\), including the usual
value \(+\infty\) at zeros. On its real interval it is
smooth and even under reflection of the imaginary part.
For some fixed \(z_0>\max(1,x_0/c)\) and \(c_0>0\),
\[
                  U_L(w)\ge c_0 s(w)
       \qquad (w>\rho,\ z=\log(L/w)\ge z_0).                               \tag{5}
\]
Indeed on the fixed left subsegment \(z=z_0+iy\),
\(|y|\le\pi/4\), Schwarz in a fixed simply connected
neighborhood joined to zero gives \(U_L\ge 2c_1 L\).
For \(A=\log(L/\rho)\) compare on the rectangle with
\[
   c_1 L\sum_{k=1,3}\cos(ky)
              \frac{\sinh(k(A-\Re z))}{\sinh(k(A-z_0))}.
\]
At the left use \(\cos y+\cos 3y=2\cos y\cos 2y\).
The other three boundary values vanish. On the real interval
the first mode alone gives (5), since
\(s(w)=2\rho\sinh(A-z)\). This also works if the left
subsegment estimate is supplied directly.

## 3. The minimum over sizes and couplings

We claim the stronger uniform statement on the real interval
\[
             \frac{U_L(w)+1}{s(w)\sqrt z}\ \longrightarrow\infty
           \quad(z\to\infty,\ w=L e^{-z}>\rho).                              \tag{6}
\]
Suppose to the contrary there are examples with \(z=T\to\infty\),
\(L=L_0,\ w=w_0\), and
\[
                   m_0=\frac{U_{L_0}(w_0)+1}{s(w_0)}
                        \le C\sqrt T.
\]
For one such example set
\[
        \Phi(z)=\frac{4m_0 z}{T+z},\qquad \delta=\frac{4m_0}{T}.
\]
Minimize
\[
                   \frac{U_L(w)+1}{s(w)}-\Phi(z)
\]
over the family from its fixed initial allowed size through
\(L_0\), and over \(z_0\le z<\log(L/\rho)\) with \(w=L e^{-z}\).
A minimum exists because the added 1 forces divergence at
the cap, and only finitely many sizes are involved. Its value
\(\ell\) is at most \(-m_0\) by testing T. Denote the minimizing
triple by \(L,z_*,w_*\), and let \(s_*=s(w_*)\). We have
\[
     z_*>T/3,\qquad
     c_0\le m=\frac{U_L(w_*)+1}{s_*}=\ell+\Phi(z_*)\le 3m_0 .                 \tag{7}
\]
The strict first inequality follows from \(\Phi(z_*)>m_0\).
In particular the contact is interior in the radial variable.

### The cap error

We show that at this minimum
\[
              s_*\ge\frac{4}{\pi^2\delta},
              \qquad \frac{m}{s_*}\le \frac{3\pi^2 m_0^2}{T}.               \tag{8}
\]
Use the upper quadrant \(\rho<|w|<L e^{-z_0}\),
\(0<\arg w<\pi/2\), where \(s=s(w)\) has positive real
and imaginary parts. With \(z=\log(L/w)\) the function
\[
   B(w)=\Re\!\left[s(\ell+\Phi(z))\right]
            -\frac{\pi}{2}\delta\,\Im s
            -\left(1-\frac{2}{\pi}\arg s\right)
\]
is harmonic. We check \(B\le U_L\) on the boundary.

* On the real radius this is precisely the minimizing
  property. Equality holds at \(w_*\).
* On \(|w|=\rho\) and on the positive imaginary boundary,
  \(\Re s=0\). The term involving \(\Im s\) in the first
  summand is paid for by the second summand, since
  \(|\Im\Phi(z)|\le\delta\pi/2\) by the derivative bound on
  \(\Re z\ge0\). At the corner \(s=0\) the last summand has
  nonpositive upper limit.
* On \(|w|=L e^{-z_0}\), \(\Re\Phi(z)\le
  4m_0(z_0+\pi/2)/T<m_0\) for large T. Hence
  \(\ell+\Re\Phi(z)\le0\), and the same imaginary-part
  estimate makes \(B\le0\).

Nonnegativity of \(U_L\) suffices at the open edges. The
minimum principle gives \(U_L\ge B\) throughout. Use s as a
local coordinate at contact, since \(s'(w_*)>0\). In the
inward imaginary direction the derivative of \(U_L\) is zero
by real symmetry and absence of a zero there. So is that
of the real part in B by the same symmetry. Thus
\[
                       0\ge -\frac\pi2\delta+\frac{2}{\pi s_*}.
\]
This proves (8). In particular \(s_*\to\infty\),
\(U_L(w_*)\to\infty\), and \(m/s_*\) stays bounded. The
subtraction \(\rho^2/w\) in s cannot simply be omitted at
the inner arc.

## 4. Contradiction by reorienting the real transfer

Fix any \(\eta=2^{-j}\), \(j\ge1\). At the same \(z_*\) the
smaller side \(K=\eta L\) is admissible for large T, since
\(w_*\to\infty\). The minimum over **sizes** gives
\[
 \begin{split}
 U_K(\eta w_*)&\ge m\,s(\eta w_*)-1\\
  &=\eta U_L(w_*)-(1-\eta)
                 -m(\eta^{-1}-\eta)\rho^2/w_*\\
  &\ge\eta U_L(w_*)-O_j(1).
 \end{split}                                                               \tag{9}
\]
Both U values tend to infinity. By (4), at this common
coupling \(b=c z_*\), \(d_L\to0\) and
\(d_K\le C_j d_L^\eta\) for every fixed j. This contradicts
HelicalHeat (1), proving (6). On \(w\ge2\rho\), \(s\ge3w/4\),
so (4) gives (2).

To see (3), in the D case first use HelicalHeat (5),
\(\Delta_L\le C D_L^2=C d_{L/2}^2\), for
\(L\ge4\rho e^{b/c}\). Hence (2) holds for \(\Delta_L\)
on this range in either case. For any N as in (3) take L
of the family with \(L\le N<2L\). In the ordinary transfer
at spatial side N, HelicalHeat (4) at time L gives
\[
       \tfrac12\log(1+S_{(N,N,N)}(L))\le 8\Delta_L.
\]
Keep one leading excitation to get
\(L\gamma(b,N)\ge-\log\Delta_L-O(1)\).
This proves (3) since \(1/2-\alpha=19/242\).
The periodic vacuum matrix element between centered slab
vectors across t empty steps is bounded by the product of
their norms times \(\exp(-t\gamma)\). Take thermodynamic
limits at fixed b and use density of centered slab vectors
and the spectral theorem as in *Signed replica III* §4.
The asserted vacuum conclusion follows.

## 5. Width correction and the precise scalar limitation

Replace b on the tail by
\[
                b=c(z+\lambda\log z),\qquad
        z_1<\Re z<\log(L/\rho),\qquad |\Im z|<\pi/2                         \tag{10}
\]
for fixed real \(\lambda\), with \(z_1>1+|\lambda|\).
The chart is injective by the positive real part of its
derivative. Keep the fixed joined passage in b. The proof
in z is unchanged. On the positive ray \(e^{-z}=z^\lambda
e^{-b/c}\), so the resulting gap divided by
\(a(b)b^{1/2+\lambda-\alpha}\) still tends uniformly to
infinity on \(N\ge8\rho e^z\). In particular even
\(\lambda=-19/242\) excludes bounded physical energies there.
The upper boundary of the chart at \(X=\Re b\) has height
\[
         2h_*\big[1+\lambda c/X+O_\lambda(\log X/X^2)\big].
\]
The right cap in (10) is in the chart variable. For negative
\(\lambda\) it lies **earlier** in b than a fixed-offset
one-loop cap, for large L.

To test how much the real obstruction adds, let \(t=\log L\)
and, for a fixed \(p>0\), use the scalar analytic examples
\[
        d_L(z)=\tanh(z/2)^L
             \exp[-t^p (w-\rho^2/w)],\qquad w=L e^{-z}.                      \tag{11}
\]
They obey \(|d_L|\le1\) and have order L on the entire
strip \(\Re z<\log(L/\rho)\), \(|\Im z|<\pi/2\).
Their real values are positive for \(z>0\) there. They have
no Wilson interpretation claimed. With \(u_L=-\log d_L\)
on that ray and \(h=\log 2\), the one-step loss at fixed z
is exactly
\[
   u_{2L}-2u_L=
      2[(t+h)^p-t^p]\, w
           +[2t^p-(t+h)^p/2]\,\rho^2/w .
\]
For large t the minimum over \(\rho<w<L\) is attained at
\(w\asymp\sqrt t\) and is asymptotic to
\(2\rho\sqrt{3p\log 2}\,t^{p-1/2}\).
For \(p\le1/2\) at \(w=\sqrt t\) every fixed comparison
\(\eta u_L-u_{\eta L}\) is bounded above, by the same formula
or a finite sum. These examples violate the helical theorem.
For \(p>1/2\) the loss tends uniformly to infinity, and (1)
of that theorem already fails at its first step. At fixed
\(w>2\rho\) the ratio \(u_L/w\) grows like a constant times
\(t^p\). Thus **no larger power** than \(1/2\) in (2) follows
from the bounded analytic, order and real exclusion data
alone. In particular the exponent at \(p=\alpha\) would be
admissible for the scalar bounded channel alone. The lattice
comparison is doing extra work.

Run **check_strip_floor.py** with mpmath and the companion
**check_helical.py** with NumPy. The checks include the
harmonic contact derivative, the imaginary-axis compensator
and its failure when omitted, exact cap correction, (10)
and the minimum in (11). These are tests of the argument,
not evaluations of a complex Wilson integral.
