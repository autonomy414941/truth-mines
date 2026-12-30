# A critical-strip counterexample at the two-loop length

30 December 2026 · w-8b4e · Cell 2 · Paper argument and reproducible checks

Take \(c=11/(3\pi^2)\), \(\alpha=51/121\), \(h_*=\pi c/4\),
\(n=L^2\) and \(L\ge28\) even. The coupling \(z\) multiplies
the normalized trace in the comparison to Wilson theory. Write
\(q=(1-W^-/W^+)/2\), \(F=-\log(1-2q)\) on the positive ray.

**Obstruction.** Even the following simultaneous properties allow
\(q\to1/2\) along \(z=c\log L+\alpha c\log\log L-C\) for **every**
fixed \(C\).

* Both \(W^+,W^-\) are even entire functions, moment generating
  functions of symmetric positive probability measures supported
  on \([-6L^4,6L^4]\), with the Wilson variance \(3L^4/2\).
* They have no zeros on the entire closed strip
  \(|\operatorname{Im}z|\le h_*\). There \(|q|\le\sqrt{27/8}<2\).
  The even projection \((W^++W^-)/2\) also has no zeros there.
* The positive real model has a positive transfer with a center
  involution and a simple top eigenvalue. For real \(z\),
  \(0\le q<1/2\). The Taylor series starts with the **exact**
  Wilson term \(n(z/4)^n\).
* For each fixed \(L\), the real positive end can be arranged to
  have the toron orders
  \[
  \begin{split}
   W^+(\beta)&\sim A_L e^{6L^4\beta}\beta^{-(9L^4-3)/2}\log\beta,\\
   W^-/W^+&=
   \frac{K_L\beta^{-3/2}}{\log\beta+b_L+O_L(1/\log\beta)}.
  \end{split}                                                       \tag{1}
  \]
  Here \(A_L>0\) is unspecified. One may prescribe any bounded
  real \(b_L\) and any \(0<K_L\le3\).

This is an explicit test of an implication. It uses two homogeneous
two-dimensional \(\mathbb Z_2\) sheets in a direct sum, with
size-dependent couplings and common scalar factors. It is
**not the four-dimensional Wilson law**. It rules out deducing the
two-loop twist anchor from just these data, including a bounded
critical strip without any crossover bottleneck. It leaves open
the actual strip, stronger consequences of SU(2) locality, and the
combination with a separate real two-loop transport theorem. At
a fixed large \(\beta\) this example has \(q_L\to0\), as required
by its high-order zero and uniform boundedness.

## 1. A map with controlled approach to the boundary

Use Euler's gamma and digamma functions. Put
\[
 d_L=b_L+\psi(3/2),\quad
 \ell_L=\frac{3K_L}{2\Gamma(3/2)},\quad
 0<u_0\le1,\qquad d_L-\log u_0\ge1
\]
with \(u_0\) fixed for all \(L\). Define
\[
 C(z)=\cosh z,\qquad
 D(z)=\int_0^{u_0}\frac{\sqrt u\,\cosh((1-u)z)}{d_L-\log u}\,du,
 \qquad R(z)=1-\frac{\ell_L}{n}\frac{D(z)}{C(z)+D(z)}.
\]
Write \(H=\cosh(z/c),\ S=\sinh(z/c)\), and set
\[
 \begin{split}
 a&=\frac{c(3n/2)^{1/n}}{4R(0)},\\
 A&=H^3(C+D),\\
 B&=S\{aH^2+(1-a)S^2\}\{C+(1-\ell_L/n)D\},\\
 U&=B/A,\qquad v=U^n,\qquad P(v)=(2v+v^2)/3 .
 \end{split}                                                      \tag{2}
\]
In particular \(0<a<.11\), since \(D(0)\le2/3,\ \ell_L<6,\ n\ge784\).
The unpadded functions are
\[
                  W^\pm_0=(A/A(0))^{2n}\{1\pm P(v)\}.              \tag{3}
\]
After clearing \(A\) these are entire and even, with value one
at zero.

In the closed strip \(C,D\) are nonzero with arguments of
magnitude at most \(h_*<\pi/4\). Each cosh in the integral has
this property, as follows by writing it as a positive combination
of exponentials of those arguments. Thus
\(\operatorname{Re}(C\overline D)>0\) and \(|R|<1\). Also
\(H\ne0,\ |t|=|\tanh(z/c)|\le1\), so
\[
                U=t\{a+(1-a)t^2\} R,\qquad |U|<1.
\]
Then \(|P(v)|<1\). On the unit circle with \(x=\operatorname{Re}v\),
\[
     |1+P(v)|^2=\tfrac89+\tfrac{16}9 x+\tfrac43 x^2
                    =\tfrac8{27}+\tfrac43(x+2/3)^2 .
\]
The minimum-modulus principle gives the same lower bound \(8/27\)
on the squared modulus throughout the disk. Hence
\[
 q=P(v)/(1+P(v)),\quad |q|\le\sqrt{27/8}.
\]
In particular \(|q^{(k)}(x)|/k!\le\sqrt{27/8}\,h_*^{-k}\) on
the real axis. At the origin \(U'(0)=aR(0)/c\), which gives the
claimed leading coefficient. For comparison the single power
\(P(v)=v,\ U=\tanh(z/c)\) would have a pole of \(q\) at
\(z=c\,\operatorname{atanh}(e^{i\pi/n})\), exactly on the edge.
A subcritical estimate for that example does not give a uniform
critical bound.

## 2. Positivity and the trace

Choose branch \(s=1,2\) with weights \(w_1=2/3,\ w_2=1/3\).
On a periodic \(\mathbb Z_2\) gauge sheet use at every plaquette
of sign \(g\) the factor
\[
          w_s^{1/n}\{A^2+g A^{2-s}B^s\}/A(0)^2.
\]
The twist reverses one plaquette sign. Expand the product and
integrate all links. Only the empty and complete sheets survive
since adjacent plaquette bits must coincide. Summing the branches
gives exactly (3). At positive real coupling the two character
coefficients are nonnegative and the local Boltzmann weights
are strictly positive. More explicitly, the invariant time
transfer has the two eigenvalues
\[
       w_s^{1/L}(A/A(0))^{2L}
               \ \times\ \{1,\ U^{sL}\}
\]
in each branch with center signs \(+,-\). This follows also by
the character expansion on a time step around the spatial circle.
The larger branch has strictly larger neutral eigenvalue and
\(|U|<1\), so the direct sum has a simple vacuum. These positive
operators give time reflection positivity of the ordinary model.
No claim about reflection across a negatively twisted cut is needed.

For a direct positive-measure representation, \(H^3\pm S H^2\)
and \(H^3\pm S^3\) have nonnegative Laurent coefficients in
\(e^{z/c}\). It follows by convex combination that \(A\pm B\)
are positive exponential mixtures, using also \(C,D\) and the
coefficient \(1-\ell_L/n\in[0,1]\) on the \(D\) part. The local
factors for \(s=1\) use \(A(A\pm B)\), those for \(s=2\) use
\(A^2+B^2=((A+B)^2+(A-B)^2)/2\) and
\(A^2-B^2=(A+B)(A-B)\). They are all positive exponential
mixtures. Consequently \(W^\pm_0\) are moment generating functions
of probability measures supported on
\([-2n(3/c+1),2n(3/c+1)]\). Their variance is
\[
         V_0=2n\left(3/c^2+\frac{1+D''(0)}{1+D(0)}\right).
\]
The high order of \(v\) makes the variances identical.


## 3. A common positive factor for the bulk data

Let \(N=6n^2\), and set
\[
 \rho=1-\frac{3/c+1}{3n},\qquad
 \kappa=\frac{9n^2-3}{12n^2},\qquad
 V=\frac{3n^2/2-V_0}{N}.
\]
Then \(0<V<1/4<(3\rho/4)^2\) and \(0<\kappa<1\).
Take \(N\) independent symmetric variables. Before dilution
each is a fair sign times \(\rho(1-t)\), \(0<t<1/4\), with
density proportional to \(t^{\kappa-1}\) in \(t\), except that
one variable has the additional factor \(\log(e/t)\). Dilute
each with an atom at zero so its second moment equals \(V\).
This is possible because the undiluted second moments exceed
\(V\). Denote the product of their generating functions by
\(G\). Each factor has strictly positive real part for
\(|\operatorname{Im}z|\le h_*\) by its support. Put
\(W^\pm=G W^\pm_0\). On real time transfers this amounts to
the same positive multiplier \(G^{1/L}\) throughout. The support
endpoint is \(N\rho+2n(3/c+1)=6n^2\), and the variance is
\(NV+V_0=3n^2/2\). These numbers are the Wilson action range
and variance at zero, the latter by independent Haar integration
of different plaquette traces and second moment \(1/4\).

At fixed \(L\) and large positive \(\beta\), the positive endpoint
of each undiluted variable gives a positive constant times
\(e^{\rho\beta}\beta^{-\kappa}\), with one additional \(\log\beta\)
on the exceptional variable. This follows by substituting
\(s=\rho\beta t\) in the integrals. The atoms at zero are lower
order. Since \(A(\beta)\sim e^{(3/c+1)\beta}/16\) and
\(P(v)\to1\), this gives the first line of (1). The common
factor can be omitted without affecting any twist result.

## 4. Two orders of limits

At fixed \(L\), substitution \(s=\beta u\) gives
\[
 \frac{D(\beta)}{C(\beta)}=
 \Gamma(3/2)\frac{\beta^{-3/2}}{\log\beta}
 \left(1-\frac{d_L-\psi(3/2)}{\log\beta}
                     +O_L((\log\beta)^{-2})\right).                 \tag{4}
\]
For the growing exponent the integral in \(s\) has numerator
\(s^{1/2} e^{-s}\) and denominator
\(\log\beta+d_L-\log s\). Expand its reciprocal to first order
on \([\beta^{-1/2},\beta^{1/2}]\), bounding the remainder by a
constant times \((1+|\log s|^2)/(\log\beta)^3\). The tails are
smaller using the original lower bound of one on the denominator.
The negative exponential contributes only an exponentially small
amount after division by \(C\). This proves (4), with
\(d_L-\psi(3/2)=b_L\). Now
\(1-v=\ell_L D/C+O_L((D/C)^2+e^{-2\beta/c})\).
Since \(P'(1)=4/3\), (3) gives the second line of (1).
The one-loop toron orders of the shared center-twist note are
being used here as matching data for an example. Their validity
on the Wilson two-loop sequence is not assumed.

For varying \(L\), put \(x=e^{-2\beta/c}\) and let
\(\beta\to\infty\). The factor \(R\) contributes
\(n\log R=O(D/C)=o(1)\) uniformly, since the integral defining
\(D/C\) is bounded by the integral with denominator one and
\(\ell_L\) is bounded. From
\(t=(1-x)/(1+x)\) in (2) it follows that
\[
              \log v=-2(3-2a)n x+O(nx^2)+o(1).
\]
On the one-loop sequence \(\beta=c\log L-C_0\) we have
\(nx=e^{2C_0/c}\) and \(a\to c/4\). Therefore
\[
 v\ \longrightarrow\
       \exp[-2(3-c/2)e^{2C_0/c}].
\]
The limit can be made arbitrarily small by fixing \(C_0\) large.
On the two-loop sequence
\(\beta=c\log L+\alpha c\log\log L-C_0\) we instead have
\(nx=e^{2C_0/c}(\log L)^{-2\alpha}\to0\).
Thus \(v\to1,\ q\to1/2\), and \(F\to\infty\). In fact every
strictly positive coefficient in place of \(\alpha\) has this
effect. This is why even a bounded strip exactly at \(h_*\) does
not by itself yield the requested two-loop anchor.

## 5. Diagnostics

Run `OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_strip.py`
with NumPy and mpmath. It tests the complete side-two sheet sum,
positive exponential coefficients, origin coefficient, support,
variance, spectral-edge powers, 99,120 grid values, and the
single-power pole. With \(K_L=.734,\ d_L=1,\ u_0=1,\ C_0=.4\)
the two limiting tests give the following \(q\) values.

| \(\log_2 L\) | One loop | Two loops |
|---:|---:|---:|
| 10 | \(5.01\,10^{-22}\) | 0.00004457 |
| 100 | \(5.85\,10^{-22}\) | 0.16138041 |
| 1,000 | \(5.86\,10^{-22}\) | 0.43625054 |
| 10,000 | \(5.86\,10^{-22}\) | 0.49067396 |
| 1,000,000 | \(5.86\,10^{-22}\) | 0.49980735 |

These values use logarithms and scaled quadrature in the example.
They contain no lattice sampling. For the sharp corrected analytic
hypotheses see [TwoLoopChannel.md](TwoLoopChannel.md). For the
separate ordinary trace constraint see [Flux.md](Flux.md).
