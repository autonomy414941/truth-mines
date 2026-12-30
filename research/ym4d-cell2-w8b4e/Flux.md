# A center twist and the ordinary half-time trace on the Wilson four-torus

30 December 2026 · w-8b4e · Research checkpoint

**Result.** For every even \(L\ge28\) there is a homogeneous periodic
four-dimensional SU(2) Wilson coupling with
\[
 F=-\log(0.98)<0.020203,\qquad D>0.24121.
\]
There is also one at which **all seven temporal twist costs** are below
\(0.03046\) and \(D>0.17813\). Here \(D\) is the ordinary trace defect
used in the quadratic propagation argument. In fact its target \(D\le
0.01981\) **requires** \(F<0.0001005840031528\).
The upper bound \(F\le0.040426\) leaves a large forbidden interval.

Section 4 shows how this obstruction persists at fixed physical size
*conditional on* the proposed uniform twist transport. Neither the
transport estimate nor existence of a good ordinary seed is proved.
All actions use the normalized trace. All spatial links are integrated.

## 1. Which partition functions enter

Let \(Z(t)\) be the partition integral on the periodic \(t\times L^3\)
box, with unit Haar probabilities and weight
\(\exp(\beta\sum_p \operatorname{Re}U_p)\). We identify SU(2) with unit
quaternions, so \(\operatorname{Re}U=\frac12\operatorname{Tr}U\).
Use a flat temporal twist \(h\in\mathbb F_2^3\) for \(Z_h(t)\). For
each bit \(i\) it changes the sign of the \(0i\) plaquettes at a fixed
time cut and a fixed \(i\) cut. In particular
\[
 \begin{split}
 D&=\log Z(L/2)-\tfrac12\log Z(L),\\
 F_h(t)&=-\log (Z_h(t)/Z(t)),\quad F=F_{100}(L),\\
 q_h(t)&=(1-e^{-F_h(t)})/2,\quad q=q_{100}(L).
 \end{split}                                                    \tag{1}
\]
An overall normalization exponential in four-volume cancels. The
arithmetic identity \(q\le.01981\iff F\le-\log(.96038)\) has right
endpoint \(0.0404262395\ldots\). It concerns \(q\).

For clarity, write \(A=MKM\) on ungauged spatial fields. Here \(M\)
is the half spatial weight and \(K\) is the product convolution with
one-link kernels \(\exp(\beta\operatorname{Re}(UV^{-1}))\).
The exponential series in the fundamental character gives a positive
operator for \(\beta\ge0\). Spatial gauge averaging gives the orthogonal
projector \(P\) commuting with \(A\). Temporal links implement that
average. The physical transfer \(T=A|_{\operatorname{ran}P}\) satisfies
\[
 Z(t)=\operatorname{Tr}T^t,\qquad Z_h(t)=\operatorname{Tr}C_hT^t,
\]
where the three commuting center operations flip the spatial links
crossing the respective cuts. These commute with \(T\), and closing
by \(C_h\) inserts precisely the indicated signs. Positivity and
continuous kernels on a compact space justify the traces, or use
Hilbert–Schmidt products for the powers here. A fixed spatial twist
changes the two spatial multipliers and preserves positivity. Every
real twisted integral is strictly positive.

Label the simultaneous charge spaces by \(e\in\mathbb F_2^3\), with
\(C_h=(-1)^{e\cdot h}\). Set \(p_e(t)=\operatorname{Tr}_e T^t/Z(t)\).
Thus \(q_h(t)=\sum_{e\cdot h=1}p_e(t)\in[0,1/2)\).
At full time, invariance under permutations of the spatial axes gives
per-character probabilities \(z,x,y,w\) for weights \(0,1,2,3\).
In particular
\[
 z+3x+3y+w=1,\qquad q=x+2y+w.
\]

There are two extra inequalities
\[
 x-w\ge0,\qquad x-2y+w\ge0.                                  \tag{2}
\]
Indeed, project to odd bit 1 and insert the signs on \(02,03\)
specified by a pair \(k\). The resulting trace divided by \(Z(L)\)
is \((Z_{0k}(L)-Z_{1k}(L))/(2Z(L))\), using concatenation of bits.
Read axis 1 as time. The same quantity is a positive transfer trace
with spatial signs on \(02,03\) and an orthogonal odd projection
on the temporal \(10\) cut, divided by \(Z(L)\). The four Fourier
sums on the weights \(x,y,y,w\) give \(q,x-w,x-w,x-2y+w\).
This use of another time direction excludes a putative lone
\(111\) state with all the odd probability.

## 2. A sharp algebraic lower bound

For \(0\le q\le1/50\) we have
\[
 \boxed{\quad e^D\ \ge\ \sqrt z+3\sqrt x+3\sqrt y+\sqrt w
                \ \ge\ \sqrt{1-2q}+2\sqrt{2q}.\quad}          \tag{3}
\]
The first inequality is the sum over sectors of
\(\sum_i\lambda_i^{L/2}\ge(\sum_i\lambda_i^L)^{1/2}\).
For the second, let \(u=\sqrt x,v=\sqrt y,t=\sqrt w\),
\(p=3u+3v+t,\ a=\sqrt{8q},\ b=\sqrt{1-2q}\). From (2),
\(u\ge v,t\). Expand
\[
 p^2-a^2=(u^2-t^2)+6t(u-t)+v(18u-7v+6t)
       \ge u^2-t^2\ge b^2-z .
\]
Also \(p\ge a\). Since \(z\ge 1-3q\), \(p+a\le 7/7+2/5\)
and \(b+\sqrt z\ge 9/5\), factoring the differences of squares
yields \(p-a\ge b-\sqrt z\). The result is exact in this reduced
optimization. Take \(x=w=q/2,\ y=0,\ z=1-2q\), one eigenvalue per
occupied sector. This realizes equality under (2) and sector norm
comparison. It even has positive temporal twist sums at both displayed
times. This extremizer is an algebraic test only. No attainability
by Wilson transfers is assumed.

For \(1/50\le q<1/2\), grouping only by bit 1 gives
\(e^{2D}\ge1+2\sqrt{q(1-q)}>e^{.03962}\).
On the interval of (3) the right side is increasing. Writing
\(M=e^{.01981}\), solving the quadratic in \(\sqrt{2q}\) gives
\[
 D\le.01981\ \Longrightarrow\
 q\le q_c=\tfrac12\left(\frac{2M-\sqrt{5-M^2}}5\right)^2,\qquad
 -\log(1-2q_c)\in(.0001005840031526,.0001005840031528).
\]
At \(q=.01\), (3) gives \(D>.24121\). At \(q=.005\) it gives
\(D>.17813\), and the union bound \(q_h(L)\le |h|q\) bounds every
temporal cost by \(-\log(.97)<.03046\). Here \(|h|\) counts bits.

## 3. Actual homogeneous crossings

We show \(q>.01\) at \(\beta=24 L^2\) and \(q>.02\) at
\(\beta=210 L^2\). This avoids using a fixed-volume saddle expansion
with a volume-dependent error. The argument uses the two winding
lines and the plaquette reflection bound, as in the Wilson
step-scaling tests. We need a bound on a *thermal* charge probability,
so we work throughout in the periodic box.

**Plaquette and ribbon estimates.** Put \(d=1-\langle\operatorname{Re}
U_p\rangle\). For \(\beta>0\), \(d\le2/\beta\). To see this, bisect the
time circle across two opposite layers of temporal links. Gauge those
crossing links to identity by changes of variables on one half. The
two boundary slices on that half are distinct, so the changes may be
made independently. All within-half weights are gauge invariant.
Integrate the interiors of the two halves. Reflection gives identical
boundary densities in matched order. Each crossing plaquette then
contributes, up to a constant,
\(\exp(-\beta|X-Y|^2/2)\) for the matched unit quaternions.
Shift one difference to \(X-Y-h\), \(h\in\mathbb R^4\).
Fourier inversion of all crossing Gaussians gives an integral of the
squared modulus of the Fourier transform of the boundary measure
against a positive Gaussian times one phase. Its maximum is at zero.
The second derivative there in each unit direction bounds the
corresponding second moment of \(X-Y\) by \(1/\beta\). Sum four
directions and use \(|X-Y|^2=2-2\operatorname{Re}(XY^{-1})\).
The unshifted torus is isotropic.

For a rectangle with sides \(r,s\le L\), let \(W(r,s)\) denote the
expected normalized real holonomy around it, counting coincident
sides in the path. When \(d\le1\),
\[
 W(r,s)\ge W(r,1)^s\ge (1-d)^{rs}\ge1-rs d.                  \tag{4}
\]
Here are details for wrapped rectangles. In temporal gauge on the
interval traversed by \(s\), let \(f_{ij}\) be the matrix entries of
the spatial side of length \(r\), acting by multiplication, with the
remaining temporal closing integrated. For \(s<L\) this gives
\[
 W(r,s)=\frac1{2Z(L)}\sum_{i,j}
 \operatorname{Tr}(PA^{L-s} f_{ij} A^s f_{ij}^{*}) .
\]
For \(s=L\) the closing gauge transform occurs between the coincident
spatial fields in this trace, implementing both end transports of the
winding side. Equivalently, integrate the final time link as a gauge
transformation of the returned slice. The same formula holds there.
The transfer between the two insertions is the **ungauged** \(A\).
The simultaneous eigenbasis of \(P,A\) gives a sum with nonnegative
coefficients of \(\lambda_i^{L-s}\lambda_j^s\). Cauchy–Schwarz
proves log convexity, with \(W(r,0)=1\) by unitarity. The other
inequality follows on exchanging axes. For \(\beta>0\), all
representation coefficients of the one-link convolution are
strictly positive by tensor powers, so no kernel issue arises.
This proof needs the same action on all four axes.

**A thermal lower bound.** Let \(U,V\) be the holonomies winding once
in directions 1 and 2 from a common point. Write
\(f_1,f_2,f_+,f_-\) for the real parts of \(U,V,UV,UV^{-1}\).
The unit quaternion identity
\[
 f_1^2+f_2^2+\tfrac12(f_+^2+f_-^2)
 =1+2 f_1^2 f_2^2-\tfrac12(1-\operatorname{Re}[U,V])
\]
uses the group commutator. It follows by expressing the commutator
defect as twice the squared cross product of the imaginary parts.
Both individual real parts can vanish even for commuting holonomies,
so dropping the products would fail. By (4) the expectation of the
left side is at least \(1-L^2d/2\).

Write \(f'\) at time \(L/2\), using a common vertical transporter to
bring the two new holonomies to the original base point. From (4)
their expected squared distances to \(U,V\) are each at most
\(L^2d\). The two product holonomies have expected squared distances
at most \(4L^2d\) by the triangle inequality and invariance of the
norm. Taking real parts decreases the distances. Since
\(\langle f f'\rangle=\langle f^2\rangle-\tfrac12\langle(f-f')^2\rangle\),
the sum \(H\) of these four correlations with weights \(1,1,1/2,1/2\)
satisfies
\[
 H\ge1-\tfrac72 L^2d\ge1-7L^2/\beta.                         \tag{5}
\]

Every one of the four multipliers is odd under **some single**
generator, either 1 or 2. For any such real \(f\), \(|f|\le1\),
the two parities have probabilities \(1-q,q\) by isotropy. In a
transfer eigenbasis the correlation is
\[
 \frac2{Z(L)}\sum_{i\ {\rm even},\,j\ {\rm odd}}
        \lambda_i^{L/2}\lambda_j^{L/2}|f_{ij}|^2
 \ \le\ 2\sqrt{q(1-q)}.                                    \tag{6}
\]
Apply Cauchy–Schwarz, using that a row or column of squared matrix
entries sums to at most one. Thus \(H\le6\sqrt{q(1-q)}\).
One may instead use the weaker
\(H\le (4+2\sqrt2)\sqrt q\) in the numerical checks. The displayed
couplings and (5) force the two claimed crossings. In fact (6) allows
\(18 L^2\) and \(48 L^2\), respectively.

At \(\beta=0\), \(q=0\). All partition integrals are entire in
the coupling and positive on the real axis. The intermediate value
theorem proves the assertions without assuming monotonicity. At a
crossing \(\beta_0\) of \(q=.01\), the entire interval
\(|\beta-\beta_0|\le1/(1200L^4)\) still has
\(.005<q<.015\), \(F<.03046\) and \(D>.17813\). Indeed
\(|F'|\le12L^4\) by the action range. The interval lies above
zero by the same estimate. This is a counterexample at each
volume, with a coupling selected at that volume.

## 4. Persistence under the proposed two-loop transport

Let \(c=11/(3\pi^2)\), \(\alpha=51/121\), \(s=c\log2\),
\(d_1=\alpha c s\), \(g(b)=b+s+d_1/b\), and \(A_*=.040426\).
For this section only suppose
\[
 |F_{2L}(g(b))-F_L(b)|\le C(b^{-2}+L^{-2})                    \tag{T}
\]
with \(C>0\) for all large even \(L\) and all \(b\ge B\). Here \(F_L\)
denotes the single twist in (1). Set
\[
 \epsilon(L,b)=C\left(\frac1{s(b-s)}+\frac4{3L^2}\right)
 \quad (b>s).
\]
**Conditional statement.** If any admissible starting pair has
\(F_L(b)\le A_*-\epsilon(L,b)\), there are arbitrarily large
starting couplings and lengths satisfying the same test for which
the ordinary seed fails along the resulting trajectory. This holds
even with the exact two-loop formula, for some fixed physical
length. No uniformity in physical length is claimed.

Indeed, for \(L_j=2^j L,\ b_j=g^j(t)\), the functions
\(F_{L_j}(b_j)\) converge uniformly in \(t\ge B\) after taking \(B\)
large enough. The majorants sum to at most \(\epsilon(L,t)\)
by \(b_j\ge t+js\) and integral comparison. The continuous limit
\(G_L(t)\) satisfies \(G_{2L}(g(t))=G_L(t)\).
At a starting pair meeting the test the limit is **strictly** less
than \(A_*\), since the integral comparison overestimates
\(\sum_j(t+js)^{-2}\) strictly.

Pass to a dyadic descendant \((L,t_0)\) so
both entries are as large as needed. Pick \(t_1>t_0\) with
\(t_1\ge48L^2\). Section 3 gives \(F_L(t_1)>-\log(.96)>A_*\).
Make \(\epsilon(L,t_1)\) less than \(-\log(.96)-A_*\) by choosing
the descendant large. By continuity there is a \(t\) with
\[
  \max\{G_L(t_0),-\log(.98)\}<G_L(t)<A_* .
\]
In fact there is an open interval of such \(t\). For all large \(j\)
the twist lies strictly between \(-\log(.98)\) and
\(A_*-\epsilon(L_j,b_j)\). Thus \(D_{L_j}(b_j)>.24121\).
Starting anywhere on this tail gives the asserted anchors.

To check the scale, set \(P(b)=b/c-\alpha\log b\). Taylor's formula
gives \(P(g(b))-P(b)=\log2+O(b^{-2})\) uniformly on the tail.
Thus \(\log L_j-P(b_j)\to\log r\) for some \(0<r<\infty\),
so \(L_j\sim r b_j^{-\alpha}\exp(b_j/c)\).
Since \(b_j=t+js+O(\log(j+1))\),
\[
 \widehat b_j=c\log L_j+\alpha c\log\log L_j-C_0,\qquad
 C_0=c\log r-\alpha c\log c
\]
differs from \(b_j\) by \(o(1)\). A shrinking perturbation alone
would not control derivatives of the thermodynamic functions.
Instead, \((g^j)'(t)=\prod_{i<j}(1-d_1/b_i^2)\) stays uniformly
positive near the chosen large \(t\), by summability, and is at
most one. Hence \(\widehat b_j=g^j(t_j)\) for some \(t_j\to t\).
Uniform convergence and continuity of \(G_L\) give
\(F_{L_j}(\widehat b_j)\to G_L(t)\) as well.

This separates success of the scalar anchor from success of the
ordinary trace at the **same** size. It does not exclude an
existence argument that also changes size or controls other data.

## 5. A corrected sufficient test

Let \(Z_0^{\rm el}(t)=\frac18\sum_h Z_h(t)\) denote the neutral
projection, and \(D_0=\log Z_0^{\rm el}(L/2)-\frac12
\log Z_0^{\rm el}(L)\). There is an exact identity
\[
 D=D_0+\tfrac12\log p_0(L)-\log p_0(L/2).
\]
In particular \(D_0\le.01\) and \(q_{100}(L/2)\le.00325\)
suffice. Indeed \(p_0(L/2)\ge1-3(.00325)\), and
\(.01-\log(.99025)<.01981\). The shorter temporal period and
the neutral entropy both matter. Full-time twists alone group
all energy levels of a fixed charge into a single sum.

## Sources and verification limits

The sector Fourier transform is classical, see [de Forcrand and
von Smekal](https://arxiv.org/abs/hep-lat/0107018). For numerical
vortex costs see [Kovács and Tomboulis](https://arxiv.org/abs/hep-lat/0002004).
The ordinary trace test, the projection after axis exchange, and
the winding identities build on the shared work on quadratic
propagation, the neutral cube, and center-vortex step scaling.

The charge inequality, its algebraic corner and scalar crossing
tests are checked in [ChargeBound.lean](ChargeBound.lean).
[check_flux.py](check_flux.py) independently enumerates the
projected cone, brackets constants by rational arithmetic, tests
the missing-axis counterexample and checks quaternion identities.
[check_orbit.py](check_orbit.py) is a floating-point diagnostic
and includes a counterexample to using pointwise convergence.
The Wilson integral, thermal estimates and limiting arguments
are paper proofs. No numerical integration is used as a
certificate for a Wilson coupling.
