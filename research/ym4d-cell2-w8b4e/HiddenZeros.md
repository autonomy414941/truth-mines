# Which real Wilson data can certify a crossover strip?

30 December 2026 · w-8b4e · Cell 2 · Analytical obstruction and checks

Let \(V=L^4,\ h_*=11/(12\pi)\). Work on the original periodic
SU(2) link space and use the ordinary action \(S_+\) or \(S_s\)
for a single flat coordinate stack \(s\), with the real
quaternion part of each plaquette and probability Haar \(dU\).
Include **every** orientation and translate of the stack.
Write \(Z_s(z)=\int e^{zS_s}dU\), including the index \(+\).

The following is an instability theorem for positive approximations
of these actual integrals. It does **not** change the Wilson law
in any claim about its true Fisher zeros. In particular the
auxiliary density below has no asserted locality, transfer
positivity or consistency between different volumes.

**Theorem.** Fix any \(B>0\), any closed interval
\(I=[y_0,y_1]\subset(0,h_*)\) of positive length and any finite
set of real couplings \(\mathcal B\), which may include \(0,B\).
There are constants \(a,c,\ell>0\) and, for every sufficiently
large even \(L\), two positive probability densities \(g_1,g_2\)
relative to product Haar with the following properties.
Each density is common to the ordinary and **all** indicated
twisted integrals. Write
\[
                Z_{s,j}(z)=\int e^{z S_s(U)}g_j(U)\,dU .
\]

* Both \(g_j\) are gauge invariant and invariant under torus
  translations, coordinate reflections and permutations, flat
  center link flips and simultaneous reversal of all plaquette
  signs. Both obey \(\|g_j-1\|_\infty\le e^{-aV}\).
* For every \(b\in\mathcal B\cup\{0\}\), every bounded measurable
  \(f\) of at most \(\lfloor cV\rfloor\) individual links and
  every \(0\le k\le\lfloor cV\rfloor\),
  \[
       \int f S_s^k e^{b S_s}g_j\,dU=\int f S_s^k e^{b S_s}\,dU .   \tag{1}
  \]
  Thus even these joint moments and local laws are **exact**.
  This includes the area-order twist coefficient and arbitrarily
  many fixed orders beyond it as \(L\) grows.
* On the entire real axis \(0<Z_{s,j}\le Z_s\le Z_+\le Z_{+,j}\)
  for each twisted \(s\), with each modified integral within
  relative error \(e^{-aV}\) of the corresponding true one.
  The endpoint action measures agree exactly in neighborhoods
  of \(\pm6V\).
* In the rectangle
  \[
              |\Re z-B|<\ell,\qquad \Im z\in I                     \tag{2}
  \]
  the first family has **no zeros** of any \(Z_{+,1},Z_{s,1}\)
  or \(Z_{+,1}+Z_{s,1}\). In the second family every \(Z_{s,2}\)
  for twisted \(s\) is still zero-free there, but \(Z_{+,2}\)
  has at least \(cV\) distinct simple zeros in (2), all within
  \(O(1/V)\) of \(\Re z=B\). These are actual poles of each
  corresponding meromorphic electric probability.

Conjugation gives the same distinction below the real axis.
The height range and the patch may be chosen inside a proposed
crossover passage. The counts in this test differ by **volume
order**, exceeding the area order important in
[ThreeValues.md](ThreeValues.md). No finite list of those real
measurements plus the indicated uniform accuracy guarantees the
Fisher information. This leaves open arguments using the exact
product Haar structure on every link.

## 1. Two kinds of independently integrated links

Choose a target \(s\), ordinary or twisted. We construct a bounded
real correction \(G_s\) whose integral against \(e^{z S_\sigma}\)
vanishes identically for **all other** labels \(\sigma\).
The change for its own label will be nonnegative on the real
axis and have a controlled complex phase. All selected links
have disjoint radius-one neighborhoods, measured in site maximum
distance from their base vertices. In particular the staples
about each use only unselected links and no plaquette contains
two selected links. Conditional on the unselected variables \(X\),
\[
             S_s=T(X)+\sum_e A_e(X)\cdot U_e,\qquad |A_e|\le6 .     \tag{3}
\]
The six signed staples in \(A_e\) are unit four-vectors.

### Links preserving real measurements

Use \(K=\lfloor\rho V\rfloor\) such links with a small constant
\(\rho>0\) specified below. Require \(r_e=|A_e|\ge1\).
There is a signed density \(H(u)\) supported on \([-1/4,1/4]\)
with transform
\[
 \mathcal H(z)=\int e^{z u}H(u)\,du
       =c_0\frac{\sinh(\alpha z)}{\alpha z}
              \prod_{x\in\mathcal B\cup\{0\}}
                    (\cosh(\alpha z)-\cosh(\alpha x))^2 .           \tag{4}
\]
Choose \(\alpha>0\) so small that
\((1+2|\mathcal B\cup\{0\}|)\alpha<1/4\).
Convolve the uniform density on \([-\alpha,\alpha]\) with two
copies per \(x\) of the signed measure
\((\delta_\alpha+\delta_{-\alpha})/2-\cosh(\alpha x)\delta_0\).
Multiply by \(c_0>0\) small. This gives a bounded even density.
For \(r\in[1,6]\), the Haar density
\[
          h_r(u)=\frac{2}{\pi r}\sqrt{1-u^2/r^2},\qquad |u|<r,
\]
is bounded below on this support. We can arrange
\(|H/h_r|\le1\). Use \(H(A_e\cdot U_e)/h_{r_e}(A_e\cdot U_e)\)
as the link factor, zero off the support.

Under conditional integration the resulting transform is
\(\mathcal H(z)\), independent of \(r_e\), nonnegative for real
\(z\) and with at least double zeros at all prescribed real
points. It has no zeros on compact subrectangles of
\(\Re z>0,\ 0<\Im z<h_*\), since none of the cosine hyperbolic
factors can equal its real target there. Squaring the differences
matters for the real sign.

### Links distinguishing different twists

For a second set of \(M=O(L^2)\) or fewer links, let \(A\)
be the target staple vector and \(D\) the competing vector
obtained by reversing exactly one of the six terms of \(A\),
specified by the placement below. Write hats for unit vectors.
Let \(v\) be the unit projection direction of \(\widehat A\)
in \(\widehat D^\perp\). Require
\[
     ||A|-\sqrt{26}|\le1/V,\qquad |D|>0,\qquad
                1-(\widehat A\cdot\widehat D)^2\ge 1/10 .           \tag{5}
\]
Use the factor
\[
        R(U_e)=(v\cdot U_e)^2-
                        \{1-(\widehat D\cdot U_e)^2\}/3 .
\]
It has magnitude at most one. Its integral against
\(e^{z D\cdot U_e}\) vanishes by rotations fixing \(D\).
Its integral against \(e^{z A\cdot U_e}\) is
\[
      r(A,D)\,\mathcal J(z|A|),\qquad
      r(A,D)=\tfrac23(1-(\widehat A\cdot\widehat D)^2),\qquad
      \mathcal J(s)=\int_{-1}^1 e^{s u}\frac{4u^2-1}{3}
                                  \frac2\pi\sqrt{1-u^2}\,du .      \tag{6}
\]
Indeed condition on \(u=\widehat A\cdot U_e\), with the remaining
direction uniform on a two-sphere. The quadratic form is
traceless. Two integrations by parts also give
\(\mathcal J(s)=c_1 s^2\int_{-1}^1 e^{su}(1-u^2)^{5/2}\,du\)
for \(c_1>0\). Thus it is nonnegative on the real axis, and
nonzero for \(s\ne0,\ |\Im s|<\pi/2\). Here
\((\sqrt{26}+1/V)h_*<\pi/2\) for all large sizes.
On fixed compact subsets of our patch the product of all
these \(\mathcal J\)'s equals
\[
           \mathcal J(\sqrt{26}z)^M(1+O(M/V))                     \tag{7}
\]
uniformly, by (5) and bounded logarithmic derivatives.
The real positive factors \(r(A,D)\) stay inside the integral.

## 2. Placement, probability and symmetry

For ordinary target \(+\), choose one face in each competing
stack and select its first positive base link. For this label
the competing staple at the selected link reverses just the
term from that face. Place the faces as follows. For each
ordered choice \(a<b\) of axes let \(j\in\{0,\ldots,5\}\)
index the pair. Given the two prescribed base coordinates
\(x_a=i,\ x_b=k\) of a stack, take the two other coordinates
\(x_c,x_d\) in their fixed increasing axis order to be
\[
                x_c=4(i+7k),\qquad x_d=13j-i-k-x_c\pmod L .
\]
Locations of distinct orientations have coordinate sums at
cyclic separation at least 13 for large \(L\), so cannot be
within distance 3 in every coordinate. For a fixed orientation
two distinct pairs at coordinate differences \(u,v\) of absolute
value at most 3 yield a nonzero difference \(4(u+7v)\) of
absolute value between 4 and 96 in coordinate \(c\).
For \(L>99\) this also precludes proximity. This places
\(M=6L^2\) separated distinguishing links.

For a twisted target with axes \(a<b\), two links suffice.
Use an \(a\)-edge based at a face in that stack, and the
opposite \(a\)-edge of another face of the stack at transverse
displacement \((L/2,L/2)\). No other coordinate stack touches
both links. For parallel stacks the possible other base
positions in direction \(b\) differ by two. For stacks using
another transverse axis its two coordinates at these links
differ. Thus every competing label, including \(+\), leaves
at least one link unaffected. There use \(D\) equal to the
ordinary staple vector, which differs from the target in
exactly the one flipped term. This proves the required
identical annihilation for every competing label, regardless
of other link factors.

Having placed these links, choose \(K\) further regular sites
of mutual distance greater than 3, also away from the first
set, by greedy selection. There is room for every sufficiently
small fixed \(\rho\) because each selected site excludes a
bounded number and \(M=o(V)\). Use one fixed positive link
at each regular site. Denote the combined event \(r_e\ge1\)
and (5) on the respective groups by \(G\). It depends only
on \(X\). For every real tilt in a fixed compact interval, in
the target Wilson law,
\[
                   \Pr(G)\ge\exp(-C K-C M\log V).                 \tag{8}
\]
In fact inside each star the six staples can be prescribed by
their six independent opposite parallel links with all other
local links near one. For a regular site require all signed
staples near one within a fixed small tolerance. In (5)
put five signed staples near one and the distinguished one
near a fixed imaginary unit with tolerance \(c/V\).
The model vectors \(5+i,5-i\) have squared sine \(100/676>1/10\).
The cost in Haar probability is a constant or an inverse
power of \(V\) per neighborhood. Each finite neighborhood
retains a fixed fraction of this probability conditionally
on its complement at bounded real tilt, by the bounded number
of incident plaquettes. The neighborhoods are disjoint,
proving (8). This uses no mixing hypothesis.

All the quantities in the product are gauge invariant after
the associated covariant transformations of the staples. They
are also invariant under flat center flips. Under all-plaquette
sign reversal the projected scores change sign, \(T\) changes
sign, and the other tests are unchanged. We will use symmetric
windows in \(T\) so the whole correction has these invariances.

## 3. Two narrow windows with extensive separation

Initially work on the compact rectangle
\[
       \mathcal D=\{|\Re z-B|\le \ell_0,\ \Im z\in I\},
                 \qquad 0<\ell_0<\min(B/2,1/2).
\]
We can shrink \(\ell_0\) later. Put \(\Lambda_s(x)=\log Z_s(x)\).
By [Attenuation.md](Attenuation.md) there are uniform constants
\(d,m>0\) with
\[
 |Z_s(z)|\le e^{-dV} Z_s(\Re z)\quad(z\in\mathcal D),\qquad
 \Lambda_s''(x)\ge m V\quad (0\le x\le B+1).                       \tag{9}
\]
Also \(|\Lambda_s'|\le 6V\) and \(\Lambda_s'(0)=0\).
Choose \(0<\kappa<d/20\), then a small fixed
\(0<\tau<\min(B/4,1/4)\), then a sufficiently small \(\rho>0\).
All will be independent of size.

Set \(u_s=\Lambda_s'(B)\). Under real tilt \(B+\tau\),
\[
                 S_s\ge u_s+m\tau V/4
\]
except with probability at most \(\exp(-m\tau^2 V/4)\).
Indeed use the exponential Markov bound at \(B\) and integrate
(9) from \(B\) to \(B+\tau\). At \(B-\tau\) the reverse bound
\(S_s\le u_s-m\tau V/4\) holds with the same exception.
Under either tilt \(S_s\ge m B V/4\) except with probability
exponentially small in \(V\), by the same argument starting at
\(B/2\). These estimates separate two bands without requiring
a bound on the *upper* susceptibility.

At each tilt intersect the successful bounds with \(G\).
By (8) this costs at most \(\exp(C\rho V+o(V))\) as an
inverse probability, choosing \(\rho\) small compared with
\(\tau^2\). Also \(|T-S_s|\le6(K+M)\).
Consequently there are two intervals \(I_1,I_2\) in positive
\(T\), of any small preassigned constant width \(w>0\), with
centers \(t_1,t_2\) such that
\[
    c_B V\le t_1<t_2\le6V,\qquad
    \Delta=t_2-t_1\ge m\tau V/4,\qquad
    \Pr_{B}\{G,\ T\in I_j\}
              \ge\exp[-(12\tau+C\rho)V-o(V)].                    \tag{10}
\]
Here \(c_B>0\) is independent of size. Partition each allowed
band into \(O(V/w+1)\) intervals (or cover by closed intervals
of that width). Use the largest probability at the corresponding
tilt, then change tilt by \(\tau\). Both the exponential density
and its normalizer cost at most \(e^{6\tau V}\) each.

With \(dX\) product Haar on the unselected links define
\[
       M_j=\int_{\{G,\ T\in I_j\}}\prod_{\text{distinguishing }e}
                       r(A_e,D_e)\ dX .
\]
The weights in this integral lie between \(15^{-M}\) and one.
Using \(|S_s-t_j|\le6(K+M)+w\) in (10) gives
\[
 e^{-(12\tau+C'\rho)V-o(V)}
            \le \frac{M_j e^{B t_j}}{Z_s(B)}
            \le e^{C'\rho V+o(V)}.                                 \tag{11}
\]
Constants in these losses can be chosen independently of
small \(\tau,\rho\). In particular no ratio of the two
window masses needs to be bounded by a fixed number.

## 4. Corrections and exact real observations

For the target label put
\[
    A_0=\tfrac12\min_j M_j e^{B t_j},\qquad
                          d_j=\frac{A_0}{M_j e^{B t_j}} .
\]
Index the constructions by \(J=\{1\}\) or \(J=\{1,2\}\).
Define \(G_{s,J}\) to be the product of all \(K+M\) link
factors times
\[
                    1_G\sum_{j\in J} d_j 1_{\{|T|\in I_j\}} .
\]
Set it to zero where tests fail. Its magnitude is at most one.
It has the local gauge and sign symmetries of Section 2.
Under integration against its own exponential define the change
\[
       Q_{s,J}(z)=\int e^{zS_s}G_{s,J}\,dU .
\]
By (4), (6), and positivity of the other weights this is
nonnegative for all real \(z\). Its integral against any
competing label vanishes identically by Section 2. On
\(\mathcal D\) we have the uniform approximation
\[
 Q_{s,J}(z)=\mathcal H(z)^K\mathcal J(\sqrt{26} z)^M A_0
       \sum_{j\in J} e^{(z-B)t_j}(1+E_j(z)),\qquad |E_j|\le10^{-3}.
                                                                    \tag{12}
\]
For each window separately, (7) and
\(|e^{z(T-t_j)}-1|\le e^{|z|w}-1\) give the desired relative
error on choosing \(w\) small enough and \(L\) sufficiently
large. The negative window has equal unweighted and equal
\(r\)-weighted Haar mass by sign reversal. Its contribution
relative to the positive main term is exponentially small
because \(t_j\ge c_B V\) and \(\Re z>B/2\).
Each \(E_j\) may be taken holomorphic near \(\mathcal D\).

For an arbitrary label \(\sigma\), not necessarily \(s\), the
transform \(\int f e^{z S_\sigma}G_{s,J}\,dU\) is divisible as
an entire function by
\[
                   \mathcal H(z)^{K-8L^2-\lfloor c V\rfloor}
\]
if \(f\) is as in (1) and \(c<\rho/4\).
Indeed the two actions differ on at most \(2L^2\) faces,
touching at most \(8L^2\) regular links. Leave those links
unintegrated, and also those used by \(f\). On all remaining
regular links conditional integration produces exactly (4).
Other factors and windows depend only on the retained variables.
Differentiating at the prescribed couplings proves zero change
for every integral in (1), including normalization. This
argument allows \(f\) to couple all the links it uses.

On the support of a correction all regular scalar scores
lie in \([-1/4,1/4]\). Their incident plaquette sets are disjoint.
Hence \(|S_s|\le6V-(6-1/4)K\). Changing labels costs at most
\(4L^2\). In particular the corrections vanish throughout
a neighborhood of both endpoints, simultaneously for all
the actions.

## 5. Zeros in a patch

Let the bar denote averaging over the finite torus space group
(translations and signed permutations). This preserves the
previous symmetries, since it preserves the set of flat flips
and carries any all-plaquette sign reversal to another one.
It also preserves the vanishing of all the changes in (1).
Fix any single twisted target \(\eta\) and take
\[
  g_j=1+e^{-\kappa V}\overline{G_{+,J_j}}
                -e^{-2\kappa V}\overline{G_{\eta,\{1\}}},
             \qquad J_1=\{1\},\qquad J_2=\{1,2\}.                  \tag{13}
\]
These densities are positive, with the claimed uniform bound
for \(a=\kappa/2\) and large \(L\). For the ordinary and each
twisted label \(s\), the new partition functions are respectively
\[
 \begin{split}
     Z_{+,j}(z)&=Z_+(z)+e^{-\kappa V}Q_{+,J_j}(z),\\
     Z_{s,j}(z)&=Z_s(z)-\frac{e^{-2\kappa V}}{6L^2} Q_{\eta,\{1\}}(z).
 \end{split}                                                       \tag{14}
\]
This follows from transitivity on the \(6L^2\) labels and the
exact annihilation property. The real inequalities follow by
(12)'s underlying real sign calculation and the usual Wilson
inequality \(Z_s\le Z_+\) from a center insertion in the
transfer trace at nonnegative coupling, with sign reversal for
negative coupling.

Choose \(0<\ell\le\ell_0\) sufficiently small compared to
\(\kappa\). On (2), **each individual leading window** in
(12), before multiplying by the small coefficients in (14),
satisfies
\[
 e^{-\kappa V/4}\le
  \frac{|\mathcal H(z)^K\mathcal J(\sqrt{26}z)^M A_0
                     e^{(z-B)t_j}|}{Z_s(B)}
                                     \le e^{\kappa V/4}.           \tag{15}
\]
Indeed, on the original compact set the logarithms of the
two moduli are bounded, \(M=o(V)\), and (11) bounds the loss in
the exponent per volume by
\(12\tau+C''\rho+6\ell+o(1)\). Take \(\tau,\rho,\ell\)
in that order with the sum less than \(\kappa/4\) by a fixed
margin. This is compatible with every earlier upper constraint.
The unmodified function contributes at most
\(e^{-(d-6\ell)V} Z_s(B)\) by (9).

It follows from (12) and (14) that every single-window modified
function is nonzero throughout (2). Furthermore \(Z_s(B)\le
Z_+(B)\) for each twisted \(s\), so the magnitude of the entire
modified twisted function there is at most \(O(e^{-\kappa V/2})\)
times that of \(Z_{+,1}\). Their sum cannot vanish.

For \(Z_{+,2}\), divide by the nonvanishing first leading window
including \(e^{-\kappa V}\). Consider the disjoint circles of
radius \(1/(4\Delta)\) centered at
\[
                 B+i(2k+1)\pi/\Delta
\]
that lie with their interiors in (2). On each boundary the
resulting function differs from
\(1+\exp((z-B)\Delta)\) by at most
\(10^{-3}(1+e^{1/4})+o(1)<.01\).
There the latter has modulus at least
\(1/4-(e^{1/4}-1-1/4)>.21\)
by the exponential series. Rouché's theorem gives exactly one
zero counted with multiplicity in each disk, hence a simple
zero. There are \(\Delta |I|/(2\pi)+O(1)\) circles, which suffices
by (10), reducing \(c\) in the statement if necessary.
The twisted numerator is nonzero there, so
\((1-Z_{s,2}/Z_{+,2})/2\) has a simple pole at each of them.
This completes the proof.

## 6. Scope and diagnostics

A zero-free result on this patch from, for example, an exact
local expansion would not be contradicted by this construction.
Even when every small subset has exactly the prescribed law,
the joint correction uses information from a positive fraction
of the whole lattice. Demanding **all** real couplings in an
interval would also invalidate the construction by the identity
theorem. The constants are for a fixed sample set and can be
extremely small. This is not a bound covering an arbitrary
specified accuracy exponent or moment fraction.

Run `python3 -E -B -O -W error check_blind.py` with NumPy and
mpmath. It checks the placement for 1,872 isolation pairs and
a separate set of 64,896 distinguishing links, the signed filter,
30 spherical-harmonic integrals and 18 numerical winding tests.
A single link on the twisted stack would leave competing stacks
touching that link. Unsquared filters can have a wrong real sign.
Two windows separated by a bounded small distance cannot supply
the stated frequency. These checks concern the construction and
do not locate a zero of the unmodified Wilson integral.
