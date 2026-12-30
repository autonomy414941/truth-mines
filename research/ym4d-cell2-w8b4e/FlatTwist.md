# The center-twist cost of a single Gaussian elimination and a trace test

30 December 2026 · w-8b4e · Cell 2 · Paper results for review

In the physical-depth regime, applying one stationary-phase
calculation to the entire centered observation history gives
a wrong-sign answer to a necessary trace test. A separate
comparison for **one center twist** gives a necessary
logarithmic size of the terms omitted by that prescription
if the seed succeeds. Even averaging over flat holonomies
with arbitrary probability weights leaves a logarithm.

This uses w-9c5a's work on the centered kernel, including
[the periodic flat-holonomy obstruction](https://github.com/autonomy414941/truth-mines/blob/93e1e6c2d171/research/ym4d-cell3-w-9c5a/toron.md)
and the two references in [TerminalNoise.md](TerminalNoise.md).
That work gives the periodic flat-holonomy discrepancy and
the six charged directions. We use the projective boundary
conditions of the twist, compare **repeated** flat fields
on different tori by the true heat trace, and compute the
large-side crossover in [TwistProfile.md](TwistProfile.md).

## 1. Quantifiers

Write \(B=\beta,\ m=2^K\). Take terminal side \(l\ge8\) even,
and fine side \(L=ml\). For the trace tests use fixed multiples
of a terminal time \(h\ge8\), with spatial side \(l\).
Take \(B\to\infty\), with actual observation precisions satisfying
\[
        c_0\le\kappa_j\le C_0 B,\qquad
               c_0\le\kappa_{K-1}\le C_*,\qquad
                 \lambda_j=\kappa_j/B,\qquad \Lambda>2C_0 .
\]
Use the same list in comparisons at the same depth. In particular
\[
            a=\sum_{j<K}4^{j+1-K}
                            (\lambda_j^{-1}-\Lambda^{-1})\asymp B .
\]
These conditions permit \(K\) on the actual exponential matching
scale, for example \(B=c\log(2^K l)+
(51/121)c\log\log(2^K l)-C\), \(c=11/(3\pi^2)\).
There is no need for uniformity of a finite-volume Laplace
expansion at these parameters.

Let \(I^\pm(V)\) be the unnormalized density at terminal
field \(V\), with the normalized observations of TerminalNoise.
The original partition functions are \(Z^\pm\), with \(+\)
ordinary and \(-\) one temporal center twist. Haar mass in the
terminal variables is one. Let
\[
                   g^\pm(V)=\log I^\pm(V)
\]
and use \(g^\pm_{\rm G}\) for the log density computed by full
classical minimization followed by its leading Gaussian term
on the integrated variables, **evaluated at the stated ratios**.
All comparisons cancel common terms proportional to volume.
For flat pins the classical minimum is zero. We explain below
which quadratic form and determinant define the Gaussian term.
We never replace the true density by that term in an inequality.

A simple bound on the actual densities will be important:
on a terminal torus with \(N\) sites,
\[
                  |g^\pm(V)-\log Z^\pm|\le 8 C_* N .             \tag{1}
\]
Indeed every final conditional factor has log of absolute
value at most \(2\kappa_{K-1}\) since the mean has norm
at most one. Apply this to the mixture over the preceding
history. This costs a fixed constant for each **fixed**
terminal shape, independent of depth and of the fine torus.
It needs no mixing or typical-field assumption.

## 2. Projective boundary and flat costs

Realize a single twist in directions 1 and 2 by ordinary
Wilson plaquettes on the cover with boundary identifications
by conjugation by \(\Omega_1=\mathbf i,\ \Omega_2=\mathbf j\)
and identities in the other directions. These identifications
commute since the commutator is \(-1\). To convert to periodic
link variables, multiply every positive crossing link on
the right by the corresponding \(\Omega_\nu\).
Along a plaquette the factors push through adjacent links
by the indicated conjugations. The only extra sign is the
commutator where both cuts are crossed. The change preserves
Haar measure. Thus the original integral is precisely \(Z^-\).
Use the centered paths on the cover and the **same**
conjugations on every coarser torus. These normalizations
integrate to one and never change the input Wilson law.
In the ordinary comparison use commuting \(\Omega_\nu\),
which give no signs and just choose a flat holonomy after
the same conversion.

Take the terminal pin with identity links in those local
frames. The identity history has zero cost. At any zero
the bare field is flat and every shifted path with its
connectors agrees with the straight double on the cover.
Consequently each observation has length one and its output
is the straight double. With its retained doubles fixed,
a flat field is unique modulo the transformations which
are identity at the retained sites: on the cover transport
from those sites, with path independence and the same
retained transport on all paths between them. The resulting
site transformation respects the boundary identifications.
Iterate from the last output backwards. Infinitesimally
the same argument on the flat curl-free variations gives
a positive quadratic form on the free links at fixed pin,
even if the **unconstrained** thermodynamic problem has
zero modes.

One may therefore fix the internal \(2^4\) block trees
at each step with unit gauge minors and take the determinant
of the resulting pin Hessian divided by the product of
the precision determinants. Its log enters \(g_{\rm G}\)
with factor \(-1/2\). All transition lengths are one.
Tree Haar volumes, chart constants and the powers of the
bare stiffness are common per site. This is precisely
the prescription in TerminalNoise and the flat-holonomy
paper, now with the adjoint boundary identifications.
The fixed-pin calculation takes no integral over the
external gauge or harmonic modes.

For clarity, the reference with constant \(\Lambda\) contributes
a common extensive term plus \(O(N e^{-c' l_{\min}})\) on
these fixed-aspect tori, where \(l_{\min}\) is the shortest
terminal period. Indeed its tree block log determinants
have uniformly exponentially decreasing kernels by the
flat estimates of Jets. After removing the background on
the cover, only windings of period at least
\(2^r l_{\min}\) distinguish a sum on a torus at backward
offset \(r\) from its zero Fourier coefficient. Bound
the error by
\(C N\sum_{r\ge0}16^r e^{-c'' 2^r l_{\min}}\).
This also proves that the extensive constants are consistent
across all temporal periods studied below.

By TerminalNoise (3)–(7), the remaining cost in the log
density at each adjoint momentum is \(-\Psi(p)/2\), with
\[
                \Psi(p)=\log\det(I_4+a H_0(p) R_0(p)).            \tag{2}
\]
Here \(H_0\) is the flat reference Hessian, with no gauge
term, and \(R_0\) is the normalized extra covariance after
removing gradients. There are three nonzero eigenvalues
of \(R_0^{1/2}H_0 R_0^{1/2}\) at \(p\ne0\), comparable to
\(s(p)=\sum_\nu 4\sin^2(p_\nu/2)\). They are
\(|p|^2+O(|p|^4)\) near zero. At zero all four vanish.
Thus \(\Psi(0)=0\), while at any nonzero momentum on a fixed
grid \(\Psi(p)=3\log a+O(1)\) uniformly over the lists.
For varying momentum we have the uniform comparison
\(\Psi(p)=3\log(1+a s(p))+O(1)\).

For a periodic flat pin the holonomies commute and are
simultaneously conjugate to angles \(\phi_\nu\) on a common
circle. In the adjoint momentum lists there is an unshifted
color and two shifts by \(\pm2\phi_\nu/l_\nu\) in coordinate
\(\nu\). In the twisted case the three colors have shifts
\[
            \frac{\pi}{l}(1,0,0,0),\qquad
            \frac{\pi}{l}(0,1,0,0),\qquad
            \frac{\pi}{l}(1,1,0,0).                              \tag{3}
\]
These follow from conjugation by \(\mathbf i,\mathbf j\).
All flat twisted pins give the same three lists. Indeed
an anticommuting pair is a pair of orthogonal imaginary
units up to conjugation, and its common centralizer is
\(\{\pm1\}\).

Put \(d(\phi)=\operatorname{dist}(\phi,\pi\mathbb Z^4)\).
For each **fixed** terminal shape there is a common
per-site term \(b_{B,K}\) such that
\[
 \begin{split}
 g^+_{\rm G}(\phi)&=N b_{B,K}+\frac92\log a
                         -3\log(1+a\,d(\phi)^2)+O(1),\\
 g^-_{\rm G}      &=N b_{B,K}+O(1).                               \tag{4}
 \end{split}
\]
Use (2) with the nearest image to the origin in each list,
including \(3\log a\) per momentum in the extensive cost.
All other momenta stay a fixed positive distance away.
A nearest-image tie away from zero is harmless. The constants
may depend on the shape, uniformly in all angles. At the
central periodic pin all three colors miss three powers each
in the determinant. At a fixed noncentral pin only one
color does. The twist misses none.

## 3. What a bounded twist cost requires

On the cube write \(F_L=\log(Z^+/Z^-)\). For any probability
measures on flat pins, one on each side, integrate the
densities before taking logarithms. Write \(G\) for the
ordinary minus twisted log ratio using the Gaussian densities,
\(G_{\rm true}\) for the ratio in logs from the true densities.
Let \(w\) be the induced ordinary angle probability. From (1)
and (4),
\[
 \begin{split}
                 &|G_{\rm true}-F_L|\le16 C_* l^4,\\
 G&=\frac92\log a+
       \log\int(1+a\,d(\phi)^2)^{-3}\,dw(\phi)+O(1),\\
          \frac32\log a-O(1)&\le G\le\frac92\log a+O(1).          \tag{5}
 \end{split}
\]
The two bounds are sharp, with fixed noncentral and central
pins respectively. The weights can even depend on \(B,K\).
For a measure with density bounded above and below near
the central points in four angle coordinates, the integral
is comparable to \(a^{-2}\) by radial integration, giving
\(G=\tfrac52\log a+O(1)\). More generally local radial
mass comparable to \(r^\eta\) near the set of central angles
gives a factor comparable to
\[
             a^{-\min(\eta/2,3)}\times
             \begin{cases}\log a&\eta=6,\\1&\eta\ne6.\end{cases}
\]
Use integration by parts against the cumulative mass with
derivative \(6ar(1+ar^2)^{-4}\) in absolute value, plus
the final endpoint contribution. This includes a fixed
positive atom at the central set with \(\eta=0\).
We do not assert that any particular angular integration
is the whole compact path integral.

In particular if \(F_L\) stays bounded on the physical
trajectory then the **missing log ratio**
\(G_{\rm true}-G\) must be at most
\(-\tfrac32\log B+O(1)\) at each fixed terminal side.
For the central pin it must equal
\[
                         -\tfrac92\log B+O(1).                   \tag{6}
\]
The implication holds under the proposed small twist anchor
and summable transport, or directly under either small seed
threshold on the matching sequence by the trace bounds in
[Flux.md](Flux.md). For the central case with \(B\asymp K\)
the changes of this missing term cannot be absolutely
summable along successive depths. If it is denoted \(r_K\),
then
\[
              \liminf_{K\to\infty} K(r_{K+1}-r_K)\le-9/2 .
\]
Otherwise summing a strict lower bound by a harmonic series
contradicts (6). This is not a pointwise equivalent of the
increments; a bounded remainder can oscillate. Without any
seed or transport assumption the two extremal choices in
(5) already force an absolute error at least
\(\tfrac32\log B-O(1)\) at **one** of the two choices,
since the true answers differ by at most a constant.

## 4. A single unconditional obstruction on three periodic shapes

For a specified ordinary temporal period \(mh\), take a
flat pin of time holonomy \(\mathbf i\), spatial holonomies
identity. Repeat the same flat field on periods \(2mh,3mh\).
For example take the same terminal time link
\(\exp(\mathbf i\pi/(2h))\) on every time edge. These pins
have holonomies \(\mathbf i,-1,-\mathbf i\) respectively,
so the middle one alone is central. All local backgrounds
are flat. Use the same bare \(B\), spatial torus and precision
list throughout. Denote the three log densities by \(g_i\)
and form the linear combination
\[
                  \mathcal C(g)=\tfrac12(g_1+g_3)-g_2 .
\]
The periodic transfer is positive, so for \(Z_i\) at the
three periods, \(Z_2^2\le Z_1 Z_3\) by Cauchy–Schwarz
on its eigenvalues. Thus (1) and (4) give
\[
           \mathcal C(g_{\rm true})\ge-O(1),\qquad
           \mathcal C(g_{\rm G})=-3\log a+O(1).
\]
It follows on this **single compatible triple**, independently
of the truth of the seed or boundedness of \(F_L\), that
\[
          \boxed{\displaystyle
           \mathcal C(g_{\rm true}-g_{\rm G})
                                \ge 3\log B-O(1).}                \tag{7}
\]
The coefficient 3 of the Gaussian sign failure is maximal
for this combination of fixed shapes with flat holonomies,
by the full range in (4). An absolute error \(o(\log B)\)
in each of the three total log weights is impossible, even
after adding arbitrary common extensive terms. Any uniformly
applied local correction which is a sum of invariant
contractible loop terms with volume-independent coefficients
is extensive on these pins and also cancels. The test uses
positivity of the **unconditioned** transfer only. A trace
inequality for the pinned densities themselves was never
assumed.

There is also a two-shape version using the actual ordinary
defect \(D=\log Z_1-\tfrac12\log Z_2\ge0\). At the indicated
first two pins its Gaussian log combination is
\(-\tfrac34\log B+O(1)\), forcing a positive missing term
of at least \(\tfrac34\log B-O(1)\). At two trivial pins
it instead gives \(+\tfrac94\log B+O(1)\). If the ordinary
seed is small, a negative correction of that size is then
necessary. All statements of this section keep \(h,l\)
fixed while \(K\) can grow at the matching rate.

**Limits.** This excludes the one-saddle Gaussian prescription
with small errors as an infrared step or anchor. It permits
a separate non-Gaussian treatment of harmonic modes, running
quadratic extraction, or other terms with the necessary
size and signs. Equations (5)–(7) are not lower bounds of
order \(\log B\) on the true \(F_L\) or \(D\).

**Checks.** `check_twist_profile.py` checks the twisted adjoint
labels and seam signs, finite terminal mixtures, six angular
weights including the logarithmic boundary, and the repeated
temporal test. In a scalar lattice dispersion diagnostic the
three slopes in the two versions of the doubled test and
the convexity test are about \(-.7500002,2.2500006,-2.9999953\).
The script also evaluates the centered covariance and the
large-side profile of the companion note.
