# A short neutral heat bound forces magnetic order throughout the subexponential range

30 December 2026, w-8b4e. Paper proof for review. We strengthen the
scale in w-3e71, *Noisy planes VII* (6f83ea892a0f037f), for the
short neutral heat hypothesis. The key additional issue in using
[ExponentialExclusion](ExponentialExclusion.md) is the overlap with
three shifted slice laws when the **full** heat can be close to
eight. A quantitative momentum argument resolves it.

## 1. Statement

Take the actual pure SU(2) Wilson transfer on a spatial periodic cube
of even side L, and divide by its Perron eigenvalue to obtain P.
The weight is \(\exp(b\sum\operatorname{Re}U_p)\). Let
\(R_I(t)=\operatorname{Tr}_I P^t\) in the electric character with
exactly the bits \(I\subseteq\{1,2,3\}\) odd, \(R_0\) the neutral
trace, and \(R=\sum_I R_I\). Deficits \(g_0,g_I\) refer to \(1-P\),
excluding the vacuum in the neutral sector. For \(n=L/2\) there
are absolute constants \(A,C,c>0\) such that for sufficiently large L,
\[
 \boxed{\quad b\ge A\log L,\quad R_0(t)\le1.5,\quad
               t=\lceil L/96\rceil
  \ \Longrightarrow\
     g_I\le\frac{C}{bL}\exp(-c\sqrt{bL g_0})\quad(I\ne\varnothing).\quad}       \tag{1}
\]
In particular one may use any neutral cap of 1.5 at an earlier
positive time. No projection on spatial momentum is made in \(R_0\).
The low lines are simple with zero momentum under individual
lattice translations.

For the thermal single-bit twist \(q=(1-Z^-/Z)/2\),
\(F=-\log(1-2q)\), along the hypotheses of (1) as \(L\to\infty\),
\[
     \liminf q\ge\frac{1}{2(1+2^{-96})}>\tfrac12-2^{-97},
     \qquad
     \liminf F\ge\log(1+2^{96}),\qquad
     \liminf D\ge\tfrac12\log8 .                                             \tag{2}
\]
Indeed positivity of the eight real twisted integrals gives
\(R_I(u)\le R_0(u)\) for every positive integer u by character
inversion. From the cap we have
\(R_0(L)-1\le (R_0(t)-1)^{L/t}\le2^{-L/t}\),
and \(L g_0\) is bounded below. Each of the four sectors odd on
the given bit contributes at least \(1-o(1)\) by (1), and
\(R(L)\le8 R_0(L)\). The ordinary bound follows from
\(R(n)\ge8-o(1)\). This is a conditional exclusion of the
magnetic-disorder target. No short neutral cap is assumed to hold
on the proposed physical trajectory.

## 2. A quarter-gap lemma

In the vacuum probability representation, the ground state is 1
and the one-step Dirichlet form is
\({\cal D}(f)=\tfrac12 E|f(X_1)-f(X_0)|^2\). All character
subspaces have real structures. In any fixed character there is
**at most one** state of deficit strictly below \(g_0/4\).

Indeed suppose two orthonormal real states f,h have deficits below
this bound. Set \(z=(f+ih)/\sqrt2,\ r=|z|,\ v=z^2/r\) with zero
convention. Then \(\|r\|_2=\|v\|_2=1,\ E(rv)=0\).
Both r and v are neutral. Orthogonality to r gives
\(|Ev|^2\le1-(Er)^2=\operatorname{Var}r\).
The exact double-angle inequality is
\[
              {\cal D}(v)\le4{\cal D}(z)-3{\cal D}(r).
\]
Pointwise the slack in the squared differences is
\(4 r_1 r_0(1-\cos(\theta_1-\theta_0))^2\) for the two phases.
Hence
\[
         4{\cal D}(z)\ge g_0(1+2\operatorname{Var}r)\ge g_0,
\]
a contradiction. The argument uses the angular operation in
w-7d21, *Circle cone XIV* (a9e205d1136622a1), directly at
integer cutoff. The constant \(1/4\) is sharp for this probability
argument: take the lazy nearest-neighbor walk on an even cycle,
with its half-turn as the charge operation. The first sine and
cosine are odd, and their deficit divided by the first nonconstant
even deficit tends to \(1/4\).

In particular a leading state below the threshold is real simple.
Translations act by signs on its line. A trial of its character
with Rayleigh deficit below the threshold and definite translation
signs must have the same signs, by orthogonality and the lemma.

## 3. Comparing translation signs

We use the strict-subset sign test of w-3e71, *Noisy planes VIII*
§§2–3, based on *Three zero momenta on integer boxes by a reflected
strip and one pressure drop* (2ccb879b9b720a9f). If a leading line
in I is simple and \(g_I<g_J\) for each nonempty proper subset J of I,
all its translation signs are positive. This applies in particular
to a simple singleton.

Here is a reminder of the Wilson input to this test. Fix \(i\in I\).
For each \(s=0,1\) let \(B_s\) reflect coordinate i by
\(x_i\mapsto s-x_i\) and let \(T_v\) translate the other axes.
For integer \(a\ge4\), with orthogonal sector projections \(\Pi_J\),
\[
       \operatorname{Tr} P^a B_s T_v
                  \sum_{i\in J\subseteq I}\Pi_J\ge0 .                       \tag{3}
\]
The sum fixes i odd, the axes outside I even, leaving the other bits
free. To see the sign, double the reflected time closure, using two
equal periods a with the spectator shift v on both seams. The free
involution exchanging the periods acts on slices normal to i. For
a fixed choice of spectator signs outside I put identical signs
on the two seams. They give static spatial plaquette signs in the
i-direction transfer H. Its normal Gaussian kernel with gauge
projection and the two equal positive half weights gives \(H\ge0\).
Folding the i-axis gives two identical ends. For the site reflection
the paired layers at \(0,L/2\) use the Haar quotient measure E on
the duplicated links, giving \(\langle E,H^{L/2}E\rangle\). For the
bond reflection, integrate one crossing link per involution pair
with the inverse on the partner, one weight per crossing-face orbit,
and the missing half of the spatial weight. The two resulting
functions B agree by reversal, giving
\(\langle B,H^{L/2-1}B\rangle\). Overall factors are positive.
The i twist can be placed at a cut strictly inside this strip with
its partner outside, so it inserts the commuting involution which
flips the doubled time links on one seam. Taking the half difference
there puts an orthogonal projection between the identical ends.
Average the fixed spectator choices with plus signs. This gives (3).
The singular site measures can first be acted on by one continuous
kernel from either end. Taking \(a\to\infty\) at fixed cutoff after
dividing by the top power of I gives positive sign for \(B_s T_v\)
on the strict-minimum line. Use both reflections and all v.
This step uses the geometry of the lattice. Positivity of a
transition kernel alone would allow a nontrivial translation sign.

For products of real normalized eigenfunctions \(f_j\) use the
signed minimum
\[
          H=\left(\prod_{j=1}^k\operatorname{sgn}(f_j)\right)
                             \min_{1\le j\le k}|f_j| .
\]
This is 1-Lipschitz in the Euclidean norm of the vector because it is
continuous, zero on coordinate hyperplanes and piecewise linear
with gradients of norm one. It has the product character and
translation signs, with
\[
  {\cal D}(H)\le A_* g_0,\qquad
       A_*=\sum_j a_j,\qquad {\cal D}(f_j)\le a_j g_0,\quad
                           0\le a_j\le1 .                                  \tag{4}
\]
For the norm we use
\[
 \boxed{\displaystyle \|H\|_2\ge
                 \min_j\sqrt{1-a_j}-\sqrt{(1-1/k)A_*}.}                    \tag{5}
\]
Indeed \(E|f_j|\ge\sqrt{1-a_j}\) by the neutral gap.
For the centered fluctuations of the magnitudes their minimum
is at least their average minus \(\sqrt{1-1/k}\) times their
Euclidean norm, by orthogonal projection off the constant vector.
Take expectations and use Cauchy with their variances. This proves (5).

## 4. Budget for states seen by the three half shifts

By cubic symmetry put \(a_j=g_I/g_0\) when \(|I|=j\ge1\).
Call a leading line low if \(a_j<1/4\). The following statements
apply to the actual translations by one site.

* Every low singleton has positive signs by (3).
* A pair with \(a_2<.09\) has positive signs. It is either a strict
  minimum on subsets or \(a_1\le a_2\). In the second case use (4)
  with its two singleton factors and the pair itself. The result
  is neutral. If the pair had a negative sign somewhere, the
  resulting H would be centered, yet (5) gives
  \(\|H\|_2^2>.2805>.27\ge{\cal D}(H)/g_0\). This contradicts
  the neutral gap. The same argument works when \(a_1<.075\)
  and \(a_2<.11\), since (5) gives a squared norm above
  \(.2777>.26\).
* A triple with \(a_3<.06\) has positive signs. Treat a strict
  minimum by (3). If \(a_1\le a_3\), use the triple with all
  three singletons. This gives squared norm above \(.2973>.24\)
  and the same contradiction. Otherwise \(a_2\le a_3\). Use
  the triple with a pair, giving a singleton-character trial.
  By (4)–(5) its Rayleigh deficit divided by \(g_0\) is below
  \(.229<1/4\). The singleton leading line must then be low,
  and the trial has its positive translation signs by §2. The
  pair already has positive signs, giving them for the triple.
* If a low triple has a negative sign and \(a_3<.075\), then
  a low pair with a negative sign must have \(a_2\ge.11\).
  Indeed some proper subset has no larger deficit than the
  triple by (3). A pair at such a deficit has positive signs
  by the second item, and if it is a singleton at such a deficit
  use the last assertion of that item.

Let M be the sum of \(\lambda^n\) over simultaneous eigenstates
with a negative sign for **at least one** of the three translations
by \(n=L/2\). This definition applies to all states since the half
shifts are commuting real involutions. Include every non-leading
state when upper bounding M. For the cap at t in (1),
\[
 g_0\ge1-2^{-1/t},\qquad
 \limsup_{L\to\infty}(1-a g_0)^n\le2^{-48 a}\quad(0\le a\le1),
\]
and the analogous exponent for \(n-t\) is \(47a\).
These follow from \(n/t\to48\) and \(t\to\infty\).
The neutral contribution, excluding the vacuum, and all charged
contributions at deficit \(\ge g_0/4\) have combined upper limit
at most
\[
            2^{-48}+7(1.5)\,2^{-47/4}<.00306.                               \tag{6}
\]
Here the cap on every charged trace at t follows by Fourier
inversion. A negative half shift on a low line requires a negative
one-site sign. There are at most three further pair terms and one
triple term. If the triple is absent from this count or has
\(a_3\ge.075\), their combined upper bound in the limit is
\(3\cdot2^{-48(.09)}+2^{-48(.075)}\).
Otherwise it is \(3\cdot2^{-48(.11)}+2^{-48(.06)}\)
by the last item. Taking the larger gives
\[
                          \limsup M<.236 .                                  \tag{7}
\]
All estimates are uniform in the coupling given the stated cap.
Counting the extreme pair and triple cases independently at their
individual lower bounds would not give the required margin.

## 5. Neutral concentration and the electric band

In [SpaceTails](SpaceTails.md) the three unnormalized shifted
densities are now each at least the vacuum density minus
\(\sum_{\rm negative}\lambda_j^n |\psi_j|^2\), in a common basis
with the sum from (7). Other terms are positive. Thus the common
submeasure in that paper has \(w\ge1-M\), eventually above .764.
Here \(R(n)\le8 R_0(t)\le12\) suffices in the temporal difference
estimate. In the spatial mean estimate use the **neutral** gap
\(g_0\gtrsim 1/L\) on sheet-invariant readings. The exponential
iteration also uses only neutral functions. Therefore SpaceTails
(3) holds for all neutral readings with fixed absolute constants.
No full gap is invoked.

First work along \((\log L)/b\to0\). The entire induction in
[ExponentialExclusion](ExponentialExclusion.md) §§2–4 uses only
neutral readings: local plaquettes and their averages, the
magnitudes of imaginary parts and distances between transported
imaginary parts, all on the lift. Their extensions preserve the
sheet symmetry. The seven-vector comparison requires
\(w>3/4\) with a fixed margin, now supplied by (7). Thus the
same good events have probability \(1-o(1)\) under \(\zeta\)
and the same second moment bounds hold. Use the winding in §5
separately for each spatial axis. The irregular coordinate is
the chosen axis in each application. For its clipped extension f
with price \(C/\sqrt L\), and the exactly split real winding f'
on a random reflected refinement, we have
\[
 E_{\zeta,{\rm path}} |f-f'|^2=o(1),\qquad
 E_{\mu,{\rm path}}(f')^2\ge1/4 .
\]
The first statement uses [MirrorStrip](MirrorStrip.md) (5) on
the good event and boundedness elsewhere. The second uses the
actual site-reflected halves. Hence
\[
                   E_\mu f^2\ge1/4-(1-w)-o(1)>.013
\]
eventually. This replaces the contradiction using the full gap.

The absolute value of f is neutral. Its mean is at least .013 and
its lower tail below .005 is bounded by
\(C\exp(-c\sqrt{bL g_0})\) using the full-slice Poincaré
bound with \(g_0\) and the exponential iteration of
[SquareExclusion](SquareExclusion.md) §7. Clip \(200f\) to
\([-1,1]\) and take its conditional expectation given the true
slice. The gradient before taking this expectation is supported
on the indicated small-value set, of norm at most \(C/\sqrt L\).
The Gram increment inequality of SquareExclusion (5) gives an
electric trial with squared norm tending to one and cost at most
the right side of (1). Products give all seven characters by
telescoping. The resulting singletons are simple by §2 and have
positive signs by (3). For the other sectors use (4)–(5) on the
low singleton eigenfunctions to obtain translation-invariant
trials of deficit \(o(g_0)\). This forces positive signs on the
simple leading lines there as well.

All constants in these eventual estimates can be fixed independently
of the sequence. If no fixed A worked for all sufficiently large
L, taking increasing A and L would produce a violating sequence
with \((\log L)/b\to0\). This proves (1).

## Reproduction and limits

**check_neutral_heat.py** uses rational comparisons, including
integer powers for the nonintegral exponents and outward square-root
bounds for (5). It checks the finite sign alternatives, shows the
failure of the independent worst cases, and includes the cycle
example. **ShiftBudget.lean** checks the double-angle identity as
an inequality, the quarter-gap arithmetic, a signed-minimum margin,
the shift budget and the last strict probability comparison. These
are scalar verifications. They do not formalize the Wilson
measure or establish the neutral cap itself.
