# A quadratic crossing deficit for stationary proper colourings

Let \(c\) be a stationary random measurable colouring of the plane with
at most \(k\) labels, almost surely weakly proper for unit distance.
Here stationarity is invariance in law under translations, with
joint measurability for the random colour indicators. Define \(d(r)\)
as the expected disagreement at displacement \(r\omega\), averaged
over a uniform \(\omega\in S^1\). The equivalently defined rooted
spatial average avoids dependence on null-set choices of representatives.

**Claim.** If \(d(r)=O(r)\) as \(r\downarrow0\), then
\(L=\lim_{r\downarrow0}d(r)/r\) exists and there is a constant \(b_k>0\),
independent of the law, such that
\[
                       Lr-d(r)\ge b_k r^2
\]
for every sufficiently small \(r>0\). The smallness threshold may depend
on the law. In particular the angular Bessel example in
[the lattice obstruction](parts-spectral-obstruction.md#adding-triangle-inequalities-and-the-unit-wheel-constraint)
cannot be the agreement of any stationary proper finite colouring:
its associated disagreement is \(Lr+O(r^3)\). This necessary condition does not
give a lower bound on optimal unit defect or decide six versus seven.

## Perimeter and line crossings

Writing \(a_i\) for the colour indicators, the assumption \(d(r)=O(r)\)
implies finite expected local total perimeter
\(\mu=\sum_i |Da_i|\). Indeed, mollify each indicator by a smooth
radial compactly supported kernel. In the gradient formula subtract
the unsmoothed indicator, using that the derivative of the kernel
integrates to zero. The expected sum of the \(L^1\) norms of the
gradients on a fixed region is then bounded by a constant times its
area, uniformly as the smoothing radius tends to zero: in polar
coordinates the angular average of the sum of indicator differences
at displacement \(r\) is \(2d(r)=O(r)\). Local \(L^1\) convergence
and lower semicontinuity, then Fatou, give the claim. Write
\(\tau\) for the intensity of the stationary measure \(\mathbb E\mu\)
per unit area.

For \(x\in\mathbb R^2\), \(e\in S^1\), let \(N_s(x,e)\) count
colour transitions on the open segment from \(x\) to \(x+se\)
in the one-dimensional BV slice, and let \(D_s(x,e)\) indicate
different endpoint colours. For almost every choice, \(N_s\ge D_s\).
BV slicing counts a colour transition twice in the sum of the
indicator variations, and the directional mean of
\(|n\cdot e|\) for a unit normal \(n\) is \(2/\pi\).
Stationarity therefore gives angular mean
\(\mathbb E N_s=s\tau/\pi\) per unit area of possible starts.
At almost every slice point the indicator difference quotient
recovers the directional variation in the integrated limit
\(s\downarrow0\). Apply the translation estimate on a slightly
larger bounded set to dominate its expectation by the corresponding
local perimeter. Averaging directions gives
\(L=\tau/\pi\) and
\[
        Ls-d(s)=\mathbb E_{\omega,c}(N_s-D_s)
\]
in the rooted spatial-average formulation. These are standard BV
slicing and difference-quotient facts; see
[Ambrosio and Braides, Functionals defined on partitions I](https://cvgmt.sns.it/media/doc/paper/1819/AmbrosioBraidesI.pdf)
for the finite-perimeter partition setting.

## Three colours require a local excess

Fix \(0<\alpha<1/k\). For any locally finite-perimeter \(k\)-partition
in which three distinct colours each occupy at least
\(\alpha |B(0,1)|\) in \(B(0,1)\), there is \(c_{k,\alpha}>0\)
such that
\[
 \int_{B(0,10)}\int_{S^1}(N_4(x,e)-D_4(x,e))\,d\sigma(e)\,dx
 \ \ge c_{k,\alpha}.
\]
Here and below \(\sigma\) is normalized angular measure.
To prove uniformity, suppose there is a sequence with excess tending
to zero, passing to a subsequence with the same three labels.
Since \(D_4\le1\), the integrated crossing count is bounded.
For every \(z\in B(0,2)\) and \(0<t<4\), the start \(z-te\)
lies in \(B(0,10)\). Slicing and Fubini therefore bound the summed
perimeters in \(B(0,2)\) by a fixed multiple of the integrated crossing
count. BV compactness supplies a subsequence converging in
\(L^1(B(0,1))\) to a partition still having three colours of positive
measure there.

Consider collinear triples in \(B(0,1)\) in their line order.
Whenever both consecutive colours differ, the triple can be
included in a length-four segment whose start is at distance
\(s\in(0,1)\) behind the first point. The length of the triple
is less than two, so both its endpoints are strictly internal.
For almost all these choices, two different-colour changes force
\(N_4-D_4\ge1\). Integrate in the first point, direction, two
positive spacings (each less than two), and the additional parameter
\(s\). After changing variables from the first point to the
segment start, the integral of the triple indicator is bounded by
a constant times the integrated excess. The integral of the triple
indicator is continuous under the local \(L^1\) convergence,
by bounding changes by the sum of the changes of the labels at the
three points and translating the first-point variable. Hence in
the limit the triple indicator is zero almost everywhere.

For any colour set or its complement, this means almost every two
endpoints in the set and almost every interior division ratio give
a point in the same set. The change of variables from direction and
two spacings to the second endpoint and division ratio has the
ordinary polar Jacobian. For any fixed colour set, the integral
counting endpoints in the set and a division point outside is
continuous in the division ratio in \((0,1)\), by \(L^1\)
approximation by continuous functions and the affine change of
variable in one endpoint on compact ratio subintervals. It thus
vanishes at every fixed ratio. If two endpoints are density-one
points of the set, perturb them independently in disks of radius
\(\epsilon\). The division point distribution has density at least
\(c/\epsilon^2\) on a fixed-multiple-\(\epsilon\) disk about the
unperturbed division point, for a constant depending on the ratio.
The two endpoint probabilities tend to one, so the unperturbed
division point is itself a density-one point. The density-one
representatives of each colour and its complement are therefore
convex inside \(B(0,1)\).

A positive-area colour with positive-area complement must now
occupy one side of a straight line up to null sets: separate the
two disjoint convex interiors and use their full-measure union.
Take an interior point on the line of one positive-area colour
away from the finitely many other distinct separating lines.
The other side of its line must there be occupied by a colour
whose separating line is the same, so the two colours fill the
ball up to null sets. This contradicts the three positive fractions
and proves the local excess bound. At scale \(r\) the bound for
length \(4r\) segments is \(c_{k,\alpha}r^2\).

## Forcing a mixed ball and concluding

Fix a square of side greater than two and \(0<\alpha<1/k\).
In almost every weakly proper sample, for every sufficiently small
\(r\) some \(B(x,r)\) centred in the square has three colour
fractions greater than \(\alpha\). Otherwise along a sequence of
radii tending to zero, the thresholded normalized disk averages
would give continuous maps of the whole square into the
one-skeleton of the label simplex, with no holes. The
[mesh proof in OpenAI result 158, Section 7](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/interfaces.tex),
with no holes to fill, rules this out: components of the positive
coordinate sets form an open cover of multiplicity at most two
and mesh at most \(1+o(1)\). The unit-distance inequality for the
disk averages is independent of the number of colours.
The mesh bound follows from the intermediate-distance crossing
on a same-coordinate path, and the final Brouwer obstruction holds
on any fixed square of side greater than two.

Replacing a mixed centre by a nearest point of an \(r\)-mesh
within distance \(r\) yields a ball of radius \(2r\) in which
each of the three fractions is at least \(\alpha/4\).
For small \(r\), the probability of at least one such grid ball
tends to one by the samplewise conclusion. There are \(O(r^{-2})\)
grid balls and stationarity gives them all the same mixing
probability. Therefore the ball \(B(0,2r)\) has this mixing
property with probability at least \(c_k r^2\) for all small \(r\).
Apply the local excess bound there, and take expectations. Its
start region has area \(|B(0,20r)|\), and the mean excess per
unit area is \(8Lr-d(8r)\). Dividing by the area gives
\(8Lr-d(8r)\ge c'_k r^2\). Renaming the scale proves the claim.

The [indecomposable component lemma](indecomposable-colour-components.md)
gives a separate necessary slope bound \(L\ge4/\pi\) in this setting.
