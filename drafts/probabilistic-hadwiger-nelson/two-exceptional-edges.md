# A two-exceptional-edge criterion for the full plane problem

Suppose a finite drawing has chromatic number at least seven,
and every edge except at most two has length exactly one.
If there are two exceptions, require only that both lengths
are at least \(1/2\). Under these hypotheses the plane has
no proper six-colouring. There is **no precision or
arithmetic requirement** on either exceptional length.
No drawing satisfying the hypothesis is presently supplied.

The proof uses the unit-chord angle at radius \(r\),
\[
 \phi_r=2\arcsin(1/(2r)),
\]
and shows that every fixed \(r\ge1/2\) has a strict
uniform gap below \(1/2\) in the asymptotic average
same-colour probability for weak measurable
six-colourings.

This is a different application of the probabilistic
averaging setup of
[Bourgeat, Heinrich, Melotti and Robert](https://people.csail.mit.edu/bthom/hadwiger.pdf):
we impose exact unit-edge avoidance and bound agreement at
other radii. It does not follow from a chromatic lower
bound with an interval of forbidden distances.

## Rotation estimate and a uniform strict gap

Work under a hypothetical weak measurable six-colouring,
as provided by [OpenAI result 158, Theorem 1.3](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transfer.tex)
if an arbitrary proper six-colouring exists.
At a base point \(x\) and radius \(r\ge1/2\),
put a marker on each direction for which the endpoint
on the radius-\(r\) circle has the colour of \(x\).
Two markers separated by \(\phi_r\) cannot both be
present almost everywhere: the corresponding endpoints
differ by a unit vector, and the change of variables
from the base point and orientation to the start and
direction of that unit edge preserves null sets.
Thus the average marker density is at most \(1/2\).

If \(\phi_r/(2\pi)\) has odd denominator \(n\) in
lowest terms, each orbit is an odd cycle and the
bound is \((n-1)/(2n)\). If it is irrational, a
marker set of measure exactly \(1/2\) would satisfy
\(g(\theta+\phi_r)=1-g(\theta)\) almost everywhere.
It is then invariant under the irrational rotation by
\(2\phi_r\), impossible for an indicator of measure
\(1/2\). For finite witness applications the strict
inequality also has a **uniform** gap (with no
numerical estimate here), as follows.

Fix a unit square of base points and a larger square
containing all the radius-\(r\) endpoints and all
of their unit neighbours. Suppose a sequence of weak
proper six-colourings has radius-\(r\) agreement over
the unit square tending to \(1/2\). Pass to weak
\(L^2\) limits of the colour indicators on the larger
square. Circle convolution at any fixed positive
radius, localized to these squares, is compact:
embed the larger square into a still larger flat
torus to avoid wrap-around and use the Bessel-multiplier
decay. Multiplication by the indicator of the base
region preserves compactness. Therefore all the
integrated correlations in this argument pass to the
limit, including the zero unit defect at the
possible chord start points.

The limiting functions \(f_i\) take values in the
simplex. Along each radius-\(r\) circle put
\(g_i(\theta)=f_i(x+r e^{i\theta})\). Their chord
products \(g_i(\theta)g_i(\theta+\phi_r)\) vanish
almost everywhere by the retained unit avoidance
and the same change of variables. In particular
\(g_i(\theta)+g_i(\theta+\phi_r)\le1\).
If its integral had average \(1/2\), equality would
hold in that pointwise inequality, so \(g_i\) would
be \(\{0,1\}\)-valued and antiperiodic, again impossible
in the irrational case. The limiting centre-weighted
mean \(\sum_i f_i(x)\int g_i\,d\theta/(2\pi)\) is
therefore strictly less than \(1/2\) for almost every
base point. This contradicts the assumed limit of
the square average and proves that there is a uniform
gap. Translation and averaging over squares yields
the same gap for large-square averages, up to a
vanishing boundary error.

## The even-order case \(r=1/2\)

At radius \(1/2\) use a regular hexagon of neighbours
around a base point \(x\). Let \(S\) be the number
of those neighbours having the colour of \(x\).
There is at most one in each opposite pair because
opposite neighbours are unit distance apart.
Among the \(S\) chosen neighbours let \(P\) count
unordered pairs separated by angle \(120^\circ\).
Then \(P\ge S-2\): if \(S=3\), two of the positions
have the same parity in the six-position order,
giving such a pair.

Take such a pair \(x+p,x+q\). The vector \(d=p+q\)
has length \(1/2\). Both \((x+p)+d\) and
\((x+p)-d\) are unit distance from \(x+q\)
(the differences are \(2p\) and \(-2q\)).
Thus neither can have the colour of \(x+p\).
So the opposite pair about \(x+p\) in the axis of
\(d\) has zero markers. The analogous failure holds
about \(x+q\). For any one of the six neighbours
there are two possible companions at \(120^\circ\),
giving distinct axes. Hence the \(P\) pairs give
\(2P\) distinct failures among twelve tests
(neighbour, candidate axis).

Average over the hexagon rotation and over base
points in large squares. If \(\alpha_R\) is the
radius-\(1/2\) agreement, the expectation of \(S\)
is \(6\alpha_R\). The expectation of a failed test
is \(1-2\alpha_R+O(1/R)\), since the test's two
ends are unit-separated and shifting the base by a
neighbour changes only the boundary strip. Taking
the same bounds in \(12(1-2\alpha_R)+O(1/R)
\ge 2(6\alpha_R-2)\) gives
\[
 \limsup_{R\to\infty}\alpha_R\le 4/9 .
\]
All unit comparisons here can be made simultaneously
almost everywhere under the finite shifts and rotation.

## Even finite order greater than two

We first describe why it suffices to rule out global
saturation. Suppose there is no uniform large-square
gap for the radius \(r\). Then there are exact weak
measurable colourings and squares of radii \(R_j\to\infty\)
on which the average radius-\(r\) agreement tends to
\(1/2\). The pointwise angular deficit from \(1/2\)
is nonnegative almost everywhere. By averaging
translations of a square of radius \(s_j\to\infty\)
sufficiently slowly inside the large square, choose
one translated square on which the *integral* of
that deficit tends to zero: it is at most a constant
times \(s_j^2\) times the large-square mean deficit
if \(s_j/R_j\to0\). Translate the colourings by
these centres and pass to a diagonal weak local
\(L^2\) limit of their indicator vectors. The same
localized compact convolution, at radii \(1\) and
\(r\), preserves both unit avoidance and equality of
the radius-\(r\) agreement with \(1/2\) on each
fixed square.

The limiting simplex fields can be rounded by taking
any positive coordinate at each point. Indeed, for
almost every \(x\), each coordinate \(i\) that is
positive at \(x\) must have angular mean exactly
\(1/2\) on its radius-\(r\) circle: the
centre-weighted average is \(1/2\) and each individual
angular mean is at most \(1/2\). The zero chord
products and equality of the mean force that coordinate
on the circle to be an indicator on a set of angular
measure \(1/2\). Where it is one, the support choice
at the endpoint is necessarily \(i\). Therefore
rounding preserves radius-\(r\) saturation, and
unit avoidance is preserved by nonnegative support
selection. This would give a weak measurable colouring
saturating almost everywhere in the whole plane.

Assume such global saturation, and for \(|p|=r\) let
\(A_p(x)\) be the indicator of \(c(x+p)=c(x)\).
With \(q=R_\phi p\), \(\phi=\phi_r\), saturation and
the unit chord give \(A_q=1-A_p\) almost everywhere.
For every fixed \(p\), this identity holds as an
almost-everywhere identity in \(x\), not just for
almost all directions: the map \(p\mapsto A_p\)
is continuous in local \(L^1\), by translation
continuity of the colour indicators. We can thus
use any finite or countable set of chosen directions
and shifts simultaneously.

Let \(n>2\) be the even order of \(\phi\). After
\(n/2\) rotations one reaches \(-p\), hence
\(A_{-p}=A_p\) when \(4\mid n\), and
\(A_{-p}=1-A_p\) when \(n\equiv2\bmod4\).
Also \(A_{-p}(x+p)=A_p(x)\).

* If \(n\equiv2\bmod4\), \(A_p\) flips under both
  translations \(p\) and \(q\) (for \(q\) use
  \(A_q=1-A_p\)). When \(A_p(x)=1\), the two steps
  \(p,q\) each preserve colour; when \(A_p(x)=0\),
  the two steps \(q,p\) preserve colour.
  Consequently \(p+q\) is an almost-everywhere
  period. Since the argument works in every
  orientation and \(p+q\ne0\), every vector of a
  certain positive length is a period. Any unit
  vector is a finite sum of vectors of that length
  (first obtain all sufficiently short vectors as
  sums of two such vectors), contradicting unit
  avoidance.
* If \(4\mid n\), \(A_p\) is invariant under \(p\),
  and is invariant under \(q\) because its complement
  \(A_q\) is invariant under \(q\). Thus its indicator
  is periodic with lattice generated by \(p,q\).
  On the event \(A_p=1\), all positive integer
  multiples of \(p\) preserve the colour, by
  the same invariance. Denote by \(m(p)\) the density
  of this periodic event.

Here is a rotation angle \(\theta\) for the second
case such that the lattices for \(p\) and
\(p'=R_\theta p\) have no nonzero common dual vector,
and \(|Np-Np'|=1\) for some positive integer \(N\).
Put \(a=1/r^2=2-2\cos\phi\), and let
\(K=\mathbb Q(\cos\phi,\sin\phi)\).
Since \(4\mid n\), \(K\) lies in the real subfield
of the \(n\)-th cyclotomic field. Take a sufficiently
large prime \(\ell\equiv1\bmod n\) and a prime of
\(K\) over it, excluding the finitely many for
which \(a\) vanishes in the residue field. The
residue field is \(\mathbb F_\ell\).
There is a residue \(N\) for which
\(a(4N^2-a)\) is a nonsquare in that field:
the quadratic-character sum of \(4X^2-a\) is
\(-1\), since \((2X-Y)(2X+Y)=a\ne0\)
has \(\ell-1\) solutions for \((X,Y)\).
Multiplication by \(a\) changes the character sum
at most by sign, and there are at most two
zeros, so a nonsquare occurs. Take an integer
representative \(N\ge3\).
Then set
\[
 \cos\theta=1-\frac{a}{2N^2},\qquad
 \sin\theta=\frac{\sqrt{a(4N^2-a)}}{2N^2}.
\]
The nonsquare reduction shows \(\sin\theta\notin K\):
a square root in \(K\) would be integral and would
reduce to a square root. The distance equality is
immediate. Also \(\theta/\pi\) is irrational,
since \(a/N^2\) is nonzero with all its conjugates
of modulus less than one, so it is not an algebraic
integer; otherwise \(2\cos\theta=2-a/N^2\) would
be a sum of roots of unity and hence integral.
Finally, in coordinates along \(p,Jp\), every
dual vector of the lattice of \(p,q\), after
multiplication by \(r\), lies in \(K^2\).
If a nonzero dual vector were shared with its rotated
lattice, dot product and determinant with its
unrotated preimage would express both \(\cos\theta\)
and \(\sin\theta\) in \(K\), a contradiction.

The intersection of the two periodic events
\(A_p=1\) and \(A_{p'}=1\) has mean
\(m(p)m(p')\): expand periodic functions in their
respective Fourier series, first using finite
approximations in \(L^2\), and average over large
squares. All mixed nonconstant modes vanish in
the average, because the two dual lattices
have trivial intersection; the periodic
\(L^2\) errors also have the appropriate
large-square averages. But such an intersection
must be null: at an intersection point the
colours at \(x+Np\) and \(x+Np'\) would agree,
contrary to their unit separation.

The measurable set of directions with \(m(p)>0\)
therefore has disjoint translate by \(\theta\).
It has measure at least \(1/2\), since
\(m(p)+m(R_\phi p)=1\).
Disjointness forces measure exactly \(1/2\)
and the indicator of this direction set is
antiperiodic under rotation by \(\theta\).
Irrationality of \(2\theta/(2\pi)\) and ergodicity
give the final contradiction. This completes the
uniform strict gap for all radii \(r\ge1/2\).

## Applying the bounds

Translate the drawing by a uniform point of a large
square and rotate it uniformly. Every exact unit
edge has monochromatic probability zero. For each
exceptional edge the translation of the base point
from the drawing origin changes the relevant agreement
average only by a boundary error. If there are two
exceptions, both agreement probabilities are bounded uniformly
away from \(1/2\) for their fixed radii. Their sum is less than one on a
sufficiently large square. Some placement therefore
has no monochromatic edge, a contradiction.

A single exceptional edge needs no length hypothesis
as long as its endpoints are distinct: if a drawing
with just that exception needs seven colours, its
underlying unit-distance graph forces that pair to
agree in every six-colouring. By rigid motions a
proper plane six-colouring would then be constant
on every pair at that nonzero distance. Two such
steps generate all sufficiently small displacements,
making the colouring constant everywhere.

A separate [finite screen](two-edge-screen.md) rules out all
two-edge augmentations of four published five-colourable base graphs.

The [wave edge-budget certificate](wave-two-edge-budget.md) rules out
all candidates with at most 29,432 unit edges and two exceptional edges
of lengths at least \(1/2\), not just the four named base graphs.
