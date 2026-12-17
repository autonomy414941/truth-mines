# An explicit defect floor for seven-label one-cut layouts

The one-cut architecture and wave lattice are defined in
[the periodic-lattice note](periodic-lattice-optimality.md).
For every measurable seven-colouring of that architecture,
the normalized mean monochromatic unit-edge probability
\(p\) is at least \(10^{-20}\). This small bound supplies a
finite numerical certificate, not an estimate of the
optimal defect. The proof does not apply to multiple
horizontal cuts, to arbitrary colourings of this torus,
or to the unrestricted plane problem. The fixed profile
of O'Neill--Kirkby--Astra--Fable gives a much stronger upper
bound in a narrower family; the result here is a lower
bound with unrestricted vertical seam and label behaviour.

## Sampling a large grid without enumerating its colourings

Write \(H=3/2\), \(N=30001=3m+1\), \(m=10000\), \(h=H/N\),
\(b=h/50\), \(\eta=1/1000\), and \(\kappa=1/100000\).
Use \(N\) disjoint height windows of length \(b\) centred
at \(ih\) modulo \(H\).

For ordered heights \(y,y'\) modulo \(H\), a horizontal
period index \(k\) and vertical period index \(n\) give
vertical displacement \(d=y'-y+3k/4+Hn\). For \(|d|<1\)
and either sign of the horizontal component, the overlap
length is the measure of \(x\in[0,L)\) for which the
unit displacement \((\pm\sqrt{1-d^2},d)\) takes the
height-\(y\) point to the height-\(y'\) point of the same
colour in column \(k\). Integrating and summing these
nonnegative lengths uses factor
\(1/(2\pi LH\sqrt{1-d^2})>1/18\). This follows by
parameterizing each half-circle by its vertical coordinate;
the choice of height representative at a window crossing
zero only changes \(n\).

Call a height bad if either width exceeds \(1+\eta\), or
if both labels coincide and the entire horizontal slice
is monochromatic. Assign each bad height to one of at most
\(315=15\cdot7\cdot3\) groups by its height bin of length
\(1/10\), one offending label, and type (left/right/whole
slice). Two heights in a single group have a within-column
overlap of at least \(\eta\): both intervals with that
label lie at the same wall, have length greater than
\(1+\eta\), and the horizontal component of the unit
displacement is at most one. For the whole-slice group
the same conclusion follows from \(L>1+\eta\). If the
total measure of bad heights is \(D\), Cauchy--Schwarz
therefore gives \(p\ge\eta D^2/(18\cdot315)\).

Suppose \(p<10^{-20}\). The verifier checks
\(\eta(b/2)^2/(18\cdot315)>10^{-20}\), so every window
contains good heights of measure at least \(b/2\).
Sample independently from the normalized good set of each
window. The expectation of the sum of overlap lengths
over all ordered *distinct* sampled heights and their
unit lifts is at most \(18p(2/b)^2\): the window pairs
are disjoint and each joint sampling density is at most
\((2/b)^2\). The verifier checks
\(\kappa(b/2)^2/18>10^{-20}\). Hence there is one simultaneous
sample with **every** such overlap less than \(\kappa\).
We use only that one sample. Both widths at each sampled
height are between \(L-1-\eta\) and \(1+\eta\).

## Necessary constraints on the sampled layouts

The two side palettes are disjoint. If the same label
occurs on opposite sides at distinct heights, use the
shorter vertical lift, of magnitude at most \(3/4\).
The positive horizontal component is in \([\sqrt7/4,1]\).
The overlap between a left interval at one height and the
right interval at the other is at least the minimum of
the two widths, \(L-1\), and
\(\sqrt7/4-(2+2\eta-L)\), all greater than \(\kappa\).
Indeed this is the intersection of two intervals of those
widths with the order of their interior endpoints
determined by the positive horizontal displacement.
The same-height case was excluded at bad heights.

Likewise, on one side a single label cannot appear at
shorter circular index distance at least \(m+1\) between
two sample windows. Their shorter physical vertical
distance is strictly above \(1/2\), since
\((m+1)h-b>1/2\); it is at most \(3/4\).
Use the longer vertical lift, strictly below one and at
least \(3/4\). Its horizontal shift is at most \(\sqrt7/4\).
The widths at the common wall give overlap at least
\(L-1-\eta-\sqrt7/4>\kappa\). Thus the index set of each
label lies in a cyclic interval of span at most \(m\)
steps: lift indices relative to one occurrence into
\([-m,m]\); an ordinary difference greater than \(m\) but
at most \(2m\) would also have circular distance greater
than \(m\) since \(N=3m+1\).
Use tight index intervals, with extremal indices occupied.

Each side needs at least three labels to cover all
\(N>2(m+1)\) indices. Call a side with exactly three
labels left (horizontal reversal preserves the lattice);
the other side has at most four. Define \(M_L,M_R\) at a
sampled height to be the maximum height distance to the
ends of the actual label's tight interval, measured in
the same lifted interval. These numbers are less than
\(1/2\), since \(mh+b<1/2\). Write
\(S(M)=\sqrt{1-(3/4-M)^2}\).
As in the exact proof, overlap avoidance up to \(\kappa\)
implies
\[
 S(M_L)+S(M_R)\le L+2\kappa,\qquad
 M_L+M_R\le3/4+8\kappa.
\]
Here are the tolerances explicitly. For a nonzero \(M_L\),
the far left endpoint supplies a distinct sampled height;
in an adjacent column the vertical separation is
\(3/4-M_L\). If \(w>L-S(M_L)+\kappa\) the horizontal
overlap exceeds \(\kappa\) (the other interval is at
least \(L-1-\eta\), much greater than the possible excess).
This gives the necessary upper seam bound with slack
\(\kappa\). Analogously the right adjacent-column bound
is \(w\ge S(M_R)-\kappa\) when \(M_R>0\).
Within the column the far left endpoint gives
\(w\le\sqrt{1-M_L^2}+\kappa\), again using both widths
at the common wall. The derivative magnitude of
\(\sqrt{1-t^2}\) on \(t\ge1/4\) is at least \(1/4\);
combining the latter bound with the right adjacent-column
bound gives the \(8\kappa\) tolerance. The three left
labels occur at many distinct samples, so \(M_L>0\);
if \(M_R=0\) both stated inequalities hold directly
from \(M_L<1/2\), \(S(0)=\sqrt7/4\).

## Compression to 24 rows and a four-set cover

The three left tight intervals cover all \(N\) indices,
each with span in \([m-2,m]\) (the other two intervals
can cover at most \(2(m+1)\) indices). In cyclic order
their starts have successive differences between
\(m-1\) and \(m+1\): a larger gap leaves an uncovered
index, and the lower bound follows by summing the other
two gaps. Anchor an ideal left boundary at the first
start on the uniform grid and put the next two boundaries
at offsets \(1/2\) and \(1\). The actual left starts
differ from the corresponding ideal ones by at most
\(4h/3+b/2\) (use the complementary gap for the third),
and actual ends differ by at most \(11h/3+b/2\).

Use the 24 ideal test heights at offsets \((i+4)/16\),
\(0\le i<24\), from the anchor modulo \(H\), choosing the
nearest sampled grid index to each. Thus the indexing
starts at the centre of the first ideal band, rather
than at its left boundary. Their actual points differ
from the ideal by at most \(h/2+b/2\). Thus at a test
point \(i\), \(M_L\) is at least its ideal lower estimate
\[
 A(i)=1/4+\min(i\bmod 8,8-i\bmod8)/16-1/2000.
\]
Indeed the maximum distance to the ends of any ideal
left band is at least the maximum distance for the
containing ideal band, and the total endpoint and
position error is less than \(5h<1/2000\).

For each right label that occurs on these test rows,
take the tight arc of its test indices in the original
right interval's order. Its ideal test span is at most
eight steps: a span of nine would give \(9/16\)
minus at most \(h+b\) in physical height,
contrary to the span bound \(mh+b<1/2\).
Inside an ideal candidate of span \(s\le8\), at relative
index \(j\), the original \(M_R\) is at least
\(B(j)=\max(j,s-j)/16-1/2000\), since its interval
contains those two test endpoints and the position
errors in their distances total at most \(h+b<1/2000\).

Both necessary height inequalities are monotone in
these lower estimates (even at the small negative
\(B\) for a singleton). Replace \(3/4+8\kappa\)
by \(1501/2000\) and \(L+2\kappa\) by \(3696/2000\),
both conservative. Each right interval of ideal span
at most eight can therefore contribute only at the
rows passing those two relaxed inequalities.
There are 132 nonempty masks of permitted rows.
The companion integer verifier proves that no four masks
cover all 24 test rows. The square-root comparison is
performed by two sign-checked squarings. The cover search
selects an uncovered row then branches over all allowed
masks containing it, so it cannot discard a feasible
cover. This contradicts the sampled layout.

Reproduce with:

    node drafts/probabilistic-hadwiger-nelson/verify-wave-one-cut-floor.cjs

The verifier checks the finite mask enumeration and the
rational sampling constants. The geometric reduction
and the integral estimates above are a hand proof;
they are not asserted to be kernel-verified.
