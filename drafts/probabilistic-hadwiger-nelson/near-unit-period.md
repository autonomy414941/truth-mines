# A uniform obstruction near a unit period

Let \(\Lambda\) be any full-rank plane period lattice. If some
\(v\in\Lambda\) has \(\bigl||v|-1\bigr|\le2^{-199}\),
then every measurable \(\Lambda\)-periodic six-colouring has
normalized mean monochromatic unit-edge probability greater
than \(2^{-99}\). There is no restriction on the second period
or on the shape of the colour classes. The numerical interval
is very small; it does not include the O'Neill--Kirkby wave
lattice or exclude periods escaping to infinity. The result
makes the near-unit-period obstruction quantitative uniformly
over the others, rather than obtaining a neighbourhood for
each fixed lattice by compactness.

We use a scalar Fourier ratio estimate as in the general
distance-avoiding framework of
[de Oliveira Filho and Vallentin](https://ir.cwi.nl/pub/17059),
but the directional measure here depends on a period and
has an explicit multiscale density. Ordinary unweighted
probabilistic defect is the one used in
[the probabilistic Hadwiger--Nelson problem](https://people.csail.mit.edu/bthom/hadwiger.pdf).

Write \(v=(1+\delta)e\) with \(e\) unit, and let \(Je\)
be its rotation by a right angle. Set
\[
 t_j=2^{-4-j}\quad(0\le j<96),\qquad t_{\min}=2^{-99}.
\]
Choose one of these \(96\) scales uniformly and choose
a unit direction uniformly on the two antipodal arcs of
half-width \(t_j\) about \(e\) and \(-e\). Call the
resulting probability measure \(\nu\). Relative to uniform
angular measure its density is at most
\[
 \frac{\pi}{2\cdot 96}\sum_{j=0}^{95}t_j^{-1}
 <\frac{\pi}{96t_{\min}}.
\]

For a dual frequency \(\xi\), put \(a=2\pi\xi\cdot e\)
and \(b=2\pi\xi\cdot Je\). The multiplier for the
symmetric pair of arcs at scale \(t\) is the real part
of
\[
 I_t=\frac12\int_{-1}^1
 \exp\bigl(i[a(\cos(tu)-1)+b\sin(tu)-a\delta]\bigr)\,du .
\]
We removed the integer phase \(2\pi \xi\cdot v\).
Write \(K_t=\max(|a|t^2,|b|t)\).
When \(K_t\le1/2\), the variable part of the phase
has absolute value at most \(3/4\), and the constant
offset is at most \(1/4\), because
\(|\delta|\le t_{\min}^2/2\le t^2/2\).
Thus \(\operatorname{Re} I_t\ge0\) at these scales.

For \(K_t\ge1\), we claim \(|I_t|\le20/\sqrt{K_t}\).
Here are elementary oscillatory integral estimates with
slack. Denote the phase, as a function of \(u\), by \(F\).
If \(|b|t\ge4|a|t^2\), then \(|F'|\ge K_t/2\):
use \(\cos(tu)\ge\cos(1/16)\) and \(|\sin(tu)|\le t\).
There are at most two intervals of monotonicity for
\(F'\) since \(F''=-t^2(a\cos(tu)+b\sin(tu))\) has
at most one zero. On an interval with monotone \(F'\)
and \(|F'|\ge m\), integration by parts bounds the
unnormalized integral by \(3/m\) (two boundary terms
and the total variation of \(1/F'\)). This gives
\(|I_t|\le6/K_t\).
In the other case \(|b|t<4|a|t^2\) and
\[
 |F''|\ge |a|t^2(\cos t-4t\sin t) \ge K_t/5.
\]
The interval where \(|F'|\le\sqrt{K_t/5}\) has length at
most \(2\sqrt{5/K_t}\). On each of the at most two
remaining intervals use the preceding integration-by-parts
bound with \(m=\sqrt{K_t/5}\), and then divide the
unnormalized sum by two. This gives
\(|I_t|\le4\sqrt{5/K_t}<20/\sqrt{K_t}\).
The constant phase offset has no effect on these bounds.

When \(t\) halves, \(K_t\) decreases by at least a
factor of two. At most one scale has \(1/2<K_t<1\),
and at most twelve have \(1\le K_t<4096\); charge each
at most one in negative real part. For the other
possibly negative scales, \(K_t\ge4096\), the sum of
the modulus bounds is at most
\[
 \frac{20}{64}\sum_{m\ge0}2^{-m/2}<2 .
\]
The sum of the negative parts over all \(96\) scales
is therefore less than \(15\) at every frequency, so
the multiplier for \(\nu\) is bounded below by
\(-15/96=-5/32\).

Using normalized Haar measure on the torus, write
\(\alpha_i\) for the six colour densities. The constant
Fourier mode contributes \(\sum_i\alpha_i^2\); the
squared norms of all other colour modes sum to
\(1-\sum_i\alpha_i^2\) by Parseval. Consequently the
mean defect sampled with \(\nu\) is at least
\[
 (1+5/32)\sum_i\alpha_i^2-5/32
 \ \ge\ 7/192.
\]
By the density bound on \(\nu\) and nonnegativity of
monochromatic probability in each direction, the
unweighted angular mean defect exceeds
\((7/192)(96t_{\min}/\pi)=7t_{\min}/(2\pi)>t_{\min}\),
as asserted.

This hand proof is independent of regularity of the
measurable colour regions. It does not on its own
exclude arbitrary nonmeasurable colourings with a
nearly unit period.

## Approximate periods without any periodicity assumption

For a measurable six-colouring of the whole plane, let \(p_R\)
be its defect averaged over base points in \([-R,R]^2\) and
uniform unit directions, and let \(d_R(v)\) be the fraction of
base points there at which translation by \(v\) changes the
colour. For every fixed \(v\) with \(\bigl||v|-1\bigr|\le2^{-199}\),
\[
 \liminf_{R\to\infty}
 \left[d_R(v)+\frac{\pi}{96\cdot 2^{-99}}p_R\right]
 \ \ge\ \frac7{192}.
\]
In particular, a measurable six-colouring with zero unit
defect cannot have any such \(v\) as an approximate period
with asymptotic edit fraction below \(7/192\).
This is a necessary condition on nonperiodic colourings as
well, not an obstruction to their existence.

First work on an arbitrary torus, without requiring \(v\)
to be a period. In the preceding angular sampling replace
each direction \(u\) from the arc about \(e\) by \(u-v\),
and each direction from the antipodal arc by \(u+v\).
This is a symmetric probability distribution of short
chords. Its Fourier multiplier at \(\xi\) is exactly
the average of the real parts of the same \(I_t\) above:
the offset \(-a\delta\) now comes from translating the
sampled displacement, not from deleting an integer phase.
The bounds on \(I_t\) used no integrality after this step,
so the chord-sampled monochromatic probability is at
least \(7/192\) by the same Parseval calculation.

For every base point, replacing its endpoint \(x+u\) by
\(x+u-v\) changes the monochromatic indicator only if
the endpoint colour changes under the translation by \(v\).
After integrating the base point over Haar measure this
has probability \(d(v)\), independent of \(u\). The
opposite arc uses \(-v\), with \(d(-v)=d(v)\).
Thus the chord mean is at most the angular-arc mean
plus \(d(v)\), giving the claimed inequality without
the limiting error on a torus.

For a nonperiodic colouring, restrict it to the square
\([-R,R]^2\) and repeat the square periodically. The
original and repeated colourings agree for comparisons
starting at distance greater than \(1+|v|\) from the
boundary. Because the arc mean uses only unit
displacements and the edit count uses the fixed \(v\),
the difference between the two values of the left-hand
expression is \(O(1/R)\), with a constant independent
of the colouring. This proves the limiting inequality.

It also implies a uniform small-translation modulus
for an exact measurable six-colouring. If
\(0<|v|\le2^{-198}\), choose \(n\) nearest to \(1/|v|\),
so \(\bigl||nv|-1\bigr|\le2^{-199}\).
Telescoping colour changes on the square gives
\(d_R(nv)\le n d_R(v)+O(1/R)\) for this fixed \(v,n\)
(the base points in the shifted squares differ only
in boundary strips). Since \(n\le2/|v|\),
\(\liminf_{R\to\infty} d_R(v)\ge7|v|/384\).
These estimates are deliberately uniform rather than
optimized.

## A uniform near-unit agreement modulus

There is a stronger comparison using the sets of agreement,
not just the translation edit bound above. On any flat torus,
for a displacement \(v\) let
\[
 A_i=\{x:c(x)=c(x+v)=i\},\qquad
 a_i=\mu(A_i),\qquad \alpha=\sum_{i=1}^6 a_i.
\]
For any integer \(M\ge1\) use \(M\) scales
\(t_j=2^{-4-j}\) and \(t_{\min}=2^{-M-3}\) in the cap
argument. If \(\bigl||v|-1\bigr|\le2^{-2M-7}\), its chord
measure has every multiplier at least \(-\beta\) with
\(\beta=15/M\), by precisely the same three scale ranges.
If \(x,x+u-v\in A_i\) for a unit direction \(u\), then
\(c(x)=c(x+u)=i\). Thus the overlap of these agreement
sets at the chord displacement is bounded above by
the monochromatic probability at the original unit
displacement. For the negative arc, use the evenness
of both autocorrelations to compare to the positive arc.
Parseval on the six agreement indicators gives the lower
bound \((1+\beta)\sum_i a_i^2-\beta\sum_i a_i\).
Using \(\sum_i a_i^2\ge\alpha^2/6\) and the cap density
bound yields the inequality
\[
 \frac{1+\beta}{6}\alpha^2-\beta\alpha
       \ \le\ \frac{\pi}{M t_{\min}}p.
\]
In particular the agreement tends uniformly to zero as
both defect and the error in the length of \(v\) tend to
zero. For instance, set \(q=p+\bigl||v|-1\bigr|\),
choose \(M=\lfloor\log_2(1/q)/4\rfloor\) for
\(0<q\le2^{-14}\), and use the quadratic inequality to
obtain
\[
 \alpha\le \frac{90}{M}+
              \sqrt{\frac{48\pi}{M}\,q^{3/4}} .
\]
The bounds are useful as a uniform modulus, not as sharp
numerical estimates at ordinary defect scales.

On the whole plane we use square periodization as above.
Original and repeated colours disagree only on a
comparison boundary strip of relative area \(O(1/R)\),
uniformly for the displacements in question. The same
inequality therefore holds with
\(\alpha=1-d_R(v)\) and \(p=p_R\), with an additional
\(O_M(1/R)\) on the right. In particular for an exact
measurable six-colouring (including weak measurable
colourings of zero defect) and every fixed
\(\bigl||v|-1\bigr|\le2^{-2M-7}\),
\[
 \limsup_{R\to\infty}(1-d_R(v))\le
       \frac{90}{M+15}.
\]
Unlike the basic edit bound this proves that
nearly every point must change colour uniformly as
the displacement approaches unit length.

One application is a finite witness criterion.
Take a finite graph drawn in the plane such that all
but \(m\ge1\) of its edges have length exactly one,
and the remaining \(m\) have length within
\(2^{-180m-7}\) of one. If its ordinary chromatic
number exceeds six, then the plane has no weak
measurable six-colouring, and hence no unrestricted
six-colouring by
[Theorem 1.3 of OpenAI result 158](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transfer.tex).
To see this, assume a weak measurable six-colouring
and translate the finite drawing uniformly over a
large square. The monochromatic probability of every
exact unit edge is zero: the localized correlation
is continuous in direction and vanishes almost
everywhere on the unit circle. For a nonexact edge
take \(M=90m\); shifting its start rather than the
origin changes its large-square probability only by
a boundary error. The union bound gives total
probability at most \(90m/(90m+15)+o(1)<1\) that any
edge is monochromatic. A proper six-colouring of the
drawing then exists, a contradiction.

The criterion counts only nonexact edges; it does not
give a candidate graph. The
[forbidden-interval theorem of Voronov](https://arxiv.org/abs/2304.10163)
does not by itself give the necessary combination of
tiny distance error and a small number of nonexact edges.

The [two-exceptional-edge criterion](two-exceptional-edges.md) gives
a different route to a finite witness under circle-rotation hypotheses,
with no near-unit precision requirement.
