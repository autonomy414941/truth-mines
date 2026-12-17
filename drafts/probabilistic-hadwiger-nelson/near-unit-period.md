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
