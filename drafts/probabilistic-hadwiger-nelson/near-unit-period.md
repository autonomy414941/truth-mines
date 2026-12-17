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

## A finite witness with a quadratic error tolerance

Allowing a random rotation as well as a translation, rather than requiring
the preceding fixed-displacement estimate, improves the finite witness
tolerance from exponential to quadratic. Let a finite graph be drawn in the
plane with edge lengths \(r_e\). Assume \(|r_e-1|\le 1/2\) for every edge. If
\[
                 3\sum_e\sqrt{|r_e-1|}<1
\]
and the graph is not six-colourable, then \(\chi(\mathbb R^2)=7\). In
particular, if only \(m\ge1\) lengths are nonunit, it suffices that every
length error be at most \(1/(10m^2)\). This is a certificate criterion;
no graph satisfying the non-six-colourability and error tests is asserted.

**Proof.** Suppose the plane has a proper six-colouring. Apply
[Theorem 1.3 of OpenAI result 158](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transfer.tex)
to obtain a weak measurable six-colouring, with class indicators \(a_i\).
Let \(Q_R=[-R,R]^2\), set \(f_{i,R}=1_{Q_R}a_i\), and define the cut-off
agreement
\[
 F_R(s)= |Q_R|^{-1}\sum_i\int_{S^1}\int_{\mathbb R^2}
           f_{i,R}(x)f_{i,R}(x+s\omega)\,dx\,d\sigma(\omega),
\]
with normalized circle measure. Nonnegativity and the weak unit constraint
give \(F_R(1)=0\), without a pointwise assumption on the colours. Plancherel
and the circle multiplier give \(F_R(s)=\int J_0(s\rho)\,d\nu_R(\rho)\):
\(\nu_R\) is the pushforward under \(\xi\mapsto 2\pi|\xi|\) of
\(|Q_R|^{-1}\sum_i|\widehat f_{i,R}(\xi)|^2d\xi\). Its mass is one, since
the colour classes partition \(Q_R\). The
[uniform two-point modulus](positive-measure-aba.md#a-uniform-two-point-modulus)
is a bound on the multipliers themselves, so it gives
\(F_R(s)\le3\sqrt{|s-1|}\) for \(s\in[1/2,3/2]\), without periodicity.

Put all drawing vertices in a fixed disk of radius \(D\) about the origin.
Choose a uniform rotation and independently choose the translate uniformly
in \(Q_{R-D}\), with \(R>D\). For each rotation, changing the translation
variable to the location of one endpoint puts the integration set inside
\(Q_R\), and both endpoints are in \(Q_R\). The integrand is nonnegative;
extending the integration to the full cut-off correlation and averaging
over rotations therefore bounds the monochromatic probability of an edge
by \((|Q_R|/|Q_{R-D}|)F_R(r_e)\). The unit direction is uniform under this
rotation regardless of that edge's original orientation. For all large
\(R\), the sum of the edge failure probabilities is less than one. Some
copy of the drawing is thus properly six-coloured, a contradiction.
The standard seven-colour upper bound finishes the proof.

The same argument allows nonnegative edge weights \(w_e\). Under a
hypothetical six-colouring of the plane, the minimum monochromatic weight
over all six-labellings of the finite graph is at most
\(3\sum_e w_e\sqrt{|r_e-1|}\); take \(R\) to infinity after bounding the
expected monochromatic weight. This can use a robust finite obstruction
instead of merely detecting non-six-colourability. The circle/Bessel
representation is the standard one used in
[Oliveira Filho and Vallentin, 2010](https://ir.cwi.nl/pub/17059/17059D.pdf);
the estimate here combines the existing multiplier modulus with a finite
rotated-copy argument. It does not resolve the fixed-direction estimate
above or produce a near-unit witness from a forbidden-interval theorem.

The edge costs can also be bounded **jointly**, since they integrate
against the same \(\nu_R\). For any \(\lambda\in\mathbb R\), any finite
collection \(s_j>0\), and \(\beta_j\ge0\), the same cut-off argument bounds
the six-labelling minimum from above by
\[
 \sup_{\rho\ge0}\left(\sum_e w_e J_0(r_e\rho)
           -\lambda J_0(\rho)+\sum_j\beta_j J_0(s_j\rho)\right).
\]
Indeed \(F_R(1)=0\) and \(F_R(s_j)\ge0\), so the integral of the
expression bounds the sum of weighted agreements from above. In this
variant, arbitrary positive lengths \(r_e\) are allowed. The bound is a
one-variable inequality to certify for a particular finite drawing.

For a simple cancellation example, two unit-weight edges of lengths
\(1-\delta\) and \(1+\delta\), with \(0<\delta\le1/100\), contribute jointly
at most \(3\sqrt\delta\), rather than \(6\sqrt\delta\) in the separate
modulus estimate. Set \(\lambda=2\), and denote the resulting central
second difference of \(J_0\) by \(K(\rho)\). For \(\rho\le10\),
the cosine integral implies \(|J_0''|\le1\), so
\(|K(\rho)|\le100\delta^2\le3\sqrt\delta\). For \(\rho\ge10\), the Bessel
equation \(J_0''=-J_0-J_0'/t\) and the bounds
\(|J_0(t)|\le(4/5)/\sqrt t\), \(|J_0'(t)|\le2/\sqrt t\) at
\(t\ge (1-\delta)\rho\ge 99/10\) imply
\[
 |K(\rho)|\le (11/10)\delta^2\rho^{3/2}.
\]
The amplitude estimate instead gives \(|K(\rho)|\le(33/10)/\sqrt\rho\).
The smaller is no greater than the first bound to the power \(1/4\)
times the second to the power \(3/4\). This is less than
\(3\sqrt\delta\), since \((11/10)(33/10)^3<3^4\).
This only demonstrates the joint estimate; it is not a finite
non-six-colourable witness.

### A size obstruction when the total length error is small

The complete wave and star repair of
[O'Neill, Kirkby, Astra and Fable](https://charlesponeill.com/maths-releases/hadwiger-nelson/)
also bound how small a qualifying witness can be. If a finite graph has
a drawing with \(N\) edges of positive lengths and total length error
\(E=\sum_e|r_e-1|\), then it is six-colourable whenever
\[
          N\,\frac{2036573446989}{5\cdot 10^{17}}+\frac{21}{5}E < 1.
\]
At \(E=0\) this is their Theorem 2 bound. This perturbation estimate
uses their certified complete wave, not a putative proper six-colouring.

For that wave, the six colour sets each consist modulo the period
lattice of one tile, up to reflection or translation and a null set.
The period area is \(3x_E\) and the tile is bounded by a vertical
segment of height \(H=1/2\), the graph of the profile \(r_E\), and
two horizontal segments. The source's profile is symmetric about
\(H/2\), nondecreasing on \([0,H/2]\), is 1-Lipschitz, and has range
in \([0.876497,0.970859]\). For \(|u|\le1\),
\(\sqrt{1+u^2}\le1+(\sqrt2-1)|u|\). Thus its tile perimeter \(P\)
satisfies \(P < 1+(5/12)\,0.189+1.942 < 3.021\).
The colour-change probability under a fixed shift, averaged over
a uniform rotation of that shift, is at most
\(L|v|\) with \(L=2P/(\pi x_E)\): for each colour indicator the
symmetric-difference translation bound integrates
\(|v\cdot n|\) along its polygonal boundary, whose directional
mean is \(2|v|/\pi\), and summing indicators counts each changed
colour twice. In particular \(2L<21/5\), using \(x_E>0.923\)
and \(\pi>3.14\).

Under random rotation and period translation, the expected number
\(X\) of monochromatic edges is therefore at most \(Np_E+LE\),
where \(p_E=2038573446989/(5\cdot10^{17})\) is the source's unit
bound. For each vertex, radially project its neighbours to exact
unit distance while leaving the vertex fixed, solely for comparing
its star statistic. Proposition 25 of the source gives expected
star credit at least \(\beta_E d\) for degree \(d\), with
\(\beta_E=8\cdot10^{-9}\). Coincident projected neighbours are allowed
in this comparison by taking limits of distinct unit directions:
the translation bound gives convergence of the joint finite label
statistics. Changing a neighbour colour changes
\(C_v-L_v\) by at most two, where \(C_v\) counts neighbours equal to
the centre and \(L_v\) indicates that all six colours occur among
the neighbours. Summing the transport loss over both ends of each
edge gives
\(\sum_v\mathbb E(C_v-L_v)\ge2N\beta_E-4LE\).
For a non-six-colourable graph, their purely combinatorial
Lemma 20 and equation (3), with no blank vertices, give
\(1\le\mathbb E X-\tfrac14\sum_v\mathbb E(C_v-L_v)\).
This proves the obstruction.

For example, at the sufficient witness tolerance \(1/(10m^2)\)
above, \(E\le1/(10m)\). A non-six-colourable graph with \(m\ge100\)
exceptional edges at this tolerance would still need over 244,000
total edges. This is a size filter, not a restriction on all
near-unit drawings and not an assertion that a qualifying graph exists.

The [Parts edge-weight obstruction](parts-spectral-obstruction.md) applies this joint test to a concrete interval drawing and certifies that no nonnegative individual edge weights can make it pass.

The [two-exceptional-edge criterion](two-exceptional-edges.md) gives
a different route to a finite witness under circle-rotation hypotheses,
with no near-unit precision requirement.
