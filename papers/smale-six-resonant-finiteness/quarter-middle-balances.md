# Quarter-mass resonance: explicit middle-body balances

This continues resonant-quarter-obstruction.md for
\(m=(1,1,1/4,p u,p^{12}v,p^{144}w)\), \(p=7\) or \(31\).
Use sufficiently small real light masses; the estimates below do not require
comparability or distinct light ratios.
This is a physical-component exclusion, not a claim about arbitrary
signed curves. At a pole of the fixed unit-unit distance \(r_{12}\),
the full-depth certificate gives no zeros of any distance and no
poles of \(z_iw_i\). The orders below are the primary values. After
balancing with a complex rotation, the two minimum coordinate
orders are \(-g<0\). Use their disjoint attaining sets \(Z,W\),
each of size at least two. The potential equals its positive
constant on any signed component containing physical points,
by \(U=I,\ \mathrm dU=-\frac12\mathrm dI\). It has the same
limit at the pole: each reciprocal distance either stays finite
nonzero or tends to zero. Jensen is used only at a physical
point, giving \(U\ge A/M^{1/3}\to 1.5/(2.25)^{1/3}\).

For a middle label \(i\) write \(a_i=\operatorname{ord}z_i\),
\(b_i=\operatorname{ord}w_i\). It attaches to \(Z\) exactly when
\(b_i\ge g\), and to \(W\) exactly when \(a_i\ge g\).
In either case all of its distances to that extreme set are finite
and nonzero, by the absence of zeros; otherwise they have poles.
Each side can have at most one attached middle label, since two
with the relevant coordinate orders at least \(g\), and with
the opposite coordinates strictly after \(-g\), would have a
zero distance between them.

## A finite bond between two middle labels

Suppose \(|Z|=|W|=2\), with two middle labels \(K,L\), and that
their distance tends to a nonzero signed value \(R\). Set
\[
 \alpha=\operatorname{ord}(z_K-z_L),\quad
 \beta=\operatorname{ord}(w_K-w_L)=-\alpha,\qquad
 -g<\alpha,\beta<g .
\]
The strict bounds follow because both body coordinates have orders
strictly greater than \(-g\) in both columns. Below, force orders
refer to individual weighted terms (all masses have primary
order zero). If middle \(i\) is unattached to \(Z\) then for every
\(j\in Z\) the z-force has order \((g-3b_i)/2\), while
the w-force has order strictly greater than \(b_i\):
indeed the coordinate differences have orders \(-g,b_i\) and
the distance order is \((b_i-g)/2<0\). Swap columns and
\(Z,W\) for the complementary rule. If \(i\) attaches to \(W\),
each z-force from \(W\) has order at least \(g\), since its
z-difference does and the distance is finite; similarly for
w-force from \(Z\) when \(i\) attaches to \(Z\).

* **Two attached labels.** They cannot attach to the same side.
  If \(K\) attaches to \(Z\), \(L\) to \(W\), necessarily
  \(a_K=\alpha\), \(b_L=\beta\), and \(a_L\ge g,b_K\ge g\).
  At \(L\) the z-force from \(Z\) has order
  \((g-3\beta)/2>\alpha\), the z-force from \(W\) has
  order at least \(g>\alpha\), and the left side \(z_L\)
  also has order at least \(g\). The sole surviving z-force
  of order \(\alpha\) from the finite bond is impossible.
* **One attached label.** Suppose \(K\) attaches to \(Z\),
  while \(L\) attaches to neither side. Then \(\beta=b_L\)
  because \(b_K\ge g>\beta\). In the z-equation of \(L\),
  forces from \(Z\) have order \((g-3\beta)/2>\alpha\),
  from \(W\) strictly after \(a_L\), and the bond order is
  \(\alpha\). Therefore \(a_L=\alpha\): a strict inequality
  in either direction gives a unique least term. In the
  w-equation of \(L\), forces from \(Z\) are strictly after
  \(\beta=b_L\), and from \(W\) have order
  \((g-3a_L)/2>\beta\). Since \(b_K>\beta\), the leading
  equation is \(w_L=m_K w_L/R^3\), giving \(R^3=m_K\).
  This covers also attachment of \(K\) to both sides.
* **Neither attached.** In either coordinate the smaller of the
  two individual orders must equal the respective difference
  order. For example, if \(a_K=a_L<\alpha\), choose one with
  \(b_i\le\beta\); this is possible by ultrametricity. Its
  z-equation has left order \(a_i\), whereas the forces from
  \(Z\) have order \(>\alpha\), from \(W\) order \(>a_i\),
  and from its bond order \(\alpha\), a contradiction.
  Now if both middle \(b_i=\beta\), both z-equations are
  clean at order \(\alpha\), and their difference gives
  \(R^3=m_K+m_L\). If both \(a_i=\alpha\), use w instead.
  Otherwise, each coordinate has exactly one leading zero.
  The zeros cannot be on opposite labels: the label with
  z leading zero but nonzero w solves the corresponding
  z-equation with no exterior force at that order, a
  contradiction. So the same label \(K\), say, has both
  leading coordinates zero, and the clean equations of \(L\)
  give \(R^3=m_K\).

In particular the middle bond is not an uncontrolled energy term
in the \(2+2+2\) case. Its potential contribution tends to zero
if a light label is involved. Otherwise its pair is \((1,1/4)\)
and its limiting modulus is at most \((1/4)^{2/3}\), since the
unit-unit distance has a pole.

## Two extreme labels plus one attached tail

Let an extreme set consist of two labels with masses \(a,b\),
and let it have one attached middle label of mass \(c\).
Use the coordinate with order \(-g\) on the extreme set to
write its leading coordinates as \(x_1,x_2\ne0\), \(x_3=0\).
Their leading centre relation is \(a x_1+b x_2=0\), since they
are the only two labels attaining that order. In the tail's
corresponding coordinate force equation, only the two extreme
labels contribute at order \(-g\): every other body has strictly
later corresponding coordinate, and no inverse distance has a
pole. This gives \(r_{13}^3=r_{23}^3\) for the signed finite
limits. In the extreme labels' order \(-g\) equations all
external forces are later (inverse distances to external
vertices vanish). Thus set \(r_{13}=D\), \(r_{23}=\theta D\),
\(r_{12}=Q D\), with \(\theta^3=1\). The metric equations and
\(a x_1+b x_2=0\) give
\[
 Q^2=\frac{(a+b)(a+b\theta^2)}{ab},\qquad
 D^3=c+\frac{a+b}{Q^3},\qquad
 U_{\rm tail}=\frac{ab/Q+ac+bc/\theta}{D}.
\]
These statements need not use the tail's equation in the
other coordinate. In particular one is not treating a coupled
middle label as a self-contained three-body CC.

If there is no attached label, the same leading-coordinate
difference gives just \(r_{12}^3=a+b\), with binary energy
\(ab/r_{12}\). With a tail, the potential formula simplifies:
since \(ab/Q=(a+b)(a+b\theta^2)/Q^3\),
\[
 U_{\rm tail}=(a+b\theta^2)D^2,\qquad
 |U_{\rm tail}|\le (a+b)c^{2/3}+\frac{ab}{(a+b)^{1/3}}.
\]
This follows by the concavity bound
\((u+v)^{2/3}\le u^{2/3}+v^{2/3}\) and the formula for
\(|Q|^2\). It does not bound a denominator away from zero:
any small \(D\) has already cancelled from the energy.
Hence the limiting contribution is zero with at most
one fixed mass, and it is bounded by \((1/4)^{2/3}\)
whenever it involves a fixed unit and the quarter mass.
The two unit masses are not in one finite-distance block.

## Consequences and concrete blocker

For \(|Z|=|W|=2\), all finite distances lie within the two
extreme sets augmented by their possible attached tail,
or in the middle bond if it is finite. Any two of these
three blocks intersect in at most one label. Every block
that can contribute nonzero limiting energy must contain
the quarter mass and one unit mass; each such pair occurs
in at most one block. Hence the limiting potential has
modulus at most \(2(1/4)^{2/3}\), strictly below the
physical lower bound. This eliminates the **entire 2+2+2
primary support** for sufficiently small real light boxes.

If the primary extreme sizes are \(3,2\), a lone middle
which is unattached, or attaches only to the two-body side,
is similarly excluded. The three-body side without a tail
then gives an honest normalized signed three-body limit as
in resonant-quarter-obstruction.md. Indeed all interactions
from the middle and opposite set have later force order in
both components of each three-body extreme label. Its
limiting potential is a binary contribution or zero, and
the two-body side's possible tail is covered by the formula
above. The finite-distance blocks are disjoint and again
their combined energy violates the lower bound.

The still-open cases require a bound on a **four-label side**:
a 2+4 extreme split with an honest signed four-body energy,
or a 2+3+1 split with the middle attaching to the three-body
side and possibly to both sides. The two-extreme plus tail
formulas do not apply to the latter four-label side. No
energy bound for those signed four-body or partial balances
is supplied here. The full quarter resonance remains open.
