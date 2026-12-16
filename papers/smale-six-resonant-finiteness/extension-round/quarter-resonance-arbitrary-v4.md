# Quarter resonance: proof candidate at arbitrary real light scales

**Theorem candidate.** There is \(\eta_0>0\) such that the
rational positive six-body masses
\[
 m=(1,1,1/4,m_4,m_5,m_6),\qquad p=7\ \mathrm{or}\ 31,\qquad
 (\operatorname{ord}_p m_4,\operatorname{ord}_p m_5,
  \operatorname{ord}_p m_6)=(1,6,35)
\]
have finitely many physical planar central configurations up to
orientation-preserving similarity whenever \(0<m_j<\eta_0\)
for \(j=4,5,6\). There is no condition on the real ratios of the
small masses and no symmetry condition. Common positive integral
multiples of the valuation pattern also work. For a concrete
nonempty sequence, choose positive integers \(L,n\) prime to \(p\)
and take \(m_j=Lp^{d_j}/[n(Lp^{d_j}-1)]\) with
\((d_4,d_5,d_6)=(1,6,35)\); fix \(L\) and let \(n\) tend to
infinity. This is only an example, not a restriction in the claim.
The numerical threshold is not evaluated. This is a research draft
with explicit exact computations, not a Lean formalization of the
full result or a solution to arbitrary positive masses.

This version preserves the audited precursor, replaces its higher
p-adic orders by an additional exact site sieve, and removes the
comparability restriction. The attached technical notes contain
the local force derivations and the exact replay.

## 1. Physical curve, arithmetic reduction, and chosen pole

Normalize the multiplier to one, the weighted centre to zero,
and use the rotation slice \(z_{21}=w_{21}=r_{12}\).
Complexify \(z,w,r\) with nonzero signed distances. If the physical
fibre is infinite, a positive-dimensional signed component over
\(\overline{\mathbb Q}\) contains a physical point after complex
base change. It has constant prescribed physical potential:
\[
 U=\sum_{i<j}\frac{m_i m_j}{r_{ij}}=I,\quad
 I=\sum_i m_i z_i w_i,\qquad dU=-\tfrac12 dI.
\]
The two force equations give these exact identities by multiplying
the z rows by \(m_iw_i\) and by differentiating the signed squared
distance equations. Characteristic zero gives constant \(U\) on
the component. Select an algebraic curve on the component; it need
not contain a physical point itself. Some distance on it is
nonconstant because the rotation slice and centre make any
fixed distance vector determine only finitely many points.

The physical upper and lower bounds both apply to this constant,
not to a signed block chosen later. Jensen with
\(A=\sum_{i<j}m_i m_j\) and \(M=\sum_i m_i\) gives
\(U\ge A/M^{1/3}\), tending to \((3/2)^{1/3}>1.1\) as the three
light masses vanish. For the upper bound let \(R=\max_i|q_i|\)
at an actual real normalized configuration. Project onto the
direction of an outermost position and use the centre equation
to obtain a nonpositive projection. Among the projections in
\([R/2,R]\) and the artificial endpoint \(R/2\) there is a gap
of at least \(R/12\). Sum the mass-weighted force equations along
the direction on the group above that gap. Internal terms cancel,
its projections are at least \(R/2\), and all exterior separations
are at least \(R/12\). Positivity lets us divide by the group's
mass and gives \(R^3\le288M\). If each light mass is less than
\(1/4\), then \(M\le3\), \(R<10\), and \(U<300\).

Take the primary order at a place of the normalized projective
curve, and compose it with an extension of the rational \(p\)-adic
order on its residue field \(\overline{\mathbb Q}\). At any place
with a primary zero of a distance or a primary pole of some
\(z_iw_i\), the corrected full-depth certificate forces the fixed
triangle, hence a zero of \(r_{12}\). For the relaxed valuation
profile use quarter-order-relaxation.md: the improved ordinary
ultrametric bound excludes ordinary-only free cycles; an exact
free-auxiliary sieve checks 384 depth-compatible cycles and
rejects each by a site with no allowable partner edge.
The rerun fixed-auxiliary mixed tree filter has 24 two-leaf cells,
all with the same orientation, and no three-leaf cell.
Their coefficient contradiction is in the **prime field**:
a rational unit's residue lies there and the quotient of fixed
masses is a square, whereas \(-1\) is not. One does not treat
\(-1\) as a nonsquare in the algebraic closure. The proof allows
the fixed triangle itself, as must be done at quarter resonance.

Apply this implication at a zero of some nonconstant distance.
It shows that \(r_{12}\) is nonconstant. Select a pole of \(r_{12}\)
on the curve. Now no distance has a zero and every \(z_iw_i\)
is regular there. This uses the implication at the new place;
the old place is not being treated as both a zero and a pole.
From here only primary orders enter the geometric extraction.

## 2. Signed blocks at the primary pole

On a finite cover complex rotation balances the two coordinate
minima to \(-g,-g\), \(g>0\), leaving all distances and all
\(z_iw_i\) unchanged. Denote the corresponding extreme sets by
\(Z,W\), each of size at least two by centring. They are disjoint
by regularity of \(z_iw_i\). All intra-side distances are finite
nonzero and all inter-side distances pole. For a label outside
both sets, having opposite coordinate order at least \(g\) is
equivalent to attachment by finite distances to *every* extreme
of that side; otherwise all those distances pole. Two separate
middle labels cannot attach to the same side. The fixed unit
labels never lie in one finite-distance block.

There are only \((3,3),(2,4),(2,2;2),(3,2;1)\) up to exchange
of the columns; after the semicolon are middle labels. For
each fixed mass vector one obtains the corresponding exact
relations on the primary leading coefficients. Their energies
sum to the original constant over exactly the finite edges.
When proving a small-mass statement, take any hypothetical
sequence with all three lights tending to zero. These block
equations, positive mass conditions and physical energy bounds
are semialgebraic in the extracted complex coefficients and
the masses. After selecting one of finitely many patterns,
transfer to a real closed Puiseux field with three positive
infinitesimal light masses. The p-adic hypothesis has served
its purpose already: it is not assumed on this auxiliary arc.
The three real mass orders are arbitrary positive rationals.
In what follows “limit” is the order-zero residue in this
last real parameter. All masses and signed terms are
real or complex as indicated; sign positivity is used only
where justified.

* In \((3,3)\) each side is a complete signed normalized
  triple. Noncollinear triples have all \(r_{ij}^3=M_{\rm side}\);
  collinear triples obey the uniform scalar position bound
  in quarter-four-side-bounded.md. This gives zero limit with
  at most one fixed mass (including an all-light triple),
  and at most the signed binary modulus with two. The combined
  limit is too small.
* For \((2,2;2)\) the middle force comparisons and exact
  finite-middle-bond possibilities are in
  quarter-middle-balances.md. A two-extreme side with one
  tail has bound \((a+b)c^{2/3}+ab/(a+b)^{1/3}\) (extreme
  masses \(a,b\), tail mass \(c\)), which makes no real
  comparability assumption. Every surviving finite block
  contributing nonzero limiting energy needs a fixed unit
  with the quarter mass, and blocks do not share edges.
  The worst combined bound is \(2(1/4)^{2/3}<1.1\).
* For \((2,4)\), both are complete honest signed blocks.
  Section 3 excludes the complete four-side.
* For \((3,2;1)\), if no tail attaches to the three-side,
  use its honest triple and the two-extreme-with-tail
  bound above. If the unattached middle is a unit and the
  three-side consists solely of lights, a noncollinear
  triple has energy \(O(M_{\rm side}^{5/3})\); the collinear
  bound gives zero as well. If the tail attaches only to
  the three-side, put \(a=\nu z_K<g\) in that side's column.
  Its incoming opposite w-force has order \((g-3a)/2\)
  and a nonzero leading coefficient: cancellation after
  squaring would equate \(m_j^2/Y_j=m_k^2/Y_k\), contradicting
  \(m_jY_j+m_kY_k=0\) and positive masses.
  If \(a>-g/3\) it is uniquely earliest, impossible.
  If \(a<-g/3\) the four-side has both complete force rows
  and Section 3 applies. If \(a=-g/3\), sum mass-weighted
  torque over the three extremes and the tail. The
  tail's \(z_KF_w\) contributes a unique nonzero term in
  order \(2g/3\); cross terms from the extremes have order
  at least \(g\), and \(w_KF_z\) has order at least \(8g/3\).
  This contradicts exact cancellation of internal torques
  and vanishing total external torque on the subset.
  The remaining double attachment is treated in Section 4.

## 3. Honest four side

The opposite binary bound and the physical upper bound on total
energy imply bounded \(U_4=I_4\). Both fixed unit labels cannot
lie in the same block. Thus the four-side has either one fixed
unit or the fixed pair \(1,1/4\), and collinearity is covered
by the scalar bound: in a signed scalar block the distances
are signed scalar differences and the escaping-cluster recurrence
bounds the positions for any positive mass scales.

For a noncollinear honest signed four-side the symmetric
shifted stress annihilates \(1,z,w\), so its rank is at most one.
Rank zero yields \(r_{ij}^3=M_{\rm side}\). Otherwise use
\(r_{ij}^{-3}=M_{\rm side}^{-1}+\alpha_i\alpha_j\), with
\(c_i=m_i\alpha_i\) and all three affine stress sums zero.
Then \(T_j=\sum_i c_i r_{ij}^2\) is independent of \(j\).
All of these equations are on a complete side, not a partial
one.

With two fixed masses use quarter-real-unequal-orders-two-heavy.md
(heavy distance pole, zero, and binary separation) and
quarter-real-unequal-orders-finite-nonbinary.md (nonbinary
separation). These proofs allow unequal real orders. The
complementary binary contributes zero in this two-fixed case,
so the four-side's limit itself is positive real. The
comparable corner's exact phase cancellation and size bound
are in quarter-real-comparable-extension.md: it forces a
real nonbinary ratio \(r^3/M_{\rm side}=1\pm3\sqrt3\), too
small for the physical energy lower bound.

With one fixed mass, the same comparable note handles equal real
orders. In the unequal-order proof in
quarter-real-unequal-orders-one-heavy.md, exact QF_LRA first
checks all 63 nonempty pole supports; just three singleton
supports survive the necessary order conditions. Eighteen
additional exact infeasibility tests fix their corner structure.
Two nonpole labels have strictly dominant opposite leading
stress and must share an isotropic corner relative to the
unique pole. Their shrinking distance metric ties imply that
the leading square of the pole has **negative real cube**
after using the exact pole multiplier products. Thus the
four-side limiting energy (which has one surviving inertia
term) is on one of three rays of argument
\(\pi/3,\pi,5\pi/3\). Its distance from the real physical
total \(>1.1\) exceeds the remaining binary contribution
\(<1/4\). This last exclusion is a leading coefficient
identity, not a claim that a tropical SAT solution lifts.

## 4. The last double attachment

The middle label is not a unit mass, because it has finite
distance to every extreme. There is one fixed unit on each
side. The torque of the three-side plus the middle has no
contribution at the initial cross order from the middle:
its position orders are at least \(g\), and its net exterior
force in either column is also of order at least \(g\)
(the w statement uses its original force equation).
The cross-extreme torque at order \(g\) gives
\[
 \sum_{i\in Z} m_i X_i^{-1/2}
   \bigl(\sigma_i+\mathrm i (M_{W,2}/M_{W,1})^{3/2}\tau_i\bigr)=0 ,
 \qquad \sigma_i,\tau_i\in\{\pm1\}.
\]
Here \(X_i\) are the z coefficients of the three extremes
and \(M_{W,1}\) is the opposite unit. The formula uses the
weighted w-centre of the opposite pair. Its factors are
units for all positive real small-mass scales.

Normalize the unit x-coordinate to one and take the middle x
coordinate zero. When there is just one fixed extreme, the
weighted x-centre and torque force the other two x-orders to be
\(-d_B,2d_C\), with \(d_B,d_C>0\) the corresponding real mass
orders. With two fixed extremes the second heavy x-coordinate
tends to \(1/16\) or \(-4\); the sole extreme light has x-order
\(-d_L\) or \(2d_L\) respectively. The four partial systems in
quarter-double-arbitrary-real-scales.md use the complete x
equations, only **differences** of the extreme w equations
and the exact partial \(I=U\) identity from the x equations.
No missing middle w-equation is supplied. Each of the four
exact linear-rational infeasibility queries excludes all
orders outside the already-explicit small energy cases.
The largest possible combined limiting modulus is still
\(2(1/4)^{2/3}<1.1\). This eliminates the last pole and proves
the candidate by contradiction, subject to independent review
of the derivations and computational interfaces.

## Scope and reproducibility

The arithmetic restriction is still real mathematical input.
The older explicitly constructed generic polynomial \(F\) of
[Tomar, §7.3 and §8](https://hexagonmath.org/pdf/2611.00377v1#page=27)
vanishes on the entire fixed-quarter slice by the explicit
projective witness in verified-prior-art files. This does not
claim that every other published sufficient condition misses
every point. In particular Xia's classical sequentially
separated small-mass regime can overlap the result here.
The small-mass literature comparison is separate.

The supporting files distinguish the previously reproduced
integer depth trees, the new arithmetic site sieve, the
equal-order geometric notes, the new exact linear-rational
inequality queries at arbitrary real scales, and the remaining
hand coefficient arguments. No machine formalization of the
whole six-body theorem is asserted.
