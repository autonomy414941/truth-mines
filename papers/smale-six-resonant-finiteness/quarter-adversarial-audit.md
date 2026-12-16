# Adversarial audit: quarter-mass physical finiteness candidate

Scope: logical implications not checked by the finite depth/tropical
enumerations. No new search counts and no claim that the theorem is
formalized or independently refereed. The main manuscript remains a
candidate. One documentary coverage omission was found and resolved
below, without changing the theorem's hypotheses.

## 1. Curve, two valuations, and the second place

Fix one rational positive mass vector satisfying the stated arithmetic
and real conditions. Work first over the algebraically closed constant
field \(K=\overline{\mathbb Q}\), using the rational rotation slice and
inverting the signed distances. Base change of each irreducible
component to \(\mathbb C\) is still irreducible; no new irreducible
components are needed. Infinitely many positive physical points imply
one positive-dimensional algebraic component whose complexification
contains a physical point. In the function field of this component,
\[
 U=\sum_{i<j}m_i m_j/r_{ij}
   =\sum_i m_i z_iw_i=I,\qquad
 dU=-\tfrac12\sum_i m_i(w_i\,dz_i+z_i\,dw_i)
    =-\tfrac12dI .
\]
The first identity follows by summing the \(z\)-force equations
times \(m_iw_i\). The differential identity follows by differentiating
the squares \(r_{ij}^2=z_{ij}w_{ij}\) and summing the actual
\(z,w\) force equations. In characteristic zero a finitely generated
field over algebraically closed \(K\) has no nonconstant elements
annihilated by the universal \(K\)-derivation. Thus \(U\in K\) is
constant, not merely at a sequence of points. It agrees with the
value at the physical point. Choose any algebraic curve over \(K\)
inside this component. The curve need not itself contain a physical
point. Each distance is a rational function on its normalized
projective completion; not all are constant because the rotation
slice and centre make a fixed distance vector have finite fibre
(subtract the squared distances to the two distinct anchor bodies).
This argument uses neither reality nor sign on the curve.

At a closed place \(P\), the primary valuation \(\operatorname{ord}_P\)
has residue field \(K\). For a local parameter \(s\), compose it with
any extension \(\widetilde v_p\) of the rational \(p\)-adic valuation
to \(K\): for \(f\ne0\) the ordered pair is
\[
 (\operatorname{ord}_P f,
   \widetilde v_p((s^{-\operatorname{ord}_P f}f)(P))).
\]
Its order is lexicographic; a strict comparison may be in the second
coordinate only. This is the input to the corrected full-depth
certificate. Masses have primary value zero. Although the final
residue field contains \(\overline{\mathbb F}_p\), the residue of
any rational \(p\)-adic unit is in \(\mathbb F_p\). In the final
two-leaf exclusion the *product* of the two mass ratios is such a
rational unit. Consequently the nonsquare \(-1\) is tested in the
prime field, not incorrectly treated as a nonsquare over its
algebraic closure. A change of \(s\) changes secondary depths by
the same shift on a fixed primary layer; it does not change the
composition or its actual order comparisons.

Apply the conditional certificate at any place with a primary
distance zero or a primary pole in some \(z_iw_i\). The maximal
\(U_e\) then has positive primary pole order and the selected
ordinary graph must contain the fixed three edges at that order;
the mixed case is excluded only conditional on absence of this
triangle, as required. Therefore every such place forces \(r_{12}=0\).
At a zero of some nonconstant distance this makes \(r_{12}\)
nonconstant. At a (different) pole of \(r_{12}\), the same
implication rules out every distance zero and every pole of
\(z_iw_i\). At this latter place the remaining argument is entirely
at **primary** order. On a finite cover an algebraic complex
rotation balances the minima to \(-g,-g\), \(g>0\).
It leaves both all distances and each \(z_iw_i\) unchanged.
The rotation need not preserve the old rotation slice; the slice
has already served its purpose. The \(p\)-adic coefficient order
is not reapplied to these rotated coordinates.

The third order in the proof is the positive real small-mass
parameter \(\epsilon\), after primary leading coefficients have
been extracted separately for each fixed mass vector. The
resulting block relations are a finite family of polynomial or
semialgebraic conditions in the masses, real and imaginary
coordinates and signed distances (use reciprocal variables and
square-root variables with the indicated real sign where needed).
The original \(p\)-adic requirement is deliberately *dropped*
at this point. If a bad sequence with arbitrarily small
\(\epsilon\) exists, this weaker finite system has solutions
with arbitrarily small \(\epsilon\); pick a finite discrete
branch and transfer that statement to a real closed Puiseux
field. There is no claim that \(p\)-adic orders transfer to a
real closed field. Positivity and the physical lower and upper
bounds transfer as conditions on the **total** potential,
not on an arbitrary signed side.

## 2. Honest four-body side: coverage and critical subcases

For any genuinely complete noncollinear four-body signed block,
the mass-weighted symmetric shifted Laplacian annihilates
\(1,z,w\), independent vectors. Rank at most one gives
\(\alpha_i\alpha_j=r_{ij}^{-3}-1/M\) after adjoining a square
root. Rank zero directly has \(r_{ij}^3=M\) throughout.
The full affine stress sums, equality of the four \(T_j\)'s,
\(U=I\), and the pair-square inertia identity are all derived
from the complete block. Neither the rank-one identity nor
the centre-zero equation in a missing coordinate is used on
a partial block. Exactly zero multipliers are treated as
absent terms (exponent \(-\infty\)), not by subtracting
infinities. In the sole binary branch where a heavy exponent
can be \(-\infty\), an unbounded light can only pole to the
other heavy and is covered by the existing case \(A_4=-h\).

With two fixed heavy labels, the heavy distance has four
exhaustive possibilities: a pole, a zero, a nonzero finite
binary value, or a nonzero finite nonbinary value. At a pole
or a zero, using bounded inertia to seek a compensating pole
is legitimate: every nonpole weighted difference except the
heavy-heavy term has positive light weight. Potentially
compensating poles require \(A_i+A_j=0\). The larger light
has \(L\ge h+1\) by stress (or by the nonzero-energy hypothesis
in the h=0 low-light exception). If both lights attain a
competing top exponent, their pair sums with the heavies are
positive and they cannot supply a new pole; otherwise the
remaining light has one of the listed opposite exponents.
The h=0 simultaneous double pole must use both edges to the
same light and the exact leading inertia coefficients are
\(ab-ab-ab\), not zero.

For finite heavy separation the heavy separation itself gives
a unit two-column gauge, even if some light positions are
unbounded. Finite nonbinary has heavy exponents \(h,-h\).
Low-light \(h=0,L<1\) forces two unbounded lights in opposite
columns: in any bounded column the two leading heavy
coefficients alone cannot satisfy affine stress in that
nonisotropic heavy gauge. Each escaping light can have a
pole to only one heavy because the two leading heavy
multipliers are distinct. In the high-light case the top
light has shrinking distances to both heavies and must be
bounded at an isotropic corner. If the other light has a
coordinate pole, its opposite coordinate matches the first
light's corner, and the remaining affine stress contradiction
applies. In the one nontrivial unbounded direction the three
orders for \(z_3-z_1,z_4-z_1,z_4-z_3\) force
\(\nu(w_4)=-2/3\); the allegedly needed cancelling term then
trails by \(1/3\). Thus only the justified bounded corner uses
the unequal real leading light ratio assumption.

For the binary unbounded case \(A_1=h>0,A_2=-k<-h\),
a pole to the heavier-exponent label or the other label gives
\(A_4=-h\) or \(k\) respectively, covering all light coordinate
poles in a unit heavy gauge. The \(k<h+1\) case compares two
independent formulas for \(x=\nu z_4<0\):
\(x=k-h-1\) from affine stress and
\(x=\tfrac23(k-h-1)\) from distance differences. The delicate
\(k=h+1\) case forces two poles to the same heavy, equal leading
multipliers, opposite mass-weighted leading large coordinates,
and equal leading small offsets. Their order is
\(x=-(2h+1)/3\). For \(h<1\) both light pole contributions to
inertia vanish; \(h=1\) gives cancellation at exactly order
zero by the affine large-column stress; for \(h>1\) the two
dominant potential terms have the same leading distance-cube.
A cube root of unity cannot be a negative real number, so
positive leading mass coefficients prevent cancellation. This
checks the needed coefficient assertions rather than inferring
them from a valuation equality alone.

With exactly one fixed heavy the largest light exponent is
unique, tied twice, or tied three times. The unique top has
\(H=L-1\), then \(L=2,H=1\) follows from bounded nonzero
potential. The twice-tied case has only the heavy--top,
tail--top, or heavy--tail pole types listed in the notes;
they exhaust all pair sums zero because \(L>0,X<L,H\le L-1\).
In the heavy--tail-only subcase with \(\delta=L-H>3\),
the text's \(L=3,H<0\) also uses \(X=-H<L\), hence
\(-3<H<0\), in the row comparison. In the three-way tie the
last cancellation is the exact identity for \(\alpha_1T_1\)
in the completion note, not a deduction from counting terms
with order zero. The collinear limit is separate and covers
zero as well as one or two fixed positive masses by the
uniform scalar position bound.

## 3. Mass placement and energy accounting

At the chosen primary pole each extreme set has size at least
two by exact centre, and they are disjoint by the regularity
of \(z_iw_i\). The only unordered possibilities are
\((3,3),(2,4),(2,2;2),(3,2;1)\), with the semicolon indicating
middle labels. All within-side distances are finite and nonzero.
A middle label either attaches to every extreme label of a
given side or to none, by its opposite-column order and absence
of distance zeros. Two middle labels cannot attach to the same
side. The two fixed unit labels can never be in the same
finite-distance block. Every pair appears in exactly one
finite block, if it survives at all; in double attachment the
sides share the middle vertex but no edge, so its mass is not
double-counted in the potential.

* In \((3,3)\) each side contains one unit mass. At most one
  contains the quarter mass.
* In \((2,4)\), or the honest augmented \((3+1,2)\) case,
  each side contains one unit mass, since the two blocks cover
  all labels and would otherwise contain the unit-unit edge.
  The four-body bound only needs one fixed mass or the fixed
  pair \(1,1/4\). If the four-body side holds that pair, the
  opposite binary contribution tends to zero. Otherwise the
  four-body contribution tends to zero and the opposite binary
  may hold the fixed pair.
* In \((2,2;2)\) the two augmented sides and possible middle
  bond may share vertices but no edge. A nonzero limiting
  contribution needs a finite block with the quarter label
  and one of the units, never both units. At most two such
  blocks can contribute. This way of counting includes a
  middle unit or quarter mass and does not require a block
  decomposition into disjoint sets of labels.
* **Documentary omission in the no-attachment-on-three-side
  case of \((3,2;1)\):** when the lone middle unit mass is
  unattached, the three-extreme side can contain *only light*
  masses. This is not an extra four-body case. A noncollinear
  honest normalized triple always has \(r_{ij}^3=M_{\rm side}\)
  by the two-coordinate Laplacian argument. For an all-light
  triple this gives \(|U|\le
  (\sum_{i<j}m_i m_j)/M_{\rm side}^{1/3}=O(\epsilon^{5/3})\).
  The collinear case follows from the scalar position bound
  and \(I=\sum m_ix_i^2\to0\). Insert this observation in the
  triple lemma or after case 4 in the main draft.
* In double attachment the lone middle is not a unit label,
  since it has finite distances to every extreme. There is
  one unit on each side. The quarter label is respectively
  the middle, on the two-side, or on the three-side; these
  correspond exactly to the fixed-tail one-heavy model, the
  light-tail one-heavy model, and the two two-heavy models.
  If the quarter is the middle each side can have energy of
  modulus at most \((1/4)^{2/3}\). If it belongs to one
  side only, the other side's limit is zero. In the partial
  four-body side \(U=I\) follows by multiplying the **complete**
  x rows by \(m_i y_i\) and summing, including the tail x
  row. The weighted x-centre makes translation in y harmless.
  No missing tail y row is used for this identity.

The physical upper bound needed to infer bounded signed-side
energy follows by sum of the mass-weighted physical equations
on an escaping cluster, *before* examining the complex pole.
The lower bound is a separate Jensen step on positive distances.
In the real light limit it is \((3/2)^{1/3}>1.1\); the four-side
nonbinary upper bound and the worst two partial-side estimates
are strictly below 1.1. These gaps are on the total potential
after summing finite edges, not bounds imposed a priori on
individual signed configurations.

No further unhandled valuation branch or mass placement was
found in this pass. This check record is not a replacement for
a separate line-by-line external mathematical review. In
particular the full-depth graph-to-site reduction and the
geometric extraction of the partial block remain the
principal dependencies not established by the arithmetic
enumerations themselves.
