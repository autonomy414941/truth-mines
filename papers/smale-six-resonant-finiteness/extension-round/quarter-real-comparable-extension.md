# Quarter-mass family: any bounded light-mass comparison ratio

This extension depends on the audited six-body candidate; it is not
a new verification of all preceding geometric reductions. Fix any
real \(C>1\). Replace its three disjoint boxes by
\[
   0<\min(m_4,m_5,m_6)\le \max(m_4,m_5,m_6)
       \le C\min(m_4,m_5,m_6).
\]
Then for sufficiently small \(\max(m_4,m_5,m_6)\), with the same
fixed heavy masses and the same arithmetic filter (or any certified
replacement), the same proof excludes infinite physical fibres.
The smallness threshold may depend on \(C\). The condition permits
equal leading real ratios, not equal actual rational masses with
distinct prescribed orders. No uniform smallness threshold as
\(C\to\infty\) is claimed.

All Puiseux transitions may use \(\epsilon=\min_i m_i\) for the three
lights. They now have real orders all equal to one, with positive
leading masses, but their leading masses need not be distinct.
Use the scalar boundedness proof for every collinear block, including
the three-body case with one or no fixed mass; it has no comparable
ratio or non-equal-leading-mass hypothesis. The old separate formula
for the collinear triple near an equal-leading-light limit is not
needed. The finite middle bond, two-extreme-plus-tail formula,
one-sided torque, double attachment and honest-four binary/zero/pole
branches use only order one and positive leading masses. The sole
old reliance on unequal leading masses and numerical ratio bounds
was the finite nonbinary bounded corner of the honest four side.

## 1. The high-heavy multiplier cannot occur even at equal light ratios

Use the notation of quarter-four-side-bounded.md: \(h\ge0\) is the
larger heavy multiplier exponent (the other is \(-h\)), and both
light multiplier exponents are \(L>h+1\) at the surviving corner.
In the heavy gauge, the two light labels approach
\((z_1,w_2)\). Each \(w_i-w_2\), \(i=3,4\), has Puiseux order
\(q=2(L-h)/3\). On the other hand, the exact affine stress relation
relative to light label 4 gives
\[
 c_3(w_3-w_4)=-c_1(w_1-w_4)-c_2(w_2-w_4).
\]
The first term on the right has order \(-h\); the second has order
\(h+q>-h\). Since \(c_3\) has order \(1-L\), the left-hand distance
has order \(L-1-h\). Subtracting the two \(w_i-w_2\)'s gives an
ultrametric lower bound of \(q\), so \(L-h\ge3\).
The exact three cases from the z-column stress relation and metric
tie are \(L>2h\Rightarrow L=3\), \(L<2h\Rightarrow L-h=3/2\),
and \(L=2h\Rightarrow L\le3\). For \(h>0\) they all contradict
\(L-h\ge3\). Hence \(h=0,L=3\), without any cancellation argument
using unequal light coefficients.

## 2. No finite-ratio size bound is needed in the last corner

Let \(a,b\) be the fixed heavy pair in the four-side. Its complementary
binary contains only one fixed mass, so its energy tends to zero.
Consequently \(U_{4,0}\) is the limiting positive real physical
energy of the entire curve and satisfies \(U_{4,0}^3\ge 3/2\).
The pair-square inertia identity in the bounded heavy gauge gives
\[
 U_{4,0}=\frac{ab}{a+b}\,r^2,\qquad
 R=\frac{r^3}{a+b}\in\mathbb R.
\]
Indeed \(r^2>0\) forces \(r\) real, whichever signed branch occurs.

For \(\delta=v/u>0\) the ratio of the limiting coefficients of the
two light masses, put \(x=\delta^{2/3}\). The corner's exact equation
from the bounded-four proof reads
\[
 (1-R)^2=-\delta^{-2}\big[(1-x\zeta)(1-x\eta)\big]^3,
   \qquad \zeta^3=\eta^3=1.
\]
The right side must be a positive real number in the nonbinary case.
If both roots equal 1 or the roots are a nonreal conjugate pair,
the product inside the brackets is nonnegative real; this does
not give a positive right side. If the two roots coincide and
are nonreal, write \(D=(1-x\zeta)^3\). Then
\[
 \Re D=(1-x)(1+\tfrac52x+x^2),\qquad
 \Im D=\mp\tfrac{3\sqrt3}{2}(x+x^2).
\]
The square \(D^2\) can be negative real only when \(x=1\).
If one of the two roots is 1 and the other is nonreal, the
same displayed imaginary part multiplied by \((1-x)^3\)
precludes reality for \(x\ne1\); for \(x=1\) the product is zero.
Thus only the coincident nonreal phases with \(\delta=1\) can give
a real nonbinary \(R\), and then \(R=1\pm3\sqrt3\).
Since \(a,b=1,1/4\) in either order,
\[
  |U_{4,0}|^3=\frac1{80}|R|^2
     \le\frac{28+6\sqrt3}{80}<\frac32 .
\]
The strict contradiction uses the true physical constant at the
parent component, not arbitrary signed energy positivity.

These replacements cover all the original real branches for every
fixed bounded comparison ratio \(C\). A putative sequence escaping
this conclusion has, after semialgebraic transfer, all light
orders one, exactly as before. If no comparison ratio is bounded,
one must admit distinct light Puiseux orders; the previous
honest-four binary/collapse and partial attachment slope tables
cannot simply be reused. The notes of the next section isolate
one of those genuinely different geometric cases.
