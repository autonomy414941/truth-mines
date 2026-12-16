# Additional unbounded four-body support exclusions

This is a separate research note complementing quarter-four-side-bounded.md.
It proves the exclusions below for *honest* normalized signed four-body
blocks. It does not settle the original six-body quarter resonance,
nor does it use a physical-energy inequality on signed blocks.

Use Puiseux order in the real light scale \(\epsilon\), as in the
companion note; fixed masses have order zero, light masses order one.
The potential \(U=I\) is assumed bounded. Let
\[
 r_{ij}^{-3}=M^{-1}+\alpha_i\alpha_j,\qquad
 c_i=m_i\alpha_i,\qquad A_i=-\operatorname{ord}\alpha_i.
\]
These equations hold for noncollinear honest signed blocks by the
rank-one stress derivation in the companion note. Thus
\[
 \sum c_i=\sum c_i z_i=\sum c_i w_i=0,\qquad
 T_j=\sum_i c_i r_{ij}^2\quad\hbox{is independent of }j.
\]
The last identity follows by expanding differences, with \(r_{jj}=0\).
Write \(x_{ij}=\operatorname{ord}(r_{ij}^2)\).
If \(A_i+A_j>0\) then \(x_{ij}=2(A_i+A_j)/3\);
if \(A_i+A_j<0\) then \(x_{ij}=0\). A pole requires
\(A_i+A_j=0\) and leading \(\alpha_i\alpha_j=-1/M_0\).
When a multiplier is identically zero, its \(A_i\) is \(-\infty\);
it then has no pole edge. The inertia identity is
\(I=M^{-1}\sum_{i<j}m_i m_j r_{ij}^2\).

## Two fixed heavy masses: their distance cannot have a pole with nonzero limiting energy

Label the fixed masses 1,2, and the lights 3,4. Suppose
\(x=x_{12}<0\). Then \(A_1=h\ge0\), \(A_2=-h\) after
interchanging heavies. The weighted stress centre forces
a light exponent \(L\ge h+1\) if \(h>0\). If $h=0$ and both lights have exponent below one, all potential
terms tend to zero: the heavy pair has a pole, light-heavy inverse distances have order greater than $-1/3$,
and light-light inverse distances have order greater than $-2/3$. In both cases the light
weights make the terms vanish. For nonzero limiting energy again
$L\ge h+1$.

If \(L>h+1\), both lights have that largest exponent, hence
there is no other pole to balance the heavy pole in \(I\).
Likewise if both have exponent \(h+1\). Hence \(A_3=h+1\)
and \(A_4<h+1\). A second pole (needed by \(I\)) may occur
only in the following cases. Values used in comparing rows
include \(\operatorname{ord}c=(-h,h,-h,1-A_4)\).

* **\(h>0,\ A_4=h\)**. Only \(24\) can be the second pole;
  inertia gives \(x_{24}=x-1\). Row \(T_3\) has unique least
  term \(c_1r_{13}^2\) of order \((h+2)/3\).
  In \(T_4\) the nonpole minimum is \(h/3\), from \(c_1r_{14}^2\);
  equality with \(T_3\) forces the pole term \(c_2r_{24}^2\)
  to cancel it, giving \(h+x-1=h/3\).
  Then in \(T_1\) the unique least term is \(c_3r_{13}^2\),
  at the same order as the least term of \(T_3\).
  Equality would require \(c_3/c_1\) to lead with \(+1\);
  the stress centre makes it \(-1\).
* **\(h>0,\ A_4=-h\)**. Only \(14\) can be the second pole.
  \(T_2\) has a unique term \(c_1r_{12}^2\) of order \(x-h<0\);
  every term of \(T_3\) has positive order, impossible.
* **\(A_4=-h-1\)**. Only \(34\) can be the second pole.
  Inertia gives \(x_{34}=x-2\). Then \(T_2\) and \(T_4\)
  have distinct unique leading orders \(x-h\) and \(x-h-2\).
* **\(h=0,\ A_4=0\)**. Here \(T_3\) has strictly positive
  order. To cancel their terms involving the heavy pole,
  \(T_1,T_2\) require both \(14,24\) to be poles, of order \(x-1\).
  All three pole relations imply that \(\alpha_1,\alpha_2,\alpha_4\)
  have the same leading coefficients. With fixed masses \(a,b\),
  the row cancellations give
  \(m_4r_{14}^2\sim-b r_{12}^2,\,
    m_4r_{24}^2\sim-a r_{12}^2\).
  In the inertia sum the coefficient relative to \(r_{12}^2\)
  is \(ab-ab-ab=-ab\ne0\), contradicting bounded inertia.

This exhausts the heavy pole alternatives.

## Two fixed heavy masses: their distance cannot collapse with nonzero limiting energy

Suppose \(A_1=h\ge k=A_2\) and \(h+k>0\), so \(r_{12}\to0\).
If \(h=k\), having \(\max(A_3,A_4)\le h+1\) would make the
heavy-heavy potential term uniquely least and divergent:
all heavy-light terms are at least \(2/3\) orders later,
and the light-light term at least \(4/3\) later. Otherwise
the two lights must share an exponent above \(h+1\) by the
stress centre. All pair sums are then positive, all distances
tend to zero, and \(I\to0\).

Now let \(h>k>-h\). At least one light, say 3, has exponent
\(L\ge h+1\). If there is any pole, its other endpoint must
be light 4, with \(A_4=-h,-k\) or \(-L\). This is because
\(L+k>1\) and \(L+h>0\). These exponents for 4 are all
below \(h+1\), so \(L=h+1\) by the stress centre.
In each case only one pole can occur; a finite nonzero
limiting inertia requires its square order to be \(-1\)
for a heavy-light pole or \(-2\) for a light-light pole.
The row contradictions at those orders are:

* **\(A_4=-h,\ x_{14}=-1\)**. \(T_2\) has unique least
  term of order \((-h+2k)/3\). The three terms of \(T_1\)
  have orders \(h,(2h-k)/3,(h+2)/3\), all strictly later.
* **\(A_4=-k,\ x_{24}=-1\)**. \(T_2\) again has unique
  least order \((-h+2k)/3\) (the pole term has order \(k\)).
  All terms of \(T_1\) are later: \((2h-k)/3,(h+2)/3,
  (3+2h+k)/3\).
* **\(A_4=-h-1,\ x_{34}=-2\)**. \(T_4\) has unique
  least order \(-h-2\), whereas every term of \(T_1\)
  is strictly later.

Without such a relevant pole, all weighted inertia terms
vanish in the limit. This proves the claimed exclusion.

## Two fixed heavy masses: finite nonbinary separation

Suppose \(r_{12,0}\ne0\) is finite and
\(r_{12,0}^{-3}\ne1/(a+b)\). Then \(A_1=h,A_2=-h\)
after swapping heavies, with \(\alpha_1\alpha_2\) having
nonzero finite limit. Set heavy 1 at the origin temporarily
by translation and normalize its separation from heavy 2
in both coordinates. The latter's two coordinates are units.
The shift does not affect the affine stress relations or distances.

For \(h>0\) stress centring gives a light exponent \(L\ge h+1\).
For \(h=0\) first suppose \(L<1\). Then all potential terms
involving light masses vanish, so the limiting \(U\) is just
\(ab/r_{12,0}\). The heavy stress coefficients lead with opposite
sign and equal magnitude after mass weighting; in particular the
heavy multipliers have distinct leading coefficients, with ratio
\(-a/b\) or its inverse. If both lights are bounded, the leading
affine relation between the two heavies alone is impossible. An
unbounded light has a pole to at least one heavy and can have one
to **at most** one heavy (its multiplier cannot yield a pole to
both distinct heavy multipliers). Its other coordinate is bounded,
because its distance to the other heavy is finite. There must be
two unbounded lights in opposite coordinate columns: otherwise
the opposite column is bounded for everyone and its leading stress
would again force the two nonisotropic heavy positions to coincide
in that column. The two light labels therefore have a pole between
them. If they have poles to different heavies, their pole products
would force \(\alpha_1\alpha_2\) to have leading value \(-1/M_0\),
a heavy pole instead of finite separation. If both have a pole to
the same heavy of mass \(a\), its leading multiplier has square
\(-1/M_0\). The other heavy multiplier is then \(-a/b\) times it
by stress centring; hence \(r_{12,0}^{-3}=1/b\) and
\(\lvert U_0\rvert=a b^{2/3}\), or the version with \(a,b\)
interchanged. This is at most \((1/4)^{2/3}\) for the relevant
fixed masses.

It remains to treat \(L\ge h+1\), including \(h=0\) in this range.
Label the largest light 3. Both its distances to heavies vanish. This
forces it to be bounded and at one of the two cross corners:
if a coordinate had a pole, the other coordinate would have
to approach both distinct heavy coordinates. By swapping
coordinate columns take its corner to be \((z_1,w_2)\).

If light 4 has an unbounded coordinate, it has a pole to a
heavy and \(A_4=\pm h\). Then \(L=h+1\) by the stress centre.
Since \(A_3+A_4>0\), its distance to 3 vanishes, so its other
coordinate tends to the corresponding coordinate of light 3.

For \(h>0\), if z is unbounded, \(w_4\to w_2\), \(14\)
is a pole and \(A_4=-h\). The w-stress relation is impossible:
\(c_3\) has order \(-h\) and \(w_3\to w_2\ne0\), while
\(c_1w_1=0\) and the other terms are later. If w is unbounded,
\(z_4\to z_1\), \(24\) is a pole and \(A_4=h\).
Write \(x=\operatorname{ord}w_4<0\).
The distance orders give
\[
 \nu(z_3-z_1)=(4h+2)/3,\qquad
 \nu(z_4-z_1)=4h/3-x,\qquad
 \nu(z_4-z_3)=(4h+2)/3-x.
\]
The last depth is strictly larger than the first, forcing
the first two equal and \(x=-2/3\). Thus \(c_4w_4\) is
again later than \(c_3w_3\), contradiction.
For \(h=0\), the three stress coefficients \(c_1,c_2,c_3\)
are units and \(c_4\) has positive order. When z is unbounded,
all w are bounded, and the leading w-stress condition would
force \(c_2+c_3\) to cancel, against \(c_1+c_2+c_3=0\)
to leading order with \(c_1\) a unit. When w is unbounded,
use z: only the heavy-2 term survives at leading order.

In this last range the positions stay bounded in the heavy gauge,
and the bounded-position corner calculation applies. Together with
the low-light calculation just above, this excludes a relevant
nonbinary finite separation in an honest four-body side of the
physical six-body pole.

## Honest four-body side with one fixed heavy: unique top light exponent excluded

As a separate residual step, let \(m_1=a\) be fixed and all
three other masses of order one. Suppose the maximum light
exponent \(L=A_2\) is unique. To balance \(\sum c_i=0\) the
heavy exponent must be \(H=A_1=L-1\).
The heavy-top-light potential term is uniquely earliest
when it is nonpositive (its order is \((4-2L)/3\));
every other heavy-light term is later, and every light-light
term at least \(2/3\) later. Hence a bounded nonzero limiting
potential requires \(L=2,H=1\). The other light exponents
are strictly below 2.

For this profile \(T_1,T_2\) have the \(12\) contribution
at order one. Every other term is later unless it is a
pole of order \(\le-1\) to the heavy in \(T_1\), or
\(\le-2\) to the top light in \(T_2\). A nonzero limiting
inertia requires a relevant pole with exactly one of those
thresholds or a light-light pole at order \(\le-2\) whose
weighted inertia can contribute. Below, outside labels
are 3 and 4.

If no relevant heavy pole exists, \(T_1\) has order one.
If a top-light pole \(2j\) has order \(\le-2\), then
\(A_j=-2\) and \(T_j\) has unique smallest order
\(-1+x_{2j}\le-3\); no other outside exponent equals
\(+2\). This contradicts \(T_1\). A remaining outside
pole \(jk\) of order \(\le-2\) pairs exponents
\(-X,X\) with \(0\le X<2\). At its nonpositive
endpoint \(T_j\) the contribution \(c_k r_{jk}^2\)
has order \(1-X+x_{jk}\le-1-X\), strictly before
the other terms (even a nonrelevant heavy pole when
\(X=1\)). Again contradiction.

If a relevant heavy pole \(1j\) exists, \(A_j=-1\)
and \(x_{1j}\le-1\). In \(T_j\) its term has order
\(-1+x_{1j}\le-2\). Only a pole to the other outside
label \(k\) of exponent \(+1\) can rival it.
If that cannot happen, equality to \(T_2\) would
force a relevant top-light pole \(2k\) with \(A_k=-2\).
Then \(T_k\) has unique smallest order \(-1+x_{2k}\),
so \(x_{2k}=x_{1j}\), inconsistent with inertia:
when this common order is below \(-1\) the heavy pole
alone is earliest in inertia; when it equals \(-1\) the
top-light pole is not relevant and \(T_2\) has order one.
If instead \(A_k=+1\), \(T_2\) has order one, so the
outside pole must cancel in \(T_j\) with
\(x_{jk}=x_{1j}-1\). But then \(T_k\) has unique
least term \(c_j r_{jk}^2\) of order \(1+x_{1j}\le0\),
a contradiction.

Thus the one-heavy unbounded residual must use a tied
largest light exponent, not a single dominant light.

## Remaining scope

The arguments above do not cover all unbounded
two-heavy branches with the *binary* limiting value of
\(r_{12}^3\), or all one-heavy branches with a tied
largest light exponent. In those cases \(U=I\) may contain
order-zero contributions of light bodies with unbounded
distances. Nor do these honest-block stress arguments
cover noncollinear partial blocks at the middle attachment.
All are separate from the established reflection result.
