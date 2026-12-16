# Honest four-body side with two fixed heavy masses, arbitrary real light orders

This is a local extension, not a proof for unbounded comparison ratios
in the six-body theorem. Let the fixed masses be \(a,b=1,1/4\) in
either order. The other two masses have orders \(d,e>0\) (not assumed
equal), and positive leading coefficients. Assume \(U=I\) bounded.
Use the rank-one stress, \(A_i=-\nu(\alpha_i)\),
\(c_i=m_i\alpha_i\), \(x_{ij}=\nu(r_{ij}^2)\), and \(T_j\) from
quarter-four-side-unbounded.md. The collinear and rank-zero cases
are immediate as before. The separate finite-nonbinary note covers
that case and uses positive real total energy to exclude its last
branch. This note covers a pole, a zero, or a binary limit for the
heavy distance.

## 1. The heavy distance has a pole

Then \(A_1=h,A_2=-h,h\ge0\). Write
\(D=\max(A_3-d,A_4-e)\). If \(h>0\), stress centre gives \(D\ge h\).
If \(h=0,D<0\), all light terms of \(U\) vanish and the heavy term
also vanishes, so there is no nonzero limit to explain. If
\(D>h\), or both lights attain \(D=h\), every pair sum with a light
is positive, so no other pole is available to balance the heavy
pole in inertia. Otherwise label the unique maximal light 3, so
\(A_3=h+d\). A second pole must be through 4, of exponent
\(h,-h\), or \(-h-d\). Let \(x=x_{12}<0\). As in the equal-order
calculation, \(T_3\) has positive order in the first two cases.

* For \(h>0,A_4=-h\), 14 is the second pole, and \(T_2\) has
  unique earliest order \(x-h<0\), contradiction.
* For \(A_4=-h-d\), 34 is the second pole. Inertia requires
  \(x_{34}=x-d-e\). The unique minima of \(T_2,T_4\) have
  orders \(x-h,x-h-d-e\), respectively, contradiction.
* For \(h=0,A_4=0\), both 14 and 24 are forced by \(T_1=T_2=T_3\),
  with square orders \(x-e\). Their pole products force all
  three multipliers on \(1,2,4\) to have the same leading
  coefficient. The three earliest inertia coefficients relative
  to \(r_{12}^2\) are again \(ab-ab-ab\ne0\).
* For \(h>0,A_4=h\), 24 is the second pole and inertia requires
  \(x_{24}=x-e\). Rather than use a potentially different order
  comparison in \(T_1\), divide \(T_2\) by \(\alpha_1\):
  \[
   m_1r_{12}^2+m_4r_{24}^2
    =T_2/\alpha_1-(c_3/\alpha_1)r_{23}^2
      -[(\alpha_4-\alpha_1)/\alpha_1]m_4r_{24}^2.
  \]
  The first two terms tend to zero because \(T_2=T_3\) has
  positive order and \(r_{23}^2\) shrinks, with \(c_3/\alpha_1\)
  a unit. The exact Dziobek difference gives
  \[
   \frac{\alpha_4-\alpha_1}{\alpha_1}
     =\frac{r_{24}^{-3}-r_{12}^{-3}}{\alpha_1\alpha_2}
  \]
  of order \(-3x/2\), since \(\alpha_1\alpha_2\) is a unit
  and \(24\) has the stronger pole. The last term has order
  \(-x/2>0\). Thus the only potentially nonzero inertia group
  tends to zero. This argument covers the coefficient cancellation
  without requiring \(d=e\).

## 2. The heavy distance tends to zero

Write \(A_1=h\ge k=A_2\), \(h+k>0\). If \(h=k\) and \(D\le h\),
the heavy-heavy term of potential is uniquely earliest, since
every heavy-light term is later by at least \(2d_i/3\), and the
light-light term by at least \(2(d+e)/3\). If \(D>h\) both
lights share that stress exponent and all distances tend to zero.
For \(h>k\), at least one light has \(A_3\ge h+d\). The only
possible poles use light 4 with \(A_4=-h,-k,-A_3\). These all
have stress exponent \(A_4-e<h\), so \(A_3=h+d\).
A unique pole can contribute finite nonzero inertia only at
square order \(-e\) for 14 or 24, or \(-d-e\) for 34.
The row comparisons from the equal-order note still apply:
\(T_2\)'s unique minimum \((-h+2k)/3\) precedes every term of
\(T_1\) in the first two cases, and \(T_4\)'s pole order
\(-h-d-e\) precedes every term of \(T_1\) in the third.
Without a relevant pole, inertia tends to zero.

## 3. The heavy distance tends to its binary value

Gauge heavy 1 at the origin, with both coordinate differences
to heavy 2 units. Bounded light positions give the binary
energy by pair-square inertia. Suppose instead a light coordinate
diverges; any such light necessarily has a pole to a heavy.
Write \(A_1=H\ge A_2\) with \(A_1+A_2<0\).

**\(H\le0\).** To have a nonzero limiting extra potential from the
lights, some heavy-light or light-light term must have order at
most zero. This implies \(D>0\): if all \(A_i\le d_i\), every
light potential term has strictly positive order. Stress centre
then forces \(A_i=D+d_i\) for both lights with opposite leading
mass-weighted multipliers. Any diverging coordinate of one light
needs the other light in the same diverging column and of the
same order to cancel. Both cannot pole to the same heavy, which
would require equal leading multipliers instead. Thus, relabel,
the poles are 13 and 24, of the same square order \(x<0\).
Each cross-heavy light distance is nonpole (bounded, not
necessarily bounded away from zero), and \(r_{34}^2\) shrinks.
The unique minimum of \(T_1\) is \(-D+x\), from pole 13.
Each term of \(T_3\) is strictly later: the pole term has order
\(A_3+x\), the nonpole heavy term at least \(A_4\), and the
mutual light term \(-D+2(A_3+A_4)/3>0\). Contradiction.

**\(H=h>0,A_2=-k<-h\).** Label an unbounded light 4, with one
diverging column (otherwise both its heavy distances pole,
impossible since the heavy multiplier exponents differ).
It poles to heavy 1 with \(A_4=-h\), or to heavy 2 with \(A_4=k\).

* \(A_4=-h\): stress centre gives \(A_3=h+d\). If 23 is not a
  pole, 14 is the only pole and has order \(x\ge-e\) by bounded
  inertia. The unbounded coordinate of 4 then contributes to
  affine stress at order \(e+h+x\ge h\), too late to influence
  the leading balance of 1 and 3. Thus light 3 tends to heavy 1
  and cannot also have \(r_{34}^2\to0\) to the escaping light
  whose bounded coordinate matches heavy 2. If 23 is a pole,
  the lights diverge in the same column and at the same order
  by \(r_{34}^2\to0\) and their distinct bounded coordinates.
  Again \(c_3\) alone dominates that affine stress row.
* \(A_4=k>h+e\): light 4 dominates the heavy stress centre, so
  light 3 has equal and opposite leading stress and must
  diverge in the same column. It can pole only to heavy 2,
  which would force \(A_3=k\) and equal leading light
  multipliers, impossible.
* \(A_4=k<h+e\): stress centre gives \(A_3=h+d\). Take the
  unbounded column of 4 to be z with order \(x<0\).
  If \(A_3\le k\), write \(y=\nu z_3\); then \(x<y\).
  Indeed if \(y\ge0\) this is immediate; if \(y<0\), the
  light-3 z-stress must cancel with light 4, whose stress
  coefficient is later. The two small coordinates have
  orders \(2(h+A_3)/3-y\) and \(2(h+k)/3-x\), respectively.
  The former is strictly earlier. The 34 metric tie then
  gives \(x-y=2(k-h)/3>0\), contrary to \(x<y\).
  If \(A_3>k\), light 3 has both heavy distances shrinking,
  lies at the heavy-2 z corner with light-4 w corner, and
  the affine z-stress forces \(x=k-h-e\). The small-column
  difference orders give independently \(x=2(k-h-d)/3\).
  The new unbalanced branch is \(k-h=3e-2d>0\) (necessarily
  \(2d/3<e<d\)). Its only pole is 24, with **weighted**
  order \(e+x=k-h>0\). Thus this branch contributes zero
  to inertia and the limiting energy is binary.
* \(A_4=k=h+e\): light 3 must also diverge in the same column,
  otherwise it cannot balance the divergent \(c_4z_4\)
  term. If it poles to heavy 1, then \(A_3=-h\) and the
  distinct bounded columns and \(r_{34}^2\to0\) force the
  same divergence order, too late to balance \(c_4\).
  Thus both pole to heavy 2 with \(A_3=A_4=k\). The stress
  centre gives \(d\ge e\). If \(d>e\), the large-column
  balance requires \(x_3-x_4=-(d-e)<0\). Then the 34 square
  order is \(x_3+2(h+k)/3-x_4\), strictly less than its
  Dziobek order \(4k/3\), a contradiction. Thus \(d=e\);
  use the original equality case after rescaling the
  valuation to make that common order one. It gives zero
  limiting light inertia, by exact cancellation at the
  boundary \(h/d=1\) and by the bounded-potential check
  otherwise.

Thus the two-heavy honest side requires no real comparability of its
light labels. What is not established by these files is the analogous
one-heavy honest bound at arbitrary rates or the non-comparable
double-attachment partial block.
