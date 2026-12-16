# Double attachment without comparable real light scales

This replaces the equal real orders in the final four-label partial
calculation. Positivity and the torque (T) give the same x-coordinate
alternatives with actual light orders inserted; no honest four-body
stress equations are used.

If the three-side has just its fixed unit extreme \(H\), weighted
centring forces a large light \(B\), and the other light \(C\) has to
balance the unit torque (the large light's torque is later).
Thus the light x-orders are \(-d_B,2d_C\). Normalize \(d_B=1\).
The tail may be fixed quarter or of arbitrary order \(d_K>0\).
If the three-side has both fixed extremes \(H,Q\), normalize
the remaining extreme light's order to 1. The torque and centre
give \(x_Q\to1/16,\nu x_L=-1\) or \(x_Q\to-4,\nu x_L=2\),
again with any light tail order \(d_K>0\). The torque factors stay
units: the opposite extreme pair always contains a fixed unit,
taken first, and its other mass is fixed quarter or vanishing.

Translate \(y_K=0\). All x rows including the tail are present,
and only differences of the extreme y rows are used. Every x
difference order is determined, in particular \(x_H-x_Q\)
has order zero in either two-heavy regime. For an x,y pair
with difference orders \(s,t\) the twice-force-orders are
\(2d_j-s-3t\) and \(2d_j-3s-t\). In a differenced row the
mutual term has mass order \(\min(d_i,d_j)\).
These equations, y-ultrametricity, and the partial \(I=U\)
identity give the exact QF_LRA input to
quarter-double-unbalanced-orders.py. For two-heavy-large,
the coefficients in the inertia expression relative to
the light's y-position have positive real leading values.
If \(y_{HL}=y_{QL}<0\) and \(y_{HQ}>y_{HL}\), the two
differences lead equally with the same sign, so the
terms cannot cancel; the script imposes this restriction.

Write \(h,b,c\) for the respective differences from the
tail to the three extremes, and \(u,v,w\) for the three
extreme-pair difference orders in the order \(HB,HC,BC\)
or \(HQ,HL,QL\). The four exact infeasibility queries
ask whether bounded nonzero partial energy can escape:

1. **One heavy and fixed quarter tail:** \(h=0\),
   \(b<3,c<0,u<1,3v<2d_C,w<3+2d_C\).
   Only HK has a nonzero limiting potential contribution
   and only its force balances H's x-position.
   Thus \(r_{HK}^3\to1/4\), and its energy modulus is
   \((1/4)^{2/3}\).
2. **One heavy and light tail:** the full bounded
   nonzero-energy system is infeasible.
3. **Two fixed extremes, large light:** \(u=0\) and
   either \(v>0,w=0,3b<2d_K\), or the counterpart
   \(w>0,v=0,3h<2d_K\). One heavy x-row has only the
   other heavy's force balancing the position. With
   \(x_Q\to1/16\), the resulting signed cubes are
   \(-15\) or \(15/64\), and energy moduli
   \(15^{-1/3}/4\) or \(15^{-1/3}\), as in the audited draft.
4. **Two fixed extremes, small light:** \(u=0,w>-3\),
   and either \(3h<2d_K,3v<2\) or \(3b<2d_K,3w<2\).
   Again one ordinary heavy x-row has only the paired
   heavy force balancing the position. Since \(x_Q\to-4\)
   the cube is \(5/4\); the light term of inertia vanishes
   by \(w>-3\). The modulus is the binary value.

All four “testsafe” queries are UNSAT using exact real
linear arithmetic. The strict clauses ensure all later
terms are actually later before the exact leading cube
is extracted. No missing tail y-row is used.

The opposite two-extreme-plus-tail estimate does not require
comparability. If the tail is fixed quarter, the combined
limiting modulus is at most \(2(1/4)^{2/3}<1.1\).
Otherwise the quarter mass lies on just one side and the
other side gives zero. Thus the physical energy gap is
retained for arbitrary positive real light orders.
