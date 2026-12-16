# Independent restriction-discriminant classification

**Draft replacement for the FTZ middle-region run record.** The published Figueras–Tucker–Zgliczyński computation is not used for the uniqueness or local order of a singular equilateral restricted site. The position-space input retained is Barros and Leandro's [simple closed analytic curve theorem](https://doi.org/10.1137/100789701) for the set of degenerate restricted sites inside the primary triangle. The new replay below certifies the radial and mass-order inequalities used to prove injectivity of the mass map. This is an exact dyadic certificate plus a mathematical reduction, not a Lean proof.

## Coordinates and checked inequalities

Use barycentric coordinates \((\xi_0,\xi_1,\xi_2)=(1-x-y,x,y)\) of the restricted point. Throughout the open triangle all squared distances \(R_i\) to its vertices are less than one. The unique normalized positive primary mass vector making this point stationary is proportional to
\[
 m_i^{\rm raw}=\frac{\xi_i R_i^{3/2}}{1-R_i^{3/2}}.
\]
Indeed the equilibrium equation says that the affine coefficients \(m_i(1-R_i^{-3/2})\) are proportional to the barycentric ones. Scale the masses to make the common proportionality constant \(-1\). In the unit-edge coordinate frame with metric \(G\), put \(g_i=G(z-P_i)\). The Hessian is
\[
 H=-G+3\sum_i \frac{\xi_i}{R_i(1-R_i^{3/2})} g_i g_i^{\mathsf T}.
\]
Let \(D=\det H,\ U=\sum_i\xi_i^2,\ k=(-H_{22}-H_{12},\,H_{11}+H_{12})\), and \(C_i=(R_i^{-3/2}-1)g_i\cdot k\).

Cover the sector \(x\le y\le 1-x-y\) inside \(U\le7/15\), using exact outward-rounded dyadic boxes. On that disk the barycentric coordinates lie within \([.03,.64]\), since their deviation from \(1/3\) is at most \(\sqrt{4/45}\); the squared distances lie in \([.10,.71]\) by \(R_i=(1-2\xi_i+U)/2\) for the upper bound and \(R_i\ge3(1-\xi_i)^2/4\) for the lower bound. These containing intervals justify the intersection operations on each box. For the diagonal derivative argument below the bridge interval is evaluated without clipping.

The replay terminates in 54,567 boxes at maximum depth 40: 759 order exclusions, 30,523 determinant exclusions, 22,723 direct strict tests, 341 boundary tests, 205 disk exclusions and 16 diagonal divided-difference tests. Run the sibling verifier with standard Python; it uses the existing exact interval primitives, not floating-point comparisons.

The replay verifies \(D>0\) at the barycentre and \(D<0\) along \(U=7/15\). At all retained points with \(D=0\) it establishes
\[
 (x-1/3)D_x+(y-1/3)D_y<0,\quad C_1>C_2,\quad C_1>C_0,
\]
and \(C_1+C_2-2C_0>0\) when \(x<y\). The latter uses either a direct enclosure or a positive \(y\)-derivative on the interval from the diagonal \(y=x\) to the box. On the diagonal the tested combination vanishes identically by reflection: \(k\) is antisymmetric, \(C_0=0\), and \(C_1=-C_2\). The replay also excludes kernel-cubic zeros outside the certified neighbourhood of the axial cusp. Inside that neighbourhood the earlier local contraction proves uniqueness; its hypotheses were rechecked when a cubic box was retained. At the unique cusp the existing exact symmetric replay gives a nonzero reduced quartic, hence a cubic force. At every other critical point the nonzero kernel cubic gives a quadratic reduced force.

## Mass injectivity

The circle boundary is disjoint from the connected position discriminant of Barros–Leandro, and a ray from the barycentre crosses the determinant zero set inside by the two boundary signs. Hence all of the position discriminant lies inside the disk. Along each radial ray the derivative at every crossing is negative by the replay, so there is exactly one crossing. The ordered sector is an angular wedge; the singular sites in it therefore form one arc with endpoints \(x=y\) and \(y=1-x-y\). The first endpoint is the independently located symmetric cusp, whose mass order is \(m_0<m_1=m_2\).

On this arc normalize \(\sum m_i=1\). Differentiating the force equation and projecting to the null direction gives \(\sum C_i\,dm_i=0\), while \(\sum dm_i=0\). On \(D=0\), \(k\) is a null vector because it is a quarter-turn of \(H(1,1)^{\mathsf T}\); the strict \(C\) inequalities show it is nonzero. Thus the mass derivative is parallel to
\[
 (C_1-C_2,\ C_2-C_0,\ C_0-C_1).
\]
The mass derivative cannot vanish in the open arc. If it did, differentiating stationarity would make the nonzero position tangent a null direction; differentiating the vanishing determinant along that tangent would force the kernel cubic to vanish (the derivative of the determinant of a rank-one matrix is its adjugate contraction). The only such position is the cusp endpoint. Consequently \(m_0\) is strictly monotone on the arc, \(dm_2/dm_0<0\), and \(d(m_1-m_2)/dm_0>0\) in its interior. At the second endpoint reflection gives \(m_2=m_0\); at the first endpoint \(m_2>m_0\). Since \(m_2-m_0\) decreases with increasing \(m_0\), this fixes the orientation: \(m_0\) increases from the first to the second endpoint. It follows that \(m_0<m_2<m_1\) in the interior. The two endpoints have distinct types of mass equality, and the equality swaps the two equal barycentric coordinates, leaving the point unchanged. Applying all primary permutations therefore does not introduce another restricted position with the same labelled mass vector. This proves at most one singular site per mass vector.

This replaces the intended derivative and connectedness input of FTZ Section 7.3 without interpreting the duplicated run image. The remaining small-light analytic charts need their own audit, and neither this replacement nor the local analysis addresses unrestricted positive six-mass finiteness.
