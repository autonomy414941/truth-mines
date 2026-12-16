# Mixed-tree elimination without coefficient residues

This is an additive exact audit of the v4 candidate; all geometric
and real Puiseux parts of the latter are unchanged. It widens its
allowed primes from 7 or 31 to every prime p other than 2, 3, 5.
The conclusion remains conditional on the proof candidate's other
steps. In particular it is not the all-mass theorem.

Use the composite valuation and gamma, and let H and V be a retained
two-leaf cell after the original barycentric test. Their row/column
sets R,C omit exactly one body L in each of the 24 cells. Write the
coordinate depths relative to the reference auxiliary body's two
depths A_*,B_* with A_*+B_*=-gamma. In each column and among every
body except L, there is one exactly prescribed weighted-coordinate
depth strictly smaller than the lower bounds of all the other
weighted-coordinate depths in that column. Denote the relative
refinements of those two minima by mu_z,mu_w. Weighted centring
forces the omitted body to have those exact minima:
v(m_L z_L)=A_*+mu_z and v(m_L w_L)=B_*+mu_w. Otherwise some term
would have strictly smaller value than every other term in its
centre equation. This uses neither the residue field nor the signs
of the leading coefficients.

The exact table gives 6 cells with mu_z+mu_w=-12 and 18 with
mu_z+mu_w=-70, always with primary refinement zero. (The codes
store twice these refinements.) Hence the omitted auxiliary
weight has valuation

    v(m_L z_L w_L) = -gamma + mu_z + mu_w - d_L < -gamma,

contradicting the definition of gamma as the top weight over all
ordinary and auxiliary edges. In this test strict flags in depth
bounds remain strict, and are never included in exact minima.
The original table at orders (1,6,35) has no three-leaf cells.
The two exact programs independently reproduce all comparison
checks. For C++ run the companion executable on 2 1 6 35 and
3 1 6 35; the Python script runs both leaf counts by default.

As a cross-check, the obsolete coefficient argument can be sharpened
without changing the necessary depth constraints. In exactly eight
surviving cells per ordered pair I<J, the product of the H and V
mass ratios equals m_I/m_J identically, so it would require
-1 = res((m_I/m_J)^3). This alone would omit primes 2, 5, 13 in
the quarter triple. The centring/cap argument above removes this
unnecessary exception at 13.

After eliminating all mixed cells, the only case without a selected
fixed triangle is an auxiliary-only leading graph. Its earlier
exclusion requires that the selected fixed masses sum to a unit
when their two common nonzero leading coordinates are factored
from the depth balance. The possible subset sums for (1,1,1/4)
are 1/4, 1, 5/4, 2, and 9/4. These are units for all primes
outside {2,3,5}; no fixed triangle residue equation is needed
once the triangle is forced. Therefore for any such prime, every
relevant curve place forces v_primary(r_12)>0, and the v4 physical
energy proof at a distinct pole applies unchanged. Common multiples
of the light valuation profile have the same table and signs.
No conclusion is asserted for p=2,3,5, where the residue assumptions
themselves fail.
