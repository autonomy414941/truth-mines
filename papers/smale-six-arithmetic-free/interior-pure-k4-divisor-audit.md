# Noncollinear pure K4 strongest poles: a real phase restriction

Author argument only. The setting is a real positive vertical
physical mass divisor, with the same meromorphic mass-gradient
line and strongest-pole framework as the triangle and auxiliary
audits. This note concerns a pure ordinary literal K4 strongest
pole for which the two coordinate site columns together with 1
are linearly independent, and the leading mass gradient is
nonzero. The collinear K4 and mixed strongest poles are separate.

Write r_ij for the six nonzero leading signed distances on the
clique and B_ij=m_i*m_j/r_ij^3 for the force weights. Their
weighted Laplacian L kills 1,z,w by the two unsourced leading
force equations. In order four it is a nonzero symmetric rank
one matrix, so for some scalar k and vector ell with all four
entries nonzero its off-diagonal weights have the form
B_ij=k*ell_i*ell_j (absorbing the Laplacian sign in k).
Then ell is the affine dependence vector, and the weighted
ordinary potential row sums D_i satisfy

    D_i=sum_(j!=i) B_ij (z_i-z_j)(w_i-w_j)
       = k*ell_i*sum_j ell_j*z_j*w_j .

As the leading normal D is nonzero and a complex multiple of
the real physical log-mass conormal, ell can be chosen real
at positive real generic masses. Put
a_i=(abs(ell_i)/m_i)^(2/3)>0 and V_i=ell_i/a_i (real,
nonzero). By cubing the relation for r_ij, the squared-distance
matrix has off-diagonal entries beta*E_ij/(a_i*a_j), for
a common nonzero beta and third roots of unity E_ij. The diagonal
of E is zero and it is symmetric. Also the squared-distance
matrix sends ell to (sum ell_j z_j w_j)*1. Consequently

    E V = c a,     c!=0,     m_i^2=V_i^2/a_i.

Write theta=arg(c). Then V is in the real kernel of the
symmetric matrix Im(exp(-i*theta)*E). If theta is not one
of the three root phase axes modulo pi, all its off-diagonal
entries are nonzero. Every 3 by 3 principal minor is twice
the product of its three entries, hence rank is at least 3.
For each theta the projective kernel has dimension at most
zero. V and theta determine the mass ratios, so this case's
real mass-ratio image has dimension at most one (finite root
patterns; the phase parameter can be represented by its sine
and cosine on the unit circle). If theta equals one of the
three axes and E has mixed phases, the imaginary matrix has
at least one nonzero off-diagonal entry, hence rank at least
two. For each of the finitely many such phases the real
projective kernel has dimension at most one, with the same
mass-ratio dimension bound. These are semialgebraic dimension
bounds: after scaling V, use Re(exp(-i*theta)*E V) to obtain
the positive a, up to a common scalar.

A generic mass divisor cannot be covered by those cases.
The unnormalized positive mass hypersurface has real dimension
five; projection to the four active masses has dimension at
least three because the two exterior masses account for at
most two dimensions. Its active mass-ratio image has dimension
at least two. If the K4 signature occurs on a generically
covered locus, mixed phase patterns therefore cannot supply it.
This conclusion is only at a generic point of such a divisor.

For the remaining single phase, absorb it and the common
distance scale so that E=J-I. Its inverse is -I+J/3.
The identity sum ell_i=0, equivalently sum a_i V_i=0,
then yields

    (sum a_i)^2=3*sum a_i^2.

Normalize sum a_i=3, so sum a_i^2=3. The explicit remaining
positive mass-ratio surface and conormal are

    m_i proportional to |1-a_i|/sqrt(a_i),
    ell_i proportional to a_i*(1-a_i),
    a_i>0, a_i!=1, sum a_i=3, sum a_i^2=3.

The last equations follow from V=c E^(-1) a;
the scalar phase and sign can be dropped from the ratio formula.
For a direct conormal check on a fixed sign sector,
ell_i*d(log m_i)=-(a_i+1)*d(a_i)/2, whose sum vanishes
on this surface. This also gives a convenient real
two-parameter description (sphere section with inequalities)
for testing partner pole constraints. It neither rules out a
pure K4 pole nor addresses the collinear option, where L may
have rank two. A concrete next step is to audit collinear
real-image components by the skew projective force matrix,
then compare their algebraic mass loci with mixed partner
necessities before attempting a global exterior-zero argument.
