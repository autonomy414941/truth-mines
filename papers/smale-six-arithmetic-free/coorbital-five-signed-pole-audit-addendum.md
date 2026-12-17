# Signed pole input to the stationary quotient

This is an author check of the exact equations tested by the
mixed- and common-phase searches. It uses the previous reduction
to a distinct-site 2+3 pole and does not independently replay
the searches or the stronger real-axis critical-value tests.

Let t_i be the three bounded-site signed square roots and put
w_i=1/t_i^2 and W_i=B_i w_i. The three B_i are fixed and
strictly positive and the limiting moment is sum W_i=0.
The t_i are nonzero with distinct squares. For i<j define
```
R_ij = t_i t_j/(t_j^2-t_i^2),
Y_ij = (t_i^2+t_j^2)t_i^3 t_j^3/(t_j^2-t_i^2)^2 .
```
The squared chord equals -(t_i^2-t_j^2)^2/(t_i^2 t_j^2).
Thus the signed direct potential is i times
`sum e_ij B_i B_j R_ij`, for edge signs e_ij. Its
realness at a physical pole means the *real part* of this sum
without i vanishes. In fact the energy is constant and real on
the signed curve because it contains a physical point. The
limiting large pair contributes a real signed energy (its limiting
ratio is negative real), and the cross direct terms vanish.
The normal moment solve gives alpha,beta=O(s^2), so the indirect
product alpha beta/s^2 tends to zero. The remaining constant
is a real mass-only term. No claim about the signs of arbitrary
signed complex critical values is needed.

For the stationary row, locally treating w_i as variables gives
`dR_ij/dw_i=-Y_ij w_j/2` and
`dR_ij/dw_j=Y_ij w_i/2`; differentiate through t_i using
`dt_i/dw_i=-t_i^3/2`. Dividing the three gradient entries
by B_i therefore gives -1/2 times P W, where P is antisymmetric
with upper entries e_ij Y_ij. Stationarity on the projective
moment line is the requirement P W proportional to (1,1,1).
Here the gradient automatically annihilates the homogeneity
direction, so taking the projective quotient loses no row.
On the plane sum W_i=0 the alternating form P has a single
coefficient in the basis (e_1-e_3,e_2-e_3):
`e_12 Y_12-e_13 Y_13+e_23 Y_23`.
A nonzero alternating form in dimension two is nonsingular;
W is nonzero. Hence this signed sum is zero, exactly as used
in the interval conditions.

Normalize the signs by putting a=(e_12,-e_13,e_23), and
g equal to the product of its entries. The pattern g*a has
product +1 and is of the form (s_1 s_2,s_1 s_3,s_2 s_3).
Replacing t_i by s_i t_i multiplies both R_ij and Y_ij by
s_i s_j. Consequently all stationary signs become plus,
while the real energy equation becomes, up to the common sign
g, the alternating (+,-,+) edge sum. Squared reciprocal
positions are unchanged. Multiplying all t_i by a common
nonzero complex number does not change the zero conditions:
R_ij is homogeneous of degree zero, and all Y_ij have the
same degree. The physical moment is rescaled by a common
scalar, and the real normal formed from its real rows is
rescaled by a positive factor.

The degenerate positive-normal case does not evade the
interval tests. If the real reciprocal rows have rank one,
scale the three w_i so that they are nonzero and real. Their
weighted sum can vanish only with both signs present. The two
like-sign labels are then either both real or both purely
imaginary in t, and their Y term is nonzero real. Each other
Y term is purely imaginary, with possible zero allowed.
Thus no signed stationary sum vanishes. With rank two the
cyclic real normal spans the one-dimensional null space and,
up to overall sign, is proportional to the positive B_i.

Finally the cross cancellation has two perpendicular real
coefficients of nonzero magnitude. Absorb the first signed
pattern into t_i. With the second pattern constant the
ordinary common-phase linear cancellation follows. Otherwise,
exchange its overall sign if needed and single out its minority
label. The remaining two-label sum and the minority term
have coefficients a+i b and a-i b for nonzero real a,b, hence
equal absolute coefficients. Equality of their absolute
amplitudes is a necessary mixed-phase condition. The later
vertex sign change simply permutes the signs inside the
two-label sum, so both signs and every minority label must be
tested, as in the quotient verifiers.

The argument identifies the first-coefficient, stationarity,
positive-moment and real-energy tests without assuming
general-position t_i beyond the already reduced distinct
squares. The higher coefficient on the real trace and the
interval arithmetic need their own independent audit.
