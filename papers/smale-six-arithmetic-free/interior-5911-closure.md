# Exclude eight-edge type 5911, including opposite sheets

Author proof continuing the hub-place and phase notes; no
independent review. Hubs A,B have varying separation d.
Three common satellites have fixed radii a_i,b_i to the
hubs; the fourth body P of mass m is attached by a fixed
bar to one satellite. Use the algebraic Cartesian hub
frame and z=x+iy,w=x-iy, in which A=(0,0), B=(d,d).
All meromorphic identities use the same physical curve.

## The P phase is forced at every infinity place

Orient the columns at an infinity place so that the
attached satellite is in phase L, with z/d->0,w/d->1;
phase R has z/d->1,w/d->0. Let M_L,M_R be the total
satellite masses of these sets; put p=lim(z_P/d),
q=lim(w_P/d), finite by the earlier O(d) estimate.
The fixed attachment gives p*(q-1)=0.

The corners (p,q)=(0,0),(1,1) are impossible. For (0,0),
the fixed attachment implies z_P=O(1/d), since its
satellite has w/d->1 and z=O(1/d) by the fixed A radius.
Also w_P=o(d). Hence the A-P squared metric tends to zero,
and its w-force has growth strictly greater than d:
if z_P=O(d^(-s)) with s>=1 and w_P has principal growth
d^t with t<1, its w-force order is (3s-t)/2>1.
Neither column is identically zero because the physical
A-P distance is positive. All other terms in the A
row are O(d), contradiction. For (1,1) exchange the
hubs and the columns, preserving the L convention.

Suppose p=0, q!=0,1. The A-P inverse cube is bounded:
otherwise both P coordinates divided by d would tend
to zero, by the A hub force, which would contradict q!=0.
At B, P's metric diverges since both leading differences
are nonzero. Set Xleft=M_A+M_L+m and Xright=M_B+M_R.
The A and B z equations at order d give

    sum_{i in R} m_i/a_i^3 = Xright/M,
    sum_{i in L} m_i/b_i^3 = Xleft/M.

Sum the original (not centre-corrected) z equations
with mass weights over A,L,P, the group with z/d->0.
All within-group forces cancel exactly. The only
cross-group forces with terms of order d are the
fixed links A–R and L–B; all other cross-group
metrics diverge because both differences have
nonzero coefficients at scale d. The limit gives
M_A*sum_R(m_i/a_i^3)+M_B*sum_L(m_i/b_i^3)
= Xleft*Xright/M. Hence (M_L+m)*M_R=M_A*M_B.
The inertia identity from the previous note at p=0
then yields q=1, contradiction. The same argument
with hubs and columns exchanged handles q=1,p!=0,1.
Thus (p,q)=(0,1) at every infinity place.

In particular P's two hub distances have squared
metrics o(d^2). Neither can vanish there: for either
hub one coordinate difference is asymptotic to d,
and its force would exceed O(d). The A z and B w
equations therefore give simultaneously

    sum_{i in R} m_i*(a_i^(-3)-1/M) = M_B/M,
    sum_{i in R} m_i*(b_i^(-3)-1/M) = M_A/M.

Constant inertia at (p,q)=(0,1) also requires
(M_L+m)*M_R=M_A*M_B. These improve the earlier four-way
necessary alternative.

## Opposite-sheet pairs reduce the vertical equations to one radical

If all three satellite radicals have distinct square
classes, one can choose the all-L phase, impossible by the
A z equation just obtained. The same applies if the
duplicate classes all choose equal phases. Hence there is
an opposite-sheet pair with identical unordered radii and
opposite raw y functions. If all three classes agree, every
vertical fixed-satellite force is already a constant times
one radical y.

Otherwise the class of the third satellite is independent
of that of the opposite-sheet pair. If the attachment is
in the pair, choose both branches of the independent
satellite while holding the pair and L convention fixed.
The R set then changes by exactly that satellite. Subtract
both hub equalities to force its two centre-corrected
radial coefficients to vanish. Thus it contributes no
vertical force in either hub equation, leaving only the
single radical of the pair.

If the attachment is instead the independent satellite,
choose either phase of the pair relative to it. The two
hub equalities are now required with either member as the
sole R satellite. If the unordered radii are swapped but
unequal, this gives m_i*A=m_j*B and m_i*B=m_j*A with
A,B>0 and A!=B, impossible. If the radii agree in order,
the two masses must agree by the same equalities.
These equal-mass opposite-y satellites have exactly
canceling vertical forces at both hubs. The vertical
terms are again constant multiples of a single radical,
that of the independent attachment. These cases exhaust
all nontrivial phase degeneracies for three satellites.

## Rational cubic obstruction

Work in Cartesian coordinates P=(X,Y), with the common
radical y chosen as above. Denote by K_A*y and K_B*y
the centre-corrected vertical forces from the fixed
satellites at the corresponding hubs, with K_A,K_B real
constants. The horizontal components are rational
functions of the form A_1*d+A_2/d and B_1*d+B_2/d,
since x_i=(d^2+delta_i)/(2d) and all fixed-radius
coefficients are constant. Include the mutual hub term
in these expressions; each is now of the form
H_j=c_j*d^(-2)+a_j*d+b_j/d.
Write rho=AP, sigma=BP, signed on the complex curve.
The vertical and horizontal rows are exactly

    m*(rho^(-3)-1/M)*Y = -K_A*y,
    m*(sigma^(-3)-1/M)*Y = -K_B*y,
    m*(rho^(-3)-1/M)*X = -H_A,
    m*(sigma^(-3)-1/M)*(X-d) = -H_B.

Neither K can vanish: Y varies with leading Y/d=i/2
at the oriented infinity place, and rho,sigma both
vanish at d=0 by the earlier two-hub argument.
Divide the horizontal rows by K and subtract to get
y/Y=(H_A/K_A-H_B/K_B)/d, a polynomial in 1/d
supported in degrees 0,2,3. Hence X is rational in d,
as is Y^2, since y^2 is rational. The vertical row
expresses rho^(-3) as another polynomial F in 1/d
with the same degree support. Its degree-three
coefficient is nonzero by the d=0 hub place.
Since rho^2 is rational, F^2=(rho^2)^(-3), so each
root of this cubic polynomial in 1/d has multiplicity
divisible by three. A cubic with one triple root and
no degree-one term is a pure cubic monomial.
Thus rho^2 is a nonzero constant times d^2, contrary
to rho^2=o(d^2) at infinity. This excludes 5911.
