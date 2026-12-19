# The last seven-edge case: necessary conditions at the hub place

Author argument for mask 5907; not excluded in full. Its fixed
graph has hubs A=3,B=4 and common satellites 0,1,5. The fourth
nonhub P=2 has fixed bars to satellites 1 and 5. Work on the
same irreducible physical curve. The hub distance d varies and
hence has a zero place, where we use an algebraic rotation and
translation putting A=(0,0), B=(d,0). The gauge is regular on
the physical arc; the expressions extend meromorphically on
its normalization, not assumed regular at d=0.

Write satellite coordinates (x_i,y_i), fixed positive radii
a_i,b_i to A,B; r_i to P is fixed for i=1,5. Thus

    delta_i=a_i^2-b_i^2,
    x_i=(d^2+delta_i)/(2d),   y_i^2=a_i^2-x_i^2.

All satellite entries are O(d^(-1)) in pole order. In the
following the natural order unit is v(d)>0.

## Required position of P near the hub collision

Write P=(X,Y), masses M_A,M_B,m, total M, and signed distances
rho=AP, sigma=BP. Subtract the centre term in each fixed-hub row,
so forces use the coefficient r^(-3)-1/M. Since known fixed
satellite forces contribute only O(d^(-1)), the row at A gives

    m X(rho^(-3)-1/M) = -M_B/d^2 + O(d^(-1)),
    m Y(rho^(-3)-1/M) = O(d^(-1)).

Hence v(Y/X)>=v(d) and the squared metric rho^2=X^2+Y^2
gives v(rho)=v(X). If rho has a pole, the force coefficient
tends to -1/M, so X has pole order 2v(d). Then sigma has
the same pole order and source force at B has the same
leading term as at A, but it must have the opposite one
(+M_A/d^2); positivity excludes equality. If rho is a
unit then X and the force coefficient are bounded,
also impossible. Thus rho vanishes, and the z-free
Cartesian balance gives v(X)=v(d), v(Y)>=2v(d).
Repeating the ratio and order argument at B yields
v(X-d)=v(d). Therefore

    X/d -> kappa != 0,1,    Y = O(d^2).

The limiting signs rho/d=epsilon*kappa and
sigma/d=eta*(kappa-1) give
kappa^2=-epsilon*m/M_B and (kappa-1)^2=eta*m/M_A,
with epsilon,eta in {+1,-1}. In particular kappa is real
(subtract the two real squares), epsilon=-1 and eta=+1.
This is a signed complex-place calculation; a negative
distance ratio here does not contradict physical positivity
on the original real arc.

For i=1,5 the P–satellite metric has limit
r_i^2=a_i^2-kappa*delta_i. Its exact equation is now

    rho^2-X*d = delta_i*(X/d-kappa)+2*Y*y_i.   (1)

The left side has exact order 2v(d) because its coefficient
is kappa*(kappa-1) != 0.

## Generic fixed-radius data are impossible

If both delta_i are zero, subtract (1) to obtain
Y*(y_1-y_5)=0. The y coordinates are distinct as functions
(the x coordinates are equal); hence Y=0 and (1) forces
rho^2-X*d=0, impossible. If both deltas are nonzero and
unequal, and the leading signs of y_1/delta_1 and
y_5/delta_5 agree at d=0, divide (1) by delta_i and subtract.
The right side has order >=3v(d) because each normalized
square root has expansion ±i/(2d)+O(d) with the same sign,
while the left side has exact order 2v(d). Contradiction.

Such a same-sign place necessarily exists if the unordered
pairs of radii {a_1,b_1} and {a_5,b_5} are different and
both deltas are nonzero. Indeed, over C(d),

    y_i^2 = -((d^2-(a_i+b_i)^2)*(d^2-(a_i-b_i)^2))/(4*d^2).

Each numerator has four distinct nonzero simple roots
because the radii are positive and unequal. The square
classes are independent when the root sets differ, and
equality of root sets identifies the unordered radii by
their sum and absolute difference. Thus the biquadratic
subfield admits independent signs at the zero place
of d (both roots are already Laurent series locally).
Choose equal normalized signs and extend that place to
the full physical function field; this extension remains
on the same physical irreducible component. Contradiction.

Remaining cases include exactly one delta equal to zero;
equal nonzero deltas; and swapped radii with unequal
deltas and opposite normalized leading signs. In the
last case the raw y functions agree and the two
satellites are reflected across the hub perpendicular
bisector. This does not exclude a seven-edge curve
on those specific fixed-length subfamilies. A complete
argument needs one more invariant at d=0 or a second
place, such as a pole of d. No new physical solution
or full finiteness result is claimed.
