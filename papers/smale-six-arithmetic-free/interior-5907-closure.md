# Close mask 5907 and the seven-edge range

Author proof continuing interior-5907-hub-place.md; no independent
review. All places are on the same physical function field, by
lifting from the stated subfields. At d=0, X/d->k real, k!=0,1;
Y=O(d^2). The fixed bars give
rho^2-X*d = delta_i*(X/d-k)+2*Y*y_i for i=1,5.
The prior note excluded both deltas zero and unequal nonzero
deltas with distinct unordered pairs of radii.

## Equal nonzero deltas

Subtract the fixed-bar equations. Satellite x coordinates agree
but the points are distinct; hence Y=0 and
X^2-(d+delta/d)*X+k*delta=0.
The discriminant numerator d^4+2*delta*(1-2*k)*d^2+delta^2
cannot be a square unless k=0 or 1, so C(d,X) contains
a place at infinity with X~k*delta/d. There rho^2=X^2.
The P force on A has nonzero order d^2; all other forces
and the centre term are O(d), contradiction.

## Exactly one delta is zero

The square classes of y_1^2,y_5^2 differ and are nonsquare:
delta=0 gives two simple nonzero roots as a polynomial in d,
delta!=0 gives four. Choose their opposite leading signs
at d=infinity and extend that place. If U=(x_1,y_1),
V=(x_5,y_5), W=V-U and S=W dot W, their x values are
d/2+O(1/d), and their y values are opposite
+/-i*d/2+O(1/d); consequently S~-d^2. For the two
fixed circles and a right-angle operator J, the formulas are
P=U+alpha*W+beta*J(W),
alpha=(S+r_1^2-r_5^2)/(2*S)=1/2+O(d^(-2)),
beta^2=r_1^2/S-alpha^2=-1/4+O(d^(-2)).
Thus for either P sheet, P lies O(1/d) from one hub in both
columns. At that hub the distance order is at least the pole
order of d; one isotropic coordinate difference has order at
most the distance order by the squared metric. The resulting
force grows at least as d^2, while all other forces and the
centre grow at most as d. Contradiction.

## Swapped radii, unequal nonzero deltas

The remaining pairs are (a,b),(b,a), a!=b, with y_1=y_5=y
(otherwise the same-normalized-sign place was already excluded).
The bar difference gives X=k*d. Set C=(a^2+b^2)/2. Then

    Y^2-2*y*Y+k*(k-1)*d^2=0,
    y^2=-d^2/4+C-delta^2/(4*d^2).

Let k!=1/2 and h=y^2-k*(k-1)*d^2. At d=infinity
one can realise either root type Y/d~i*k or i*(1-k) while
y/d~i/2. Indeed h/y^2 is nonsquare (simple poles at the
four roots of y^2); if h is also nonsquare the classes
are independent. If h is square over C(d), changing the
y-sheet changes the relative leading sign, and reflection
of both Y,y permits the y/d~i/2 convention. For the k root,

    y=i*d/2-i*C/d+O(d^(-3)),
    Y=i*k*d-2*i*k*C/((2*k-1)*d)+O(d^(-3)),
    rho^2 -> 4*k^2*C/(2*k-1).

If k<1/2 the limit is negative and nonzero. If k>1/2
choose the other root and exchange hubs (k->1-k) for
a negative nonzero limit of sigma^2 instead. At the
selected hub, the horizontal force equation divided by d
has a unique nonzero imaginary term: P has a signed
cubed distance inverse with purely imaginary limit and
a real nonzero horizontal ratio k (or k-1 at B).
All other horizontal force and centre terms have real
limits, since prescribed cross radii are positive and
the coordinates x_i/d tend to 1/2. Contradiction.

If k=1/2, the earlier hub place gives M_A=M_B.
Now h=C-delta^2/(4*d^2) tends to C>0; hence Y=y±sqrt(h)
and rho^2=sigma^2 both have nonzero order-d terms.
The P distance inverse cubes vanish at infinity.
With y/d->i/2, satellites 1,5 and P have z/d->0,w/d->1.
If satellite 0 has that phase too, the A equation in z
(or B equation in w), divided by d and using the
centre-corrected force, has only the nonzero opposing hub
centre term, impossible. If 0 has the opposite phase,
those rows require m_0*(a_0^(-3)-1/M)=M_B/M and
m_0*(b_0^(-3)-1/M)=M_A/M. Then a_0=b_0. Its quadratic
square class is consequently independent of the quartic
class of y. We can choose the same phase and extend
this place, contradicting the first alternative.

This excludes all 5907 cases. Combined with the exact sparse
inventories and preceding proofs, every nonconstant normalized
physical six-body curve at fixed positive masses must have
at least eight varying distances: the union over all places
of its complex zeros has at least eight edges. No claim for
eight or more edges, or of full Smale finiteness, is made.
