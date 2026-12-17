# Local exclusion of all one-zero-weight contacts

The [projection classification](coorbital-five-mixed-one-zero-weight-addendum.md)
found six possible finite, noncolliding contacts where exactly one
triplet weight tends to zero. Here all six are locally isolated as
relaxed phase-and-energy zeros, and the contact point itself has a
zero weight. Thus no strictly positive mixed-phase candidate can
approach any of these contacts in shape space. This does not exclude
arbitrary stationary sheets over the same projected disks, nor deal
with shape collisions, rank-deficient moments without a vanishing
normalized weight, or positive weights bounded away from zero.

## Holomorphic shape chart

Use the all-plus stationarity gauge and set the triplet to
`(u,1,v)`, with `v=i` at the contact. The chart equation is
`P(u,v)=Y(u,1)+Y(u,v)+Y(1,v)=0` with
`Y(a,b)=(a^2+b^2)a^3 b^3/(a^2-b^2)^2`.
At `v=i` its six admissible roots are the sextic roots from
the classification. All are simple: the ratio
`(u^2+1)/(u^2-1)` has nonzero derivative there, and the three
roots of its cubed equation are simple. Hence `u=u(v)`
holomorphically in a neighbourhood of each contact.

Write `v=i+xi+i eta`, and `w_j=1/t_j^2` with
`B_j=Im(w_next conj(w_previous))` in cyclic order.
At the anchor `w_1=i beta, w_2=1, w_3=-1` for nonzero real beta.
Thus `B_1=0,B_2=B_3=beta`. To first order,
`B_1=2 xi`, and the linear part of `B_2-B_3` is
`-2 beta eta`. In the formulas below phases are label-specific,
with `U_j=B_j t_j`:
`G_2=|U_1 +/- U_3|^2-|U_2|^2` and
`G_3=|U_1 +/- U_2|^2-|U_3|^2`.
Both signs are allowed. Their eta derivatives at the anchor
are respectively `6 beta^2` and `-6 beta^2`.
The minority-1 choices are already nonzero at the anchor.

## The four nonreal projected contacts

They have `u=a(1-i)`, with `b=2a^2=2 +/- sqrt(3)`.
Write the real energy condition as
`E=Re(B_1 C+B_2 B_3 f(v))=0`, with
`C=u[B_2/(1-u^2)-B_3 v/(v^2-u^2)]` and
`f(v)=v/(v^2-1)`. Since `f(i)=-i/2` and `f'(i)=0`,
the pair contribution has zero derivative in the real energy.
The remaining part gives `E_eta=0` and
`E_xi=4 beta a(1-b)/(1+b^2)`, which is nonzero.
Thus each pair `(E,G_2)` or `(E,G_3)`, in either sign choice,
has invertible real Jacobian. The inverse function theorem
isolates the anchor for each of these four choices; their
finite union is isolated as well.

## The two real projected contacts

Here `u=+/- (1+i)/sqrt(2)`, so `beta=-1` and
`Re C=0` at the anchor. All first derivatives of E vanish.
Use `v=i exp(x+i y)`; to first order `xi=-y, eta=x`.
Conjugate, swap the two nonzero-weight labels and divide the
triplet by `conj(v)`. This takes the local stationary branch
to itself, by its uniqueness and the anchoring equality for u.
It sends `v` to `1/conj(v)`, hence `(x,y)` to `(-x,y)`.
The signed edge sum is alternating under the label transposition;
the common complex scale multiplies E by the positive factor
`|v|^8`. Consequently `E(-x,y)=-exp(8x) E(x,y)`.
In particular E is divisible by x as a real-analytic function,
and its x-squared quadratic coefficient is zero.

It remains to compute the mixed second derivative. The exact
verifier obtains `u_v=-P_v/P_u` and differentiates
`C` in the eta direction to give
`E_xi,eta=2 Re C_eta+beta^2/2=1/2 +/- sqrt(2)`,
with the same sign as u. The pair contribution here comes from
`f''(i)=-i/2`; no second derivative of u is needed. Thus
`E_xy=-(1/2 +/- sqrt(2))` is nonzero. Also `G_x=+/-6` at
the centre for each surviving phase test. The implicit function
theorem writes each phase-zero branch uniquely as `x=x(y)`.
Its slope is nonzero because `G_y` is nonzero: the xi
derivative comes from the term involving `B_1=2 xi` and
has magnitude `4 |Im u|` for G2 or `4 |Re u|` for G3.
Therefore x and y are both nonzero at any sufficiently close
noncentral phase zero. Along such a branch the analytic
quotient E/x equals `E_xy y+O(y^2)` and cannot vanish.
This isolates both real contacts, including the one not
covered by the earlier explicit Cauchy neighbourhood.

Replay the exact derivative checks with
`python3 verify-coorbital-mixed-zero-weight-transversality.py`
(SymPy). This is an author result and does not complete the
intermediate complex sweep or the general six-body problem.

## Uniform lower margin on normalized triplet weights

There is consequently a positive lower bound for the smallest
of the three normalized weights among remaining physical
mixed-phase candidates. No explicit numerical value is asserted.

Indeed, the preceding quotient exclusions put d in a bounded
closed region separated from 0, -1, 3, 4 and -3/7. The leading
coefficient of the projection cubic stays bounded away from zero,
so its roots k are uniformly bounded. The reconstruction roots
are uniformly bounded as well; the certified squared-modulus
ratio bound and their sum one bound them away from zero.
The same-sign coincidences are absent from the reconstruction
discriminant outside the listed excluded values. An opposite-sign
coincidence would force k=1, but substituting k=1 into F gives
-2(d+1)^4. Thus no limit in this bounded region has equal squares.

If there were a sequence of positive candidates with one
normalized weight tending to zero, pass to a convergent
subsequence of its labelled t roots, unit-sum weights and
finite phase choices. At least two weights survive, since a
single nonzero weight cannot give a zero reciprocal moment.
If all reciprocal positions at the limit were projectively real,
their positive surviving moment would require both signs. Upon
a common scale, each square root would then be real or purely
imaginary; the unique same-type edge in the all-plus stationary
sum is nonzero real and the other two edges are purely imaginary,
a contradiction. The moment has rank two. Its cyclic null normal
is nonzero and varies continuously, reproducing the normalized
weights up to common scalar. The limiting shape is thus one of
the six contacts classified and isolated above. The sequence
would eventually enter its isolating shape neighbourhood,
which contains no positive candidate. This contradicts the
assumed approach and proves the lower-margin assertion.
