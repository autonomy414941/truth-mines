# Scale selection and inherited stiffness at the one-primary vertex

This is an author audit of the physical scale selection used by the
[vertex argument](one-primary-one-positive-satellite-vertex-addendum.md).
It assumes the primary-centred boundedness and absence of primary
collisions needed to take the initial physical limit. It is not a
formal verification of those compactness inputs.

The normalized mass of one satellite tends to one. Form occupied
sites by taking the limits of all relative positions. Weighted
mean relative forces cancel internally, so every site is on the
unit circle. In the angular mean of a site not containing the
dominant satellite, divide by total satellite mass S. All other
sites except the dominant one have vanishing relative mass.
The limiting one-source torque, with the sign of the relative
residual, is
```
f(theta)=sin(theta)*(1-(2-2 cos(theta))^(-3/2)).
```
Its noncollision real zeros are plus/minus pi/3 and pi. Its
derivatives there are respectively 9/4 and -7/8. Thus every
initial soft site has nonzero normalized angular stiffness. The
dominant site has angular gauge fixed and is treated separately.

## Diameter dichotomy

For a cluster of mass m and diameter D, the weighted virial
inequality gives m<=C D^3 for bounded exterior force secants,
without lower bounds on the individual mass fractions. Partition
its labels by distinct limiting locations in D units; these
coarse classes have at least two distinct positions. Their
weighted means cancel intra-class interactions exactly, and all
interclass forces in dimensional units are O(m/D^2), regardless
of whether the target class fraction vanishes.

At the dominant site m is comparable to S. The angular extreme
rows give angular width at most C(S/m)D^4, since the exterior
torque is Lipschitz with constant O(S) there. If D were much
larger than the cube-root mass length, the coarse radial mean
differences divided by D, with radial stiffness three, would
force identical radial coordinates. The angular bound already
forces identical tangent coordinates in D units, contradicting
distinct coarse classes. Thus the dominant node is radial at
the cube-root mass length.

The same angular bound holds at each soft node with bounded
exterior torque derivative after division by S. If D is
comparable to m^(1/3), the width is O(S D), and this is again
a radial node. Otherwise, along a subsequence,
D/m^(1/3) tends to infinity. The projected radial mean
differences divided by D force the coarse positions to differ
only tangentially, since the interaction contribution tends
to zero and the radial stiffness is three. In particular the
angular width is comparable to D. The extreme angular bound
now implies that mu=m/(S D^3) is bounded. If mu tended to zero,
the angular mean difference between any two distinct coarse
classes, divided by S D, would tend to h times their nonzero
tangent separation, where h is the nonzero limiting exterior
angular stiffness. The bounded normalized exterior derivatives
and the o(D) radial difference justify using just the tangent
derivative here. This is impossible. Hence the tangential scale
is comparable to (m/S)^(1/3). These two branches exhaust the
diameter ratios after subsequence extraction.

## Tangential stiffness stays positive below a tangent node

In the tangent branch, the normalized coarse law is
```
h (x_i-x_bar)=sum_(j!=i) b_j (x_i-x_j)/|x_i-x_j|^3,
```
with b_j nonnegative and summing to one. Subtract the leftmost
row from the rightmost. Each summand in the difference is
nonnegative, and for each possible source at least one extreme
row has a strictly positive contribution to the difference
(the source's own force is omitted). Therefore h>0 even if some
or all extreme fractions vanish. For positive weights, ordered
shapes are nondegenerate by strict convexity. The derivative of
each scalar test row for a zero weight is h plus twice the
positive-source inverse-cube sum, hence strictly positive.

For a child at tangent location x, a separated sibling in the
parent units contributes 2 b_j/|x-x_j|^3 to the child's inherited
normalized angular derivative. Indeed the same-line derivative
of (x-x_j)/|x-x_j|^3 is -2/|x-x_j|^3, and the force is subtracted
in the residual. The differentiation of the torque projection
instead of the force contributes only O(L) after division by S,
where L is the parent length: the sibling force itself has size
O(S L), and the derivative of the projection is bounded.
The other derivative terms from that parent remain bounded,
and its radial stiffness is still three because the full sibling
force derivative carries a factor S. Thus the child is soft with
strictly positive limiting h+2W, even when W=0. The separated
sibling coefficients are holomorphic at positive limiting gaps
in parent units; at a child with length o(L) their normalized
Taylor derivatives approach these values. No lower bound on a
child mass fraction is used.

At a radial node with strictly negative limiting tangent
stiffness, an oversized diameter is impossible by subtracting
coarse mean force rows and using both nonzero exterior
stiffnesses. At radial scale the centered transverse weighted
force identity places positive weights on the radial line;
zero-weight tests are radial as well, since their transverse
row has strictly negative derivative. The earlier weighted
virial comparison forces the fraction of any unresolved smaller
collision child in this radial scale to tend to zero. At least
one positive sibling contributes W>0 and the inherited stiffnesses
are then (h+2W,k-W), with h positive and k nonpositive for the
parent. This gives another nonsingular radial node. Every branch
passes through strictly fewer labels on moving to a child.

This checks the diameter choices and sign of inherited stiffness
in the vertex argument, to be combined with the separate
[relative-row factorization](one-primary-vertex-relative-rows-addendum.md).
A full boundary theorem still requires a coherent independent
audit of the initial compactness, all regular coarse systems,
the other support faces, and the signed angular pole reductions.
