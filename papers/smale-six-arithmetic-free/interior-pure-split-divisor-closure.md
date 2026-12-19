# Pure split O6 with three shared rows as the detector

Author argument and exact modular witnesses. This closes the generic
positive divisorial case, conditional on the inherited strongest-depth
profile list and earlier rival closures. It does not address exceptional
intersections. Unlike the split O6+A6 proof, we do not assert that all
cross distances are nonzero at the pole.

## The generic parameterization and its partition

A pure split strongest ordinary group consists of two literal
triangles with different coarse sites in at least one column.
Call that column w. If there are at most two common fine z rows,
the force in either triangle on unmatched rows vanishes.
The possible force contributions on its at most two common
rows have zero total and zero moment (the latter is the cyclic
residue sum from its exclusive w force). Thus they vanish as
well. The two literal triangles have separate source-free
three-mass resonances on disjoint labels, which together have
codimension at least two. In particular if the z coarse
classes are also distinct there is no divisorial detector.

Otherwise normalize the three rows shared in z to (0,1,alpha).
Write the two mass triples (x,y,h),(u,v,j) in that row order.
The signed cyclic edge ratios in the two triangles are
(-1-theta,theta,1) and (-1-psi,psi,1). The same exclusive
cubes as in the three-row sourced audit imply

    h^2/x^2=(1-alpha)*(1+theta)^3,
    y^2/h^2=-1/(alpha*theta^3),

and the corresponding identities for j^2/u^2 and v^2/j^2.
Thus the mass data lie in the image of a five-parameter cover
with free x,u,alpha,theta,psi. The four square classes are
independent: the valuations at theta=-1 and theta=0
distinguish h/x and y/h, and those at psi=-1 and psi=0
distinguish j/u and v/j. This domain is irreducible over C.
For fixed masses the parameter fibres are finite by the
ordinary shape sextics and the finite cube phases; the mass
image has dimension five. Thus it contains a detecting
divisor as its unique possible generic locus, and actual
leading data over such a divisor are dense in the cover.

For each triangle the z-force vector on its three rows
lies in the one-dimensional space annihilated by 1 and z:
its total vanishes and its weighted moment is the sum of
the ordinary residues, also zero by the w-force balance.
The two vectors cancel because z rows are common between
the two triangles and there is no auxiliary term. Neither
vector can vanish generically (if either vanishes, both
do, forcing the two independent source-free resonances).
Thus, after scaling the first cyclic weights to (-1-theta,
theta,1), multiply the second list by the negative ratio
of their forces at row alpha. This is a rational normal
formula in the parameter space, since each vertex
normal is its incident degree sum, the negative opposite
ordinary residue. In particular each triangle's normal
sum is zero.

The companion script uses exact F_1009 witnesses satisfying
the parameter equations to establish that none of the 60
other nonempty proper subsets has identically zero normal
sum. Each sample lifts through the four simple square
equations with nonzero derivatives. In particular all six
normal entries are nonzero generically, their only
identically zero pair-partition sums are the two triangle
sums, and there is no opposite-equal pair. All five-label
mass projections are dominant. This excludes all smaller
single-group rivals, the isolated rank-one auxiliary
case with its multiple zero sums, the shared-label
O3--A6--O3 (whose generic normal has none), and the
connected K4+A5/A6 (opposite pair). The same-depth
sourced split O6+A6 and the mixed single ordinary
triangles are independently closed as generic detectors,
and the mixed-ten/eleven six-mass alternatives also
fail in 720 assignments each in the companion script.
Other geometric and source-free reductions are those
of the inherited shape list.

Consequently at all matching positive strongest poles
the two triangles are the same label partition (even
if the roles of the coordinate columns interchange).
Moreover their nonexclusive shared rows must match by
the same label bijection. To see this, fix an ordering
on each triangle by the original labels. Within that
ordered triangle the cyclic weight ratios are fixed
by its normal ratios, so the relative row coordinate
alpha is uniquely fixed by the cubic metric identity,
e.g. alpha=-h^2/(y^2*theta^3). A different row bijection
between the two triangles would give two distinct
affine identifications of the same three-point shapes,
hence a nonidentity affine permutation of the
three points. The nontrivial permutations require
special values of alpha (a 3-cycle requires
alpha^2-alpha+1=0 and a transposition requires one
of -1, 2 or 1/2). Since alpha is free in the
irreducible cover this cannot be generic.

## The sign obstruction for nonmatching cross distances

Take one allowed strongest pole and use the rotation
gauge to give the two internal difference depths of
each ordinary triangle the common value gamma>0.
The w difference between the two triangle centres
has a depth delta<gamma, and every cross w difference
oriented from the first triangle to the second has
that same leading value. All cross z differences
have depth at least gamma because there is one z
coarse class with the three shared rows. Their
centre difference Z has depth at least gamma too.

On the completed fixed-mass complex curve containing
a physical arc, inertia I is a positive constant C.
Its decomposition by the two clusters is

    C=I_A+I_B+mu*Z*W,

with W their w centre difference and mu>0 the
reduced mass. Both internal inertias tend to zero
because all their ordinary squared distances have
positive depth. Thus ZW tends to a nonzero
constant, so delta<=-gamma.

For any nonmatching pair of cross labels, its z
difference has depth exactly gamma, so that its
squared distance has depth gamma+delta<=0.
In particular no such cross distance can vanish
at a matching strongest pole. Since the same row
bijection holds at every positive strongest pole,
a fixed nonmatching cross distance has no zeros on
the completed curve: a zero would create a
positive ordinary order and thus a pole of the
kind just analyzed. A rational function without
zeros on a complete curve is constant. Here its
squared distance constant is strictly positive,
because that curve contains the physical arc.

Finally choose two distinct rows i,j. The two
cross squared distances between A_i and B_j and
between A_j and B_i are both such constants.
If delta<-gamma they would have poles, contradiction.
If delta=-gamma their nonzero limits at this pole
are opposite: the leading z differences are
z_i-z_j and z_j-z_i while the leading oriented w
difference is the same for both edges. They cannot
both be positive constants. This contradiction
closes the generic pure split divisor without
having to exclude weak zeros of matching-row distances.
