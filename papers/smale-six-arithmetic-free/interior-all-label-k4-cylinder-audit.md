# Fixed-ratio cylinders for a sourced four-clique

Author argument. This establishes that the relevant leading-pole
images are proper in mass space and excludes some generic competing
profiles. It does not yet exclude all strongest partners.

## Algebraic properness from the leading energy

Consider one ordinary literal K4 in the W auxiliary w class and
an opposite two-label V class. The V pair occupies two of the
W far z rows. Write x,y for the two V masses in matched row order,
r=x/y, a,b,c,d for the ordinary masses with a,b at those rows,
and T=a+b+c+d. Normalize W=1 and z_A=1; write z_B=-r, by the
V centroid. The W centroid is a*z_A+b*z_B+c*z_C+d*z_D=0.
The absolute w leading value of every ordinary label is 1
and that of the opposite pair is -T/(x+y). The normalized
leading z forces are consequently

    F=(a-T*r/(1+r), b-T/(1+r), c, d).

These equations are for the ordinary force after subtraction
of the signed auxiliary source, and the exclusively ordinary
w force is zero. The same formulas for the far entries hold
in connected K4+A5, with one of C,D the ordinary origin:
its z coordinate is identically 0, and the unknown origin
force then drops out of the argument. In that case T includes
the origin because it shares the nonzero leading W site.

For fixed ordinary masses use an algebraic system whose
variables include the z and w differences and the six
nonzero signed ordinary weights u_ij. Work on the open set
where all clique differences and x,y,1+r are nonzero. The
coordinate normalizations can be made in the homogeneous
leading equations; the z rescaling multiplies u by the
same z factor when W has been set to 1. The squared metric
identity is u_ij^2 z_ij w_ij=(m_i*m_j)^2, or differs by a
single nonzero common scalar after normalization. Use a
gauge retaining its constancy: z change of units can be
paired with inverse-cube change of units in the internal
w differences (and the same z change in u), so the identity
is then exactly in the displayed form. Here only the
deeper ordinary w differences change units; the auxiliary
leading W site and z-force right sides remain fixed. No
motion of the physical solution is implied by this gauge.

Each w equation is sum_j u_ij/(w_i-w_j)=0. Multiplying by
w_i and summing gives P=sum_(i<j)u_ij=0. Differentiate the
squared metric equation with fixed masses on any irreducible
component of the leading algebraic system. In its function
field of characteristic zero,

    0=dP=-(1/2) * sum_i(F_i dz_i + 0 dw_i).

Even a varying common scalar in the squared metric identity
would give only a multiple of P, so yields the same result.
By the fixed-mass W centroid and z_A=1, z_B=-r (and dz_O=0
if present), the last sum is T/(1+r) dr. T is positive.
Thus dr=0: r belongs to the constant field of the component.
Consequently for any fixed four positive masses only a
finite set of r can occur in this leading system. Equivalently
the argument works in the generic base function field (T
nonzero) and forces r algebraic over the four masses. Since
the leading pole conditions apart from w centre only depend
on x,y through r and (x+y)V=-T, they permit the common
opposite-pair scale freely. The mass-image closure of this
system therefore has dimension at most five and is a union
of cylinders for the labelled exterior pair. This is stronger
than scale-invariance of some necessary equations alone:
a vertical mass divisor detected by it must be a component
of this proper algebraic image closure. The divisor component
has that same scale symmetry, since a connected algebraic
torus cannot permute finitely many irreducible components.

This calculation uses complex algebraic leading systems, not
a physical positive-dimensional family at every height on the
scale ray. Real physical fibres might cease to be infinite
somewhere along that ray without invalidating a conormal or
polynomial identity known generically on the divisor.

## Scale-invariant rival obstructions

Log mass conormals are unchanged (up to common scalar) on
each exterior scale orbit of such a cylinder. Their exterior
entries are nonzero opposites; the value in the W=1
normalization has magnitude T*r/(2*(1+r)). This permits a
uniform test on any competitor whose necessary relation
would have to hold on the cylinder.

* A pure split ordinary six-edge pole consists of two
  literal triangles, with all log-normal entries nonzero.
  The normal restricts on each to the negative opposite
  edge residue (by the cyclic residue sum). In an
  unsourced exclusive column, the second-coordinate
  differences are proportional to the squared edge
  masses divided by the cubed opposite residues. Hence
  the sum of those three quantities is zero. Pick a
  triangle containing at least one scaled label. Scaling
  one of its masses gives one term of degree 0 and two
  of degree 2; scaling two gives one degree 4 and two
  degree 2. The unique term cannot vanish, so neither
  case gives an identity. A pair cannot scale all three.

* The six-mass mixed-ten cubic is
  (x+y+v+h+o+d)*(h*x-y*v)+h*o*d. Its coefficient
  support under joint scaling of any two arguments is
  sign-definite at some degree, except for (y,h) and
  (v,h) (exact index check in the companion script).
  In either exception the leading coefficient first
  forces h*x=y*v at scale 1, after which the strictly
  positive h*o*d term cannot vanish.

* The five-mass mixed-ten formula and six-mass mixed-eleven
  formula have the common form

      d^2 = A*B / ((T+S)*(A^(1/3)+B^(1/3))^3),
      A=x^2*T, B=v^2*S, T=x+y+h,

  with S=v or S=v+e respectively. All entries and roots
  are positive. Compare lambda->0 and lambda->infinity
  when the candidate exterior pair is scaled by lambda.
  Positivity makes the exponent of every sum the minimum
  or maximum respectively, with no cancellation.
  The companion exact enumeration finds no two-argument
  scaling compatible with both ends for five masses. If
  only one scaled label is present in the five-mass
  equation, its nontrivial dependence on that single
  positive argument already suffices (for x,v tend to 0,
  for y,h to infinity, and d is the origin). Both scaled
  labels cannot be absent because six labels are in use.
  For six masses only (y,e) and (h,e) survive. In either
  case x,v,d are fixed; the displayed ratio becomes the
  positive nonconstant analytic function of T/S obtained
  by dividing numerator and denominator by S^2. It
  tends to zero as T/S tends to 0 and is not identically
  constant. Thus T/S must be constant along the scale
  path. Equality of the constant and linear fractions
  of T and S gives one relation among the other masses;
  the displayed formula fixes d^2 independently, giving
  codimension at least two and ruling out a divisor.
  None of these arguments assumes a way of continuing
  physical solutions along the scale orbit.

## Specific remaining obstruction

One would like all strongest poles on such a cylinder to keep
the same opposite pair, after excluding any profiles without
a 4+2 split. Then the already audited cross-group pole/zero
argument applies to A6. It also applies to K4+A5 with that
same pair: the ordinary origin has a deeper z absolute value
than the far rows, and a cross edge involving it has at most
far-row z depth, so cannot vanish. Distinct-row cross poles
exist regardless of the origin. The scale-symmetry alone
does not distinguish two different opposite pairs: two
distinct coordinate scale directions can both be tangent to a
hypersurface. Another outstanding profile is the shared-label
O3--A6--O3 polynomial family (or split O6+A6), whose resultant
cannot be ruled out by the above scalar exponents alone.
These issues are specific obstacles, not counterexamples to
finiteness.

## The five-label sourced clique has a proper image too

For connected K4+A4 with ordinary masses o,a,b,c, take the
ordinary origin at z=0. The extra auxiliary mass e shares
row A; the other two rows have masses b,c, and the whole
five-label detector shares the common nonzero leading w
value W=1. The three far force entries are the row totals
(a+e,b,c); the origin force is irrelevant since its z
differential vanishes. Fix o,a,b,c and differentiate the
far centroid. On the leading variety the same ordinary
energy argument gives

    0 = (a+e) dz_A+b dz_B+c dz_C = -z_A de.

The far row coordinate z_A is nonzero. Consequently e is
constant on each component in the fixed ordinary-mass
fibre. The image is again proper, with the sixth mass
free by the strongest equations. This avoids extrapolating
from the exclusion of K4+A4 as a partner of a different
known detector.

If a divisorial component is detected only by this shape
and all its partners have the same five-label support,
the one-exterior pole argument used for O3+A4 works
unchanged: the exterior w leading site is opposite to the
five core labels, its z coordinate is deeper than gamma,
and the only candidate positive exterior edge uses the
unique origin. Its fixed A and z force would demand the
ratio -2, against the mass-centre ratio in (0,1). A far
row supplies an exterior-distance pole. The unresolved
step for this route is the strongest partner restriction,
not the local exterior-zero proof.
