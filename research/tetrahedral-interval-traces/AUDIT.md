# Audit map for the proposed full-interface second variation

Status: author reduction, not independently audited. No global claim.

Use unit simplex vertices v_i with v_i.v_j=-1/3 for i distinct.
C_i is where v_i wins; its extreme rays are -v_j, j distinct from i.
F_ij has the two rays with labels outside {i,j}. Orient its normal
outward from i. Let K_t(x,y)=exp[-(|x|^2+|y|^2+2t x.y)/(2(1+t))].
At x on F_ij, set m_ij=partial_N(V_i-V_j), with V_i=int_Ci K_t.
Differentiation in the normal x direction is t times differentiation
in the normal y direction. The divergence theorem therefore gives m/t
as twice the integral over F_ij plus one half times each integral
over the four adjacent faces. All contributions are positive.

Compute the second variation of sum_i int_Ci int_Ci K_t for smooth
normal velocities supported away from face edges. Dividing by two gives
the diagonal form int m f^2 plus the double integral of K_t with signed
face incidence Gram coefficient, where a face has incidence +1 at i
and -1 at j. This follows by differentiating each indicator in the
double integral; moving the boundary evaluation point supplies m.
Stationarity makes acceleration terms vanish. Thus normalized Hessian
is I+B_t, B_t having the Gram kernel divided by sqrt(m_F(x)m_G(y)).
The trace estimates use its Hilbert-space closure.

## Spectrum bookkeeping

Translations have eigenvalue +1/t: the boundary term from translating
all cones equals the derivative in y integrated over each cone,
whereas m uses the derivative in x. On the tie plane the tangent
derivatives of V_i-V_j vanish. Rotations have eigenvalue -1 because
rotating both the input and the partition preserves the zero
potential difference; their two differentiation terms cancel.
The modes are three independent each. The symmetric group on four
labels acts by its standard representation on translations and its
sign twist on rotations (the exterior square in dimension three).
The trivial representation is absent because transposing the two
face labels fixes its points and reverses its normal. Each eigenvalue
on any remaining irreducible type has multiplicity at least the
dimension of that type. At t=1, a total square trace <9 therefore
excludes any additional modulus >=1 in the two three-dimensional
types (six known units already). The sign and two-dimensional types
are handled by square traces <1 and <2, respectively.

## Scalar kernels and cutoff

On F_01 with ordered ray coordinates a>=b and c>=d let
A=exp(-2ac/3), B=exp(-2ad/3), C=exp(-2bc/3), D=exp(-2bd/3).
Write H=exp[-(|x|^2+|y|^2)/4+(a+b)(c+d)/6].
For the sign type the contracted full-face sum is
2H(AD-D+B); antisymmetrizing c,d gives 2H(AD-BC-A-D+B+C).
For the two-dimensional type take the sum-zero action on the
three unordered pairings, with reference unit vector
(0,1,-1)/sqrt(2). Each adjacent-face overlap is plus or minus
one half, with coefficient signs opposite to the sign type.
The pre-antisymmetrized sum is H(2AD+D-B), giving
H(2AD-2BC+A+D-B-C). Multiply its resulting scalar squared trace
by two. The full squared trace follows by summing squared Gram
coefficients over the six faces and using the two orderings on
each face. It has weights (48,48,24,24,24,24) on the squared
exponentials (AD,BC,A,D,B,C). Common face Jacobians cancel the
Jacobians of m. See the source for the same order.

The shared card supplies the geometric tail proof and arithmetic
gates. In particular the discarded squared Hilbert--Schmidt norm
is <5.45e-6. In the box, the rescaled weight is bounded below by
its positive midpoint sum times exp(-h^2/6), and the tangent of
the logarithm of that sum bounds each cell's denominator. Equal
coordinate cells have half weight by coordinate reflection.
The quadratic numerator remainder is bounded above by h^2/3
for the full square trace and in modulus by h^2/2 for each linearized
signed kernel term. Weighted Cauchy--Schwarz bounds the squared
absolute-term norms by 5/6 and 2/3 of the corresponding total bound.
Thus the signed norm errors are <.16 at h=.33; the tail adds <.002335.
This is why the finite-box program checks 8.9, .67 and 1.40.

## Finite negative correlations

Project -t x onto the common cell cone C to lower-bound m_t by
integrating over a translated small sector in a containing face.
For x.y=-c|x||y|<=0, comparison with the best ray in the partner
direction gives d(-t x,C)^2+d(-t y,C)^2 <=t^2(1-c^2)(|x|^2+|y|^2).
In the tetrahedral cone c<=1/sqrt(3), by the coordinate support
argument in the notes. Substituting into the squared normalized
kernel gives a uniform Gaussian exponent (1-c)^2/4 or stronger.
This proves Hilbert--Schmidt convergence at t=1, and the spectral
gap, with three exact rotation modes, transfers to t<1 close enough.
Extra Euclidean dimensions tensor the operator with the
Ornstein--Uhlenbeck multiplier (-t)^j. The translation eigenvalue
+1/t times degree one yields exactly the extra ambient rotations;
all other new modes are stable. This is second variation, not
unrestricted local or global optimization.
