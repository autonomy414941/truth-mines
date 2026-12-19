# Matched cross covers of a sourced four-clique: exact nonidentity witnesses

Author certificate. This removes the two specifically matched-cover
cases of the opposite-pair graph analysis, not the balanced six-label
case or the remaining five-label strongest-partner problem.

## The two log-normal patterns

Suppose a generic positive mass divisor allows several sourced K4+A5/A6
strongest poles. Every exterior pair is an opposite nonzero log-normal
pair. Use the complete opposite-normal graph and the two candidate
cross-distance covers of the split-triangle-scale audit. The outstanding
matched case of a two-block 2+2 signed normal has a complete K2,2 on four
labels and two zero normals. Its two covers are its two colour sides.
If at a pole neither cover gives a distinct-row cross distance, the
two covered pairs must both match their corresponding rows. Normalize
those rows of the ordinary clique to z_A=1,z_B=-r, and let p,q
be the exterior masses at A,B respectively, r=p/q. With W=1,
the exterior normal is (-K,+K), K=T*r/(2*(1+r)), where T=a+b+c+d is
the ordinary clique mass total. Matching both covers forces the
ordinary normal (N_A,N_B,N_C,N_D)=K*(-1,1,0,0). The divisor
equation is a*p/(b*q)=C for some positive constant C, hence
r=C*b/a. Indeed this monomial's logarithmic gradient is the
fixed normal up to common scale and sign.

For the five-label star the sole cover is the centre with the
isolate, whose log-normal entries have ratio 1 to 3. If it is
matched, use this row as A and the other exterior row as B.
The four ordinary entries are K*(-3,1,1,1), and the divisor
satisfies a^3*p/(b*c*d*q)=C, so r=C*b*c*d/a^3. Thus in either
case the ordinary masses can vary independently on the divisor
with the displayed ratio and a fixed positive C. It suffices to
rule out generic occurrence of the matched shape on any one of
these binomials, even if an individual parameter choice does
admit a matched pole.

## Necessary equations and degree bounds

Write z=(1,-r,t,-(a-b*r+c*t)/d), S=2*(1+r).
Use numerator vectors

    Nnum = T*r*(-3,1,1,1) or T*r*(-1,1,0,0),
    fnum = (S*a-2*T*r, S*b-2*T, S*c, S*d),
    Dnum_i = Nnum_i - (1+r)*m_i*z_i.

The z-force moment is Q=sum(Dnum_i*z_i-fnum_i*z_i^2)=0,
of total degree at most three in t,r and t degree two.
For K4+A5 the ordinary origin is one of C,D and its
z coordinate is zero, so the same moment is necessary
regardless of the actual origin force. Neither A nor B
can be the origin: both rows are exterior far auxiliary
rows. The same barycentre applies.

Let v1=z_A-z_B, v2=z_A-z_C, v3=z_A-z_D and let
H=v1*(v3-v2). It is nonzero at an admissible literal
clique. With an unnamed variable p for the scaled AB
weight (not the exterior mass p above), the AB and AC
numerators are

    X=p*H,
    Y=v1*v2*(fnum_A*v3-Dnum_A)-p*v2*(v3-v1).

The remaining weights follow from the four degree sums
G_i=Dnum_i*H. The four exclusive w-force cubics F_i sum
cubes of these weights multiplied by directed z differences
and divided by the squared edge masses. They have a common
p-root at each admissible pole. Use fixed cubic Sylvester
resultants R_j=Res_p(F_0,F_j), j=1,2,3, including all
pair sums of these three R_j as additional necessary
polynomials on Q. The p^i coefficient of each F_j has
total (t,r) degree at most 13-2*i and t-degree at most 7-i.
Each degree-three Sylvester term has six factors and
p-index sum 9. Thus R_j and its sums have total degree
at most 60 and t-degree at most 33. The padded t-resultant
with Q has degree in r at most 2*60+33*3-66=153:
its factors' t-index sum is 66. Substitution of r as
a constant multiple of C at fixed ordinary masses does
not increase this bound.

## Exact specialized certificates

For each normal pattern and each of (a,b,c,d)=(2,3,5,7),
(3,4,2,5), interpolate six polynomials in C over F_1009
from 154 distinct inputs where Q has invertible leading
coefficient (the only excluded input is r=-1 in these
samples). Work in the quadratic quotient of Q, compute
the six fixed cubic Sylvester determinants and their sums,
then return the quadratic norm times Qlead^33. This is
the padded outer resultant as a polynomial, even if the
inner polynomial's t degree drops. Explicit out-of-grid
evaluation checks the interpolation. All twelve degree
checks in each pattern reach the universal bound 153;
the gcd of the twelve polynomials is one.

The two choices of positive ordinary masses are only
specializations of necessary polynomials in the ordinary
masses and C. If a fixed complex C made a matched pole
possible generically across the four ordinary masses,
all such polynomials would vanish at that C for both
specializations. They have no complex common root:
degree 153 survives reduction and the finite-field
homogenized gcd is one (no common root at infinity
either). Equivalently the finite quotient by any first
degree-preserving polynomial is spanned by the ideal of
the others; the corresponding full rank lifts over Q.
This rules out the matched pole generically on each
of the two binomial types. No use is made of treating
a generic finite-field point as a positive physical
configuration.
