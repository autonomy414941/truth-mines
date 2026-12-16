# Rational elimination for the positive anisotropic triple

This note supplies an alternative to the monodromy step of
Section 1 of the companion binary-intermediate draft. It also
gives a uniform, non-sharp bound. Let H=diag(a,b), a,b>0 and
a≠b, and let the three fixed label masses w_i>0 sum to one.
For the centered anisotropic equations with positive physical
distance branches, there are at most **168 noncollinear**
configurations in the given coordinate system, or **180**
including collinear ones. The counts are for labeled bodies,
with no identification by reflection or axis signs. These are
bounds for the limiting three-body model, not for the
six-body physical spectrum. The complex isolation conclusion
does not require a real Jacobian to be invertible.

## Laurent coordinates and single rational eliminant

Use the companion notation: s_e=r_e^(-3) are independent
linear coordinates on the symmetric force Laplacian L, and
G=sum_e D_e d_e is the coordinate Gram matrix, with
d_e³=s_e^(-2). At a noncollinear solution [L,G]=0 and
(tr L,det L)=(a+b,ab). In orthonormal label coordinates
put tau=(a+b)/2 and rho=(a-b)/2. Parametrize this complex
conic by q in C* using
L = tau I + rho [[X,Y],[Y,-X]],
X=(q+q^(-1))/2, Y=(q-q^(-1))/(2i).
Then X²+Y²=1. Each s_e is a Laurent polynomial with exponents
-1,0,1. It has constant term tau: when all the s_e are equal,
L is that common scalar times I, since the normalized weights
sum to one. Its two nonconstant coefficients are nonzero:
the real linear functional s_e on the trace plane is not
constant, as follows from the independence of the three edge
forms, and its two nonconstant complex coefficients are
conjugates. Each s_e therefore has two finite nonzero
roots counted with multiplicity (either simple or double),
and a simple pole at both ends of the q-line.
The zero sets of distinct s_e in C* are disjoint,
since two zero edge coefficients would give rank at most one
but det L=ab>0.

Let g_e(q) be the one independent entry of [L,D_e].
It has zero constant term and nonzero q and q^(-1)
coefficients. In fact D_e is real symmetric and nonscalar
(the dual squared-distance constraints have zeros), and the
commutator with traceless symmetric matrices is a nonzero
real linear functional. Thus any zero of g_e in C* is simple.

Set A_e=g_e³/s_e². Since the three quantities g_e d_e
sum to zero and their cubes are the A_e, the elementary
identity x³+y³+z³=3xyz for x+y+z=0 gives the single
necessary rational equation
R(q)=(A_1+A_2+A_3)³-27 A_1 A_2 A_3=0.
No choice of a cube-root branch is needed for this implication.

For any edge e, at least one of its s_e zeros is an actual
pole of A_e. If s_e has two simple zeros, g_e cannot vanish
at both: otherwise q g_e and q s_e would be proportional
quadratics with the same pair of roots, contrary to their
different middle coefficients. If s_e has one double zero,
at most one zero order of g_e can occur there, so the pole
of A_e has order at least 4-3=1. At the resulting pole of
A_e, the other A_f are holomorphic, and the triple-order
pole of the first term in R cannot cancel the at-most-single-
order pole of the product. Thus R is not identically zero.

At a finite zero of s_e of multiplicity m, the pole order
of R is at most 6m; over the three s_e this totals at most
36. At 0 and infinity each A_e has pole order at most one,
so the two further bounds are three each. The rational
function R on the projective line hence has at most 42 zeros,
counting multiplicities. Physical configurations have q in
C* and all distances nonzero, so there are at most 42
possible Laplacian matrices. For each L the physical values
d_e are uniquely specified by positive s_e. The Gram G
is then unique. Its decomposition into the two fixed,
distinct L eigenaxes permits at most two choices of sign
on each coordinate vector, hence at most four configurations.
This gives the bound 168. For collinear configurations there
are two possible coordinate axes and six orders on each;
the one-dimensional positive-mass central-configuration
argument gives a unique centered normalized configuration
in each order. This gives the additional 12.

## Use in the complex-isolation argument

Locally complexifying a collision-free real physical phase
fixes its distance branches. The rational necessary condition
still holds on these branches. For each of the finitely many L
there are at most finitely many cube roots of each d_e, hence
of G. The two distinct bilinear L-eigenaxes are nonisotropic
and determine the coordinate vectors from G up to finitely
many signs, as in the companion argument. Thus all complex
noncollinear sites are discrete. The horizontal Jacobian at a
real collinear site is invertible, and any nearby complex
collinear configurations stay on its H axis, so there is
no positive-dimensional local complex fibre at such sites
either. The argument here assumes strictly positive w:
zero-weight limiting charts are not replaced by the bound.

The identity and Laurent templates are checked exactly by
`verify-anisotropic-rational-elimination.py`. Compare
[Moczurad–Zgliczyński, Sections 5–7](https://arxiv.org/html/2109.09110v1)
for the anisotropic model and selected equilibrium
classification/computation. No priority or sharpness claim is made.
The role of this note is to give a short algebraic replacement
for a key finite-fibre step in the existing draft.
