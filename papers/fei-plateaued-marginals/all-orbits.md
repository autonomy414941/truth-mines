# Limits of separate spectral feasibility tests

This is not a counterexample to FEI. It strengthens the unrealizable
probability distribution in the README. All individual affine orbit
mean/second-moment tests hold simultaneously, and the Boolean convolution
equations on any separately selected subgroup of logarithmic rank admit
a shared phase assignment. The phase assignments need not agree between
subgroups. With all equations present a degree-eight certificate does
detect the inconsistency.

## Construction and exact normalization

Take the transversal example with four groups on either side, r a power
of four, n=8r and N=2^n. Choose a positive power-of-two amplitude a so
M=N a^2 is of order r^(-3/2). Scale the old nonconstant amplitudes by c,
where (3/4)(1-c^2)=M, keeping the old constant amplitude 1/2. Round
each old amplitude down to an odd multiple of a, and give each other
label amplitude a. The mass is at most one: before rounding the old
mass is 1-M, and the floor occupies fewer than N labels. The missing
mass is o(M): omitting a polynomial-size set costs only poly(r) a^2,
and rounding the old amplitudes costs poly(r) a. In a^2 units every
square equals 1 modulo eight, N is divisible by eight, and 1/a^2 is
also divisible by eight. Thus upgrading the exact requisite number
of new labels from a to 3a gives mass one. There are o(N) upgraded
labels. Write q for this squared-amplitude distribution and p for the
old transversal distribution. Their total variation distance is O(M);
hence entropy differs by at most h(O(M))+O(M)n=o(1), and the increase
in mean degree is at most O(M)n=o(1).

For a center s and a rank-d subgroup U, the orbit average of the
modulated sign would have mean m=sqrt(q(s)) and second moment
q(s+U-perp). The orbit lattice has spacing Delta=2^(1-d); the least
second moment at mean m is the linear interpolation of x^2 on its
two adjacent lattice points. Above m^2 the required correction is
at most Delta^2/4, at most m Delta when m<=Delta, and at most
Delta |m-1/2| when 1/2 is a lattice point. These follow by multiplying
the distances to the adjacent endpoints. At rank zero the sole
test is second moment one.

For d<n each fiber contains at least half its size in noncenter
labels, all at amplitude at least a. The extra mass is therefore at
least (M/2)2^(-d). For s nonzero the maximum amplitude is O(r^(-2))=
o(M), so this floor pays both cases m<=Delta and m>=Delta. At the
zero center and d>=2, |m-1/2|<2a=o(M) and the same floor pays.
At rank n every amplitude is already on the orbit lattice.
For d=1 at the zero center, the directional odd mass is at most
c^2/2+M/2+o(M) <1/2: the dense floor contributes M/2 and its
upgrades cost o(M). This proves the remaining test. All labels are
nonzero, and all amplitudes are multiples of the finest Walsh grid,
so the degree granularity also holds in every affine frequency basis.

The noise tests in the README still hold: at nonzero centers the
maximum amplitude is o(1), and at the zero center the total level-one
mass in any affine basis is at most n times the largest nonconstant
mass, which is o(1). The constant-center minority bias tends to 1/4
from above; the same strictly positive margins in the README apply
by continuity on the compact interior, with the endpoint slope
bounds unchanged in a sufficiently small neighborhood of 1/4.

## Exact phases on a selected subgroup

For t nonzero, write its equation as the vanishing of the sum of
unordered products over the perfect matching {s,s+t}. Work in a^2
units, so unsigned amplitudes at each vertex are odd integers. Let
D be a selected subgroup with Q=2^d elements; enlarge it by at most
one dimension to make d even. Take Q<=r^(1/8). Cosets with any
amplitude other than a occupy at most poly(r)+poly(r)/a points'
worth of affected cosets, o(N/Q). Indeed the upgrade count is bounded
by (poly(r) a+poly(r) a^2)/(8a^2). All other cosets are clean.

Assign independent random signs on affected cosets. Each fixed
matching has independent signed products, and the sum of squared
weights before dividing by a^4 is at most max_{s!=0} q(s), since
each pair has a nonzero endpoint and its other masses sum to at most
one. Hence some sign assignment has every residual bounded by
O(sqrt(Q)N/sqrt(r)) using the sum of the Q residual second moments.
Modulo four a matching sum on each coset is Q/2 minus twice the
number of negative products, whose parity is the parity of the
negative residues at all vertices. Thus the residues modulo four
are common to all nonzero t. For Q>=4 this common residue is even.
If needed, place one odd-parity clean sign pattern to make it zero.

On a clean coset, the mixed difference of the correlations obtained
by flipping two positions i,j is zero at every shift except i+j,
where it is four times a sign. Either orientation is obtainable
using 2Q clean cosets: start with all Q character modulations of
each of the two negatively charged patterns, whose correlation sum
vanishes; replace the respective unmodulated patterns by the two
positive patterns. Consequently the residual is canceled with
O(Q^(5/2)N/sqrt(r)) clean cosets. This is o(N/Q) in the stated range.
Fill all unused cosets by an even-dimensional bent sign, whose
nonzero correlations vanish. Rank zero is vacuous. This proof gives
exact integer equalities, not merely small rejection probability.
It does not give an assignment valid across different selected D.

## Global refutation for this law

For the two flips specified in the README, let A and B be the zero
and one A-side orbit coefficient, and let P be the old transversal
part of B. The old law has zero orbit-coefficient variance off the
constant atom, so E(A-1/2)^2=o(1). The squared error E(B-P)^2 is
o(1) because the added spectral mass is o(1). On an actual sign orbit,
A=1/2 forces |B|=1/2, and the other possible A values are at distance
at least 1/2. Thus B^4 <= 1/16+(15/4)(A-1/2)^2.
But the row decomposition P=sum x_i P_i(y) on any one of its four
groups gives E P^4 >= 3(E P^2)^2-2 sum E P_i^4 = 3/16-o(1).
Indeed E P_i^4 <= 9^3 (E P_i^2)^2 by Bonami, and all row masses are
O(1/r). Also ||P||_6 is bounded. Cauchy-Schwarz on
P^4-B^4=(P-B)(P^3+P^2 B+P B^2+B^3), with |B|<=1, gives an o(1)
difference, a contradiction.

These inequalities also hold under a degree-eight pseudoexpectation
in the coefficient signs, with their square-one equations and all
phase equations imposed. In place of the pointwise orbit inequalities,
use the sixteen four-sign indicator polynomials: each indicator
equals its square modulo the four square-one equations, in degree
eight. This certifies both the bound on B^4 and B^6<=1. The moment
upper bounds on P and P_i follow by bounding each phase monomial by
one using pseudo-Cauchy-Schwarz, then applying Bonami to the
absolute-coefficient polynomial. The fourth moment expansion and
its variance lower bound are sums of squares. For the difference
bound use pseudo-Cauchy-Schwarz and
(P^3+P^2 B+P B^2+B^3)^2 <= 8(P^6+B^6), a sum-of-squares inequality
by (u-v)^2(2u+v) with u=P^2 and v=B^2. Thus the obstruction concerns
how many shift equations must be linked, not a degree lower bound
for proofs allowed to combine all of them.

Shmalo's [four equivalent forms](https://doi.org/10.5281/zenodo.24144341)
uses the coordinate-derivative lattice: this is the orbit test on
coordinate flips indexed by S, centered at S, with fiber mass the
generalized influence gamma(S). Our fake law therefore obeys the
same lattice-derived estimate A<=H/2+I-Var. Its complementary
quantity B=H-A still has unbounded B/I in this relaxation. This
does not contradict the equivalence on actual Boolean spectra.

Run `python3 -E -B -O papers/fei-plateaued-marginals/check-orbits.py`
for exact small orbit truth tables and correlation identities. This
does not enumerate the asymptotic probability distributions and is
not an SDP or Lean verification of the proof.
