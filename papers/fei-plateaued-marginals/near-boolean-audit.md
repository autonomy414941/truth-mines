# Audit notes: a near-Boolean, locally phase-feasible spectrum

Status: analytic draft for independent review. Do not infer an FEI
counterexample. This note combines the separate phase tests of
all-orbits.md with an additional almost-Boolean real realization.
The exact global nonrealizability here is arithmetic, not a constant
distance from Boolean spectra.

## Parameters and the reference real function

Let m tend to infinity, delta=(log m)^(-1/4), d an even integer of
order sqrt(log m)/log log m, n=md+k, and N=2^n. Choose even
k=Theta(log log m) with a sufficiently large constant. Use m disjoint
d-bit parities X_i and an independent k-bit bent sign h. Put
u=1/sqrt(m), v=2/sqrt(m). Let g be the centered difference of the
cosines of u and v times sum X_i, with the second cosine scaled by
the ratio of the two level-two Fourier amplitudes. This ratio is
bounded above and below by positive constants. The level-two
coefficients cancel exactly. The level-four amplitude has absolute
value Theta(m^-2): divide each level-four amplitude by its
level-two amplitude to get tan^2 u and tan^2 v respectively.
All other nonconstant coefficients are on even levels and have
absolute value O(m^-2). The squared spectrum has level-four mass
Theta(1), and its level-index second moment is O(1); the latter
follows by comparison with the two binomial laws with parameters
sin^2 u and sin^2 v and the inequality (x-y)^2<=2x^2+2y^2.

Use a real function with leading part c+delta*g*h. Add a full
n-bit bent floor with per-coefficient amplitude aq, where
q=2^(1-n) and a is a positive multiple of 16 chosen so that the floor
mass M=N(aq)^2 is Theta(K delta/m^2), K=m^(1/5). Here the full bent
function is normalized in amplitude; its uniform norm contribution
is sqrt(M). On the old support (at most 2^(m+k)+1 labels), replace
the floor by the old coefficient, rather than summing. The deleted
floor has uniform norm at most (2^(m+k)+1)aq, exponentially small.
Choose c positive for squared norm 1-N^(-1/3) before the low-bit
rounding. Thus this signed realization is uniformly 1+O(delta).
In the original physical basis the influence is Theta(delta^2 d)
and the entropy is Omega(delta^2 log m). The floor influence is
O(nM)=o(delta^2 d). The perturbations described below are
exponentially small in total variation and uniform norm.

## Odd set and the mod-four obstruction

Write frequency labels as (x,y) with x one bit. Let h0 be a random
binary polynomial in y of degree at most r-1, with r=floor(n/4).
Choose a nonzero direction v0 on y, and let o(0,y)=D_v0 h0(y) and
o(1,y)=h0(y), with D the binary difference. Let O be the support of o.
For any shift t, the intersection O with O+t has cardinality
divisible by four. To see this, expand each Boolean polynomial
indicator as (1-product(1-2 monomial))/2 over the integers. A term
choosing L total monomials from both indicators has a coefficient
divisible by 2^(L-2). The cases L=2,3 have enough extra powers of two
from n-rL unused bits; L>=4 needs no extra powers. The one-indicator
calculation likewise gives |O| divisible by eight.

Prescribe all magnitudes in q units to have low residues
o_s+2e_s modulo four. On O the e_s can be independently random (their
effects can be absorbed into phase bits). Off O, set them to zero
except at an optional pair specified below. For t nonzero, impose
a zero sum over the unordered matching {s,s+t}. If b_s is the phase
bit, reduction modulo four gives a binary row with entries
o_s o_(s+t) on O and right side
(number of odd-odd pairs)/2 + sum_s e_s o_(s+t).
Division by two is allowed by the intersection divisibility.

Any Q=m^(1/40) of the nonzero-shift rows can be made independent
even when columns on a prescribed sparse exceptional set are
removed. For a nonzero combination of shifts, write its convolution
kernel as (u0,u1) on the two halves. On x=1 its action on o is
h0*(u0+D_v0 u1). If this kernel is zero, its action on x=0 is h0*u1
since D_v0^2=0. Thus on a suitable half, membership in O and a
nonzero convolution output are two nonzero homogeneous linear
forms in at most 4Q+O(1) evaluations of h0. With independent
evaluations they are simultaneously one with probability at least
1/4. For any one row combination, pack Omega(N/Q^2) shifted, disjoint
evaluation neighborhoods avoiding the old or special points.
Greedy packing loses at most O(Q^2) translations per neighborhood.
Random degree-(r-1) evaluations are (2^r-1)-wise independent by
the Reed--Muller dual minimum distance. A high-moment tail bound
of order O(nQ) gives at least Omega(N/Q^2) successful witnesses
for every combination, by union bound over at most 2^(O(nQ))
choices. Retain the many witnesses, not just their existence.

Yet the full system is inconsistent. A highest-degree monomial
J of h0 gives D_J o=x. Also o+T_(1,0)D_v0 o=x h0, so the sum gives
w=x(1+h0). The coefficient at shift zero cancels between the two
expressions. The resulting row combination vanishes on O and is
nonconstant on its complement. Choosing either no exceptional e_s
or two outside O, one with w=0 and one with w=1, makes its right hand
side odd, preserving the required even count of exceptional e_s.
The event that h0 has full allowed degree tends to one.

## Integer amplitudes and normalization

Apart from the old support and finitely many special labels,
round the floor a to a magnitude in the prescribed residue class
modulo four within distance three. For odd labels the two nearest
allowed values are a+1,a-3 or a-1,a+3; select them independently
with mean a. At ordinary even labels keep a. For the old support
round its absolute amplitude in q units within distance four on
the prescribed residue class, with the baseline signs. A zero
magnitude can be replaced by a floor-size magnitude if necessary,
changing the original function by at most O(2^(m+k)aq); if the
low magnitude is below aq, in general floor it in this way.
The exact quadratic norm moves by exponentially less than the
allocated deficit: old rounding is bounded by O(q sqrt(N)) and
old replacement by O(2^(m+k) (aq)^2); the floor rounding has
linear term O(q sqrt(N)) even without cancellation. For the
uniform-norm error at all N real cube points, independent
mean-zero floor rounding gives O(q sqrt(N log N)) by Hoeffding
and a union bound; old rounding has deterministic l1 error
exponentially small (its support is much smaller than sqrt(N)).

Reserve four ordinary residue-zero labels with unassigned
magnitudes. The residual squared norm in q units is 0 modulo 8:
each odd square contributes one modulo eight, and each exceptional
even residue-two square contributes four. By moving one odd
magnitude x by 4j, the quotient of its square change by eight
is j(x+2j), a permutation modulo sixteen because x is odd.
Choose j so that the squared residual divided by 16 is 4 modulo
eight. This change is negligible. Represent the latter residual
as four positive odd squares using Gauss's three triangular
numbers theorem. Give their four positive roots times 4, in q
units, to the reserved labels. No residue is changed, and the
normalization is exact with exponentially small extra mass.
The optional exceptional residue-two points are chosen before
this step; all events that counted ordinary cosets allow removal
of their finitely many cosets.

## Local exact integer matching

For each selected subgroup D of at most Q elements consider a
particular nonzero t in D. Outside the old and reserved supports,
there are Omega(N/|D|) cosets that contain a designated t-pair of
each magnitude type (a,a), (a-1,a-1), (a+1,a+1). For all subgroups
at once, prove this as follows: fix a pair in each coset, choose
a constant fraction of cosets with disjoint underlying h0-value
sets (each evaluation can occur in only constantly many designated
pairs across distinct cosets). The desired odd or even pair of
values of o has probability bounded below, since it prescribes two
homogeneous nonzero linear forms simultaneously to be one or
simultaneously zero. Conditional on the odd set, the independent
e_s and rounding realize each requested magnitude with probability
bounded below. A moment bound using O(n^2)-wise independence
gives failure probability exp(-Omega(n^3)), enough to union-bound
over at most 2^(n^2+O(n)) subgroups and shifts. Affected old cosets
and reserved points can then be removed. The same assertion holds
with odd pivot positions restricted to unaffected cosets by the
short row-independence argument above.

On unreserved cosets start with independent random phases; the sum of second moments
of unordered correlations on D, in a^2 units, is
O(|D|N^2/K^2), since the sum of squared physical pair weights at
each shift is at most the maximum nonconstant spectral mass
O(delta^2/m^4), and (aq)^2=Theta(M/N). Solve the modulo-four rows
by changing at most |D| pivot signs on ordinary points whose
whole coset avoids exceptions. This changes each normalized
correlation by O(|D|); a simultaneous initial bound
O(sqrt(|D|)N/K+|D|) follows. A pair of identical magnitude patterns
admits the same localized two-point mixed-difference correction
as in all-orbits.md. A full set of character modulations has zero
nonzero-shift correlation even with arbitrary fixed magnitudes.
Thus each elementary correction costs 2|D| cosets sharing its
pattern. At most 5^|D| ordinary magnitude patterns exist, so not
having enough in a given class wastes only O(|D|5^|D|)=o(N/|D|)
candidate cosets in each greedy selection.

Apply the (a,a) correction in increments 4a^2 to make each residual
less than 4a^2 in absolute value. If needed apply (a+1,a+1) once
to obtain a multiple of eight; then
4[(a+1)^2+(a-1)^2-2a^2]=8 gives the remaining exact correction.
The number of required cosets is
O(|D|^(5/2)N/K + |D|^2 a^2)=o(N/|D|).
Substitutions are on disjoint reserved batches. Initial correlation
accounting must exclude those batches, not add them a second time:
one may first reserve a vanishing fraction of the cosets for all
three correction libraries, initialize each reserved batch in its
zero-correlation modulated configuration, and put independent
phases on the other cosets. Make this reservation by allocating for every shift and each of
the three pair types the number of batches sufficient for the above
deterministic upper bound on the accepted residual. The total
number of reserved points is
O(Q^(7/2)N/K+Q^3 a^2)=o(N/Q^2), so the many row witnesses leave all
pivots available on unreserved cosets. For each type, all earlier
reservations and rare-pattern discards together consume
o(N/|D|) of its candidates. A residual-dependent replacement is
then made in previously reserved zero-sum batches only. This does
not change any of the prior residual calculations.

## Orbit and noise audit

Write tau=1-p(0), s0=sqrt(p(0)). The ideal nonconstant mixture is
the squared spectrum of g times the flat k-bit law, at mass
alpha=Theta(delta^2), plus a uniform floor at mass M; p differs
from that ideal (with the bias adjusted for normalization) by
exponentially small total variation. The ideal floor is the whole
frequency cube; excluding, adding or perturbing the old support
does not impair that estimate.

For center zero and subgroup rank j write Delta=2^(1-j).
The normalized conditional nonconstant spectrum of g has
directional correlation >=-O(1/m): at each even level its
without-replacement correlation differs from the nonnegative
with-replacement even power by O(level^2/m), and the expectation
of level^2 is bounded. Averaging correlations over the subgroup
and using the uniform bent factor gives kernel mass at least
2^-j-O(1/m) for the nonconstant core. For Delta>=1-s0 the required
off-center mass is (1-s0)(Delta-1+s0), whereas the available
tau Delta/2-O(alpha/m) has slack Theta(tau^2). When
1-s0>Delta>>1/m the same estimate covers the general bound
Delta^2/4.

For intermediate widths M<<Delta=O(1/m), use the level-four
kernel. If the quotient induces colors on m parity labels, and
w is the reciprocal quotient size, the number of ordered
zero-sum quartets with replacement is at least m^4 w. Write A
for the number of distinct ordered same-color pairs divided by
m^2. If A<=mw/24, at most 6m^3(A+1/m) quartets have repeated
indices. Otherwise the number of disjoint same-color pair pairs
is at least A^2 m^4-4Am^3. Either estimate supplies Omega(m^4 w)
distinct quartets when w>>1/m^2. Including the independent flat
bent factor simply multiplies the bound by the reciprocal size
of its quotient image and uses the residual quotient for the
parity labels. Thus there is Omega(alpha Delta) available
off-center mass, enough for Delta^2/4. For Delta=O(M) small
enough, the floor pays the correction directly; constant-factor
transition widths are covered by the level-four bound since
M>>1/m^2 and M<<alpha.

For nonzero centers the maximum amplitude is O(delta/m^2)=o(M),
so the floor handles all orbit widths while fiber size is at
least eight. At most four amplitudes can be below a fixed
fraction of the floor. At rank n-1, a nongrid center needs only
q^2 and the second point contributes at least q^2; at rank
n-2 the other three points pay the interpolation cost because
every amplitude is at least a floor-sized coefficient or 4q
at a reserved point. Rank n is on the finest lattice. The same
high-rank argument applies at zero center. Support is all of the
cube, so Walsh granularity holds in every basis.

At zero center set b=(1-s0)/2 and L=ln(1/b). For any affine basis,
a uniform k-flat can be projected bijectively onto k physical
frequency coordinates and therefore has noise moment at most
((1+rho)/2)^k. For rho<=1/4 and a flat excluding zero, the bound
improves to 4rho(5/8)^k. The uniform floor restricted to nonzero
labels has the same bounds up to exponentially small errors.
The allowed normalized hypercontractive moment is
R_b(rho)=(exp(2L rho/(1+rho))-1)/(exp(L)-1). For rho>=1/4 its
logarithmic derivative is at most 4L (for large m), so the
allowance is at least exp(-4L(1-rho)). Choose k>=16L so the
flat moment is at most exp(-8L(1-rho)); the remaining gap
dominates the perturbation O(n TV (1-rho)). For rho<=1/4
use R_b>=bL rho and the improved moment bound plus O(TV rho).
At every other center the minority bias exceeds e^-1 for large
m, so R_b>=rho as in the main note, and the condition follows
from absence of degree zero in the conditional noncenter law.

The almost-Boolean error O(delta) is smaller than every fixed
positive power of the influence, which is Theta(1/log log m).
These tests do not catch the mod-four contradiction globally.

## Verification scope and comparison

The Reed--Muller input is the standard dual distance, for example
in [Abbe, Shpilka and Wigderson](https://www.ias.edu/sites/default/files/math/csdm/14-15/AbbeShWi2014.pdf).
The deterministic obstruction concerns the Fourier phase equations,
and the finite script tests only the modular identities and incidence
inequalities, not the asymptotic concentration or the independent
review of the whole proof. Shmalo's
[four equivalent forms](https://doi.org/10.5281/zenodo.24144341)
use a lattice condition on actual Boolean derivatives. Here the
strengthened affine-coordinate lattice and noise tests hold even
for the uniformly near-Boolean real realization, and modular
inconsistency prevents it from serving as a counterexample on
actual signs. The purpose is to identify the global exact condition
needed by a relaxation proof, not to improve the Boolean FEI bound.

Reproduce the finite audit with
`python3 -E -B -O papers/fei-plateaued-marginals/check-near-boolean.py`.
