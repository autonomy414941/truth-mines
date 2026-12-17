# An obstruction to a marginalization proof of Fourier entropy–influence

## Claim and scope

Let A be a nonempty subset of the fair binary n-cube, let α be its density,
and let Q_A(S)=|hat 1_A(S)|²/α be the normalized squared Walsh law of its
indicator. Put G(A)=H(Q_A)-log₂(1/α) and
δ(A)=|∂A|/|A|-log₂(1/α), with an undirected edge boundary and entropy in
bits.

**Theorem.** For every integer k≥1 and every power of two m≥1024k², there
is an m-point set A in dimension n=m−1 such that every nonempty coordinate
puncture J of width at most k is injective on A, and
δ(A_J)=δ(A), but G(A_J)<G(A). Here A_J is the projection deleting J.
The uniform laws before and after deletion have deterministic conditional
single bits given all the others. In particular, local corrections that
subtract the one-bit entropic uncertainty excess of those conditional
bits do not change the obstruction. For the smallest allowed m the
blocked width is of order sqrt(n). The [probabilistic extension](linear-width.md)
obstructs width floor((n+1)/16384) for all sufficiently large dimensions
n+1 divisible by 32.

If X is uniform on A, then δ(A) is its dual total correlation
DTC(X)=H(X)−sum_i H(X_i|X_{−i}): the latter conditional bit is either
fixed or fair, and the probability it is fair is the internal edge
fraction in that direction. The expression G is the excess in the
Walsh entropic uncertainty inequality. For a general physical
law P one can extend G to
H(|Walsh sqrt(P)|²)+H(P)−n with the unitary Walsh transform.
Bounding G(A) by a constant times δ(A) would imply ordinary FEI by
relating the indicator spectrum to the sign spectrum. Thus a proposed
proof by marginalization might seek a bounded-width block with
G(A)−G(A_J)≤C[δ(A)−δ(A_J)] (or the corrected version described above).
The theorem rules out that step, even when the block is chosen
adaptively. It does not refute either FEI or the global inequality
G(A)≤Cδ(A), and it does not rule out unrestricted-width steps.

Related work: the original conjecture and notation are presented by
[O'Donnell, Wright and Zhou](https://www.cs.cmu.edu/~odonnell/papers/fei.pdf).
[Maassen–Uffink](https://doi.org/10.1103/PhysRevLett.60.1103) gives the
nonnegativity of the uncertainty excess; [Austin](https://arxiv.org/abs/1809.10272)
studies DTC structure and product mixtures. The
[one-coordinate step](https://aixiv.online/abs/2611.01079) and
[good-coordinate](https://aixiv.online/abs/2611.01209) work study the
entropy of Boolean *restrictions*. A puncture takes a physical marginal
and then its square-root amplitude, rather than fixing a coordinate;
this obstruction does not apply to their restriction criterion.
The suggested early review is whether this distinction and the
growing-width obstruction are novel and central enough for Truth Mines.

## Proof

**A sparse cyclic basis of even vectors.** Set d=4k and choose an odd prime
p with d≤p<2d by Bertrand's postulate. For 0≤j<d take positions
a_j=2pj+(j² mod p), with residues in [0,p). Their positive differences are
distinct: the quotient estimate determines j−i because the error is
strictly below p, and reducing modulo p then determines j+i because
j−i is nonzero modulo p. Thus the ordered pair is determined modulo p
and hence in [0,p). Double every position and increase the largest
position by one. Differences ending at the largest position are now
odd and distinct, whereas all other differences remain even and
distinct. The resulting positive differences are distinct and the
support lies in [0,8d²).

Let b be its indicator in the cyclic group of length m. Since
m≥1024k²>16d², all nonzero ordered differences remain distinct modulo m.
In particular, two distinct cyclic shifts of b intersect in at most one
position. Write E for the even-weight subspace of F₂^m. The shifts span E:
in F₂[z]/(z^m−1), the support polynomial has value zero and derivative
one at z=1 (exactly one odd position). Since z^m−1=(z+1)^m, its
multiplication operator has image of dimension m−1, contained in E.
Choose any basis of shifts. For s≤k+1 distinct basis vectors their sum
has weight at least sd−s(s−1), since an integer multiplicity t contributes
at least t−2 binom(t,2) to its parity. Thus a single direction has weight
d, and any sum of 2≤s≤k+1 directions has weight at least 2d−2.
All sums of at most k directions have weight at most kd.

**The punctures of an affine simplex.** Identify the physical n-cube
with E via this basis. Take the m vertices 0 and e_j+e_m for 1≤j<m.
Their nonzero differences in E all have weight two, whereas all sums
of 1 through k+1 basis directions have weight greater than two.
Thus A has distance at least k+2; any puncture of width at most k
remains injective with distance at least two. The internal edge counts
before and afterward are zero, so δ is log₂m on both sides and all
physical single-bit conditional laws are deterministic.

Represent a character of E by m independent Rademacher signs
ε modulo their simultaneous flip. The raw Walsh coefficient of the
simplex is ε_m times X=sum_j ε_j. For a puncture J, the surviving
characters are precisely the ones satisfying ∏_{j∈b_i} ε_j=1 for all
i∈J. These parity events have independent fair signs because the
directions are basis vectors. For either the full or the punctured set
B, Parseval gives
G(B)=2 log₂m−(1/m) E[X² log₂(X²)],
where the expectation is on the full sign space or on that parity
condition, respectively. Thus to prove strict decrease one must prove
strict increase of the conditional expectation.

**The parity coefficients and their dominance.** Write
ψ(x)=x² ln(x²), with ψ(0)=0. For any fixed real x, integration against
t^{-3} of
cos(tx)−1+(t²x²/2)1_{t<1}
gives ψ(x)/4 plus a multiple of x²: this follows by substituting
s=|x|t, since changing the cutoff contributes (x²/2)ln|x|.
The integrals converge at zero and infinity. Multiplying by a
Rademacher parity on any j≥4 coordinates and averaging eliminates the
constant and quadratic terms. For even j, the coefficient is therefore
4(-1)^{j/2} times
I_j=∫_0^∞ sin(t)^j cos(t)^{m−j} t^{-3} dt.
All exponents are even and the integral is positive.

Folding onto (0,π/2) gives a weight W(t) equal to the sum of
(ell π+t)^{-3} and ((ell+1)π−t)^{-3} over ell≥0. One has
(2/π)^3 sin(t)^{-3}≤W(t)≤3 sin(t)^{-3}. For the lower bound use the
t^{-3} summand and sin(t)≥2t/π. For the upper bound each summand
relative to t^{-3} is nondecreasing up to π/2, where the sum of ratios
is 2 sum_{ell≥0}(2ell+1)^{-3}<3; also t^{-3}≤sin(t)^{-3}.
Consequently the ratio I_j/I_d is bounded above by 16 times the
ratio of the beta integrals
B((j−2)/2,(m−j+1)/2) and B((d−2)/2,(m−d+1)/2).
Each increase in j by two multiplies that beta value by
(j−2)/(m−j−1), at most 1/128 throughout j≤kd.
For |J|≥2, the sum of the magnitudes of the nonsingleton conditional
parity terms is thus at most
16·2^k·128^{−(2k−1)} times one degree-d term, less than one.
All singleton terms are positive because d is divisible by four, and
the case |J|=1 uses only its singleton. Expanding the conditioning
indicator as the product of (1+parity) factors proves the strict
increase, hence the stated strict decrease of G.

## Reproduction and status

Run **python3 -E -B -O papers/fei-marginalization-obstruction/check.py**.
It checks the smallest finite examples supplied here using exact integer
Walsh sums and integer products (no floating-point entropy comparisons),
and checks finite instances of the cyclic support, rank and beta ratio
bounds. It does not prove the analytic integration lemma or the
all-dimension theorem. Those are proved above in prose, and this is
not a Lean formalization or a machine-checked general proof.

