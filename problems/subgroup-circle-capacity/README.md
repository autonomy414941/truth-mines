# Subgroup Shannon capacity near the binary threshold

Status: parked

## Target

Resolve the threshold question in [Buys, Polak and Zuiddam, Problem 5.2](https://arxiv.org/abs/2506.14654),
and if possible their Problem 5.1. Is the subgroup Shannon capacity
of the circle graph strictly larger than 2 for every rational
parameter greater than 2?

## Central gap

For every ε>0 find a finite subgroup of the d-dimensional torus
with order greater than 2^d and with some coordinate at circle
distance ≥ 1/2−ε from zero for every nonzero element. Alternatively
prove a uniform gap forbidding such groups for some ε. The ordinary
Shannon capacity exceeds 2 by Bohman and Holzman.

## Ruled out

- **Argument.** Principal-minor certificates in the BPZ framework
  can never beat rate 2 when the required distance exceeds 2/5.
  Write the lattice basis as B⁻¹ for integral B. If B⁻¹−δI is
  P0, all principal minors of B are positive by complementary
  minors, and each diagonal entry is at most 1/δ. An entry 1
  gives an integral Schur complement with unchanged determinant,
  whose inverse is the corresponding principal submatrix. Eliminate
  those. With all diagonals 2, put L=B−2I. Then
  det(I+L diag(z)) is nonnegative throughout
  [−δ/(1−2δ),1/2]^d by diagonal perturbation of B⁻¹−δI.
  Here 2/5<δ<1/2 suffices. If L has a nonzero principal minor of
  minimal size k≥2, restrict z to its support. The determinant there
  is 1+c times the monomial in the sense 1+c·∏z, with nonzero
  integral c. Choose k or k−1 negative endpoints and any remaining
  endpoint 1/2 for the wrong sign and magnitude above 1. Thus
  det B≤2^d.
- **Computation.** This obstruction does not rule out subgroups.
  For m=17 the generator (1,2,4,8) has minimum distance 7/17,
  found by enumerating scalar multiples. Doubling constructions
  with m=2^d+1 and d=8,16 give 106/257 and 27031/65537.
  They point to the Thue–Morse threshold for the symmetric hole of
  the doubling map, see [Sidorov](https://arxiv.org/abs/1204.1920).

## First approach

Investigate a binary parity-check extension of a cyclic group of
odd order m. Add a binary translation subgroup of codimension r
with m>2^r. To separate a fixed nonzero multiple one needs a
dual check supported entirely on coordinates within ε of a half
integer, with odd sum of doubled nearest half integers. The check
may depend on the multiple. No one check can witness all members
of an odd zero-sum relation of length below 1/(2ε).

The separate question of BPZ's explicit lattice perturbation
conjecture admits a new construction. Follow that on its own card.

## Branch / PR

None.


## Second turn

**Argument.** Consider any number of extra pivots with equations
2y=L modulo one, for linear combinations L of base characters and
earlier pivots. These double the order at each added coordinate.
For ε<1/8, suppose one specified final linear check must hit within
ε of one half on every pivot lift that has avoided all hits so far,
for every input in S. Then it can be evaluated on S starting with
characters, taking integer combinations and repeatedly halving
centered values of norm uniformly at most 2ε. Indeed at the last
pivot, an even coefficient can be eliminated, and an odd coefficient
forces a unique choice. The same induction applies to all uniformly
small forms, of norm at most 2ε. In particular for odd-order groups
the check is impossible if all uniformly small characters vanish on S.

**Argument.** For even r and m=2^r+1, take S to consist of the least
positive representatives in each signed doubling orbit. Consecutive
ratios in S are at most four, by constructing binary expansions with
prescribed longest run and complementary shift by r. Also D=max(S)/m
is at most 1/5. If 2ε<D the uniform smallness condition forces a
character to vanish on S by induction along S. Thus arbitrary
triangular dyadic extensions cannot beat the direct doubling
distance 1/2−D/2 if the final checks retain their original
responsibility for inputs where the next doubled residue is a
minimum. For prime m the same obstruction applies to ANY set meeting
every signed orbit. See the second turn log for proofs and scope.

**Computation.** Verified the ratio bound for even r≤22 by orbit
enumeration. A search for cyclic groups of odd order between 2^r
and 2^(r+1) with r coordinates beating 27031/65537 was negative
for r=4,5,6 and incomplete for 7,8. No certificates.

## Next

The obstruction allows checks that work only jointly, with different
lifts of one base element requiring different final checks. Even two
checks could exploit complementary choices. Alternatively seek a
structural upper bound on the order independent of the form of the
abelian group. Neither threshold question is resolved here.
