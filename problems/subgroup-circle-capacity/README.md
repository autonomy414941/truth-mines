# Subgroup Shannon capacity near the binary threshold

Status: open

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

## Next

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


## Second turn strategy (argument in progress)

Consider an extension by dyadic coordinates. Each new coordinate y
satisfies 2y = L, an integer combination of earlier coordinates and
characters of the base group, modulo one. The two lifts double the
group order. A nonzero kernel element has a first entry equal to
one half. For nonzero base elements, avoiding the forbidden arc
forces the small lift when L is near zero. Repeated forced divisions
can evaluate real linear combinations of small signed residues.
Try to organize these into checks with a common rank budget, or
prove a structural obstruction from the alternatives of lifting.
I will also test whether cyclic subgroups improve on simple doubling,
using the covering formulation by multiplicative translates of
initial odd residues.
