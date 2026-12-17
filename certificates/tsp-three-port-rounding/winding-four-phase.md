# Winding-four rings and adversarial cable phase

Suppose a factor ring has winding four on every bundle, so each
bundle has eight seams of x-mass 1/8 and its alternating mark/seam
circuit has length sixteen. Each factor has eight distinct marks,
four from each side, each of deficit 1/8; all other internal edges
have x=1. Distinct marks may meet at an endpoint: split them with
a compulsory zero-length gap and contract it after construction.
The cap 4/3 holds for any such ring with at least eight factors,
independently of wiring. It also holds from six factors if the
cable-incidence cyclic order on each side agrees up to rotation or
reflection with the factor's cyclic order of those four marks.

## Local phase law

There are eight cyclic binary words, up to rotations and
reflections. For each word choose a fixed dihedral correspondence
p of the mark ranks from left to right. The certificate uses
i->3-i except for the cyclic word 11010010 (one denotes right),
for which it uses i->-i modulo four. For every independent choice
of the four endpoint flips F, the local singleton map is pF and
the pair map is its induced map on unordered two-element subsets.
The 128 exact laws verify internally connected completions
through compulsory unmarked gaps. Unconditional singleton mass
is 1/12 per label and unordered pair mass 1/84. The numeric
coordinate bounds are 4/3 for gap edges and 7/6 for marks.
A deterministic factor orientation labels both mark groups by
their rank along the physical cycle; endpoint flips are unrestricted
without changing the mark correspondence.

## Arbitrary wiring and exact reachability

Number factors in cyclic order. Let H_i be the group of 16
independent transpositions of the four input mark pairs at
factor i. Write A_i for the composition of its fixed map p_i
with the subsequent actual cable permutation. The full chosen
map has factors A_i F_i where F_i lies in H_i. Extract the fixed
product of all A_i to the left: the remaining sequence consists
of conjugates of H_i by the fixed prefix of A's. Because p_i sends
marks to marks, the two pairings defining consecutive conjugated
flip groups have union a single eight-cycle, exactly the incidence
condition of a winding-four cable. This holds regardless of
whether its cyclic mark order is aligned with either factor.

For arbitrary sequences of pairings with that property, the
minimum reachability sizes after three and five layers are
2,576 and 37,856. The verifier fixes the first two pairings to
the standard two matchings of an eight-cycle, which is possible
by conjugating the symbol labels. It then enumerates the remaining
pairings via orbits under the stabilizer of the entire prefix:
8 initial automorphisms, 13 third-layer cases, 355 fourth-layer
cases, and 14,506 fifth-layer cases. A final subgroup closure
is counted exactly by 16 times the number of its left cosets
hit by the earlier reachable set. These are cardinalities of
actual permutation sets, not probabilities. The sum of the two
lower bounds is 40,432, greater than 8!=40,320. Split any sequence
of at least eight layers into three and at least five. Further
layers cannot decrease the reachable cardinality since their
subgroups contain the identity. For any required target T, the
larger segment's set meets T times the inverse of the smaller
one, by pigeonhole. Hence choose flips realizing the inverse
of the fixed A product and the singleton phase closes. The pair
phase closes automatically under its induced subset maps.

With a uniform initial label (singleton mode, probability 2/3)
or uniform initial two-subset (pair mode, probability 1/3),
propagation on the closed permutations preserves the exact
local mixture. All factors remain internally connected, all
bundles nonempty, and each actual seam has expected multiplicity
(2/3)/8+(1/3)*2/8=1/6, its 4/3 budget.

## Shorter aligned rings

If actual bundle incidence orders agree with the physical
mark ranks up to rotation/reflection, every permitted local
dihedral map maintains alignment. Open the ring and gauge
the mark labels successively so each cable sends b to either
b or b+1 (modulo four). This is possible because the two
allowed next ranks for b are consecutive, and reverse gauge
orientations are absorbed by swapping the names of the two
endpoint-port labels. The state (b,e) records the current
rank and the previous step's increment e in {0,1}. The choice
of endpoint flips selects e'=e XOR f(b) and advances to
(b+e',e'). At the wrap, the gauge twist is one of the
eight maps (b,e)->(r+b,e) or (r-b,1-e), for r modulo four;
a rank reflection reverses the adjacent-step direction and
hence toggles e. Exact products of six steps contain all
eight twists, and seven steps attain the full permutation
group on eight states. Thus every length at least six works
under alignment. The certificate makes no claim about
shorter arbitrary rings or repeated marks.

## A short fixed-phase obstruction and repair

There is a three-factor winding-four example whose three
normalized flip pairings alternate between the standard
opposite matchings of an eight-cycle, and whose legal
closing permutation misses the 2,576 reachable choices.
A single alternative local singleton permutation that
mixes the endpoints of marks, with its induced pair map,
repairs this example. The exact checker verifies that its
local law meets every coordinate cap, that all real cables
have winding four and that the modified permutation product
closes. This is an explicit short-ring repair, not a
statement about all short rings or an obstruction to 4/3.
