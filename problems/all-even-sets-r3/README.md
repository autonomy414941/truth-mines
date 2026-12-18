# All-even sets in R^3 (Seoane-Sepúlveda's question)

Status: parked

## Problem

A finite nonempty set S ⊂ R^d is *all-even* if every orthogonal projection of S onto a line has an even number of points. Equivalently, every family of parallel hyperplanes meets S in an even number of hyperplanes.

Planar all-even sets exist. Examples are S_8 = {(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)} and cyclotomic sets such as P_15∖P_3.

Seoane-Sepúlveda asked whether every finite nonempty S ⊂ R^3 has a plane direction meeting it in an odd number of planes. This is Question 1.1 of Kalmanovich–Nivasch, arXiv:2610.38864 (KN). The weak Conjecture 1.2 there states that no all-even set exists in R^3. It is open.

## Literature status (checked 2026-12-18)

- **KN, arXiv:2610.38864.**
  - Theorem 3.3 (rigidity reduction): the strong Conjecture 2.1 holds iff every planar all-even set is height-rigid. Conjecture 2.1 says no spanning line-all-even set exists in R^3.
  - Theorem 8.1 (six-line theorem): a planar all-even set with some direction meeting it in at most 6 lines is height-rigid.
  - Proposition 7.3: every all-even S ⊂ R^3 meets at least 4 parallel planes in every direction.
  - There are no planar all-even sets of size 2, 4 or 6. All-even sets are not centrally symmetric.
  - Problem 9.2 asks about the bound 8 in place of 6.
  - Section 6 reports cyclotomic searches only. KN report no search in R^3.
- **arXiv:2612.11566 (line-all-even sets in all dimensions).** Gives a 40-point spanning line-all-even set, {(kx, ky, k) : (x, y) ∈ S_8, k ∈ {−16, −9, 9, 12, 16}}. This refutes the strong conjecture. Problem 5.1 asks for the smallest non-planar line-all-even set.
- **Jain, Zenodo 10.5281/zenodo.25141007 (2026-12-13).**
  - A Lean proof that no all-even set is invariant under a half-turn.
  - SAT searches: no all-even integer set in a box of 6×5×5 lattice points, and no C3-invariant one in [−2,2]^3.
  - A 164-point line-all-even set with tetrahedral symmetry.
- No resolution of Conjecture 1.2 is known.

## Facts from this turn

Each item is labelled `argument` (informal proof) or `computation` (search output). Nothing here is checked in Lean.

1. **Projection lemma** (`argument`). If S ⊂ R^3 is all-even, then for every direction d the projection π_d(S) is a planar all-even set. The reason is that its 1D projections are 1D projections of S. So the number of lines parallel to d that meet S is even and at least 8 (KN: no planar all-even sets of size 2, 4 or 6). If that number is exactly 8, then π_d(S) is an 8-point planar all-even set.

2. **Higher-dimensional lifts** (`argument`). Let T ⊂ R^n be finite and L: R^n → R^3 a generic linear map (its kernel avoids finitely many subspaces). Then L(T) is all-even iff:
   - |T| is even; and
   - for every subspace U spanned by differences of T with dim U ≤ 2, the number of cosets of U meeting T is even.

   Conditions for subspaces of dimension 3 and higher are not needed. So R^3 all-even sets can be sought as T in R^n under weaker conditions. It is enough to check these U:
   - U spanned by a single difference;
   - U spanned by the two differences from a common point of a non-collinear triple of T.

   For other U, every coset slice is collinear, and the count follows from the line counts.

3. **Cone parity** (`argument`). For a cone S = K·(P×{1}) with P planar and K ⊂ R∖{0}, consider the maximum of |k| / (|k| − |k'|) over same-sign pairs in K. That maximum must be attained by an even number of ordered pairs. If it is not, a generic line through the extreme coincidence centre gives an odd projection. Symmetric K is excluded because it makes S centrally symmetric.

4. **Verifier check** (`computation`). The independent verifier confirms the 40-point set above:
   - 0 odd line directions;
   - 1752 odd plane directions;
   - the minimum number of parallel lines over all directions is 20, attained along (1,0,0).

   So its generic planar projection is a non-height-rigid all-even set whose smallest directional line count is 20. KN Problem 9.2 concerns 8.

5. **Searches** (`computation`). CryptoMiniSat with native XOR, or CaDiCaL with XOR chains. Plane and line conditions are added lazily. Unless stated otherwise, each result below is "no set exists" within the stated family:
   - no all-even subset of {0..3}^3;
   - no spanning line-all-even subset of {0..3}^3 with at most 16 points;
   - **cones**, P ⊂ {−3..3}^2:
     - all 46 four-element K ⊂ {−9..9}∖{0} with gcd 1 that pass the parity condition in 3;
     - K ∈ {{1,±2}, {1,±3}, {2,3}, {1,2,3,4}, {1,2,3,6}, {1,3,9,27}, {1,2,4,8,16,32}, {−2,−1,1,2,3,6}};
     - also P ⊂ {−4..4}^2 for K ∈ {{1,−2}, {1,3}, {2,3}, {1,2,4,8}};
   - **cylinders** (vertical projection S_8, integer heights 0..H, every fibre nonempty):
     - no all-even set for H ≤ 5;
     - no spanning line-all-even set for H ≤ 10;
   - **cylinders over the four cyclotomic 8-point sets** (KN Table 1; re-enumerated for n = 13 and 14): with rational heights these are trivially impossible (`argument`). Parallel chords of the 13- or 14-gon have irrational length ratios, so the secant from the lowest point of one fibre to the highest point of another is the only secant in its direction, and its line count is odd. Nontrivial cases need heights in Q(ζ_n).
   - **few columns**: no spanning line-all-even subset of {0..3}^3 lying on at most 8 vertical lines;
   - **C3-invariant** under (x,y,z) → (y,z,x): none in [−2,2]^3, even line-all-even (all-even agrees with Jain);
   - **cyclotomic lifts** T = {(ζ^j, ζ^{mj}) : j ∈ J} ⊂ R^4, with ζ = e^{2πi/n}, n ≤ 30 and every 2 ≤ m ≤ n/2: no J satisfies the conditions in 2.
     - This family is essentially trivial. In both coordinates, parallel chords with equal ratio are rare, so line counts of |J| − 1 appear at once, and each case dies within 3 CEGAR rounds.
     - As a sanity check, the same code recovers KN's planar cyclotomic sets, for example 8 points at n = 13 and P_15∖P_3.
   - **line-all-even cones over S_8** (`computation`), searched exhaustively over K up to sign and gcd normalisation:
     - none with |K| = 2 or 3 (|k| ≤ 30 and ≤ 20);
     - none with |K| = 4 (|k| ≤ 30);
     - with |K| = 5 and |k| ≤ 16, the only solution is K = {−16, −9, 9, 12, 16} (the known 40-point set, up to sign). This doubles as a positive control.
     - Over the 10-point planar all-even set {(0,0),(0,6),(2,0),(2,1),(2,3),(2,4),(2,5),(3,3),(4,0),(4,6)}: none with |K| ≤ 3, and none with |K| = 3 (|k| ≤ 12) over its translates by t ∈ {−3..3}^2.
     - Over integer translates S_8 + t, t ∈ {−3..3}^2 (the cone depends on the apex position): none with |K| = 3 (|k| ≤ 12); for t ∈ {−4..4}^2, none with |K| = 4 (|k| ≤ 16). So no line-all-even cone over a translate of S_8 has fewer than 40 points in these ranges.
     - Over the cyclotomic 8-point bases, checked numerically with tolerance (n = 13, J = {0,1,2,3,4,5,8,10}; n = 14, J = {0,1,3,4,9,10,12,13}), with the apex over the centre, a base point, or a midpoint of two base points: none with |K| = 3 (|k| ≤ 10) or |K| = 4 (|k| ≤ 8).
   - **Admissible heights** (`computation`, rank modulo two large primes):
     - The generic planar projection of the 40-point set has a 4-dimensional admissible height space, spanned by the affine functions and the third coordinate. So its only line-all-even lifts are affine images of the 40-point set, and none is all-even. This parallels Jain's dimension-4 result for the 164-point set.
     - S_8 has dimension 3 (height-rigid).
   - **Encoding checks** (`computation`):
     - Positive control: the cone SAT model accepts the 40-point set on all 266 line constraints and rejects it once one of its odd plane constraints is added.
     - Brute force over P ⊂ {−1,0,1}^2 agrees with the cone search.
     - The C3 orbit encoding agrees with direct counts on random invariant sets.

6. **Ruled out by argument**:
   - generic 3D images of hypercube subsets T ⊂ {0,1}^N, which are the generic subset-sum sets {Σ_{i∈A} v_i}, for every N. Parallel differences in {−1,0,1}^N are equal or opposite, and no three vertices are collinear. So the generic diameter pair determines a direction by itself, and that line count is odd (as in KN Lemma 7.1). Hence nontrivial lattice lifts need boxes {0..k}^N with k ≥ 2.
   - product sets P×B;
   - two-translate sets;
   - centrally symmetric sets (KN; Jain's half-turn theorem).

   An Euler-characteristic count gives no obstruction; it reduces to the definition.

## What stalled

Lazy SAT on boxes beyond {0..3}^3 stalls. Unfinished runs of 15–60 minutes:
- C3-invariant sets in [−3,3]^3, both all-even and line-all-even;
- all-even cylinders over S_8 with H = 8, and line-all-even ones with H = 14;
- few-column boxes {0..4}^3;
- lattice lifts {0,1,2}^4 (killed after 70 min). In each, the solver spends minutes to tens of minutes per proposal while proposing tiny sets. Multithreaded pycryptosat also crashed occasionally, including a Gauss-elimination assertion.

## Next steps

- **Lattice lifts** {0..k}^N with k ≥ 2 and N = 4, 5 under the weaker conditions in 2 (k = 1 is trivially dead). Their generic projections lie outside every small integer box searched so far.
- **Better encodings.** Add cardinality lower bounds: |S| ≥ 10 (a generic planar projection is non-height-rigid, and KN show such sets have ≥ 10 points), at least 8 lines per direction, at least 4 planes per direction. Add short-direction constraints eagerly. Try CaDiCaL with XOR chains rather than CryptoMiniSat.
- **All-even analogue of KN Problem 9.2.** Can an all-even S have a direction meeting exactly 8 lines? If so, π_d(S) is an 8-point planar all-even set. S_8 and four cyclotomic examples are known (KN Table 1), but no classification of 8-point planar all-even sets exists. The cylinder searches over S_8 found none so far.
- **Admissible heights.** Harvest planar all-even sets A and compute dim H(A) = dim ker R(A). A non-affine part of dimension 1 (dim H = 4) gives only affine images of one lift, so only dim H ≥ 5 yields new candidates. For those, coplanarity of 4 lifted points is linear in the heights, so all-evenness of the lifts is constant on the faces of a finite hyperplane arrangement in projectivised height space. That makes it a finite exact check. Sources of A: generic projections of new line-all-even sets, unions and overlays of known ones, and cyclotomic sets.

Code: fork branch `research/all-even-sets-r3`, directory `experiments/all-even-sets-r3/` (exploratory, not for merge).
