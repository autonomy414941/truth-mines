# All-even sets in R^3: exploratory search code (not for merge)

Exploratory code for Seoane-Sepúlveda's question, which is Question 1.1 and the weak Conjecture 1.2 of Kalmanovich–Nivasch, arXiv:2610.38864. The question asks whether some finite nonempty set S in R^3 is *all-even*, meaning every orthogonal projection of S to a line has an even number of points.

Nothing here is a proof. Every statement below is labelled `computation` (finite search output) or `argument` (an informal proof). None is machine-checked in Lean.

## Verifier

`cegar.py:odd_constraints` lists every violated condition of an integer point set S.

- The size of S must be even.
- For every difference direction d, the number of lines parallel to d that meet S must be even.
- For every normal n of a plane through three non-collinear points of S, the number of planes perpendicular to n that meet S must be even.

`argument`: these conditions are equivalent to all-evenness.

- A line direction that is not a difference direction gives |S| lines.
- Take a plane direction V whose slices are all collinear. Let D be the set of slice directions. Then m_S(V) = |S| − Σ_{e∈D} (|S| − n_S(e)), where n_S(e) is the number of lines parallel to e that meet S. So m_S(V) is even whenever the line conditions hold.

`sanity.py` checks the verifier on two known sets.

- The planar set S_8 of Kalmanovich–Nivasch is all-even in the plane.
- The 40-point set {(kx, ky, k) : (x, y) ∈ S_8, k ∈ {−16, −9, 9, 12, 16}} from arXiv:2612.11566 has 0 odd line directions and 1752 odd plane directions.

`minline.py` shows that the smallest number of parallel lines meeting that 40-point set, over all directions, is 20. This minimum is attained in direction (1,0,0).

## Searches

The SAT searches use CryptoMiniSat (`pycryptosat`) with native XOR clauses; `lat.py` can use CaDiCaL instead. For each line or plane class there is an occupancy OR-gadget, and the occupancies of each direction are constrained by an XOR. Plane and line constraints are added lazily: a counterexample-guided loop adds the conditions violated by each proposed set until the solver returns UNSAT.

| script | family | result |
|---|---|---|
| `cegar.py 3` | all subsets of {0..3}^3 | `computation`: none is all-even |
| `ae_search.py` | the same box, eager encoding | `computation`: agrees (UNSAT) |
| `lae.py` | spanning line-all-even sets in {0..3}^3 with ≤ 16 points | `computation`: none |
| `cone.py`, `kgen.py` | cones S = K·(P×{1}) with P ⊂ {−3..3}^2 | `computation`: none for the K listed below |
| `cyl.py` | S ⊂ S_8 × {0..H} with every fibre nonempty | `computation`: see the cylinder notes |
| `fewcol.py` | S ⊂ {0..C}^2 × {0..H} with at most M occupied vertical lines | `computation`: see the few-column notes |
| `c3.py`, `c3test.py` | S ⊂ [−R,R]^3 invariant under (x,y,z) → (y,z,x) | `computation`: none for R = 2, including line-all-even; R = 3 unfinished |
| `lat.py`, `lat_brute.py` | generic linear images in R^3 of T ⊂ {0..k}^N | k = 1 is trivially excluded; k = 2, N = 4 unfinished |
| `cyc.py`, `cycsweep.py` | generic linear images in R^3 of cyclotomic T ⊂ R^4 | `computation`: none for n ≤ 30; the family is essentially trivial, see the lifts notes |

### Cones

`argument`: in a cone S = K·(P×{1}), a 1D projection takes the values k·φ(p) for an affine function φ. A coincidence k·φ(p) = k'·φ(p') happens exactly when φ vanishes at the centre (kp − k'p')/(k − k').

Take a generic direction u. The centre farthest out in direction u comes from three choices made together:

- p is the u-maximal point of P;
- p' is the u-minimal point of P;
- the pair k, k' has the same sign and maximises |k| / (|k| − |k'|).

A generic line through that centre must merge an even number of value pairs. So the maximal same-sign ratio must be attained by an even number of ordered pairs (k, k').

This rules out K = {1,2}, {1,2,4,8}, {1,2,3,6} and every symmetric K. Symmetric K would make S centrally symmetric, which Kalmanovich–Nivasch exclude.

`computation`: with P ranging over {−3..3}^2, no cone is all-even for these K:

- 46 four-element sets K ⊂ {−9..9}∖{0} with gcd 1 that pass the ratio filter;
- {1,±2}, {1,±3}, {2,3}, {1,2,3,4}, {1,2,3,6}, {1,3,9,27}, {1,2,4,8,16,32}, {−2,−1,1,2,3,6}.

The same holds with P ranging over {−4..4}^2 for K = {1,−2}, {1,3}, {2,3} and {1,2,4,8}.

Encoding checks:

- `cone_posctl.py` is a positive control. With P fixed to S_8 and K = {−16, −9, 9, 12, 16}, the cone model satisfies all 266 line constraints of the 40-point line-all-even set. Adding one of its odd plane constraints makes the model UNSAT.
- `cone_brute.py` enumerates all P ⊂ {−1,0,1}^2 by brute force. It agrees with `cone.py` for K = {−2,−1,2,4}, {1,2} and {−4,−2,−1,4}.
- `c3test.py` checks the orbit encoding against direct counts on random C3-invariant sets.

### Cylinders over S_8

`argument`: if S is all-even, then every projection π_d(S) along a direction d is a planar all-even set, because its 1D projections are 1D projections of S. Planar all-even sets have even size, and there are none of size 2, 4 or 6 (Kalmanovich–Nivasch). So n_S(d) ≥ 8 for every direction d, and n_S(d) = 8 forces π_d(S) to be an 8-point planar all-even set. `cyl.py` takes that set to be S_8 and puts integer heights on each fibre.

`computation`:

- no all-even S ⊂ S_8 × {0..H} for H ≤ 5;
- no spanning line-all-even S ⊂ S_8 × {0..H} for H ≤ 10. The planar affine lifts of S_8 are line-all-even, so they are excluded as non-spanning.

`cyc8.py` enumerates the 8-point cyclotomic planar all-even sets for n = 13 and 14, up to dihedral symmetry. It finds the four sets of Kalmanovich–Nivasch Table 1: three for n = 13 and one for n = 14.

`cylnum.py` is a floating-point version of `cyl.py` for these bases. It returns UNSAT for heights 0..6, but the result is trivial. Parallel chords of a regular 13- or 14-gon have irrational length ratios unless they are the same chord. So with rational heights, a non-horizontal secant direction is parallel only to secants between the same two fibres. The secant from the lowest point of one fibre to the highest point of the other is then the only secant in its direction, and its line count is odd. A nontrivial cylinder over a cyclotomic base needs heights in the cyclotomic field.

### Few vertical lines

A spanning line-all-even set S with a direction d where n_S(d) = 8 would give a non-height-rigid planar all-even set with an 8-line direction. Through the rigidity reduction (Theorem 3.3), that would answer Problem 9.2 of Kalmanovich–Nivasch negatively.

`fewcol.py` searches for such sets in boxes. Every projection of a spanning line-all-even set has at least 8 points (Theorem 8.1 together with the rigidity reduction), so the script also requires at least 8 occupied lines in each axis direction.

`computation`: there is no spanning line-all-even S ⊂ {0..3}^3 with at most 8 vertical lines.

### Lifts from higher dimensions

`argument`: let T ⊂ R^n be finite and L: R^n → R^3 linear with generic kernel. Then L(T) is all-even iff:

- |T| is even; and
- for every subspace U spanned by differences of T with dim U ≤ 2, the number of cosets of U meeting T is even.

Proof sketch:

- A nonzero functional ψ = φ∘L vanishes on ker L. Let D(ψ) be the span of the differences of T that lie in ker ψ. Then |ψ(T)| = |T / D(ψ)|.
- By genericity, D(ψ) + ker L has dimension dim D(ψ) + n − 3 ≤ n − 1, so dim D(ψ) ≤ 2.
- Conversely, for each such U, a generic ψ vanishing on U + ker L has D(ψ) = U.

As in R^3, only two kinds of U need checking:

- U spanned by one difference;
- U spanned by the two differences from a common point of a non-collinear triple.

`lat.py` searches T inside lattice boxes, and `cyc.py` searches T = {(ζ^j, ζ^{mj}) : j ∈ J} ⊂ C^2 = R^4.

`computation`:

- **Hypercube subsets.** These are excluded by an `argument`. Differences of points of {0,1}^N lie in {−1,0,1}^N, so two such differences are parallel only if they are equal or opposite. No three cube vertices are collinear, and a generic linear map adds no new parallelisms. Take the argmin and argmax of a generic functional; their difference is realised by no other pair. That direction is therefore singly determined, and its line count is |T| − 1, which is odd (compare KN Lemma 7.1). The SAT runs (N ≤ 6) and `lat_brute.py` (N ≤ 4) only confirm this; they are a sanity check of the encoding, not evidence. A nontrivial lattice family needs k ≥ 2: `lat.py 4 2` searches {0,1,2}^4.
- **Cyclotomic sets.** No J ⊂ Z_n with n ≤ 30 and 2 ≤ m ≤ n/2 works. Each case is refuted within 3 CEGAR rounds. `argument`: for m ≠ ±1, two distinct chords are almost never parallel in both coordinates with the same ratio, so most line counts are |J| − 1, which is odd. The same code with the planar embedding (m-list {1}, line conditions only) recovers the cyclotomic planar all-even sets of Kalmanovich–Nivasch, for example 8 points at n = 13 and P_15∖P_3. This serves as a sanity check.

### Line-all-even cones and admissible heights

`lae_cone.py` searches exhaustively for K ⊂ Z∖{0}, with gcd 1 and up to sign, such that the cone K·(B×{1}) is line-all-even.

`computation`:

- For B = S_8:
  - none with |K| = 2 (|k| ≤ 30), |K| = 3 (|k| ≤ 20) or |K| = 4 (|k| ≤ 30);
  - with |K| = 5 and |k| ≤ 16, the only solution is K = {−16, −9, 9, 12, 16} up to sign. This is the 40-point set of arXiv:2612.11566 and doubles as a positive control.
- For the 10-point planar all-even set {(0,0),(0,6),(2,0),(2,1),(2,3),(2,4),(2,5),(3,3),(4,0),(4,6)}: none with |K| ≤ 3.

`lae_cone_cyc.py` runs the same search numerically over the cyclotomic 8-point bases (n = 13 and 14). The cone apex is placed over the centre, over a base point, or over the midpoint of a pair of base points. `computation`: there is no solution with |K| = 3 (|k| ≤ 10) or |K| = 4 (|k| ≤ 8). `lae_cone_tr.py` searches cones over the integer translates S_8 + t with t ∈ {−3..3}^2 and finds no solution with |K| = 3 (|k| ≤ 12). With t ∈ {−4..4}^2 it finds none with |K| = 4 (|k| ≤ 16). The |K| = 3 search over translates of the 10-point set also finds none.

`admissible.py` computes the admissible height space of the generic planar projection of a set in R^3, by rank modulo two large primes.

- `computation`: for the 40-point set the space is 4-dimensional, spanned by the constants and the three coordinates. So every line-all-even lift of that planar projection is an affine image of the 40-point set, and none is all-even.
- `computation`: S_8 itself gives dimension 3, so S_8 is height-rigid, consistent with Kalmanovich–Nivasch Theorem 8.1.

## Running

```
python3 -u cegar.py 3 600            # box {0..3}^3
python3 -u cone.py -2,-1,2,4 3 600   # cone, K = {-2,-1,2,4}, P in [-3,3]^2
python3 -u cyl.py 10 600 lines       # line-all-even cylinders over S_8, heights 0..10
python3 -u fewcol.py 4 4 8 600 line  # at most 8 vertical lines in {0..4}^2 x {0..4}
python3 -u c3.py 3 600               # C3-invariant sets in [-3,3]^3
python3 -u lat.py 4 2 1800            # generic images of subsets of {0,1,2}^4
python3 -u cycsweep.py 5 35 30        # cyclotomic lifts in R^4
```

Multithreaded `pycryptosat` occasionally aborted on these instances. `c3.py`, `cyl.py`, `fewcol.py` and `lat.py` use one thread. Even single-threaded, it once failed with a Gauss-elimination assertion. Setting `LAT_CNF=1` switches `lat.py` to CaDiCaL (through `pysat`) with XOR constraints encoded as Tseitin chains; see `cnfxor.py`.
