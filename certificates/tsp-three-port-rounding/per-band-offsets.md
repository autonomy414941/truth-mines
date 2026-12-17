# Permuting offsets independently in thick bands

Fix odd r≥5 and an odd number m≥3 of thick bands, each with r ports. The remaining r ports on each rim are the thin band. Each thick band matches to one right band according to a band permutation, and the offset bijection inside that matched band can now be arbitrary, separately for every band and block. Thin interface bijections are arbitrary as well. We prove a 4/3 law for the endpoint a=1/r under the fairness conditions below. This also allows mixed certified blocks around one cycle with the same r. We do not claim that every band permutation obeys these conditions or that arbitrary metric TSP is solved.

## Single-arc shuffling lemma

The old uniform shift j in {0,…,r−1} gives arc [j,r+j). For a fixed B parity p, the even-arc deletion picks uniformly among the B edges in that arc. Retain the marginal deletion mass on every B position, scaled so each shift has unit mass. Replace the arc for shift j by [j,r+γ(j)) for any permutation γ of the r indices. If γ(r−1)≠0, every new arc has length at least two and thus has a B position of either parity. The old deletion marginals can be realized by the new arc supports.

Number B targets by x for original edge 2x+p. The number of new supports wholly contained in any run [u,v) is at most
```
min(C(r+1-p-2u), C(2v+p-r+1))
```
where C clamps to [0,r]. The two factors count permitted start and end labels, respectively, using the permutation property, not independence. Let this upper bound be l≥1. The run must contain the central run with first index floor((r+1−p−l)/2) and end index ceil((r−p−1+l)/2). The demand from the old intervals is symmetric and unimodal over the B positions (by reflection and nesting of the old intervals on either side of center). As l grows by two, each end of the central run expands by one, with nonincreasing demand increments. Thus central demand minus l is concave on each parity progression of l. The endpoint checks are:
- for p=0, l=1 and l=2 both have the central target of demand 2; l=r has all r units of demand, and l=r−1 omits only the two extreme positions, each of demand 1/(k+1), k=(r−1)/2;
- for p=1, the l=1 central run is empty, but any nonempty run spanning that separator has one of its two neighbors of demand 2−1/(k+1); at l=2 or 3 the central run has both neighbors and demand at least three; at l=r−1 or r it contains all r units.

This proves old demand is at least l for every nonempty run. Divide an arbitrary subset of targets into maximal runs. Every new support is an interval and contained in just one such run, so new total supply confined to the subset is at most its demand. This complement form of Hall, with equal overall totals, gives an exact deletion routing. A translated arc follows with the corresponding transformed parity.

## A common latent index, different local labels

Use one uniform latent index J∈{0,…,r−1} throughout the cyclic ladder. Each thick matching bundle is assigned its own bijection from J to its left offset; the right offset is then dictated by that bundle's supplied bijection. Each thin interface is assigned a bijection from J to its outgoing offset and its incoming offset is dictated by the thin wiring. This does not require the product of seam permutations to have a fixed point.

For each adjacent pair of marked bands on either rim, forbid the outgoing offset r−1 and incoming offset 0 from occurring at the same J. Assign the latent-index bijections greedily. A variable controls two marked appearances, each with two incident adjacency constraints, hence at most four constraints against already assigned variables. Each such constraint forbids one cell of its permutation matrix. A uniformly random permutation uses a specified cell with probability 1/r; the union of at most four forbidden events has probability less than one. This also proves that the greedy choice can be made deterministically by finding any admissible permutation. The two endpoint shifts of each arc now differ by a permutation satisfying the single-arc lemma. Each rim's old equal-shift reference contribution is retained arc by arc, so each physical B edge still has odd-mode deletion probability at least 1/r, including its fair phase weight.

In the base odd mode each band supplies just one chosen thick edge, uniformly marginally; the order of marked bands is unchanged by independent within-band bijections. For the band permutation, require a perfect matching in the 2-by-2 table of phase pairs that make the marked graph a connected thin-to-thin path. Pick its two choices equally, so each rim phase is fair conditional on J. All three-band permutations qualify: an incompatible phase pair means the same chosen thick endpoint is excluded from the interior pair in the two rims, with at most one incompatible pair per row and column.

The original two modes suffice. With probability 2/3 use this odd state. With probability 1/3 keep full rims, double a thin spanning path and one thick edge per block. No adjacent-pair repair is required. The thick caps, odd M cap 3/2, and odd B cap 3/2−2/r therefore give the coordinatewise 4/3 law. The usual cut proof still applies, since each rim's thin and thick ports go to their designated adjacent rims even when every offset bijection differs.

## Robust duplicated bands

An even number b of designated bands may each get a second marked port using that band's latent bijection at J+1 modulo r. Its second physical edge is uniform and never coincides with the first. Child intervals inherit the old B deletion as follows: before the fair phase is drawn, sample the old intended deletion from the single-arc routing. The child containing this edge uses it whenever it is even; on other even children choose an available B edge, or M if necessary. Thus every old deletion marginal can only increase. As before, no duplicated band is used for the doubled thick-edge choice, and the total caps for that choice equal m−b≥1.

Require a connected fair phase table for every choice of relative order of the two marks in each duplicated band on the two rims. We treat those order flips independently; a shared physical offset rule across bands is not assumed. The finite verifier finds 108/120 five-band permutations (66 with no duplication and 42 with two), and 4,630/5,040 seven-band permutations (1,992 with none, 2,382 with two, 256 with four). These are coverage claims about the sufficient condition, not claims that the remaining cases fail 4/3. In particular, the previously larger coverage counts under identity within-band offsets are not replaced by these figures. The additional result is removal of the shared-offset-permutation and adjacent-repair hypotheses.

Reproduce the finite topology counts and single-arc arithmetic replays with the accompanying checker. The greedy latent indexing and unbounded single-arc demand proof are written arguments. The theorem extends the structured non-half-integral setting motivated by the symmetric metric TSP subtour conjecture; the [JKW half-integral theorem](https://arxiv.org/abs/2211.04639) does not apply at a=1/r with these arbitrary band bijections.

Run `node verify_per_band_offsets.js` to reproduce the finite positive checks; `--negative` rejects a corrupted input.
