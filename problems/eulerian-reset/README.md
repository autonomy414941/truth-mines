# Extremal binary Eulerian synchronization

Status: open

## Target

Prove the binary Eulerian lower bound (n²−5)/2 for odd n in the unpublished series conjectured by Martyugin, or construct a different binary Eulerian family attaining it. [Volkov, A6](https://arxiv.org/abs/2508.15655) explicitly records this open case and the best proved odd-order lower bound (n²−3n+4)/2. [Szykuła and Vorel, Conjecture 19](https://arxiv.org/abs/1604.02879) predict the matching upper bound in the binary case. Their four-letter example attains (n²−3)/2 at n≡1 mod 4.

## Central gap

The odd target is now proved. Extend to even orders, for which the cited conjecture gives an upper target n²/2−3, stated to be unattainable at 6 and 10. The upper bound itself is open in the binary case.

## Ruled out

- **Computation.** The unrestricted-alphabet upper conjecture fails. Independently checked the [existing seven-state five-letter example](https://github.com/elder-plinius/v3r1t4s/pull/1124) by subset breadth-first search, total incoming degree counts and graph reachability. It has reset threshold 24 rather than the conjectured upper bound 23. This leaves the binary question untouched.

## Construction

Enumeration with complementary missing targets and one duplicated state per letter at n=5,7,9 recovered the extremal examples. Use reverse breadth-first search to identify a path of reachable two-point fibers and close it to a circle. In the new labeling, a maps x to 1−x mod n except 0 goes to 0. Letter b maps x to −1−x mod n except −1 goes to 1. Forward subset breadth-first search gives the predicted threshold through n=19 odd. This appears to reconstruct the unpublished series. Need no identification with it for a lower-bound theorem.

## Odd proof

Proved the exact threshold for this explicit family. Inverse intervals reverse order, with endpoints sent to 2−x (letter a) or −x (letter b), except gap 1 goes to 0 for both letters. A length change therefore leaves a boundary at zero. Between length changes the motion is parameterized by k, the signed length of the alternating product of the two reflections, changing by one per letter. At either extreme of the allowable k-range a boundary reaches gap 1 and length changes by one. The resulting sign is determined by the old length parity. Thus every change after the first puts the other endpoint at a positive even residue, unless the interval has emptied or filled. Charge the first passage of each interval size.

## Even proof

Vary the second reflection to 1+s−x except 1+s goes to 1, with u the inverse of s modulo n. Lean proves an exact threshold 2(u+1)(n−u−1)−3 for 1≤u and 2u+2≤n. Choosing u=n/2−1 or n/2−2 according to parity gives n²/2−3 on multiples of four and n²/2−5 at n≡2 mod 4, respectively. Scale the left gap position by u. The two ordinary reflections then give adjacent steps on a path split in two at twice the residue of ud for interval size d. Charge the nearer endpoint for growth, allowing arbitrary directions of arrival after a shrink.

Independent computation by reverse subset breadth-first search and forward replay confirmed the formula for all 362 admissible pairs through 50 states.

## Next

Seek an upper bound improving Kari’s n²−3n+3, including in the unrestricted Eulerian class. The obstruction is tight single-set extension time n−1 in Szykuła and Vorel’s examples. Test whether high delays can repeat across many distinct sizes using growth and dimensional constraints on preimage indicator vectors.

Candidate general upper bound. Let L=n−m. All subsets whose preimages do not grow in L letters have indicator in a common subspace of dimension at most m, since Eulerian averaging forces exact equality on short words and the short-word kernels drop strictly until stable. Count at most 2^m such subsets. On each shortest extension, charge L letters plus one for each initial position that still has more than L left to go. These positions are distinct subsets even across extensions, since the current size grows strictly between them. Taking m near log₂ n would give an unbounded-factor improvement in the deficit below n².

## Branch / PR

First turn. Odd orders merged in [#613](https://github.com/tomato414941/truth-mines/pull/613) on `binary-eulerian`. Even orders submitted in [#617](https://github.com/tomato414941/truth-mines/pull/617) on `even-eulerian`. General upper bound in progress on `eulerian-delay`.
