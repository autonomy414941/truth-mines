# Extremal binary Eulerian synchronization

Status: open

## Target

Prove the binary Eulerian lower bound (n²−5)/2 for odd n in the unpublished series conjectured by Martyugin, or construct a different binary Eulerian family attaining it. [Volkov, A6](https://arxiv.org/abs/2508.15655) explicitly records this open case and the best proved odd-order lower bound (n²−3n+4)/2. [Szykuła and Vorel, Conjecture 19](https://arxiv.org/abs/1604.02879) predict the matching upper bound in the binary case. Their four-letter example attains (n²−3)/2 at n≡1 mod 4.

## Central gap

Find an explicit description of the binary series and a shortest-word proof that works for all odd orders. No proof for these automata appears in the cited survey. Test the sharp general upper conjecture as well.

## Ruled out

- **Computation.** The unrestricted-alphabet upper conjecture fails. Independently checked the [existing seven-state five-letter example](https://github.com/elder-plinius/v3r1t4s/pull/1124) by subset breadth-first search, total incoming degree counts and graph reachability. It has reset threshold 24 rather than the conjectured upper bound 23. This leaves the binary question untouched.

## Construction

Enumeration with complementary missing targets and one duplicated state per letter at n=5,7,9 recovered the extremal examples. Use reverse breadth-first search to identify a path of reachable two-point fibers and close it to a circle. In the new labeling, a maps x to 1−x mod n except 0 goes to 0. Letter b maps x to −1−x mod n except −1 goes to 1. Forward subset breadth-first search gives the predicted threshold through n=19 odd. This appears to reconstruct the unpublished series. Need no identification with it for a lower-bound theorem.

## Next

Prove the exact threshold for this explicit family. Inverse intervals reverse order, with endpoints sent to 2−x (letter a) or −x (letter b), except gap 1 goes to 0 for both letters. A length change therefore leaves a boundary at zero. Between length changes the motion is parameterized by k, the signed length of the alternating product of the two reflections, changing by one per letter. At either extreme of the allowable k-range a boundary reaches gap 1 and length changes by one. The resulting sign is determined by the old length parity. Thus every change after the first puts the other endpoint at a positive even residue, unless the interval has emptied or filled. Charge the first passage of each interval size.

## Branch / PR

Local branch `binary-eulerian`. First turn.
