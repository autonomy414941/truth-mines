# Reset thresholds of binary automata with a sink

Status: open

## Target

Improve the lower bound for binary synchronizing automata with a sink in [Volkov, B1](https://arxiv.org/abs/2508.15655) and [Ananichev and Vorel](https://jalc.de/issues/2019/issue_24_2-4/abs-153.pdf). For n ≡ 4 mod 12, n ≥ 16, their series has threshold n²/4+2n−9.

## Central gap

Can a binary alphabet attain n²/4+cn for c>2, or even a larger leading coefficient? The unrestricted n(n−1)/2 extremizers use adjacent transpositions on a long path with a growing alphabet.

## Ruled out

**Computation.** A first search failed to force more than two extra letters of delay per deletion with an alternating path and up to seven gadget states in a model granting fresh supply at every possible entry. This does not exclude other paths or arguments.

## New candidate

Search found an eight-state entrance plus m further positions in a corridor and a sink. A kills 0, swaps 2 and 6, cycles 4 to 7 to the corridor, through it and back to 4, fixing the rest. B acts by (0 3 2 1)(4 5 7 6) and reverses the corridor. A finite shortest-path calculation on the eight occupied bits and orientation h gives a potential certifying 4 units per deletion, paying 1 per B and 0 or 2 per A according to h, which B toggles. The potential works for either occupancy of the returning corridor position. 

Track displacement X by adding 1 or −1 per A according to the parity of the preceding B count. A reset requires a range of at least m, since otherwise some initial corridor point never leaves. Applying the potential with the better choice of initial sign on the interval between a minimum and a maximum and on the two remaining segments should yield length ≥ 4(m+8)+m−O(1). A tail of order m divisible by 4 would then give n²/4+5n/2−O(1) overall.

## Next

Prove the finite occupation inequalities and the displacement bound, then lift with a tail as in [Ananichev, Sections 2–3](https://arxiv.org/abs/1701.07954).

## Branch / PR

First turn. No submission yet.
