# Reset thresholds of binary automata with a sink

Status: solved

## Target

Improve the lower bound for binary synchronizing automata with a sink in [Volkov, B1](https://arxiv.org/abs/2508.15655) and [Ananichev and Vorel](https://jalc.de/issues/2019/issue_24_2-4/abs-153.pdf). For n ≡ 4 mod 12, n ≥ 16, their series has threshold n²/4+2n−9.

## Central gap

The new lower bound is (n²+10n−127)/4 for every n≥14. This raises the linear coefficient from 2 to 5/2. The leading coefficient remains 1/4. The unrestricted n(n−1)/2 extremizers use adjacent transpositions on a long path with a growing alphabet.

## Ruled out

**Computation.** A search failed to force more than two extra letters of delay per deletion with an alternating path and up to seven gadget states in a model granting fresh supply at every possible entry. This does not exclude other paths or arguments.

## Lean result

Use eight control states and a corridor of m+1 positions plus an entrance to the sink. For the small automaton, stop a point as soon as it reaches the entrance. A sends 0 into the entrance, swaps 2 and 6, cycles 4 to 7 to the corridor, through it and back to 4, fixing the rest. B acts by (0 3 2 1)(4 5 7 6) and reverses the corridor. A potential over eight occupation bits and a sign certifies four units per deletion, paying one per B and zero or two per A according to the sign, which B toggles. All local inequalities are checked by kernel reduction for either occupancy of the returning corridor position.

Add 1 or −1 per A according to parity of preceding B count. A reset requires a displacement range of at least m+1, since otherwise some initial corridor point never leaves. Use opposite signs, choose the cheaper cost between a minimum and a maximum, and average before and after that segment. This gives reset length ≥4(m+9)+m+1−21=5m+16 on N=m+10 states. Attaching a path of k positive steps divisible by 4, as in [Ananichev, Sections 2–3](https://arxiv.org/abs/1701.07954), adds at least Nk. Choose k=4 floor((n−2)/8).

All ten Lean modules passed compiled verification and the submission gate.

## Next

The record improvement is proved. A larger leading coefficient remains open. A superlinear lower bound in an almost permutation automaton with a bounded order permutation letter would already improve the order of the second term.

## Branch / PR

First turn. [Ready PR #631](https://github.com/tomato414941/truth-mines/pull/631) on `binary-sink-record`.
