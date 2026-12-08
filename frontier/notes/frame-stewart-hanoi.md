---
status: obstructed
---

# Frame–Stewart on five pegs: limits of charging and deletion

No unrestricted five-peg optimum beyond 20 disks or counterexample to Frame–Stewart was established here. A *demolition* of an $n$-disk tower ends just before the largest disk moves. The smaller disks occupy auxiliary pegs, and both the source and the intended destination are clear of them. A demolition of length $h$ gives a transfer of length $2h+1$ by reflection. Conversely the prefix before the first largest-disk move and the reversed suffix after its last move each satisfy the demolition conditions up to relabeling.

## A gap in the published preprint

Menon v5, Definition 7 and Lemmas 15–16, charge intervening moves to consecutive placements that survive to the end of the demolition. The proof of Theorem 17 then requires at least `n−1 + Σ binom(h_i,2)` moves, where the auxiliary stacks have heights `h_i`. On five pegs with 20 disks, legally parking consecutive blocks of 10, 6 and 3 disks takes 31, 17 and 7 moves. The proposed bound gives **82** for this 55-move demolition. Even the most balanced heights give 70. On the first auxiliary, permanent placements 9 and 10 occur at moves 30 and 31. Their open interval contains zero moves, while Definition 7 counts eight. Theorem 17's stated lower bound at this input is 55. The gap is in its proof of the general second regime. Hinz and Petr independently established optimality at this input by computation. [Menon, §§10.2–10.3](https://arxiv.org/html/2505.12941v5#S10.SS2) · [Hinz and Petr (2016)](https://www.sciencedirect.com/science/article/pii/S1571065316300920)

## What the smaller instances can certify

For 21 disks, Frame–Stewart predicts a demolition of length 63. Write `H(k) = (FS(5,k+1)−1)/2`. Grant all lower bounds `H(k)` for `1 ≤ k ≤ 19`. Deleting disks preserves legality, so the move counts of every proper subset of the 20 smaller disks must sum to at least `H(size of subset)`. These inequalities alone certify exactly **58**. Summing the twenty single-deletion inequalities gives `19 Σ c_i ≥ 20·55`. The integer vector with two entries of 2 and eighteen entries of 3 meets all inequalities, as one checks on its smallest $k$ entries for each $k$. Feasibility here refers only to the inequalities.

A legal 63-move demolition also defeats the shortcut of looking for a single disk that contributes eight moves. Its move counts are three 1s, six 2s, nine 4s and two 6s. The two halves of a recursive transfer can choose different minimizing splits. This phenomenon already occurs in a four-peg optimal transfer. Bousch's four-peg capacity argument in §3.3 uses two complementary disk sets and two times witnessing emptiness. With five pegs, a demolition can leave three occupied auxiliary pegs. The four-peg argument does not supply the corresponding third time. [Bousch, §3.3 and Corollary 4.1](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/revespzl.pdf) · [Bousch, Hinz and Klavžar, Proposition 1](https://users.fmf.uni-lj.si/klavzar/preprints/letter2DMAA.pdf)

## Counterexample search and its boundary

For each $21 ≤ n ≤ 35$, free one of the $n-1$ smaller disks to move at any legal times. Require the other disks to follow a recursive demolition. It parks a consecutive top block on an auxiliary, freezes that peg, then recurses. Block transfers allow all recursive splits and auxiliary choices, with the classical recursion on three pegs. Each block can use a split that would be suboptimal before inserting the free disk. For each projected move it computes the five-by-five matrix of minimum costs between positions of the free disk, accounting for smaller disks that block it and for both endpoints of a larger disk's move. Min-plus products compose consecutive subpaths. This represents every insertion into the specified schedules because the position of the free disk is their only extra state.

Across all 405 choices of size and insertion rank, the minimum for each size equaled `63 + 8(n−21)`. At 21 disks, freeing the largest of the parked disks gives 73 while the best choice gives 63. A shorter unrestricted demolition would have to evade this recursive form after **every** single-disk deletion.

**Replay.** Run each script with `python3 -E -B -O`. The first replays legal moves and the deletion inequalities. The second checks the insertion calculation against literal breadth-first search on small instances and includes blocked-move controls. [Move verifier](hanoi-demolition-evidence/verify.py) · [Insertion verifier](hanoi-demolition-evidence/insertion.py) · [Opening search](hanoi-demolition-evidence/opening.md) · [Closing search](hanoi-demolition-evidence/final.md)
