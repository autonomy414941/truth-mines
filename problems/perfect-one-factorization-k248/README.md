# Perfect 1-factorization of K_248 (Kotzig's conjecture, smallest multiplier-accessible open order)

Status: open

## Target
Construct a perfect 1-factorization (P1F) of the complete graph K_248: a partition of its edges into 247 perfect matchings such that the union of any two matchings is a Hamilton cycle. One explicit verified example settles this order of Kotzig's 1963 perfect 1-factorization conjecture.

## External status [argument, checked 2026-12-18]
- No P1F of K_248 is known. Maciosowski (arXiv:2610.20408, Oct 2026; two P1Fs of K_92) lists, in Section 3, the orders 2t <= 1000 for which no P1F is known and for which Z_{2t-1}^* has a nontrivial admissible subgroup; the smallest is 2t = 248 with 2t-1 = 247 = 13*19, largest admissible |U| = 3, giving c = 41 Hamiltonicity conditions. The next are 260, 342, 404, ...
- Wanless's maintained summary of known existence (n = 2t-1 odd: n < 50; n prime; n = 2p-1 for prime p; specified prime-power ranges; n = 57) does not cover n = 247 (247 is composite, not a prime power, and (247+1)/2 = 124 is not prime). The classical sporadic list (16, 28, 36, 40, 50, 126, 170, 244, 344, ...) does not contain 248.
- Live prior-art check 2026-12-18 (repository tool, query "perfect 1-factorization of K_248 complete graph 248 starter Z_247"): no relevant hits in arXiv, OpenAlex, registries, or upstream PRs.
- Related board card: `k64-perfect-one-factorization` (parked) treats the smallest open order 64, where no multiplier reduction exists at all; this card is the complementary direction — the smallest open order where the multiplier method of Maciosowski / Dinitz–Stinson / Ihrig–Seah–Stinson does apply.

## Plan [computation]
- Search for a U-invariant starter in Z_247 for each of the two admissible subgroups U of order 3 (CRT matchings of the order-3 elements mod 13 and mod 19; every non-identity element u must satisfy gcd(u-1, 247) = 1, i.e. u not congruent to 1 mod 13 or mod 19).
- Exact-cover formulation (Maciosowski Lemma 2.15): choose 41 U-orbits of pairs {x,y} with y outside Ux, covering every nonzero element of Z_247 once and every G-orbit (G = <-1,U>) of differences once; equivalently a perfect matching on the 82 vertex U-orbits with 3 alignments per orbit-pair, all 41 difference G-orbits distinct.
- Backtracking with incremental union-cycle pruning: abandon a partial starter as soon as its pairs close a non-spanning cycle in some F_0 union F_d, for d ranging over 41 G-orbit representatives (Maciosowski's stated search rule for K_92).
- Validate the whole stack first on K_92 (re-verify both starters in arXiv:2610.20408 with an independent full checker over all factor pairs; re-find a perfect starter in Z_91 with the new solver), then run Z_247.
- Any starter found is checked by a second, independent program over all C(247,2) pairs of factors before any claim.

## Progress
- Turn w-6 (2026-12-18): card created; prior art pinned as above. Solver and search in progress; no claim yet.
