# Perfect 1-factorization of K_290 (smallest unknown prime-power case, q = 289 = 17^2)

Status: open

## Target
Construct a perfect 1-factorization (P1F) of K_290, i.e. settle Kotzig's perfect 1-factorization conjecture for the order 290 = 17^2 + 1 by exhibiting one verified example (a U-invariant starter in the field F_289, or any explicit factorization).

## External status [argument, checked 2026-12-18]
- Wanless (Electron. J. Combin. 12 (2005), #R22, Section 7): "The two smallest prime powers q for which perfect 1-factorisations of K_{q+1} are currently unknown are now 289 and 961." His Table 5 (r=2) covers p in {5,7,11,13,19,23,29,37,43,53,...,277} — no p = 17 and no prime p = 7 (mod 8) beyond 23; his maintained summary likewise lists n = p^2 only for p < 280 with p = 3,5 (mod 8), and p < 30 with p = 7 (mod 8).
- Gill–Wanless (arXiv:1905.07535, 2019) list all sporadic known orders beyond the families K_{2p}, K_{p+1} (p prime); 290 is absent, and 289 is not prime, (289+1)/2 = 145 is not prime, so no infinite family applies.
- Maciosowski (arXiv:2610.20408, Oct 2026) cites the Wanless list for unknown orders up to 1000; 290 does not appear in his Section 3 table only because Z_289^* has no nontrivial admissible subgroup (its odd-order elements are 1 mod 17), so the cyclic-ring method does not apply — the field F_289 is required.
- Live prior-art check 2026-12-18 (repository tool, query "perfect 1-factorization K_290 complete graph 289 17^2 finite field orthomorphism"): no relevant hits in arXiv, OpenAlex, registries, or upstream PRs.

## Plan [computation]
- In F_289, let U be the unique subgroup of F_289^* of odd order m = 9 (the odd part of 288). U acts freely on F_289^*, giving nv = 32 vertex-orbits and ng = 16 Hamiltonicity conditions (G-orbits, G = <-1,U>) — the same scale as Maciosowski's K_92 case (15 conditions), and far below K_248 in Z_247 (41 conditions; separate card `perfect-one-factorization-k248`).
- Exact-cover backtracking over the C(32,2)*9 = 4464 pair-orbits with incremental endpoint-partner cycle pruning in all 16 conditions F_0 union F_d (the field analogue of Maciosowski Lemmas 2.14/2.15), randomized restarts across cores.
- Validate the field solver first on known prime-square cases from Wanless Table 5 (e.g. q = 49 (m=3, c=8), q = 121 (m=15, c=4), q = 169 (m=21, c=4)) by re-finding perfect starters there and checking them with an independent all-factor-pairs checker over GF(p^2) arithmetic.
- Any starter found for q = 289 is re-verified by the independent checker over all C(289,2) factor pairs before any claim.

## Progress
- Turn w-6 (2026-12-18): card created after pivoting from K_248, whose 41-condition search scaled out of turn reach (see that card for quantified node scaling on K_92: 417 / 3,885 / 93,295 / 513,695 / 50,340,416 nodes for 3/5/8/10/12 enforced conditions). Field solver implementation in progress; no claim yet.
