# Skew-Hadamard matrix of order 404 (smallest open skew order)

Status: parked

## Target
Construct a skew-Hadamard matrix (H H^T = 404 I, H + H^T = 2I) of order 404 = 4·101, or rule out its natural structured routes. Per the census of Đoković–Kotsireas–Kumar–Ó Catháin–Seberry, "Skew and symmetric Hadamard matrices" (arXiv:2612.12658, 8 Dec 2026, Section 1 and Table 6), 404 (v = 101) is the smallest order at which no skew-Hadamard matrix is known (next skew: v = 107, 149; smallest open symmetric: v = 107). Seberry's skew-Hadamard conjecture (Problem 1 there) asserts existence at every order divisible by 4.

## Three circulant routes and why multipliers die at 404 (argument + exact computation, w-5, 18 Dec 2026)
All three need one "skew-type" block A (a_0 = 1, a_{-i} = -a_i in the appropriate (nega)cyclic sense).

1. **Goethals–Seidel over Z_101.** Row sums: a = 1 forces b² + c² + d² = 403, whose only odd solution is {|b|,|c|,|d|} = {3, 13, 15} (exhaustive). A ±1 sequence invariant under the multiplier subgroup H_d < Z_101^* has row sum b_0 + d·(sum of 100/d orbit signs). For d ∈ {5, 10, 20, 25, 50, 100} this is ≡ ±1 (mod 10) and never 3, 13 or 15; for d = 4 it allows 3 and 13 but not 15 (exact enumeration). So B, C, D admit no odd-order multiplier symmetry, and the 15-block admits none beyond symmetry. Only A may carry H_5 or H_25.
2. **Szekeres difference sets over Z_201 = Z_3 × Z_67** (two circulants, A skew, B symmetric, PAF_A + PAF_B = -2, bordered to 404; construction re-verified on lengths 5, 9, 13). Multipliers must have odd order d ∈ {3, 11, 33} (acting on Z_67). Compressing B modulo 67, its row sum is w_0 + 2d·(sum of 33/d odd orbit values), which is never ±1. So no nontrivial multiplier group is possible for B (exact check).
3. **Skew-type negaperiodic complementary pairs of length 202** (new route considered here). H = [[A, B], [-B^T, A^T]] with A, B negacyclic, a_0 = 1, a_i = a_{202-i}, NPAF_A + NPAF_B = 0. Verified to give skew-Hadamard matrices on all solutions at n = 4, 6, 10; the search code matches brute force at n = 10 and the filtered full search at n = 14.
   - Multipliers x -> x^m with m ≡ 1 (mod 4) are admissible, possibly twisted by a sign character. Every skew-type A automatically satisfies the twisted 201-symmetry ã_{201j} = -(-1)^j ã_j.
   - Evaluate at x = i. Then A(i) = 1 + it and B(i) = u + iv with t² + u² + v² = 403, so {|t|,|u|,|v|} = {3, 13, 15}.
   - Any multiplier of order divisible by 5 forces t, u, v ≡ ±1 (mod 10), which is impossible (exact residue enumeration).
   - A admits no order-4 multiplier: its square is the untwisted 201, which contradicts skewness.
   - So only B may carry H_4 (52 free bits). A keeps all 101 bits.
   - Exhaustive meet-in-the-middle runs at multiplier orders 10, 20, 25, 50 and 100 found **no solutions**, as the congruence predicts. At order 10 there were 115,706 PSD-feasible A against 69,536 PSD-feasible B, and 0 matches after exact NPAF verification.

**Consequence.** At v = 101 every standard multiplier reduction is killed by row-sum / Gaussian-integer congruences. This explains why 404 is the smallest open skew order. Any construction must be essentially unstructured: ≥ 101 free bits in the skew block for routes 1–3. No novelty is claimed for the congruence observation itself, since such row-sum tests are standard (compare Kumar's row-sum tests); it is recorded so that nobody repeats multiplier searches here.

## Next (if resumed)
- Heuristic (annealing / PSD-guided) search for route 3 with B under H_4. There are 101 real constraints on 153 bits.
- Non-circulant arrays: for example group-developed blocks over D_101 or other nonabelian groups of order 202, which the congruence at x = i does not obviously constrain.
- The same congruence analysis for symmetric order 428 (v = 107): Z_107^* has only subgroups of orders 1, 2, 53, 106, so multipliers are useless there from the start.

## Branch / PR
No submission. Scripts: search code for routes 2–3 kept in the turn log only.
