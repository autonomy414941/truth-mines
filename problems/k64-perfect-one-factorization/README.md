# Perfect 1-factorization of K_64 (Kotzig's conjecture, smallest open case)

Status: open

## Target
Kotzig (1964): every K_{2n} has a perfect 1-factorization (P1F: the union of any two factors is a Hamiltonian cycle). Smallest open order: 2n = 64. Sources: Pike, arXiv:1810.08734 (K_56, the previous smallest open case; 1024 cores for 33 days merging Z_27 starters); Maciosowski, arXiv:2610.20408 (K_92 via multiplier-invariant starters in Z_91, 15 orbit conditions; open orders <= 100 are 64, 66, 70, 76, 78, 88, 96, 100; Section 3 says the multiplier method "says nothing about K64"); Cheng–Sgueglia, arXiv:2607.09459 (asymptotic version; still lists 64 as smallest open).

## Established this turn
1. **Symmetry obstructions for K_64** (argument; the brute-force parts are computation). Ihrig: a non-identity automorphism of a P1F fixes at most 2 vertices (cited as Lemma 2.7 in arXiv:2610.20408).
   - (a) *One fixed vertex.* A group that fixes a vertex and is transitive on the other 63 vertices is regular of order 63. Otherwise it is Frobenius. Its kernel N has order 63 and is nilpotent (Thompson), so N is Z_63 or Z_3^2 x Z_7. The complement order divides gcd(62, |Aut N|) = 2, so the complement is inversion. Inversion forces the patterned starter, which has short cycles. Computation: brute force over Aut(Z_63) and GL(2,3) x Z_7^* finds no automorphism other than -1 whose non-identity powers are all fixed-point-free. So no group of order 63 gives a multiplier-type reduction. This extends Maciosowski's cyclic remark to all groups of order 63.
   - (b) *No vertex-transitive group, K_{2^t} with t >= 3.* A transitive Sylow 2-subgroup P permutes the 2^t - 1 ≡ 3 (mod 4) factors, and all orbit sizes are powers of 2. Hence there is either an orbit of size 2 or two orbits of size 1. Either way P preserves a Hamiltonian cycle and embeds transitively in its dihedral group. Then either P contains a regular cyclic group, which gives a cyclic 1-factorization excluded by Hartman–Rosa (Eur. J. Combin. 6, 1985), or P is regular. For regular P, a size-2 orbit is the pair of alternating matchings of an invariant Hamiltonian cycle, and those matchings are themselves invariant, a contradiction. At most 2 factors are invariant, so the count fails mod 4. Sanity checks: computation shows Aut(GK_8) has order 42 with no fixed-point-free element. The K_16 census (Gill–Wanless, arXiv:1905.07535) reports only cyclic nontrivial groups. This may already be known (Bonisoli–Labbate on G-regular 1-factorizations); not checked.
   - (c) *Two fixed vertices* (Pike type, Z_62 ∪ {∞1, ∞2}). The stabilizer of ∞1 is regular on the 62 other vertices (Z_62 or D_31), with 31+1 or 46+1 pair classes. Adding a swap τ: x -> -x + c with ∞1 <-> ∞2 forces a skew even starter (-E = E - (a0 + b0)), and τ fixes every pair class. So the number of conditions is not reduced. Multipliers x -> ux fix 0, 31, ∞1 and ∞2, so they are excluded.
   - Consequence: every symmetric family for K_64 keeps at least 31 independent Hamiltonicity conditions. For comparison, K_50 and K_92 were reduced to 8 and 15 by multipliers. This is a plausible structural reason why K_64 resists while K_92 fell.
2. **Unstructured cyclic starters in Z_63 are out of reach at turn scale** (computation, C backtracking with incremental path-end Hamiltonicity pruning on all (v-1)/2 unions; independent Python checker confirmed every solution reported).
   - Time to first perfect starter: v=27 in 0.3 s; v=33 in 45 s (1.1e8 nodes); v=35 in 22 s and 6 min with an MRV/forward-checking ordering; v=39 none after more than 12 min on 3 seeds; v=45 none.
   - Knuth estimates of the pruned tree size (smallest-element branching, 2e5 probes): v=27 1.1e9 (about 4e3 perfect starters); v=33 1.1e12 (about 1e6); v=39 1.9e15; v=45 4.4e18; v=51 1.5e22; v=55 4.0e24; v=63 3.9e29.
   - Simulated annealing on relaxed starters (difference collisions plus excess cycles) is far worse: no solution at v=27 within 100 s.

## Ruled out
- Multiplier or extra-automorphism reductions in the 1-rotational, vertex-transitive and Pike-type families. These are arguments, not Lean.
- Blind or MRV backtracking over Z_63 starters on 16 cores within a few hours (computation and extrapolation above).

## Next (if resuming)
- Look for automorphism groups whose orbit shape is not (63,1), (62,2) or (64), but which still act nontrivially on pair classes. Any such group must respect the at-most-2-fixed-points rule.
- Pike-type merging at m = 16 (two Z_31 starters into an even starter in Z_62) is the natural cluster-scale route.
- Not a submission candidate at present.
