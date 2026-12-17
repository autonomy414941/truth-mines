# Hadamard matrix of order 2676 (smallest open order)

Status: open

## Target
Construct a Hadamard matrix of order 2676 = 4·669 = 12·223, or rule out its natural routes. This is the smallest order with no known matrix after 2396 (Hanson, doi:10.5281/zenodo.24761030) and 2572 (Kumar). Sources:
- Egan–Kotsireas–London–Ó Catháin, arXiv:2610.27175v2 (EKLO): Tables 3–5 and Theorems 3, 4, 5, 7.
- K. Kumar, public repository github.com/vatskishan03/Hadamard: FRONTIER.md, search/NOTES.md.
- TruthMines/HadamardOpenOrders: automorphism restrictions at 2676.

## Prior art: read Kumar's notes first
Kumar's repository already covers most routes to 669:
- FRONTIER.md row 2676: no admissible Goethals–Seidel multiplier structure and no Spence group.
- search/NOTES.md §6: T(223) has one admissible plain structure, h = 3, with 74 K-orbits and 37 classes.
- WT(223) is listed as a near miss (Cooper–Wallis with T(3)).
- §18 defines the bordered GS family with a character set T on Q = G/K. For Q = Z_3 with T = all characters (border 12), a border exists for every Z_3-compression pattern.
- That family produced order 2148 over Z_6 × GF(89) (§19).
- "Alternatives that fail" lists, for 669:
  - Q = Z_9 → Z_3 hits a Parseval wall at G/Z_37.
  - Z_4² × Z_41 (t = 13) is empty at the first quotient.
- The tied GS census found nothing at small orbit counts.
- The §18/§19 stage-1 scans (bgs.py, bgs_uw.py) cover only cyclic Z_m × GF(r).

## Routes (argument)
1. Cooper–Wallis: T(223) with WT(3), or WT(223) with T(3). T(223) would also settle 4460. The Paley/Miyamoto block route with (s,t) = (3,223) also needs T(223).
2. Theorem 3 (GS) over Z_669.
3. Theorem 4: Legendre pair of length 1337 = 7·191.
4. Theorem 5: Legendre quadruple of length 668.
5. EKLO Theorem 7 (border b = 4(k−1)): v + k = 670 and k | v.
   - FF^T = 4kI − 4(I_4⊗J_k) forces the k rows of each block of F to sum to the zero vector, so k must be even.
   - Hence k ∈ {2, 10, 134}, i.e. v ∈ {668, 660, 536}.
6. Kumar §18 family with Q = Z_q and T = all characters (border 4q, n = |G| + q). This needs q | 669, so q ∈ {3, 223}.
   - q = 223: |G| = 446, and the Z_223-compressions are a {0,±2} GS quadruple with ΣPAF = 892δ. That is T(223) again.
   - q = 3: |G| = 666, with G ∈ {Z_666, Z_2×Z_3²×Z_37}. Four ±1 sequences are needed with ΣPAF = 2664 at 0, −12 on K∖0, and 0 off K, where |K| = 222.

## Results (provenance marked)
**R1 (computation; consistent with Kumar). T(223) multiplier groups.**
- Only |U| ∈ {1, 3} pass the row-sum test.
- Any even |U| contains −1, which forces symmetric T-matrices. Then Σs² ≡ 1 (mod 4), contradicting 223 ≡ 3 (mod 4).
- |U| = 37 and |U| = 111 are infeasible.
- At |U| = 3 there are 75 orbits (including {0}) and 37 shift classes.

**R2 (computation). GS over Z_669.**
- Every multiplier group containing an element of order 37 (|U| ∈ {37, 74, 111, 148, 222, 444}) fails the row-sum test.
- The feasible groups have |U| ≤ 12, i.e. at least 76 orbits per sequence. Without −1 the largest is |U| = 6, with 114 orbits.

**R3 (computation, floating-point keys). Legendre pairs of length 1337.** No U-invariant pair exists for any multiplier group with ≤ 42 orbits.
- Method: exhaustive meet-in-the-middle over orbit signs, with row sums ±1. The PSD filter keeps only |Â|² ≤ 2676 at every ⟨U,−1⟩ class, and a hash match finds complements 2676 − PSD.
- Groups covered: |U| = 1140, 570 (three groups), 380, 285, 228, 190 (three groups), 114 (three groups), 95, 76, 60, 57 (33 orbits, 154,976 candidates; none), and 38 (39 and 42 orbits).
- Not finished: the |U| = 38 group with 44 orbits (2²² per half).

**R4 (computation + Gauss-period argument). Theorem 5 at length 668.** With the multiplier of order 83 on Z_167 there is no Legendre quadruple, over either Z_4×Z_167 or Z_2²×Z_167.
- Each sequence has 12 orbit signs.
- After the PSD filter, 17 distinct PSD vectors remain per type (from 280 and 317), and no pair matches.

**R5 (argument + exact computation; new). The q = 3 bordered family over G = Q × Z_37, with H0 ≤ Z_37^* acting only on Z_37.** Here |Q| = 18, K ⊇ Z_2×Z_37, and K̄ = K/Z_37 has index 3 in Q.
- Write F = |H0| and e = 36/F. The fibre sums over Z_37 are y = f + F·s, with f = ±1 and s a sum of e signs.
- Parseval over Q fixes the "budget": Σ_blocks Σ_q y² = (15·2676 + 3·12)/18 = 2232 over the 72 fibres.
- **F ∈ {12, 18, 36} is impossible (argument).**
  - F = 12 gives |y| ≥ 11, so Σy² ≥ 72·121.
  - F = 18 gives y ∈ {±1, ±35, ±37}, and no combination reaches 2232.
  - F = 36 gives |y| ≥ 35.
- **F = 9 forces a rigid shape (argument).** Σ(y² − 1) = 2160 is a sum of spike costs 288, 360, 1224, 1368, for y = ±17, ±19, ±35, ±37.
  - The coset rule says each K̄-coset sum is in {0, ±2}. It also requires the three nonzero Z_3-compression entries to lie in three different blocks.
  - Together these force exactly six spikes, all ±19, arranged as (+19, −19) pairs inside K̄-cosets.
  - The other options fail: 4a + 5b + 17c + 19d = 30 has the other solutions (5,2,0,0) and (2,1,1,0), and both are impossible by the coset rule.
- **F = 9 stage 1 is empty (exact computation).** No four fibre sequences meet the PSD targets at all 18 characters of Q. This holds for Q = Z_2×Z_3² (integer-exact PSD keys) and for Q = Z_18.
  - Spike distributions over the blocks: (1,1,1,0) gives 0 matches from about 9.0·10⁶ left pairs against 2.3·10⁸ right pairs. (2,1,0,0) has no admissible left pair. (3,0,0,0) has no admissible block.
  - Both runs were repeated with exact integer PAF keys (Fourier-equivalent to the PSD targets): 0 matches.
  - The Z_18 case agrees with Kumar's cyclic scan. The non-cyclic Q is new (Kumar's notes do not treat G = Z_2×Z_3²×Z_37).
- **Consequence.** In this family at n = 669, no solution is invariant under a group H ≤ Aut(G) whose subgroup acting trivially on Q has order ≥ 9 in Z_37^*.
- **Checks (computation).**
  - Border existence: all 56 unordered Z_3-compression patterns admit a border (K, E, F of order 12). A complete small example (G = Z_6, n = 36) assembles to H Hᵀ = 36I.
  - The same budget/coset method on Kumar's 537 structure (Q = Z_6, F = 11) finds the two-spike ±23 stage-1 solutions.
  - The join recovers planted targets.
  - The canonical (translated) one-pair list has the same 15,273 PSD keys as full enumeration.

**R6 (computation; heuristic). Local search calibration.** Tabu search and annealing over U-invariant T-matrices:
- Easy: they reproduce T(t) for t ≤ 61, t = 101 (u = 5) and t = 163 (u = 9). All of these were verified by an independent PAF check.
- Stalls: they stall at 103 and 127 (u = 3) and at 151 (u = 5). T(127) stays at best energy 6 after about 5·10⁶ steps.
- T(223) with u = 3 reaches best energy 31–50.
- T(463) with u = 11 reaches 24–42.
- Plain local search is far from T(223).

## Next steps
- q = 3 family with F = 6 (H0 of order 6 on Z_37). The budget allows up to 18 spikes (±11, ±13, …). This needs a coset-level enumerator, and the stage-2 lift has 7 orbits per fibre.
- Twisted multipliers (α on Q, × on Z_37) whose kernel on Q is smaller than 9. Their K-orbits differ from R5.
- EKLO Theorem 7 with k = 10 (v = 660, b = 36).
  - Unverified reduction: take compressions (8 on K̄, 2 elsewhere), 4, 2, 0. Then the zero-mean array is 6P (P a signed permutation), and the border needs 40 vectors bent with respect to an H(36).
  - With the automorphism (a,b) ↦ (a, a+b) on Z_2² there is a parity obstruction: a fibre pair forces f + 2g = 2 with f, g odd.
- Finish R3 for the |U| = 38 group with 44 orbits.
- Any construction found here must be checked by exact H Hᵀ.
