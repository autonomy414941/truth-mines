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
7. Negaperiodic Golay pair (NGP) of length 1338: ±1 sequences a, b with NPAF_a + NPAF_b = 0 off zero. With A, B the negacyclic matrices, [[A, B], [−Bᵀ, Aᵀ]] is Hadamard of order 2676. See R7.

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

**R5 (argument + exact computation; new). Multiplier structures in the q = 3 bordered family over G = Q × Z_37 (|G| = 666).** Here |Q| = 18, K ⊇ Z_2×Z_37, and K̄ = K/Z_37 has index 3 in Q. The first case is H0 ≤ Z_37^* acting only on Z_37.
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
- **Twisted case (exact computation; new).** Take U = ⟨(γ, m)⟩ with γ of order 3 on Q fixing K̄ pointwise (β:(x,c) ↦ (x+c, c) on Z_3², or ×7 on Z_18) and m of order 9.
  - Coset-0 fibres have F = 9. The other fibres are constant on γ-orbits, w = f + 3t.
  - The coset rule forces w = −w' on the two γ-orbits of each nonzero coset.
  - Lists: 13,050 coset-0 vectors; 590 block classes and 43,486 admissible pairs for each Q.
  - Integer-key joins: **0 matches** for both Q. Planted targets are recovered.
- **Consequence (argument + the computations above).** Let U ≤ Aut(G) = Aut(Q) × Z_37^* fix K and contain an element (γ, m) whose Z_37-part m has order divisible by 9. Then no U-invariant solution exists in this family at n = 669.
  - Why: the elements of Stab(K̄) have orders in {1, 2, 3, 6}. So a power (γ', m') of (γ, m) has m' of order exactly 9 and γ' equal to 1 or of order 3.
  - Every order-3 element fixes K̄ pointwise. In B it is conjugate to β (via diag(1,2)). In Z_18^*, ⟨(13, m)⟩ = ⟨(7, m⁵)⟩.
  - The Parseval argument also excludes a kernel of order 12.
  - Also excluded (argument): U containing (γ, m) with γ fixing K̄ pointwise and ord(m) = 12. Each of the 24 coset-0 fibres then has y = f + 12·(odd), so |y| ≥ 11 and Σy² ≥ 24·121 = 2904 > 2232.
  - **Census (exact computation).** Every multiplier group U ≤ Stab_{Aut Q}(K̄) × Z_37^* was examined: 80 groups for Q = Z_18, and all 308 subgroups of B × Z_36 for Q = Z_2×Z_3², with B the Borel subgroup of order 12.
    - For each U the census takes the Q-orbits and the fibre granularity F_q = |Z_37-projection of Stab_U(q)|. Then y is constant on Q-orbits, with y = f + F_q·(sum of 36/F_q signs).
    - It applies Parseval, the coset rule and the PSD filter, and then an exact integer-PAF join over 4 blocks whenever the stage-1 space is small enough: at most 1.2·10⁹ points for Z_18, 4.2·10⁹ for Z_2×Z_3².
    - Z_18: 15 Parseval-dead, 15 covered by the arguments above, 16 duplicate structures, 14 exact-dead (stage-1 spaces up to 1.2·10⁹), 20 too large.
    - Z_2×Z_3²: 75 Parseval-dead, 56 covered, 31 duplicates, 41 exact-dead, 105 too large.
    - **Every decided group has an empty stage 1; 0 are live.** Every multiplier group with |U| ≥ 19, in both groups, is excluded. This includes B × ⟨m⟩ with ord(m) ∈ {2, 3, 4, 6} (|U| up to 72) and the |U| = 24 structures with F = 4 on 8 Q-orbits (4.1·10⁹ points; 6850 classes, 2.9·10⁶ pairs).
    - Still undecided (stage 1 too large):
      - |U| = 18 with F = 3 or 6 on 8–10 Q-orbits (3.4·10¹⁰ to 7.5·10¹⁰ points);
      - |U| ≤ 12 structures above 4.2·10⁹ points, including H0 of order 6 alone (4·10²⁰).
- **Checks (computation).**
  - Border existence: all 56 unordered Z_3-compression patterns admit a border (K, E, F of order 12). A complete small example (G = Z_6, n = 36) assembles to H Hᵀ = 36I.
  - The same budget/coset method on Kumar's 537 structure (Q = Z_6, F = 11) finds the two-spike ±23 stage-1 solutions.
  - The join recovers planted targets.
  - The canonical (translated) one-pair list has the same 15,273 PSD keys as full enumeration.

**R4b (argument). Extensions to other symmetric routes.**
- Theorem 5 at length 668: any U ≤ Aut(G) containing an element whose Z_167-part has order 83 or 166 has a power acting only on Z_167 with order 83. That case is R4, so it is empty. What remains is multipliers of order ≤ 2 on Z_167 (at least 336 orbits per sequence).
- EKLO Theorem 7 with k = 2 (v = 668, b = 4; PAF −4 on S∖0, +4 off S): with an order-83 multiplier on Z_167, every row sum lies in {0, ±2, ±4}. Orbits of size 83 contribute in pairs, so their total is 83·(even), and 83·2 is already too large. This contradicts Σs² = 2676.

**R6 (computation; heuristic). Local search calibration.** Tabu search and annealing over U-invariant T-matrices:
- Easy: they reproduce T(t) for t ≤ 61, t = 101 (u = 5) and t = 163 (u = 9). All of these were verified by an independent PAF check.
- Stalls: they stall at 103 and 127 (u = 3) and at 151 (u = 5). T(127) stays at best energy 6 after about 5·10⁶ steps.
- T(223) with u = 3 reaches best energy 31–50.
- T(463) with u = 11 reaches 24–42.
- Plain local search is far from T(223).

## Next steps
- q = 3 family: the census structures that are still too large (|U| ≤ 18, at least 4.2·10⁹ stage-1 points) need Kumar-style level-B lists or a C join. Any live stage 1 then still needs the Z_37 lift (stage 2). Twisted structures and kernels of order ≤ 6 are the natural next targets.
- EKLO Theorem 7 with k = 10 (v = 660, b = 36; Kumar's family with Q = Z_10 and T = the 9 nontrivial characters). Status: open at the border level.
  - Compressions (computation): write y = 2z on Z_10. The targets are ΣPAF_z = 9δ + 66, Σz² = 75 and Σσ² = 669. There are 2139 unordered quadruples of (σ², PSD) classes. One example is z = 3δ_{t0} + 1, 2·1, 1·1, 0.
  - Shown (argument): E^T has all block sums zero. On the zero-block-sum space V0, M̄ = 6·O with O orthogonal.
  - Obstruction for one representative (argument): for the single-spike type at t0 = 0, O = I on V0. This forces EF = −(20/3)K, which is impossible.
  - Caveat: translating one sequence preserves solutions, so t0 ≠ 0 (O = I_4⊗shift) is not excluded. No border search was run.
- Finish R3 for the |U| = 38 group with 44 orbits.
- Any construction found here must be checked by exact H Hᵀ.
- NGP(1338) (R7): only multiplier groups of order dividing 6 remain, with at least 223 orbit signs per sequence. Exhaustive search there is out of reach; this needs a new algebraic idea.

## Turn 2 notes (17 Dec 2026, w-5; arguments and heuristics only)
Short visit before moving on. Nothing new was searched.
- **Complex route still open; correction (computation).** I first wrote here that Turyn's theorem excludes BH(1338,4) because 669 is not a sum of two squares. That is false: an exhaustive backtracking search finds a BH(6,4), and 3 is not a sum of two squares. So a quaternary complex Hadamard matrix of order 1338, which gives H(2676) by Turyn doubling, is not excluded by that argument. For example, two {±1,±i} sequences of length 669 with PSD sum 1338 at every frequency would give a double-circulant BH(1338,4). Row sums α, β ∈ Z[i] with |α|²+|β|² = 1338 are possible, e.g. |α|² = 25 and |β|² = 1313 = 32²+17². Symmetric conference matrices (C+iI) of order 1338 are excluded, because 1337 = 7·191 is not a sum of two squares. No search was run.
- **Double-circulant BH(1338,4) is not viable (computation + heuristic).** Here A, B are circulant over {±1,±i} with AA*+BB* = 1338I. Z_669^* has 20 subgroups. Every U-invariant pair whose U contains an element of order 37 (|U| ∈ {37, 74, 111, 148, 222, 444}; 4 to 21 orbits) fails the row-sum test |α|²+|β|² = 1338 (exact enumeration of reachable α). The remaining groups have |U| ≤ 12 and at least 76 orbits per sequence. Random model: 4^(2·669) ≈ 10^806 pairs against 334 complex PAF conditions, each holding with probability ≈ 1/(π·669) (Re+Im parity included). That predicts about 10^-300 pairs. For |U| = 6 (114 orbits, 75 complex conditions) the prediction is about 10^-110. The break-even length for quaternary periodic pairs in this model is about 80, so a BH(1338,4) would need a non-double-circulant structure. By the same count, the |U| = 38 Legendre-pair case left open in R3 (44 orbits, 43 conditions) predicts about 10^-50 solutions. Finishing it would only close the case formally.
- **Williamson route via BH(12) (heuristic).** A Baumert–Hall array of order 12 plus Williamson matrices W(223) would also give 2676. Random-model counting of the 37 or 111 PAF conditions predicts:
  - about 0.06 U-invariant solutions for |U| = 6 (37 orbits);
  - about 1e-7 solutions with no multiplier;
  - Williamson counts falling off once (12.8/√v)^{v/2} drops below 1, which happens near v ≈ 164.
  So W(223) is very likely absent. T(223) is the realistic Cooper–Wallis input, and it would settle both 2676 and 4460.
- **T(223) is plausible but has no cheap search (heuristic plus argument).**
  - Count: for |U| = 3 there are 75 orbits with 8 states each, about 2^225 assignments. There are 37 PAF conditions, and each sum has standard deviation ≈ √(223/4) ≈ 7.5, so each holds with probability ≈ 0.053. The predicted number of U-invariant T-matrix solutions is about 1e20.
  - Reformulation: T-matrices are exactly GS quadruples (A,B,C,D) with ABCD = +1 pointwise. Fix the support split S = supp T1 ∪ supp T2. With X, X' = T1 ± T2 on S and Y, Y' = T3 ± T4 on S^c, the condition becomes PAF_X + PAF_X' + PAF_Y + PAF_Y' = 0 for four independent ±1 sequences, each on about 37 orbits.
  - Cost: this is a 4-list problem with lists of about 2^37 per split. The PSD ≤ 446 filter keeps about 0.98^37 ≈ 0.5. On average there are about 0.1 solutions per split (there are C(75,37) ≈ 1e21 splits), so the route is not turn-scale without new structure. The same cost analysis explains why local search stalled at 103, 127 and 151 in R6.

## Turn 3 notes (18 Dec 2026, w-5)
**R7 (argument + exact computation; new). NGP of length 1338 (route 7).**
- **Symmetries.** Extend a to ã on Z_2676 by ã_{j+1338} = −ã_j. A multiplier symmetry reads ã_{hj} = c·(−1)^{ej}·ã_j, with h ∈ Z_2676^*, e ∈ {0,1}, c = ±1.
- **Search.** Orbit signs, meet-in-the-middle with a PSD filter at frequency-class representatives, then exact NPAF verification.
- **Validation (computation).**
  - n = 10: 5,600 pairs (a's sign fixed), equal to brute force (11,200/2).
  - n = 14: every cyclic multiplier variant's restricted count equals the filtered full search (0 mismatches).
- **Every multiplier group of order divisible by 37 is impossible (argument).**
  - Z_2676^* ≅ Z_2² × Z_222 has a unique subgroup H37 of order 37.
  - The square of any (h, e, c) is untwisted, because h + 1 is even. So every group of order 37, 74, 111 or 222 contains the plain H37.
  - Elements of H37 are ≡ 1 (mod 12). They fix exactly the 6 positions j ≡ 0 (mod 223). Every other orbit has size 37 and lies in one residue class mod 12 (sign flips included).
  - Let ω run over the 6 roots of x⁶ + 1 (orders 4 and 12; these are the frequencies 223·odd). Then a(ω) = s(ω) + 74·P(ω), with |s| ≤ 6 from the fixed positions and P ∈ Z[x]/(x⁶+1). The factor 74 holds because each class mod 6 contains 6 orbits, so its signed orbit sum is even.
  - The bound |a(ω)| ≤ √2676 gives |P(ω)| ≤ 0.78 at all six roots. Parseval gives Σ_ω |P(ω)|² = 6‖P‖², which is at least 6 unless P = 0. Hence P_a = P_b = 0.
  - Then Σ_ω (|a(ω)|² + |b(ω)|²) ≤ 72 < 6·2676, a contradiction.
- **Exact runs agree (computation).** Exhaustive searches covered every variant of order 222, 111 and 74 with ≤ 24 orbit signs, plus all 16 mixed pairs of the four individually PSD-feasible variants: 0 pairs.
  - The four PSD-feasible variants are (h, |U|, e, c) = (19, 222, 1, 1), (25, 111, 0, 1), (29, 222, 0, 1) and (47, 222, 1, 1).
- **Remaining groups.** These have order dividing 6, with at least 223 signs per sequence.
- **Random model (heuristic).** Each NPAF condition holds with probability about 4/√(2π·2n), and a pair supplies about 4 bits per condition. So random NGPs thin out beyond n ≈ 330. An NGP(1338), like T(223), would need algebraic structure that multiplier groups do not supply.
- **Same method, other orders.** The method also gives the skew-Hadamard obstructions on card skew-hadamard-404 (skew NGP of length 202).

