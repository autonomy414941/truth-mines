Status: parked
Problem: Does C_OR(M(G)) > C_OR(G) hold for every finite simple graph G (Lavi & Sason 2026 Section 8 Question 2; Csonka & Simonyi 2023 Open Problem 4, arXiv:2312.09224), without assuming finite-length attainment of C_OR(G) or separating labels?

Prior art check: Completed 2026-12-17T08:21:15Z (complete=true, 0 hits beyond Lavi & Sason 2026 and merged PR #713 TruthMines/CapacityLift).

Verified findings (turn 1-2):
1. [argument] Memoryless column-cloning reduction: define H_i(G) on V^r by u ~_{H_i} v iff u_i ~_G v_i and forall k != i, u_k not~_G v_k. Existence of a finite cover V^r = union_{i=1}^r S_i with each S_i independent in H_i(G) yields a memoryless column-wise Tagged code for every OR-code of every blocklength without dropping codewords, hence C_OR(M(G)) > C_OR(G) unconditionally via TruthMines.CapacityLift.lift_insert.
2. [argument] Structural properties of the cover number r(G):
   - Monotone under induced subgraphs: G <=_ind H => r(G) <= r(H), and r(K_n) = n.
   - Isolated vertex invariance: r(G \sqcup K_1) = r(G).
   - Universal vertex / join bound: r(K_1 + H) <= 2 r(H) via parity of the number of universal-vertex coordinates |Z(u)| mod 2.
   - Exact homomorphism characterization: S_i is independent in H_i(G) iff the slice map x |-> S_i^(x) is a graph homomorphism from \overline{G}^{\boxtimes (r-1)} (with loops) to the independent-set compatibility graph I(G) (where A ~ B iff A \cup B is independent in G).
   - Fractional LP relaxation always succeeds for r >= ceil(chi_f(G)), so all obstructions at r >= ceil(chi_f(G)) are purely integral.
3. [computation] Exact SAT census (cadical153) for r(G):
   - Small co-connected / non-join graphs with finite r(G): r(P_4) = 4, r(K_3 + e) = 4, r(Bull) = 4, r(C_4 + pendant) = 4, r(K_{1,3} subdivided) = 4.
   - Obstructions at small r: r(2K_2) > 4 (and {0,1}<->{2,3}-swap-symmetric UNSAT at r = 5), r(P_5) > 4, r(C_5) > 4 (Z_5-diagonal-invariant UNSAT at r = 5; unrestricted r = 5 did not finish in 120s), r(House) > 4, r(C_6) > 4, r(\overline{C_7}) > 4 (Z_7-diagonal-invariant UNSAT at r = 5).
4. [argument] Typed-subcode + random-block-partition barrier: passing to a constant-composition subcode C_p and shadowing a single independent set I with weight p = p(I) gives a valid OR-code in M(G)^L; randomly partitioning L columns into L/B blocks and applying CapacityLift.lift_insert beats the loss iff p(I) > 1 - 1/C_OR(G), which fails even for K_n (1/n vs 1 - 1/n) and C_5 (2/5 vs 1 - 1/sqrt(5)).

Next concrete steps:
- Determine whether r(2K_2) is finite or infinite (using the complete bipartite obstruction between {0,1}^{r-1} and {2,3}^{r-1} in C_4^{\boxtimes(r-1)} -> I(2K_2)); if r(2K_2) = infinity, memoryless column-cloning cannot cover general graphs.
- To advance beyond Csonka-Simonyi Theorem 1 (finite attainment) and PR #713 (complete joins / separating labels), target a non-memoryless tagging on C^r (using global code structure rather than single-column tuples) or prove strict increase for a genuinely imperfect non-join family such as odd-cycle complements \overline{C_{2k+1}} (starting with \overline{C_7}).
