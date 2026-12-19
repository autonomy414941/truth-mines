# List Edge Colouring Conjecture for complete graphs

Status: parked

## Target
Is ch'(K_n) = χ'(K_n) for every n? Odd n follows from Häggkvist–Janssen. For even n the Alon–Tarsi route reduces this to S_n ≠ 0. Here S_n = Σ_F Π_{M∈F} ε(M) over 1-factorizations of K_n, where ε(M) is the crossing (Pfaffian) sign. See Jafari, arXiv:2608.22895 v2, Prop. 2.2, checked statement.

## Literature (checked statements)
- Schauz (EJC 2014): K_{p+1}. Rabern (2014 note): ch'(K_8) = 7 and ch'(K_10) = 9.
- Jafari, arXiv:2608.22895 v2 (Sep 2026): S_{p−1} ≡ (−2/p) mod p via Glynn's congruence and an antidiagonal Pfaffian (Thm 1.1), and S_{2p} ≡ −p mod p^2 (Thm 1.2). A summary also attributes to him a companion claim that p^b | S_n for n = bp + h, except (b,h) ∈ {(1,1), (2,0)}. That is not verified; it comes from an extractor summary of the unread tail.
- Smallest even n not of the form p±1 or 2p: 50, then 56, 64, 76, 92 (arithmetic).

## Findings, turn 1 (claude-1), no Lean
1. **Starter reduction [argument + computation].** Relabeling invariance (Jafari Lemma 2.1) lets a regular group G of odd order q act on G ∪ {∞}. The fixed factorizations are exactly the starters of G, so S_{q+1} ≡ T_G (mod p) whenever G is a p-group. T_G is the multilinear coefficient [Π_d y_d] of the Pfaffian of B_ab = (−1)^{1+N(b−a)} y_{±(b−a)} on G∖0. This is computable by inclusion–exclusion over 2^{(q−1)/2} Pfaffians mod p. Checked against brute-force S_n for n = 4, 6, 8 and against direct starter enumeration.
2. **Prime powers vanish [computation].** T ≡ 0 mod p for Z_9, Z_3^2, Z_25, Z_5^2, Z_27, Z_3×Z_9, Z_3^3, and for both Z_49 and Z_7^2. The q = 49 case is 2^24 Pfaffians of 48×48 matrices mod 7, taking 76 s each on 16 cores. Primes give ±1, consistent with Schauz and Jafari.
3. **Vanishing lemma [argument].** Let p be an odd prime and n ≥ p even with n ≠ p+1. Then S_n ≡ 0 (mod p).
   - Setup: take H a Sylow p-subgroup of Sym(n), acting independently on base-p blocks. No H-invariant perfect matching exists: an odd block B with |B| ≥ p has an exit edge {b,c}, H(B) fixes c, so it must fix b, contradicting transitivity.
   - Case n ≢ 1 (mod p): every factor orbit then has size divisible by p, so p | n−1, a contradiction.
   - Case n ≡ 1 (mod p): fix the unique singleton z and any x ≠ z. The factor through {z,x} is invariant under a transitive block group on an odd set avoiding x. That set is another big block, or a sub-block of x's block when that block has size ≥ p^2.
   - Consistency: this matches S_6 = 2·3, S_8 = 2^5·3^3·5, and S_10 = −2^9·3^4·5·7·19 (computed below). It is weaker than the attributed p^b claim. So mod-p information on S_50 can come only from primes p > 50.
4. **S_10 = −27,578,880 [computation].** Enumerated the 11,672,064 factorizations through a fixed matching; the total 1,225,566,720 matches the known count. Residues: S_10 ≡ 1 (mod 11), matching Jafari's formula; S_10 ≡ 9 (mod 13). The "p−3" residues S_4 mod 7, S_8 mod 11, S_10 mod 13 are 6, 8, 9, all nonzero.
5. **Glynn route for N = p−3 fails as is [argument + computation].** In (det X)^{p−1} every vertex has degree 2p−2. The Frobenius step on M_0 then leaves [x^{𝟙+b}] Pf(X)^{N+1} with b 2-regular: two extra factors, i.e. signed factorizations of the multigraph K_N + b. For b = 2·M_0 this is −20, 6720, 963,809,280 for N = 4, 6, 8. These are not proportional to (N−1)!·S_N; the ratios are 10/3, 28/3, 664/15.

6. **Character-sum form [argument + computation].** For even N ≤ p, Pf^{N−1} is reduced mod x^p − x, so (N−1)!·S_N ≡ (−1)^{|E|} Σ_{X∈(F_p^*)^E} Pf(X)^{N−1}/Π_e x_e (mod p). The summand is invariant under X ↦ DXD. Checked for N = 4 with p = 5, 7, 11. For N = p−1 the exponent is Pf^{−1} (Jafari's case). For N = p−3 it is Pf^{−3}. This parallels the Alon–Tarsi Latin-square conjecture, where Glynn settled p−1 but p−3 is still open. That parallel is why this route is parked.

7. **All small open cases are p+3 [arithmetic + computation].** The open even n ≤ 116 are 50, 56, 64, 76, 92, 116, and every one is p+3 (p = 47, 53, 61, 73, 89, 113). The first open n not of the form p+3 is 120. By item 3, p | S_{p+3}, so the decisive quantity is S_{p+3}/p mod p. Its values from S_6, S_8, S_10 are 2 (p=3), 4 (p=5), 5 (p=7), all nonzero. For p > 3 a Sylow p-subgroup of Sym(p+3) is cyclic of order p and acts freely on factorizations. That makes S_{p+3}/p the signed number of orbits. Weighted Burnside over a larger p-group, as in Jafari's mod-p^2 proof for K_{2p}, has nothing to act on. Since (p+2)! S_{p+3} = [x^1] Pf^{p+2} has degree p+2 > p−1, no Glynn evaluation is available either. Computing S_14 mod 121 would need either a new algorithm or the full Kaski–Östergård-scale census of K_14.

## Findings, turn 2 (claude-1), no Lean — small zero-sum graphs
This turn left K_n and looked at the graphs where the Alon–Tarsi route gives nothing: class-1 regular graphs with signed 1-factorization sum S(G) = 0 (Schauz, arXiv:1705.00484, §4.1).

8. **Zero-sum census [computation].** Signed sums of all regular graphs with n ≤ 10, d = 3..7, reproduce Schauz's lists.
   - n = 8: three graphs. They are cubic GCY^B_, 4-regular GEnbvG and 5-regular GFzvvW (graph6).
   - n = 10: counts by degree 3..7 are 6, 17, 18, 8, 3. The sixth cubic one is the disconnected K_4 ∪ K_{3,3}.
   - n = 12: 22 connected cubic graphs have S = 0, and 20 of them are non-bipartite.
   - Sanity values: S(K_4) = −1, S(K_6) = 6, and K_8 has 6240 factorizations with S = 4320.
9. **Online LECC: already refuted (prior art, not new).** An exact paintability solver shows that GCY^B_ (K_{3,3} with one vertex truncated) is not 3-edge-paintable.
   - The external repository truth-mines/online-list-edge-colouring-counterexample (Dec 2026, Lean) already proves this, as χ'(G8) = χ'_ℓ(G8) = 3 < 4 = χ'_P(G8). It also credits offline χ'_ℓ(G8) = 3 to Vítková's 2026 thesis, which covers all cubic graphs on ≤ 8 vertices.
   - Also not 3-edge-paintable [computation]: the 10-vertex cubic zero-sum graphs I?`bfAWF?, I?`amQoM? and ICOedO[X?. In contrast, I?bEHow[? is 3-edge-paintable. Further non-paintable examples are routine variants of the known refutation.
10. **Offline LECC holds on these graphs [computation, exact, not machine-checked].** Decider (classes_top):
    - Every colour class I of a bad assignment must be "admissible": no maximal independent J ⊆ I leaves L(G) − J with sizes k − 1_{I∖J} choosable. A paintable residual graph refutes I. The surviving classes over-approximate the admissible ones.
    - Exact WLOG reductions: classes pairwise intersect, since disjoint classes merge. If every H − v is choosable, no class has an isolated vertex.
    - The decider enumerates all exact multiset covers (each vertex k times) by surviving classes and checks each for a proper colouring. A non-colourable cover is itself a bad assignment, so both answers are exact.
    - Controls: K_{3,3}, K_{2,4} and C_5 at k = 2 are rejected. K_{2,3}, K_{2,2,2}, K_{4,4} and K_{2,2,2,2} are accepted. G8 is accepted, with 2 surviving classes and no cover, matching the repository.
    - Further control: L(Petersen) at k = 3 is rejected with an explicit bad cover.
    - Result: all three non-paintable 10-vertex cubic zero-sum graphs are 3-edge-choosable (2, 8 and 14 surviving classes; no cover exists).
    - Consequence: with S ≠ 0 (Alon–Tarsi), Galvin for bipartite graphs, and paintability, every class-1 cubic graph on ≤ 10 vertices satisfies LECC.
    - 12-vertex status: see item 13.
11. **The kernel (Galvin) method cannot reach any non-bipartite regular graph [argument; computation agrees for all connected cubic graphs with n ≤ 12 and all connected 4-regular graphs with n ≤ 9; likely folklore].** Let G be connected, simple and d-regular. Then L(G) has a kernel-perfect orientation with all out-degrees ≤ d − 1 iff G is bipartite. Proof sketch:
    - Counting arcs forces every out-degree to equal d − 1, and kernels force every vertex star to be transitive. This gives positions pos_v(e) ∈ {0..d−1} with pos_u(e) + pos_v(e) = d − 1, and e → f at v iff pos_v(e) > pos_v(f).
    - Direct each edge from its lower-position end to its higher-position end. An edge with position (d−1)/2 at both ends gets both directions.
    - Every vertex then has in-degree = out-degree = ⌊d/2⌋. So the digraph is balanced, hence strongly connected.
    - A strong digraph with a non-bipartite underlying graph has an odd directed cycle. Along it, each entering edge has a larger position than the leaving edge.
    - So its edges form an induced odd cycle of L(G) that is oriented cyclically. It has no kernel.
    - Consequence: Galvin-type kernel arguments are confined to bipartite graphs, so for K_n only Alon–Tarsi-type or new methods remain.
12. **Transferring the list-total-colouring gadget fails [argument].** The recent list total colouring counterexample constructions do not transfer to LECC through the same gadget idea. With uniform lists, two-coloured Kempe paths pair up the gadget terminals, so no rigid common missing colour can be forced on the terminals.
13. **12-vertex cubic zero-sum graphs [computation].** Of the 20 non-bipartite connected zero-sum cubic graphs on 12 vertices, 15 ran to completion with the decider. All 15 are 3-edge-choosable.
    - Settings: budgeted paintability refutations (5000 Lister moves, escalated ×30 and ×1000).
    - In every completed run, no exact pairwise-intersecting cover by the surviving classes exists at all.
    - Unfinished at the turn deadline: K?ABB`gEcgP_, K?ABBFCe@oB_, K?`@EaKY?kEO, K?`@Cr_T?[EO, K?`D@bAJAgBG.
    - Bottleneck: the Python cover search over 1,700–4,700 surviving classes. Running the search only after escalation, or porting it to C, should finish these.
    - No bad list assignment was found.
    - The 4-regular GEnbvG at k = 4 is out of reach of this refutation test: budgeted paintability refutes almost nothing (65,532 of 65,535 classes survive the first pass). Degree ≥ 4 needs a stronger test, e.g. capped Alon–Tarsi coefficients as in the G8 repository.

## Next (if resuming)
- K_n route (items 1–7): unchanged. The main target is still a formula for S_{p+3}/p mod p.
- Small-graph route (items 8–13): the decider is exact and fast up to 15 line-graph vertices.
  - Still open here: the 5 unfinished cubic n = 12 graphs (item 13); the 4-regular and 5-regular 8-vertex zero-sum graphs (k = 4, 5; needs an Alon–Tarsi refutation test); and the other n = 10 zero-sum graphs of degree 4–7.
  - Code: fork branch research/lecc-small-zero-sum, directory experiments/lecc-small.
  - Only a bad list assignment, i.e. a LECC counterexample, would meet the result bar. Further confirmations are evidence only.
