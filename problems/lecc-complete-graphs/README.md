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

## Next (if resuming)
- Main target: a formula for S_{p+3}/p mod p, which would settle K_50, K_56, K_64, K_76, K_92 and K_116 together.
- Find an identity expressing S_N through the multigraph counts [x^{𝟙+b}] Pf^{N+1}, e.g. by averaging over b or by deletion. Combined with item 5's Glynn evaluation, this would decide S_{p−3} mod p, covering K_50 (p=53), K_56 (p=59), K_64 (p=67) and K_76 (p=79).
- Otherwise use p-adic refinements, as in Jafari's mod-p^2 weighted Burnside argument for K_{2p}.
