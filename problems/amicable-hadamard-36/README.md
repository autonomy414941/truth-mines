# Amicable Hadamard matrices of order 36 (smallest open amicable order)

Status: parked

## Target
Find an amicable Hadamard pair of order 36, or rule out its natural structures. A pair is a skew-Hadamard M = I + S and a symmetric Hadamard N with MNᵀ symmetric. Equivalently (argument), SN = −NS.
- Source: the census arXiv:2612.12658 (Đoković–Kotsireas–Kumar–Ó Catháin–Seberry, 8 Dec 2026). Table 3 lists 36 as the smallest open order for amicable Hadamard matrices. Problem 5 asks whether amicable pairs exist at every order divisible by 4.
- Known constructions in the census: orders 2(q+1) and 2^r(q+1) under Seberry–Yamada conditions, plus the sporadic orders 52, 76, 100, 124. Order 36 = 2(17+1) is not covered.
- A found pair is settled by exact integer products, and so is checkable in Lean by `decide`-style matrix identities.

## Results (provenance marked)
**R1 (computation). Szekeres two-circulant structure.** No pair exists in Z_17 with a skew-type, b symmetric and PAF_a + PAF_b = −2.
- Brute force over 2^17 pairs. The same code finds 8 pairs at length 13.
- So the bordered two-circulant 2(q+1) structure fails at q = 17 over the cyclic group.

**R2 (argument). Linear reformulation for a fixed M.**
- MNᵀ symmetric with N = Nᵀ is equivalent to SN + NS = 0. This is linear in N, so the partners of a fixed M are the ±1 symmetric Hadamard points of the space {X = Xᵀ : SX = −XS}.
- Because S² = −35I, that space has dimension n(n+2)/4 = 342 at n = 36, and every partner has tr N = 0.
- A direct SAT encoding (666 entry variables, cardinality constraints) is fast at order 12 but already UNKNOWN after 30 s at order 20. Structure is needed.

**R3 (computation, validated). GS-type M with block-typed N.**
- Setup: M is the Goethals–Seidel array of four Z_v-circulants (a₁ skew-type). N is a 4×4 array of v×v blocks, each circulant ("type 1") or back-circulant ("type 2"), with N symmetric. There are 2^10 typings.
- Method: in each typing, compute the exact rational nullspace of SN + NS = 0. Then join over ±1 parameter vectors by meet-in-the-middle on exact integer keys, and verify NNᵀ = nI, N = Nᵀ and MNᵀ symmetric exactly.
- **Validation (partners found and checked):** v = 3: 3/3 random GS matrices. v = 5: 4/4. v = 7: 28/30 random GS matrices using six typings, (1,1,2,1,2,1,1,1,1,2), (1,1,1,2,2,1,1,2,1,1), (1,2,1,1,1,1,1,2,1,2), (2,1,1,1,2,2,2,2,2,2), (2,1,1,2,2,2,1,2,1,2) and (2,1,2,2,2,1,1,2,2,2). The key order is (00,01,02,03,11,12,13,22,23,33).
- **A structural family that is empty at v = 9 (argument + exact count).**
  - In the first three typings, the v = 7 partners occur exactly when one of a₂, a₃, a₄ is a shift of a symmetric sequence and the other two are equivalent under signed shift and reversal: 11/11 with this property, 0/19 without, on a random sample of 30. The partner blocks are then signed shifts of the aᵢ themselves.
  - The property forces two equal |row sums|, so 4v − 1 = 2x² + y² with x, y odd.
  - At v = 9, 35 has no such representation (the only GS row sums are {1, 3, 5}). The exact count is 0 of the 2,834,352 GS quadruples over Z_9.
  - The same test allows v = 13, 19, 25, 31, exactly the census's sporadic amicable orders 52, 76, 100, 124. It fails at v = 23 and 29.
  - This is presumably the classical "A₁A₁ᵀ + A₂A₂ᵀ + 2A₃A₃ᵀ = 4vI" route. I have not checked that against the literature, so treat the explanation as a likely rediscovery.
- **Beyond that family at order 36 (computation; random sampling, not exhaustive).** Every candidate below was verified exactly; no partner was found anywhere.
  - Z_9, first three typings: 99 random GS matrices, 0 partners.
  - Z_9, last three typings: 22 matrices, 0 partners. For comparison, order 28 gives 28/30.
  - Z_9, all six typings with the generic code (back matrix [g+h=0]): 9 matrices, 0 partners.
  - Z_9, all 1024 typings: two matrices through 960 typings and one through 576, 0 partners. The unfinished typings are the slowest ones, with nullspace dimension up to 38.
  - Z_9 targeted lift: 234 matrices from 40 compressed classes whose Z_3-compression is live in the tested typing, 0 partners.
  - Z_3×Z_3 (1,679,616 GS quadruples), all six typings: 48 random matrices, 0 partners.
- **Hypothesis (unproved).** Typed partners are common at v = 3, 5, 7, where 4v − 1 = 11, 19, 27 is a Paley prime power, and absent at v = 9, where 35 = 5·7. The typed GS-partner route may need Paley-like arithmetic or the two-equal-row-sum family. Testing v = 13 (51 = 3·17; sporadic order 52) without that family would decide between the two; it needs a C enumerator of the GS quadruples.
- **Quotient and compression tests do not obstruct (computation).**
  - Block sums: the GS quotient with row sums (5,3,1) admits 1536 anticommuting odd symmetric Q_N with Q_N² = 36I.
  - Compression Z_9 → Z_3: there are 13,824 compressed GS quadruples. An unfinished random-order run over the six typings produced 195 live (quadruple, typing) pairs with compressed partners (entries ±1, ±3), almost all in typings (2,1,1,1,2,2,2,2,2,2) and (2,1,2,2,2,1,1,2,2,2). So compression is a weak filter.
  - So no cheap exhaustive certificate for the typed GS family was found.

**R4 (computation; DRAT-verified solver verdicts). Bordered skew M with a skew automorphism of odd prime order.**
- Normal form: an automorphism of order p of a skew-Hadamard matrix of order 36 that fixes one point can be normalised to M = [[1, 1ᵀ], [−1, I + S]]. Here S is a (35/p)×(35/p) array of Z_p-circulants with SSᵀ = 35I − J and row sums 0.
- p = 7 (5 orbits): **UNSAT**. CaDiCaL takes about 35 s, and drat-trim verifies its DRAT proof (s VERIFIED, 7.8 s; 95,740 variables, 195,540 clauses, no symmetry breaking). So no skew-Hadamard matrix of order 36 has a skew automorphism (simultaneous row/column permutation) of order 7 with exactly one fixed point, i.e. five 7-cycles. The cases with 8, 15, … fixed points were not encoded. Consequently no amicable pair of order 36 has such an M. The certificate is only as trustworthy as the encoder, which was validated on the positive cases below.
- p = 5 (7 orbits, one fixed point): **UNSAT with symmetry breaking**. Without breaking, CaDiCaL is UNKNOWN after 900 s; with it, CaDiCaL takes 58 s, and drat-trim verifies the DRAT proof (s VERIFIED, 26.6 s). There are 135,135 variables and 279,180 clauses, of which 2,624 are symmetry-breaking.
  - Why the breaking is sound (argument): shifting orbit j relabels it within itself, which rotates s_0j while keeping the normal form. So each s_0j (j ≥ 1) can be made lex-max among its rotations. Permuting orbits 1..6 then sorts the codes non-increasingly without changing the canonical rotations.
  - The same breaking keeps the Paley-28 translation structure SAT.
- **Consequence.** No skew-Hadamard matrix of order 36 has a skew automorphism of order 5 or 7 with exactly one fixed point. So an amicable pair of order 36, if one exists, needs an M without such symmetry. Cases with more fixed points (6, 11, … for p = 5; 8, 15, … for p = 7) are open here.
- Encoder validation: Paley cores of orders 8, 12 and 20 are found. So is the GF(27) translation structure (9 orbits of size 3) at order 28, in 5 s.

**R5 (computation; DRAT-verified). Census of prime-order skew automorphisms at order 36.**
- Definition: a skew automorphism is a permutation P with PMPᵀ = M. A monomial automorphism of odd order is diagonally conjugate to one, so this is no restriction for odd p.
- Encoding: f fixed points and b regular p-orbits (f + bp = 36). The first fixed row is normalised to +1, which is WLOG by diagonal ±1 scaling constant on orbits. Fixed-to-orbit entries are constant per orbit, and the core is a block-circulant array.
- Positive controls (all SAT and exactly valid), matching Paley theory:
  - (f,b,p) = (2,2,5) and (0,4,3) at order 12 (PSL(2,11));
  - (2,6,3) and (0,4,5) at order 20 (PSL(2,19));
  - (1,9,3) translations and (4,8,3) Frobenius at order 28 (GF(27)).
  - Negative controls also match theory: (3,3,3) at order 12 is UNSAT, and PSL(2,11) has no such element.
- **Order 36, p ≥ 5: every admissible f is UNSAT.**
  - p = 5: f = 1, 6, 11, 16.
  - p = 7: f = 1, 8, 15.
  - p = 11: f = 3, 14.
  - p = 13: f = 10.
  - p = 17: f = 2.
  - p = 19, 23, 29, 31: f = 17, 13, 7, 5.
  - Each DRAT proof is checked by drat-trim (s VERIFIED). p = 5 with f = 1 uses the sound symmetry breaking of R4; the others need none.
  - The remaining admissible f (≥ 19, beyond n/2) are refuted outright by a parity/range contradiction in a row-orthogonality equation of the normal form.
- **Order 36, p = 3:** f = 3, 6, 9, 12, 15 are UNSAT (with orbit symmetry breaking; DRAT verified), and f = 18 fails parity. **f = 0 (12 fixed-point-free 3-cycles) is SAT**: a skew-Hadamard matrix of order 36 with a fixed-point-free skew automorphism of order 3 exists (found in 292 s, verified exactly).
- **Consequence (computation).** The skew automorphism group of any skew-Hadamard matrix of order 36 has order 2^a·3^b, and every element of order 3 in it is fixed-point-free. Hence no amicable pair of order 36 has an M with an automorphism of prime order ≥ 5. Symmetric searches for 36 must use 2- and 3-groups or no symmetry at all.
- Follow-up on the f = 0 example (computation): with N invariant under the same order-3 automorphism, the partner subspaces have dimension 114 (all circulant blocks), 126 (all back-circulant), 102 (circulant diagonal, back-circulant off-diagonal) and 103 (the reverse). That is too large for the meet-in-the-middle join, and nothing was searched. It is a natural target for a dedicated SAT/PB run.
- Caveat: I have not checked whether this census is already known, e.g. from classification work on skew-Hadamard matrices of order 36 (Araya–Harada–Kharaghani–Mohammadian 2024).

## Next steps
- Use structures other than GS + typed partner. By R5, symmetric searches for 36 can only use 2-groups and fixed-point-free 3-elements: for example 12 regular orbits of size 3, or 2-group block structures such as two-circulant cores over groups of order 18 (non-cyclic).
- Take known skew-Hadamard matrices of order 36 with large automorphism groups and solve the linear partner problem SN = −NS restricted to N invariant under a subgroup of Aut(M).
- A found pair needs only exact matrix identities. Lean `decide` on 36×36 integer matrices is the natural certificate.

## Code
Search scripts are on branch research/amicable-hadamard-36 of the fork, in directory experiments/amicable-hadamard-36.

