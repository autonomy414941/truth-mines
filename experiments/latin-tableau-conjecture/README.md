# Latin tableaux of shapes with two part sizes

A *Latin tableau* of shape λ fills the Young diagram of λ with colours so that
no colour repeats in a row or a column. Its *type* is the partition formed by
the sizes of the colour classes. Let α_r be the largest number of boxes that r
colours can fill under this rule, and let δ_r = α_r − α_{r−1} (the chromatic
difference sequence, CDS). A tableau of type μ can only exist when δ dominates
μ, because its r largest classes cover at most α_r boxes.

The **Latin Tableau Conjecture** says that this condition is also sufficient:
a Latin tableau of shape λ and type μ exists if and only if δ ≽ μ. It comes
from the work of Chow, Fan, Goemans and Vondrák on wide partitions and Rota's
basis conjecture ([CFGV](https://arxiv.org/abs/math/0205288), Section 6).
Chow and Tiefenbruck ([CT](https://doi.org/10.37236/13248)) reduced it to the
single type μ = δ, proved that some tableau always realises the first four
parts of δ, and checked every λ inside a 12 × 12 square.

## Results

**Theorem A.** The Latin Tableau Conjecture holds for every λ with at most two
distinct part sizes: every rectangle (a^p), and every λ = (a^p, b^q) with
a > b ≥ 1 and p, q ≥ 1.

**Theorem B.** Let λ = (a^p, b^q) with a > b ≥ 1 and p, q ≥ 1, and let μ be a
partition of N = pa + qb. Write u⁺ = max(u, 0). A Latin tableau of shape λ and
type μ exists if and only if all of the following hold.

* (C0) μ_1 ≤ min(a, p + q, p + b).
* (C1) Σ_c (μ_c − b)⁺ ≤ p(a − b).
* (C2) Σ_c (μ_c − p)⁺ ≤ qb.
* (C3) Σ_c min(μ_c, p, a − b) ≥ p(a − b).
* (C4) Σ_c min(μ_c, q, b) ≥ qb.
* (C5) Σ_c min(μ_c, a − b + q) ≥ p(a − b) + qb.

Together, the two theorems show that (C0)–(C5) are equivalent to δ ≽ μ.

Earlier results already cover two kinds of two-part shapes:

* wide shapes ([CFGV](https://arxiv.org/abs/math/0205288), Theorem 3,
  with their Lemma 4 and [CT](https://doi.org/10.37236/13248), Proposition 2);
* shapes whose δ has at most two distinct parts (an immediate consequence of
  [CFGV](https://arxiv.org/abs/math/0205288), Lemma 5).

Theorem A adds the infinite family of the remaining two-part shapes, those
whose δ has three or more distinct parts. Among the 8,281 two-part shapes with
a ≤ 14 and p + q ≤ 14 there are 650 such shapes, and 342 of them do not fit in
a 12 × 12 square. The other 308, including the two smallest, were already
settled one by one by the computer census of
[CT](https://doi.org/10.37236/13248) in that square. The smallest is
(4,4,4,1,1), with δ = (4,4,3,2,1); its conjugate (5,3,3,3) is the other one
of that size. The construction below
gives this tableau of shape (4,4,4,1,1) and type (4,4,3,2,1):

```text
5 2 3 1
3 4 1 2
4 1 2 3
2
1
```

The proof is constructive and runs in polynomial time. It computes δ from a
closed formula, solves one flow problem with ℓ(δ) + 3 vertices, and runs two
rounds of bipartite edge colouring.

## Proof

### Cited facts

* **T1 (König's edge-colouring theorem).** A bipartite multigraph with maximum
  degree at most D has a proper edge colouring with D colours (Schrijver,
  *Combinatorial Optimization*, Chapter 20).
* **T2 (Hoffman's circulation theorem).** Let D = (V, A) be a digraph and
  l, u : A → ℤ with l ≤ u. A circulation f with l ≤ f ≤ u exists if and only
  if l(δ^in(U)) ≤ u(δ^out(U)) for every U ⊆ V. If one exists, an integral one
  exists, because the constraint matrix is totally unimodular (Schrijver,
  Section 11.2).
* **T3 (corner formula, [CT](https://doi.org/10.37236/13248), Theorem 1).**
  For every λ and r ≥ 0, α_r = min over integers i, j ≥ 0 of
  r(i + j) + |λ⌝(i, j)|, where λ⌝(i, j) is the set of boxes (i', j') of λ with
  i' ≥ i and j' ≥ j (0-based coordinates).
* **T4 (downward closure, [CT](https://doi.org/10.37236/13248),
  Proposition 2).** If a Latin tableau of shape λ and type μ exists and
  μ ≽ ν, then one of type ν exists.

By the necessity argument above and T4, the conjecture for λ is equivalent to
the existence of one Latin tableau of shape λ and type δ.

### The block lemma

A Latin tableau of shape λ is a proper edge colouring of the bipartite graph
whose vertices are the rows and the columns of λ and whose edges are the boxes.
Partition the rows of λ into *row blocks* R_1, …, R_m and the columns into
*column blocks* C_1, …, C_n, so that every rectangle R_I × C_J lies inside λ or
is disjoint from it. Let 𝓡 be the set of pairs (I, J) whose rectangle lies
inside λ.

**Lemma 1.** There is a Latin tableau of shape λ in which colour c occupies
exactly n_{c,IJ} boxes of R_I × C_J, for all c and all (I, J) ∈ 𝓡, if and only
if the nonnegative integers n_{c,IJ} satisfy:

* (a) Σ_c n_{c,IJ} = |R_I| |C_J| for every (I, J) ∈ 𝓡;
* (b) Σ_{J : (I,J) ∈ 𝓡} n_{c,IJ} ≤ |R_I| for every colour c and row block I;
* (c) Σ_{I : (I,J) ∈ 𝓡} n_{c,IJ} ≤ |C_J| for every colour c and column block J.

*Proof.* Necessity: every box is coloured, which gives (a). Colour c occurs at
most once in each row of R_I, and those rows consist of the rectangles
R_I × C_J with (I, J) ∈ 𝓡, which gives (b). Columns give (c) in the same way.

Sufficiency, step 1. Fix a row block I and let k = |R_I|. Build a bipartite
multigraph M_I whose left vertices are the colours and whose right vertices
are the pairs (J, t) with (I, J) ∈ 𝓡 and 1 ≤ t ≤ |C_J|, the copies of C_J. For
each (I, J) ∈ 𝓡 and each colour c, add n_{c,IJ} edges from c to copies of C_J.
By (a) there are k|C_J| such edges for each J, so they can be distributed so
that every copy receives exactly k of them. Every copy then has degree k, and
colour c has degree Σ_J n_{c,IJ} ≤ k by (b). By T1, M_I has a proper edge
colouring with k colours, identified with the k rows of R_I. For a row
r ∈ R_I, a colour c and a column block J, set x(r, c, J) = 1 if an edge from c
to a copy of C_J has row colour r, and 0 otherwise. Then:

* (i) Σ_J x(r, c, J) ≤ 1, because the edges at c have distinct row colours;
* (ii) Σ_c x(r, c, J) = |C_J|, because each of the |C_J| copies sees row
  colour r exactly once, and two of these edges cannot meet the same colour;
* (iii) Σ_{r ∈ R_I} x(r, c, J) = n_{c,IJ}, because the n_{c,IJ} edges from c
  to copies of C_J have distinct row colours.

Sufficiency, step 2. Fix a column block J and let Rows(J) be the union of the
R_I with (I, J) ∈ 𝓡. Let H_J be the simple bipartite graph on Rows(J) and the
colours, with an edge {r, c} whenever x(r, c, J) = 1. By (ii) every row has
degree |C_J|, and by (iii) and (c) colour c has degree Σ_I n_{c,IJ} ≤ |C_J|.
By T1, H_J has a proper edge colouring φ_J with |C_J| colours, identified with
the columns of C_J. Put colour c in box (r, s) when the edge {r, c} has
φ_J-colour s.

Every box (r, s) with s ∈ C_J and r ∈ Rows(J) gets exactly one colour, because
r has degree |C_J| in H_J. No column repeats a colour, because φ_J is proper at
every colour vertex. No row repeats a colour: within one block J because H_J is
simple, and across blocks by (i). By (iii), colour c occupies n_{c,IJ} boxes of
R_I × C_J. ∎

Step 1 is the bipartite case of de Werra's equitable edge colouring. The lemma
belongs to Hilton's outline method for Latin squares. Allsop, Kotlar and
Wanless ([AKW](https://arxiv.org/abs/2511.10548), Definition 11 and
Theorem 13) prove an analogous statement for type λ' only, with the symbols
also grouped into blocks. A version with per-colour counts and an arbitrary
type was not found in the literature.

### Rectangles

For λ = (a^p), take one row block and one column block. Lemma 1 says that a
tableau of type μ exists if and only if μ_1 ≤ min(a, p). By T3 (the minimum is
attained at i ∈ {0, p}, j ∈ {0, a}), α_r = min(pa, r·min(a, p)), so
δ = (m^M) with m = min(a, p) and M = max(a, p). For a partition μ of pa,
δ ≽ μ holds if and only if μ_1 ≤ m, because μ_1 + … + μ_k ≤ min(kμ_1, pa).

### Feasible counts for two part sizes

From now on λ = (a^p, b^q) with a > b ≥ 1 and p, q ≥ 1, and N = pa + qb. Use
the row blocks P (the first p rows) and Q (the last q rows), and the column
blocks B (the first b columns) and A (the last a − b columns). Then P × B,
P × A and Q × B lie in λ, and Q × A is disjoint from it. Write X = pb,
Y = p(a − b) and Z = qb for their sizes, and x_c, y_c, z_c for the counts of
colour c in them. By Lemma 1, a tableau of type μ exists if and only if there
are integers x_c, y_c, z_c ≥ 0 with:

* x_c + y_c + z_c = μ_c for every c;
* Σ x_c = X, Σ y_c = Y and Σ z_c = Z;
* x_c + y_c ≤ p, z_c ≤ q, x_c + z_c ≤ b and y_c ≤ a − b.

**Lemma 2.** For one colour of size m, the map (x, y, z) ↦ (y, z) is a
bijection onto the integer pairs with (m − b)⁺ ≤ y ≤ a − b,
(m − p)⁺ ≤ z ≤ q and y + z ≤ m.

*Proof.* Put x = m − y − z. Then x ≥ 0 is y + z ≤ m, x + y ≤ p is z ≥ m − p,
and x + z ≤ b is y ≥ m − b. ∎

**Lemma 3.** Let D be the digraph on vertices o, η, ζ and one vertex v_c per
colour, with these arcs and bounds [lower, upper]:

* o → v_c: [0, μ_c];
* v_c → η: [(μ_c − b)⁺, a − b];
* v_c → ζ: [(μ_c − p)⁺, q];
* η → o: [Y, Y];
* ζ → o: [Z, Z].

Integral circulations within the bounds correspond exactly to feasible counts,
through y_c = f(v_c → η), z_c = f(v_c → ζ) and x_c = μ_c − y_c − z_c.

*Proof.* Conservation at v_c gives f(o → v_c) = y_c + z_c ≤ μ_c. Conservation
at η and ζ gives Σ y_c = Y and Σ z_c = Z, and then Σ x_c = N − Y − Z = X. The
other bounds are those of Lemma 2. ∎

**Lemma 4.** Feasible counts exist if and only if (C0)–(C5) hold.

*Proof.* Apply T2 to D. The hypothesis l ≤ u reads μ_c ≤ a and μ_c ≤ p + q.
For U ⊆ V let slack(U) = u(δ^out(U)) − l(δ^in(U)), and let ω, e and z be the
indicators of o ∈ U, η ∈ U and ζ ∈ U. A colour vertex contributes
(1 − e)(a − b) + (1 − z)q to slack(U) if v_c ∈ U, and
ω μ_c − e(μ_c − b)⁺ − z(μ_c − p)⁺ if v_c ∉ U. The arc η → o contributes +Y if
(e, ω) = (1, 0), −Y if (e, ω) = (0, 1), and 0 otherwise, and ζ → o
contributes in the same way with Z. For fixed (ω, e, z) each colour vertex can
be placed independently, so the cut conditions reduce to eight conditions in
which every colour takes the smaller of its two contributions.

| (ω, e, z) | Condition | Meaning |
|---|---|---|
| (0,0,0) | Σ_c min(a − b + q, 0) ≥ 0 | always true |
| (0,1,0) | Y − Σ_c (μ_c − b)⁺ ≥ 0 | (C1) |
| (0,0,1) | Z − Σ_c (μ_c − p)⁺ ≥ 0 | (C2) |
| (0,1,1) | Y + Z − Σ_c ((μ_c − b)⁺ + (μ_c − p)⁺) ≥ 0 | (C1) + (C2) |
| (1,0,1) | −Y + Σ_c min(a − b, μ_c, p) ≥ 0 | (C3) |
| (1,1,0) | −Z + Σ_c min(q, μ_c, b) ≥ 0 | (C4) |
| (1,0,0) | −Y − Z + Σ_c min(a − b + q, μ_c) ≥ 0 | (C5) |
| (1,1,1) | Σ_c min(0, μ_c − (μ_c − b)⁺ − (μ_c − p)⁺) ≥ 0 | μ_c ≤ p + b whenever μ_c > max(b, p) |

Together with l ≤ u, the per-colour conditions are exactly
μ_c ≤ min(a, p + q, p + b), which is (C0). ∎

Lemmas 1–4 prove Theorem B.

### The CDS of (a^p, b^q)

**Lemma 5.** For every integer k ≥ 0,
α_k = min(N, p(a − b) + kb, ka, kp + qb, k(p + b), k(p + q)).

*Proof.* Let g(i, j) = k(i + j) + |λ⌝(i, j)|; by T3, α_k is the minimum of g.
For fixed i, |λ⌝(i, j)| = Σ_{i' ≥ i} (λ_{i'} − j)⁺ with every λ_{i'} ∈ {a, b},
so j ↦ g(i, j) is affine on [0, b], [b, a] and [a, ∞) and nondecreasing on the
last piece. Its minimum is therefore attained at j ∈ {0, b, a}. For fixed j,
the column lengths lie in {p + q, p}, and the same argument gives
i ∈ {0, p, p + q}. Of the nine values on {0, p, p + q} × {0, b, a}, the three
with (i, j) ∈ {(p, a), (p + q, b), (p + q, a)} are at least k(p + b) or
k(p + q), and the other six are the terms of the lemma. ∎

Consequences:

* (F1) α_k is the restriction to the integers of a minimum of affine
  functions, which is concave, so δ is weakly decreasing.
* (F2) δ_1 = α_1 = min(a, p + b, p + q).
* (F3) For k ≥ max(a, p + q), every term is at least N, so α_k = N and
  Σ_c δ_c = N.

**Lemma 6.** If δ_1 ≥ δ_2 ≥ … ≥ 0 is eventually zero with partial sums α_k,
then Σ_c (δ_c − t)⁺ = max_{k ≥ 0} (α_k − kt) for every real t ≥ 0.

*Proof.* For every k, α_k − kt = Σ_{c ≤ k} (δ_c − t) ≤ Σ_c (δ_c − t)⁺, with
equality for k = #{c : δ_c > t}. ∎

Since min(μ, s) = μ − (μ − s)⁺ and Σ_c δ_c = N, Lemma 6 turns each of
(C1)–(C5) for μ = δ into the statement "α_k ≤ kt + C for all k ≥ 0":

| Condition | t | C |
|---|---|---|
| (C1) | b | p(a − b) |
| (C2) | p | qb |
| (C3) | m₁ = min(p, a − b) | b(p + q) |
| (C4) | m₂ = min(q, b) | pa |
| (C5) | s = a − b + q | pb |

### δ satisfies (C0)–(C5)

**Proposition 7.** For λ = (a^p, b^q), μ = δ satisfies (C0)–(C5).

*Proof.* Each step bounds α_k by one term of Lemma 5.

* (C0): δ_c ≤ δ_1 = min(a, p + q, p + b) by (F1) and (F2).
* (C1): the term p(a − b) + kb.
* (C2): the term kp + qb.
* (C3), case p ≤ a − b: α_k ≤ kp + qb ≤ kp + b(p + q).
* (C3), case a − b < p: if k ≤ p + q, then
  α_k ≤ ka = k(a − b) + kb ≤ k(a − b) + b(p + q); if k > p + q, then
  α_k ≤ N = p(a − b) + b(p + q) ≤ k(a − b) + b(p + q).
* (C4), case q ≤ b: if k ≤ a, then α_k ≤ k(p + q) ≤ pa + kq; if k > a, then
  α_k ≤ N = pa + qb ≤ pa + kq.
* (C4), case b < q: α_k ≤ kb + p(a − b) ≤ kb + pa.
* (C5): if k ≤ p, then α_k ≤ ka = ks + k(b − q) ≤ ks + pb; if p < k < b, then
  α_k ≤ k(p + q) = ks + k(p − a + b) ≤ ks + kp ≤ ks + pb; if k > p and k ≥ b, then
  α_k ≤ N = pb + p(a − b) + qb ≤ pb + k(a − b) + kq = ks + pb. ∎

### Proof of Theorem A

Rectangles are handled above. For λ = (a^p, b^q), Proposition 7 shows that
μ = δ satisfies (C0)–(C5). Lemma 4 gives integral counts, and Lemma 1 turns
them into a Latin tableau of shape λ and type δ. The necessity argument and T4
give the full equivalence. ∎

## Checks

The proof does not depend on these computations; they test it. Every tableau
is checked by `check_tableau`, which tests every row and column for repeats,
the cells against the shape, and the sorted class sizes against the target
type. Times were measured on a shared 8-core machine at the lowest priority.

| Command | Result | Time |
|---|---|---|
| `python3 -B check_delta.py build 14 14` | All 8,281 shapes with a ≤ 14 and p + q ≤ 14: (C0)–(C5) hold for δ and the construction gives a verified tableau of type δ. | 22 s |
| `python3 -B check_delta.py sat 14 14 0 1 multi` | The 650 of those shapes whose δ has three or more distinct parts: SAT finds a verified tableau of type δ without the construction. | 16 min |
| `python3 -B check_delta.py sample 3000 60 60 1` | 3,000 random shapes with a, p + q ≤ 60: verified tableaux of type δ. | 16 min |
| `python3 -B check_all_types.py 26 12` | All 1,230 two-part shapes with \|λ\| ≤ 26 and all 1,175,151 types μ: δ ≽ μ, (C0)–(C5) and flow feasibility agree; 53,824 tableaux built and verified; 5,744 SAT checks at \|λ\| ≤ 12 agree. | 45 s |
| `python3 -B check_alpha.py 8 14` | The corner formula agrees with max-flow α for all 12,869 partitions in an 8 × 8 box, with exhaustive search for all 507 partitions of n ≤ 14, and Lemma 5 agrees with it on 7,986 two-part shapes. | 1 min |
| `python3 -B z3_conditions.py` | z3 proves the five inequalities of Proposition 7 for all integers a > b ≥ 1, p, q ≥ 1 and k ≥ 0, and for real k ≥ 0. | 23 s |
| `python3 -B -m unittest test_two_part_sizes -v` | Small shapes and every type of four shapes. | 0.3 s |

The SAT checks need `python-sat`, and `z3_conditions.py` needs `z3-solver`.

## Relation to other work

* [CFGV](https://arxiv.org/abs/math/0205288), Theorem 3, proves that every
  wide λ with at most two part sizes has a Latin tableau of type λ'. For wide
  λ, δ = λ' (their Lemma 4), so with T4 this gives the conjecture for wide
  two-part shapes, whose δ = ((p + q)^b, p^{a−b}) has two distinct parts.
* [CFGV](https://arxiv.org/abs/math/0205288), Lemma 5, shows that a tableau of
  type δ exists when there is a chain of maximum k_i-edge-colourable subgraphs
  with k_i = #{c : δ_c ≥ d_i}, one for each distinct positive part d_i of δ.
  With two distinct parts the last subgraph is the whole graph, so the chain
  is a single maximum subgraph and always exists. Hence the conjecture holds
  whenever δ has at most two distinct parts. This consequence is immediate but
  was not found stated.
* De Werra (Discrete Math. 1 (1971) 167–179) gives a criterion for the types
  of a bipartite graph to have a unique maximal element, which for this graph
  is equivalent to the conjecture. CFGV call it hard to verify for wide
  partitions. The paper itself was not available, so it is not ruled out that
  the criterion is easy to check for two-part shapes; no such consequence has
  been stated.
* [AKW](https://arxiv.org/abs/2511.10548) (Discrete Math., 2026) and
  [Daugherty et al.](https://arxiv.org/abs/2610.29291) prove
  cases of the wide partition conjecture, which concerns type λ' only.
* Pozdnyakov's [LADA bundle](https://doi.org/10.5281/zenodo.21718549)
  (July 2026) is an unrefereed, AI-assisted candidate proof that some tableau
  always realises the first five parts of δ. It does not cover two-part shapes
  whose δ has more than five parts.
* The [V3R1T4S note](https://github.com/elder-plinius/V3R1T4S/blob/main/known-unknowns/erdos-and-proofs/latin-tableau-conjecture.md)
  points to Academia.edu uploads that claim a full proof:
  [a 2025 upload](https://www.academia.edu/144327967/A_Constructive_AI_Proof_of_the_Latin_Tableau_Conjecture_with_Applications)
  and [a 2026 upload](https://www.academia.edu/165419781/A_Constructive_Proof_of_the_Latin_Tableau_Conjecture_via_Canonical_Anti_Diagonal_Matchings).
  The cross-vendor audit of this work read them. Their key step (Section 2.3
  and Section 2.4) claims that removing a matching of size δ_1 leaves a
  Ferrers diagram. This fails already for λ = (2,2), δ = (2,2): removing
  either matching of size 2 leaves two boxes in different rows and columns,
  which is not a Ferrers diagram even after permuting rows and columns. The
  uploads therefore do not settle the conjecture.

## Files

| File | Contents |
|---|---|
| `common.py` | Shapes, the corner formula, max-flow α, bipartite multigraph edge colouring, the tableau checker. |
| `blocklemma.py` | The construction of Lemma 1. |
| `twopart.py` | Conditions (C0)–(C5), the circulation of Lemma 3, and the tableau of any feasible type. |
| `sat_tableau.py` | SAT search for a tableau of a given type, independent of the construction. |
| `check_delta.py`, `check_all_types.py`, `check_alpha.py`, `z3_conditions.py` | The checks in the table above. |
| `test_two_part_sizes.py` | Fast unit tests. |
| `prior-work.md` | Output of `tools/check_prior_art.py`. |
