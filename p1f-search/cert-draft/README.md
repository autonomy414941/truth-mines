# Perfect 1-factorization of K_290

This certificate establishes that the complete graph K_290 has a perfect
1-factorization: a partition of its edges into 289 perfect matchings (called
1-factors) such that the union of any two distinct matchings is a Hamilton
cycle. Existence for the order 290 = 17^2 + 1 was open: it is the smallest
prime-power case not covered by the literature (Wanless, *Atomic Latin
squares based on cyclotomic orthomorphisms*, Electron. J. Combin. 12 (2005),
#R22, Section 7, lists 289 and 961 as the two smallest prime powers q for
which a perfect 1-factorization of K_{q+1} was unknown; the maintained list
in Gill–Wanless, arXiv:1905.07535 (2019), and Maciosowski, arXiv:2610.20408
(2026), still do not include 290, and neither classical family K_{2p} /
K_{p+1} (p prime) applies, since 145 and 289 are composite). This settles
the order 290 of Kotzig's perfect 1-factorization conjecture (1963).

## The certificate

`starter.txt` encodes a *starter* in the additive group of the field
F_289 = F_17[a]/(a^2 + ca·a + cb), invariant under the subgroup
U = <u> of F_289^* of order 9, the odd part of |F_289^*| = 288.
Field elements are encoded as integers a0 + 17·a1 representing a0 + a1·a.
The file's first line is `F q p ca cb u` (here q = 289, p = 17, and u is
the encoded generator of U); the remaining lines list 16 representative
pairs {x, y}. The starter S is the union of the U-orbits of these pairs:
144 disjoint pairs of nonzero field elements.

## What the verifier checks

`verify.py` (Python 3, standard library only) reads `starter.txt`, rebuilds
the field arithmetic from the header, expands S, constructs the 289 factors
F_i = (S + i) ∪ {{i, ∞}} on the vertex set F_289 ∪ {∞}, and checks directly:

1. the pairs of S partition F_289 \ {0};
2. the differences ±(x − y) over the pairs of S cover F_289 \ {0} exactly once;
3. each F_i is a perfect matching, and together they partition the edge set
   of K_290 (every unordered pair of vertices occurs in exactly one factor);
4. for every one of the C(289, 2) = 41,616 pairs of distinct factors, the
   alternating cycle through vertex 0 in their union has length 290, i.e.
   the union is a single Hamilton cycle.

Checks 3–4 are performed on the explicit factors, so no symmetry reduction
is trusted at verification time: the verified statement is exactly that
these 289 explicit matchings form a perfect 1-factorization of K_290.
(Checks 1–2 are included because they are the classical starter conditions
under which the F_i form a 1-factorization; the verifier's direct edge
partition check makes the conclusion independent of that implication.)

## How it was found

Exact-cover backtracking over U-orbits of pairs (the field analogue of
Maciosowski, arXiv:2610.20408, Lemma 2.15), with incremental cycle pruning:
a partial set of pair-orbits is abandoned as soon as its pairs close a
non-spanning cycle in some F_0 ∪ F_d. The solver and an independent
checker were validated before the search by re-finding perfect starters
for the known cases q ∈ {49, 121, 169, 529} (Wanless 2005, Table 5) and by
checking Maciosowski's two Z_91 starters for K_92.

## Checks

- Positive: `verify.py starter.txt` exits 0 and prints the `OK:` summary.
- Negative: `verify.py starter_bad.txt` (one pair altered) exits 1.
