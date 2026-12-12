# Covering codes over composite alphabets

This package constructs covering codes by splitting each letter into two
components. It also proves a size obstruction by projecting onto either
component. The Lean 4 proofs use only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Five candidate improvements at length eight

The minimum size of a code covering all length-$n$ words on $q$ letters within
Hamming distance $R$ is $K_q(n,R)$. Each theorem below proves the existence
of a code with **exactly** the displayed size and radius **at most** $R$.
These are upper bounds. The proofs leave optimality open.

| Parameter | [Kéri's table](https://old.sztaki.hu/~keri/codes/6-21_tables.pdf) | Code size | Syndrome count | Theorem in `Paired` |
|---|---:|---:|---:|---|
| $K_{12}(8,2)$ | 323,040 (p. 4) | **248,832** | $3^3 \cdot 2^6$ | `twelvePairs` |
| $K_{10}(8,3)$ | 11,968 (p. 3) | **10,000** | $2^4 \cdot 5^4$ | `tenTriples` |
| $K_{12}(8,3)$ | 26,920 (p. 4) | **20,736** | $3^4 \cdot 2^8$ | `twelveTriples` |
| $K_{18}(8,3)$ | 215,784 (p. 7) | **209,952** | $2^3 \cdot 3^8$ | `eighteenTriples` |
| $K_{20}(8,3)$ | 380,160 (p. 8) | **320,000** | $2^7 \cdot 5^4$ | `twentyTriples` |

Both 12-letter comparisons come from the size-26,920 bound for $K_{12}(7,2)$,
by appending every possible letter or a single fixed letter, respectively.
The other three entries are direct sums of length-four codes of radii one
and two, with sizes $352 \cdot 34$, $1944 \cdot 111$ and $2816 \cdot 135$.
The comparison also covers recent results from
[Marosi, Table 1](https://arxiv.org/abs/2608.19872v3),
[Quantavane](https://quantavane.com/achievements/covering-codes/),
[AlexOnGidhup](https://github.com/AlexOnGidhup/improved-code-bounds/blob/687d880785a8b7afec9ada093bcad49578f84ba7/README.md),
[Patzdorf](https://doi.org/10.5281/zenodo.23214556),
[Hashimoto](https://doi.org/10.5281/zenodo.24867073) and
[House of Vibe Research](https://doi.org/10.5281/zenodo.24908141).
None of these sources reported matching or stronger bounds for the five entries.
Priority is provisional.

### How to check the constructions

Each letter consists of two vectors. For example, a 20-letter symbol has
two binary digits and one digit modulo five. The two check matrices then have
16 binary columns of height seven and eight columns of height four modulo
five. Both binary columns for a position belong to the same letter, so changing
both digits and the digit modulo five still costs just one Hamming error.

For each allowed set of at most $R$ positions, enumerate the two syndrome
images of errors supported there. Form their Cartesian product **before**
taking the union over position sets. This ensures both components can be
corrected on the same positions. With $T$ possible second syndromes, bit
$aT+b$ of the resulting integer records the pair $(a,b)$. Lean checks that
all bits are set. For the 18-letter alphabet, 31 of the 56 triples suffice.

Every syndrome therefore has a preimage of weight at most $R$. Subtracting
such a preimage from any word gives a nearby kernel word. Surjectivity also
gives the exact kernel size by dividing $q^8$ by the syndrome count. For
example, the 20-letter case needs just 80,000 syndrome bits to certify
coverage of $20^8$ words.

Simulated annealing varied the columns to reduce the number of missing
syndrome pairs. In the 20-letter case, the search started from the 10-letter
code and added a second binary column at each position.
The small matrices and support lists in [LengthEightCodes.lean](LengthEightCodes.lean)
are the complete certificates. To replay them, run
`lake build TruthMines.CoveringCodeBounds.LengthEightCodes` from the repository root.

## Split-radix construction and projection obstruction

When $q = p_L \cdot p_R$ is composite ($q \in \{6, 14, 15\}$), no finite field $\mathbb{F}_q$ exists,
so classical $\mathbb{F}_q$-linear covering codes and prime-power $\mathbb{F}_p$-subfield constructions
do not apply, while free $(\mathbb{Z}/q\mathbb{Z})$-module quotients restrict code sizes to integer
powers of $q$. Identifying $[q]^n$ coordinatewise with $(\mathbb{Z}_{p_L} \times \mathbb{Z}_{p_R})^n$
preserves Hamming distance (`hammingDist_eq_splitHammingDist`) and unlocks **asymmetric split-radix
additive syndrome homomorphisms**
$$\pi \;:\; (\mathbb{Z}_{p_L} \times \mathbb{Z}_{p_R})^n \;\longrightarrow\; \mathbb{Z}_{p_L}^{r_L} \times \mathbb{Z}_{p_R}^{r_R}$$
with independent primary ranks $(r_L, r_R)$ and exact kernel size $p_L^{n - r_L} \cdot p_R^{n - r_R}$
(`card_splitKernelWordCode`). Using balanced base-$2^{20}$ packed binary witness trees (`WitTree`,
`hasExactCoveringCode_of_splitRadixWitTree`), covering radius $\le R$ across all $(p_L p_R)^n$ ambient
words is certified in $O(\log |Q|)$ pure-kernel recursion depth over the finite syndrome group
$|Q| = p_L^{r_L} p_R^{r_R}$.

On the dual side, we prove the **Primary-Component Projection Obstruction**
(`primaryProjection_card_le_of_jointCover`, `primaryProjection_card_le_of_surjective_centerZero`,
and `no_senary_seven_two_fiveBinaryRank_splitKernel`):
- If $S \subseteq Q_L \times Q_R$ covers $Q_L \times Q_R$ (`Nonempty QR`) by product perturbations
  from $B_L \times B_R$, then $|Q_L| \le |S| \cdot |B_L|$ (`primaryProjection_card_le_of_jointCover`).
- If $C \subseteq G_L \times G_R$ covers $G_L \times G_R$ (`Nonempty GR`) by product perturbations
  from $B_L \times B_R$ and a surjective additive homomorphism $\pi_L : G_L \to_+ Q_L$ annihilates
  the left coordinates of $C$ (`∀ c ∈ C, πL c.1 = 0`), then $|Q_L| \le |B_L|$
  (`primaryProjection_card_le_of_surjective_centerZero`).
- Instantiating this obstruction on $[6]^7 \simeq (\mathbb{Z}_2 \times \mathbb{Z}_3)^7$ rules out
  every surjective binary-rank-five split-radix kernel ansatz for $K_6(7, 2)$
  ($|Q_L| = 2^5 = 32 > 29 = V_2(7, 2)$, `no_senary_seven_two_fiveBinaryRank_splitKernel`), even when
  the full $6$-ary sphere-covering bound has large positive slack ($2^5 \cdot 3^2 = 288 < 561 = V_6(7, 2)$
  and $6^7 / 288 = 972 > 534$).

## Three candidate improvements from split-radix witnesses

Checked against the dynamic-programming closure of Kéri's international tables, Florath
(`arXiv:2606.09600`), Marosi (`arXiv:2608.19872v3`, September 2026), Arhan Canli / Quantavane
(November 2026), `AlexOnGidhup/improved-code-bounds` (25 November 2026), Hashimoto
(`Zenodo 24867073`, December 2026), and Patzdorf (`CoveringLean`, December 2026):

| Parameters $(q, n, R)$ | Prior Best Known | Certified Bound | Gain | Quotient / Construction | Theorem |
|:---|---:|---:|---:|:---|:---|
| $K_6(8, 3)$ | $1,005$ (Marosi, Sept 2026) | **$864$** | $-141$ | $\mathbb{Z}_2^3 \times \mathbb{Z}_3^5$ ($|Q|=1,944$) | `coveringBoundSenaryEightThree_proved` |
| $K_{15}(6, 2)$ | $10,625$ (Kéri's table) | **$10,125$** | $-500$ | $\mathbb{Z}_3^2 \times \mathbb{Z}_5^3$ ($|Q|=1,125$) | `coveringBoundFifteenSixTwo_proved` |
| $K_{15}(6, 3)$ | $730$ (Kéri's table) | **$675$** | $-55$ | $\mathbb{Z}_3^3 \times \mathbb{Z}_5^4$ ($|Q|=16,875$) | `coveringBoundFifteenSixThree_proved` |

## Six candidate improvements at radii four and five

The minimum size of a length-$n$ code over $q$ letters with covering radius
at most $R$ is $K_q(n,R)$. The comparisons use
[Kéri's tables, pp. 3–4](https://old.sztaki.hu/~keri/codes/6-21_tables.pdf#page=3)
and [Marosi, Table 1](https://arxiv.org/pdf/2608.19872v3#page=3).
The four length-eight entries in Kéri are direct sums of two length-four
codes of radius two. Their sizes are the squares of 34, 41, 48 and 57.

| Parameter | Table upper bound | Proved upper bound | Lean theorem |
|---|---:|---:|---|
| $K_6(9,4)$ | 660 (Marosi) | **648** | `Paired.senaryRadiusFour` |
| $K_6(10,5)$ | 484 (Marosi) | **432** | `Paired.senaryRadiusFive` |
| $K_{10}(8,4)$ | 1,156 (Kéri) | **1,000** | `Paired.denaryRadiusFour` |
| $K_{10}(9,5)$ | 1,055 (Marosi) | **1,000** | `Paired.denaryRadiusFive` |
| $K_{10}(10,5)$ | 5,799 (Marosi) | **5,000** | `Paired.denaryLengthTen` |
| $K_{11}(8,4)$ | 1,681 (Kéri) | **1,331** | `Systematic.elevenRadiusFour` |
| $K_{12}(8,4)$ | 2,304 (Kéri) | **2,184** | `Systematic.twelveRadiusFour` |
| $K_{13}(8,4)$ | 3,249 (Kéri) | **2,197** | `Systematic.thirteenRadiusFour` |

[Patzdorf's ledger](https://github.com/thiagopatzdorf/Matematica/blob/080a818c39e01dcb0b0140ee764dad339c359444/ledger/cells.json)
lists the same eight values. The literature check also covered
[Quantavane](https://quantavane.com/achievements/covering-codes/),
[AlexOnGidhup](https://github.com/AlexOnGidhup/improved-code-bounds/blob/687d880785a8b7afec9ada093bcad49578f84ba7/README.md),
[Hashimoto](https://doi.org/10.5281/zenodo.24867073) and
[House of Vibe Research](https://doi.org/10.5281/zenodo.24908141).
The six entries for $q=6,10,12$ are candidate improvements. Priority
remains provisional. None of the eight proofs asserts optimality.

The other two entries reproduce bounds implied by
[Kéri's classification of complete arcs](https://doi.org/10.1002/jcd.20091).
His tables list complete eight-point arcs in
[$\mathrm{PG}(4,11)$](https://old.sztaki.hu/~keri/n-arcs/n-arcs_in_PG(4,11).pdf)
and [$\mathrm{PG}(4,13)$](https://old.sztaki.hu/~keri/n-arcs/n-arcs_in_PG(4,13).pdf).
Take the eight points as columns of a parity-check matrix. Any five are
independent, so its kernel has size $q^3$. Completeness puts every
projective point in the span of at most four columns, giving covering
radius at most four. The Lean proofs use independently found matrices
and check coverage directly.

For $q=12$, simply projecting a thirteen-letter code onto the smaller
alphabet already gives $2,197$. Omitting the letters of one center
would also let us discard that center. The pair construction below
saves thirteen centers in total, giving $2,184$.

### Certificates

[SyndromeImages.lean](SyndromeImages.lean) adapts the column traversal
from [the length-eight codes](https://github.com/tomato414941/truth-mines/pull/210)
to one scalar per position. Each attainable sum contributes a bitmap.
What its bits represent depends on the construction.

**Six and ten letters.** Each code in [PairedRadiusBounds.lean](PairedRadiusBounds.lean)
uses a binary check matrix and a second matrix modulo three or five.
The first matrix starts with an identity block and the second ends
with a reversed identity block. This lets `card_splitKernelWordCode`
compute the code size. For each allowed set of error positions,
[IdentityColumns.lean](IdentityColumns.lean) enumerates coefficients on the
nonidentity columns of the second matrix and fills every possible
value of each available identity digit. Pairing this image with the
binary image on the *same* positions certifies all pairs represented by
that support. Lean checks that the union contains every syndrome pair.
For length ten, 123 sets of positions suffice over six letters
and 136 over ten. The latter certify all $2^7 5^6 = 2{,}000{,}000$
syndromes, giving a kernel of size $10^{10}/2{,}000{,}000 = 5{,}000$.
Appending one fixed letter to the length-eight code gives the
length-nine bound over ten letters.

**Eleven and thirteen letters.** [PrimeRadiusFour.lean](PrimeRadiusFour.lean)
specifies $5 \times 3$ matrices $H$ over the two prime fields. The code
consists of the $q^3$ words $(x,Hx)$. For a received word $(u,v)$, changing
$u$ to $u+w$ on a set $S$ leaves at least $4-|S|$ changes for the last
five symbols. [SystematicSyndromes.lean](SystematicSyndromes.lean) checks
that the balls of those radii centered at $Hw$ cover every possible
syndrome $v-Hu$. Only eight choices of $S$ are needed.

**Twelve letters.** In the thirteen-letter code, omit the letters
$(0,0,0,12,10,11,11,2)$ in the eight respective positions. Wherever
two centers differ, require one of their letters to be the omitted one.
Keeping the other letter preserves every possible match at that position.
[AlphabetRestriction.lean](AlphabetRestriction.lean)
checks thirteen disjoint pairs satisfying this condition. Replacing
each pair by one center preserves coverage on the smaller alphabet and
saves thirteen words.

Simulated annealing searched for matrices by counting missed syndromes
up to nonzero scalar multiples in each field. A greedy search selected
shorter lists of position sets and compatible pairs of centers. The
searches are unnecessary for verification. The Lean kernel checks the
matrices, supports and pairs directly. Replay all eight bounds with

```sh
lake build TruthMines.CoveringCodeBounds.PairedRadiusBounds
lake build TruthMines.CoveringCodeBounds.AlphabetRestriction
```

## Five Pure-Kernel Split-Radix Formalizations of Prior Public Bounds

We retain and certify algebraic split-radix and direct-sum constructions formalizing five composite
covering-code bounds previously reported in public releases:

| Parameters $(q, n, R)$ | Certified Bound | Prior Public Report Credited | Earlier Table Baseline | Quotient / Construction | Theorem |
|:---|---:|:---|---:|:---|:---|
| $K_6(6, 2)$ | **$216$** | [`AlexOnGidhup/improved-code-bounds`](https://github.com/AlexOnGidhup/improved-code-bounds/blob/687d880785a8b7afec9ada093bcad49578f84ba7/README.md) (25 Nov 2026) | $274$ (Rivas Soriano, Kéri's table) | $\mathbb{Z}_2^3 \times \mathbb{Z}_3^3$ ($|Q|=216$) | `coveringBoundSenarySixTwo_proved` |
| $K_6(7, 3)$ | **$216$** | [`AlexOnGidhup/improved-code-bounds`](https://github.com/AlexOnGidhup/improved-code-bounds/blob/687d880785a8b7afec9ada093bcad49578f84ba7/README.md) (25 Nov 2026) | $227$ (Marosi, Sept 2026) | $\mathbb{Z}_2^4 \times \mathbb{Z}_3^4$ ($|Q|=1,296$) | `coveringBoundSenarySevenThree_proved` |
| $K_6(9, 3)$ | **$3,888$** | [Quantavane](https://quantavane.com/achievements/covering-codes/) (15 Nov 2026) & `AlexOnGidhup/improved-code-bounds` (25 Nov 2026) | $4,752$ (Kéri's table) | Direct sum $K_6(6,2)\cdot K_6(3,1) = 216\cdot 18$ | `coveringBoundSenaryNineThree_proved` |
| $K_6(10, 3)$ | **$15,552$** | [Quantavane](https://quantavane.com/achievements/covering-codes/) (15 Nov 2026) & `AlexOnGidhup/improved-code-bounds` (25 Nov 2026) | $19,347$ (Kéri's table) | Direct sum $K_6(6,2)\cdot K_6(4,1) = 216\cdot 72$ | `coveringBoundSenaryTenThree_proved` |
| $K_{14}(7, 2)$ | **$76,832$** | [Arhan Canli / Quantavane](https://quantavane.com/achievements/covering-codes/cov-14-7-2/) (Nov 2026) | $78,934$ (Rivas Soriano, 2008) | $\mathbb{Z}_2^2 \times \mathbb{Z}_7^3$ ($|Q|=1,372$) | `coveringBoundFourteenSevenTwo_proved` |

## Module Structure

- [PairedSyndromes.lean](PairedSyndromes.lean) proves `sparse_preimage` and
  `hasExactCoveringCode_of_bitmap` for pairs of check matrices with blocks of columns.
- [LengthEightCodes.lean](LengthEightCodes.lean) checks the five length-eight
  codes above by kernel reduction.
- `CoveringCodeFoundations.lean`: `Word`, `hammingDist`, `IsCoveringCode`, `HasCoveringBound`,
  `HasExactCoveringCode`, exact direct-sum and radius-length propagation, right-invertible additive
  fiber equivalence `kerProdEquivOfRightInverse`, `primaryProjection_card_le_of_jointCover`, and
  `primaryProjection_card_le_of_surjective_centerZero`.
- `SplitRadixQuotientEngine.lean`: coordinatewise split-radix equivalence, pure-`Nat` mixed-radix
  encoding/decoding homomorphisms, planted right-inverse kernel cardinality, `WitTree` pure-kernel
  syndrome verifier `hasExactCoveringCode_of_splitRadixWitTree`, and concrete obstruction
  `no_senary_seven_two_fiveBinaryRank_splitKernel`.
- `CompositeSplitRadixRecords.lean`: pure-kernel certificates for the candidate new improvements
  $K_6(8, 3) \le 864$ and $K_{15}(6, 2) \le 10,125$, the classical small factors
  $K_6(3, 1) \le 18$ and $K_6(4, 1) \le 72$, and formalizations of the prior public bounds
  $K_6(6, 2) \le 216$, $K_6(7, 3) \le 216$, $K_6(9, 3) \le 3,888$, $K_6(10, 3) \le 15,552$, and
  $K_{14}(7, 2) \le 76,832$.
- `FifteenSixThreeRecord.lean`: pure-kernel certificate for the candidate new improvement
  $K_{15}(6, 3) \le 675$ ($|Q| = 16,875$).
- `Questions.lean`: `#frontier` registration of the three settled candidate improvements, five
  formalized prior bounds, the refuted binary-rank-five split-radix kernel ansatz
  `SenarySevenTwoFiveBinaryRankKernelAnsatz`, and open frontier threshold questions on $K_6(7, 2)$
  and $K_{12}(6, 2)$.

## Equality in the rounded partition bound

[The equality criterion for radius $n-2$](RoundedEquality.md) relates optimal
covering codes to strength-two orthogonal arrays of two consecutive orders.
It yields $K_{16}(4,2)=87$ and $K_{20}(4,2)=135$, and excludes the lower
endpoints of several other intervals in Kéri's tables.
