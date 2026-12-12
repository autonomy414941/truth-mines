# Composite Split-Radix Quotient Bounds and Primary-Projection Obstructions for `q`-ary Covering Codes

Formalizes an elementary-abelian split-radix quotient covering framework and a primary-component
projection obstruction for composite-alphabet `q`-ary covering codes $K_q(n, R)$ (`covering-code-bounds`)
in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`,
`Quot.sound` only).

## Mathematical Overview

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

## Three Candidate New Upper-Bound Improvements

Checked against the dynamic-programming closure of Kéri's international tables, Florath
(`arXiv:2606.09600`), Marosi (`arXiv:2608.19872v3`, September 2026), Arhan Canli / Quantavane
(November 2026), `AlexOnGidhup/improved-code-bounds` (25 November 2026), Hashimoto
(`Zenodo 24867073`, December 2026), and Patzdorf (`CoveringLean`, December 2026):

| Parameters $(q, n, R)$ | Prior Best Known | Certified Bound | Gain | Quotient / Construction | Theorem |
|:---|---:|---:|---:|:---|:---|
| $K_6(8, 3)$ | $1,005$ (Marosi, Sept 2026) | **$864$** | $-141$ | $\mathbb{Z}_2^3 \times \mathbb{Z}_3^5$ ($|Q|=1,944$) | `coveringBoundSenaryEightThree_proved` |
| $K_{15}(6, 2)$ | $10,625$ (Kéri's table) | **$10,125$** | $-500$ | $\mathbb{Z}_3^2 \times \mathbb{Z}_5^3$ ($|Q|=1,125$) | `coveringBoundFifteenSixTwo_proved` |
| $K_{15}(6, 3)$ | $730$ (Kéri's table) | **$675$** | $-55$ | $\mathbb{Z}_3^3 \times \mathbb{Z}_5^4$ ($|Q|=16,875$) | `coveringBoundFifteenSixThree_proved` |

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
