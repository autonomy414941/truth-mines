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
(`primaryProjection_card_le_of_jointCover` and `no_senary_seven_two_fiveBinaryRank_splitKernel`):
every primary quotient factor $Q_i$ of a split-radix covering code must independently satisfy
$|Q_i| \le |S| \cdot V_{p_i}(n, R)$, ruling out every surjective binary-rank-five split-radix kernel
ansatz for $K_6(7, 2)$ ($|Q_L| = 2^5 = 32 > 29 = V_2(7, 2)$) even when the full $6$-ary sphere-covering
bound has large positive slack ($2^5 \cdot 3^2 = 288 < 561 = V_6(7, 2)$ and $6^7 / 288 = 972 > 534$).

## Certified New Upper-Bound Records

Every bound below strictly surpasses the dynamic-programming closure of Kéri's international tables,
Florath (`arXiv:2606.09600`), Marosi (`arXiv:2608.19872v3`, September 2026), Hashimoto
(`Zenodo 24867073`, December 2026), and Patzdorf (`CoveringLean`, December 2026):

| Parameters $(q, n, R)$ | Prior Best Closure | New Certified Bound | Gain | Quotient / Construction | Theorem |
|:---|---:|---:|---:|:---|:---|
| $K_6(6, 2)$ | $274$ | **$216$** | $-58$ | $\mathbb{Z}_2^3 \times \mathbb{Z}_3^3$ ($|Q|=216$) | `coveringBoundSenarySixTwo_proved` |
| $K_6(7, 3)$ | $227$ | **$216$** | $-11$ | $\mathbb{Z}_2^4 \times \mathbb{Z}_3^4$ ($|Q|=1,296$) | `coveringBoundSenarySevenThree_proved` |
| $K_6(8, 3)$ | $1,005$ | **$864$** | $-141$ | $\mathbb{Z}_2^3 \times \mathbb{Z}_3^5$ ($|Q|=1,944$) | `coveringBoundSenaryEightThree_proved` |
| $K_6(9, 3)$ | $4,752$ | **$3,888$** | $-864$ | Direct sum $K_6(6,2)\cdot K_6(3,1) = 216\cdot 18$ | `coveringBoundSenaryNineThree_proved` |
| $K_6(10, 3)$ | $19,347$ | **$15,552$** | $-3,795$ | Direct sum $K_6(6,2)\cdot K_6(4,1) = 216\cdot 72$ | `coveringBoundSenaryTenThree_proved` |
| $K_{14}(7, 2)$ | $78,934$ | **$76,832$** | $-2,102$ | $\mathbb{Z}_2^2 \times \mathbb{Z}_7^3$ ($|Q|=1,372$) | `coveringBoundFourteenSevenTwo_proved` |
| $K_{15}(6, 2)$ | $10,625$ | **$10,125$** | $-500$ | $\mathbb{Z}_3^2 \times \mathbb{Z}_5^3$ ($|Q|=1,125$) | `coveringBoundFifteenSixTwo_proved` |
| $K_{15}(6, 3)$ | $730$ | **$675$** | $-55$ | $\mathbb{Z}_3^3 \times \mathbb{Z}_5^4$ ($|Q|=16,875$) | `coveringBoundFifteenSixThree_proved` |

## Module Structure

- `CoveringCodeFoundations.lean`: `Word`, `hammingDist`, `IsCoveringCode`, `HasCoveringBound`,
  `HasExactCoveringCode`, exact direct-sum and radius-length propagation, right-invertible additive
  fiber equivalence `kerProdEquivOfRightInverse`, and `primaryProjection_card_le_of_jointCover`.
- `SplitRadixQuotientEngine.lean`: coordinatewise split-radix equivalence, pure-`Nat` mixed-radix
  encoding/decoding homomorphisms, planted right-inverse kernel cardinality, `WitTree` pure-kernel
  syndrome verifier `hasExactCoveringCode_of_splitRadixWitTree`, and concrete obstruction
  `no_senary_seven_two_fiveBinaryRank_splitKernel`.
- `CompositeSplitRadixRecords.lean`: pure-kernel certificates for $K_6(3, 1) \le 18$,
  $K_6(4, 1) \le 72$, $K_6(6, 2) \le 216$, $K_6(7, 3) \le 216$, $K_6(8, 3) \le 864$,
  $K_6(9, 3) \le 3,888$, $K_6(10, 3) \le 15,552$, $K_{14}(7, 2) \le 76,832$, and
  $K_{15}(6, 2) \le 10,125$.
- `FifteenSixThreeRecord.lean`: pure-kernel certificate for $K_{15}(6, 3) \le 675$ ($|Q| = 16,875$).
- `Questions.lean`: `#frontier` registration of all eight settled upper-bound records, the refuted
  binary-rank-five split-radix kernel ansatz `SenarySevenTwoFiveBinaryRankKernelAnsatz`, and open
  frontier threshold questions on $K_6(7, 2)$ and $K_{12}(6, 2)$.
