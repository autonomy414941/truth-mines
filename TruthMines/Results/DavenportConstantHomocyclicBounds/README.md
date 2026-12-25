# Davenport Constant of Homocyclic Abelian Groups: Sharpened Composite Thresholds and Prime-Power Dichotomy

Pure-kernel Lean 4 formalization resolving the 1969 van Emde Boas–Kruyswijk conjecture on the
Davenport constant $D(C_n^r)$ of finite homocyclic abelian groups $C_n^r = (\mathbb{Z}/n\mathbb{Z})^r$
into a complete if-and-only-if prime-power dichotomy across all integers $n \ge 2$, with a sharpened
universal composite rank threshold $R_n^* = 9(2n + 1 - P - Q) - 1$ that strictly improves the recent
threshold $R_n = 9(2n + 1 - P - Q)$ of Gao, Geroldinger, Wang, and Zeng (`arXiv:2611.24775v5`,
Theorem 1.1) across every non-prime-power exponent $n = PQ$ ($\gcd(P, Q) = 1$, $P, Q > 1$).

## Main Results

1. **Olson's Prime-Power Group-Ring Barrier** (`vanEmdeBoasKruyswijkAt_isPrimePow`,
   `primePowerBarrier_of_counterexample`):
   Constructing the finite characteristic-$p$ convolution group algebra $\mathbb{F}_p[G]$ from
   first principles and proving the augmentation-nilpotency ceiling
   $\prod_{i=1}^L (1 - g_i) \ne 0 \implies L \le r(p^k - 1)$ over every homocyclic $p$-group
   $C_{p^k}^r$, we establish $D(C_{p^k}^r) = r(p^k - 1) + 1$ for every prime power $n = p^k$ and
   every rank $r \ge 1$. Consequently, any counterexample to the van Emde Boas–Kruyswijk formula
   forces $n$ to admit coprime factors $P, Q > 1$ with $n = PQ$.

2. **Multiplicity-Exempt Chinese-Remainder Rewiring and Universal Composite Sharpening**
   (`exists_basisReserveGadget_multiplicityExemptRewiring`,
   `admitsZeroSumFree_sharpened_coprime`, `sharpenedRankThreshold_lt_prior`):
   By isolating a single specified shared element (`sharedAdd`) from the auxiliary reserve-coordinate
   multiplicity penalty during CRT idempotent rewiring ($e^2 \equiv e \pmod{PQ}$,
   $e \equiv 1 \pmod P$, $e \equiv 0 \pmod Q$) and verifying that the dual OR-propagation array
   omits the target both with zero and one extra copy of `sharedAdd`, we save one full rank in the
   basis-reserve gadget over `arXiv:2611.24775v5` Lemma 3.2. For all coprime $P, Q > 1$ ($n = PQ$)
   and every rank $r \ge 1$, $C_n^r$ admits a zero-sumfree sequence of length
   $$r(n - 1) + \left\lfloor \frac{r - 1}{9(2n + 1 - P - Q) - 2} \right\rfloor,$$
   so $D(C_n^r) > r(n - 1) + 1$ for every rank
   $$r \ge R^*(P, Q) = 9(2n + 1 - P - Q) - 1 < 9(2n + 1 - P - Q).$$

3. **Complete Exponent Dichotomy and Global Refutation**
   (`completeExponentDichotomy_vanEmdeBoasKruyswijk`, `not_vanEmdeBoasKruyswijkConjecture`):
   For every integer $n \ge 2$,
   $$(\forall r \ge 1,\; D(C_n^r) = r(n - 1) + 1) \iff n \text{ is a prime power}.$$

4. **Odd-Double Star-Leaf Five-Halves Linear Rank Bound**
   (`admitsZeroSumFree_odd_double_star_leaf`, `not_vanEmdeBoasKruyswijkAt_odd_double`):
   For every odd integer $k \ge 3$ ($n = 2k \equiv 2 \pmod 4$) and every rank $r \ge 1$, the
   four-coordinate block plus star-leaf basis-reserve gadget yields a zero-sumfree sequence in
   $C_{2k}^r$ of length
   $$r(2k - 1) + \left\lfloor \frac{r - 1}{5k - 1} \right\rfloor,$$
   refuting $D(C_{2k}^r) = r(2k - 1) + 1$ for all $r \ge 5k = \frac{5}{2}n$ (in particular
   $D(C_6^{15}) \ge 77 > 76$ at $k = 3$ and $D(C_{10}^{25}) \ge 227 > 226$ at $k = 5$).

## Module Layout

- `Defs.lean`: Homocyclic groups `HomocyclicGroup n r`, indexed zero-sumfree sequences, direct-sum
  concatenation bounds, the classical lower bound `r * (n - 1) + 1`, and rank-one pigeonhole
  equality `D(C_n) = n`.
- `PrimePowerGroupRingBarrier.lean`: Characteristic-$p$ group ring `GroupRingFp p G`, cyclic
  augmentation-power annihilation `(1 - g)^{p^k} = 0`, Olson's prime-power theorem
  `vanEmdeBoasKruyswijkAt_isPrimePow`, and coprime factor extraction for non-prime-powers.
- `ChineseRemainderGadgets.lean`: CRT idempotent arithmetic over `ZMod (P * Q)`, basis-reserve
  contraction and all-rank iterated inflation (`admitsZeroSumFree_of_basisReserveGadget`), and the
  sharpened multiplicity-exempt CRT rewiring theorem
  (`exists_basisReserveGadget_multiplicityExemptRewiring`).
- `SharpenedHomocyclicBounds.lean`: Dual CRT OR-propagation array zero-sumfreeness and target
  omission (`arrayOrigFull_zeroSumFree`, `arrayRewiredFull_omits_target`), the sharpened universal
  composite bound (`admitsZeroSumFree_sharpened_coprime`), the complete prime-power dichotomy
  (`completeExponentDichotomy_vanEmdeBoasKruyswijk`), and the odd-double $5k$ Star-Leaf bound
  (`admitsZeroSumFree_odd_double_star_leaf`).
- `Statement.lean`: Defines homocyclic group zero-sumfree predicates, rank thresholds, and the
  settled claims (`Claim.vanEmdeBoasKruyswijkHomocyclicConjecture_disproved`,
  `Claim.vanEmdeBoasKruyswijkPrimePowerDichotomy`,
  `Claim.sharpenedCompositeHomocyclicDavenportBound`, and
  `Claim.oddDoubleStarLeafLinearDavenportBound`).
- `Solution.lean`: Exports the verified public theorems matching `Claim.*`.
