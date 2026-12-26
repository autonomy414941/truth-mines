# Sub-Mossinghoff–Pinner Full-Tail Group Determinant Bounds for Mixed Abelian `p`-Groups

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) improving the full-tail upper bounds on integer
group determinant sets $S(G)$ of mixed abelian $p$-groups $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$
($p \ge 3$), $\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ ($p \ge 5,\ 2 \le s \le t$), and
$\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n - 1}$ ($p \ge 5$) from:

- **Michael J. Mossinghoff and Christopher Pinner**, *The integer group determinants for
  $\mathbb{Z}_p^n$*, `arXiv:2609.21224v1` (September 18, 2026), `https://arxiv.org/abs/2609.21224`
  (Theorems 3.2(i) and 3.3, Equations (14) and (22)).

## Main Results & Comparison with `arXiv:2609.21224v1`

Let `groupDetSet G` denote the set $S(G) = \{\det(v(g - h))_{g, h \in G} : v \in \mathbb{Z}^G\}$
of integer group determinants of a finite additive group $G$, and let
$S_0(G) = \{m \in S(G) : \gcd(m, |G|) > 1\} \subseteq S(G)$ denote the subset of determinants not
coprime to $|G|$. For every nontrivial $p$-group $G$ and every exponent $e \ge 1$, every integer in
$p^e \mathbb{Z}$ is divisible by $p$, so $p^e \mathbb{Z} \subseteq S(G)$ is equivalent to
$p^e \mathbb{Z} \subseteq S_0(G)$.

| Group $G$ | Prior external bound (`arXiv:2609.21224v1`) | Bound in `TruthMines.Results.MixedAbelianGroupDeterminants` | Exponent gain |
| :--- | :--- | :--- | :--- |
| $\mathbb{Z}_{3^t} \times \mathbb{Z}_3$ ($t \ge 3$) | $3^{6 t + 2}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{3^t} \times \mathbb{Z}_3)$ (**Thm 3.2(i)**, $p = 3, t \ge 3$) | $3^{6 t - 1}\mathbb{Z} \subseteq S(\mathbb{Z}_{3^t} \times \mathbb{Z}_3)$ (`zmod_pow_prod_zmod_full_tail_three`; `zmod27_prod_zmod3_full_tail` at $t = 3$) | $3$ ($17 < 20$ on $\mathbb{Z}_{27} \times \mathbb{Z}_3$, $23 < 26$ on $\mathbb{Z}_{81} \times \mathbb{Z}_3$; settles `ZMod27ProdZ3FullTailImprovementQuestion`) |
| $\mathbb{Z}_{25} \times \mathbb{Z}_5$ ($p = 5, t = 2$) | $5^{22}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{25} \times \mathbb{Z}_5)$ (**Thm 3.2(i)**; level-1 bound $5^{19}\mathbb{Z}$) | $5^{16}\mathbb{Z} \subseteq S(\mathbb{Z}_{25} \times \mathbb{Z}_5)$ (`zmod25_prod_zmod5_full_tail_sixteen`) | $6$ over Thm 3.2(i) and $3$ over level-1 ($16 < 19 < 22$; settles `ZMod25ProdZ5FullTailImprovementQuestion`) |
| $\mathbb{Z}_{5^t} \times \mathbb{Z}_5$ ($t \ge 2$) | $5^{10 t + 2}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{5^t} \times \mathbb{Z}_5)$ (**Thm 3.2(i)**, $p = 5$) | $5^{10 t - 1}\mathbb{Z} \subseteq S(\mathbb{Z}_{5^t} \times \mathbb{Z}_5)$ (`zmod_pow_prod_zmod_full_tail_five`) | $3$ for all $t \ge 3$ ($29 < 32$ at $t = 3$; sharpened at $t = 2$ to $5^{16}\mathbb{Z}$ above) |
| $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$ (all primes $p \ge 7$, $t \ge 2$) | $p^{2 t p + 2}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{p^t} \times \mathbb{Z}_p)$ (**Thm 3.2(i)**) | $p^{2 t p - p + 5}\mathbb{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_p)$ (`zmod_pow_prod_zmod_full_tail_ge_7`) | $p - 3 \ge 4$, regular & irregular ($26 < 30$ at $p = 7$, $38 < 46$ at $p = 11$, $116 < 150$ at irregular $p = 37$) |
| $\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ (all primes $p \ge 7$, $2 \le s \le t$) | $p^{2 t p^s + 2 s}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s})$ (**Thm 3.3 / Eq. (14)**) | $p^{p^{s - 1}(2 t p - p + 5) + 2(p^{s - 1} - 1)/(p - 1)}\mathbb{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s})$ (`zmod_pow_prod_zmod_pow_full_tail_ge_7`) | $> p^{s - 1} + 2 s$ (below the single-point exponent $2 t p^s$: $184 < 200$ on $\mathbb{Z}_{49}^2$, $420 < 488$ on $\mathbb{Z}_{121}^2$) |
| $\mathbb{Z}_{5^t} \times \mathbb{Z}_{25}$ ($t \ge 2$, $s = 2 \le t$) | $5^{50 t + 4}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{5^t} \times \mathbb{Z}_{25})$ (**Thm 3.3 / Eq. (14)**, $p = 5, s = 2$) | $5^{50 t + 2}\mathbb{Z} \subseteq S(\mathbb{Z}_{5^t} \times \mathbb{Z}_{25})$ (`zmod_pow_prod_zmod25_full_tail_five`) | $2$ ($102 < 104$ on $\mathbb{Z}_{25}^2$, $152 < 154$ at $t = 3$) |
| $\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n - 1}$ ($p \ge 7, t \ge 2, n \ge 3$) | $p^{2 t p^{n - 1} + e_{\mathrm{sub}}}\mathbb{Z}$ (**Eq. (22)**, including with `VandiverBernoulliGroupDeterminants` bounds on $e_{\mathrm{sub}}$) | $p^{p^{n - 2}(2 t p - p + 5) + 2(p^{n - 2} - 1)/(p - 1)}\mathbb{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n - 1})$ (`zmod_pow_prod_elemAbelian_full_tail_ge_7`) | $> p^{n - 2} + e_{\mathrm{sub}}$ for every $e_{\mathrm{sub}} \ge 0$ |
| $\mathbb{Z}_{5^t} \times \mathbb{Z}_5^{n - 1}$ ($t \ge 2, n \ge 3$) | $5^{10 t \cdot 5^{n - 2} + e(\mathbb{Z}_5^{n - 1})}\mathbb{Z}$ (**Eq. (22)**; $e(\mathbb{Z}_5^2) = 8$ at $n = 3$ by Thm 2.1(i), $e(\mathbb{Z}_5^{n - 1}) \ge 5^{n - 2} + 2 \cdot 5^{n - 3} + 3$ for $n \ge 4$ by Thm 2.1(ii)) | $5^{10 t \cdot 5^{n - 2} + 2(5^{n - 2} - 1)/4}\mathbb{Z} \subseteq S(\mathbb{Z}_{5^t} \times \mathbb{Z}_5^{n - 1})$ (`zmod_pow_prod_elemAbelian_full_tail_five`) | $6$ at $n = 3$; $(5^{n - 2} + 1)/2 + 2 \cdot 5^{n - 3} + 3 \ge 26$ for $n \ge 4$ |

## Module Architecture

1. **`CyclicPowerExtensionTransfer.lean`** — *Index-$p$ Cyclic-Power Extension Transfer*:
   - Defines the coset bijection `cyclicPowerStepEquiv` between $(G_0 \times \mathbb{Z}_{p^r}) \times \mathbb{Z}_p$
     and $G_0 \times \mathbb{Z}_{p^{r + 1}}$ and the lifted transfer family `cyclicPowerStepVec`.
   - Proves carry cancellation on all off-diagonal coset differences (`cyclicPowerStepVec_sub_equiv`),
     showing via `Matrix.det_reindex_self` that the group matrix on $G_0 \times \mathbb{Z}_{p^{r + 1}}$
     is permutation-similar to the direct-product transfer matrix (`groupDet_cyclicPowerStepVec_eq`:
     $\Theta(w_k) = k p^2 \Theta(v_1)^p$, with `sum_cyclicPowerStepVec_one` preserving augmentation
     matching at $k = 1$).
   - Iterates to prove `exists_augmentation_matched_witness_prod_zmod_pow` and
     `full_tail_prod_zmod_pow_of_witness`: any augmentation-matched witness on $G_0 \times \mathbb{Z}_p$
     with determinant $p^{e_1}$ induces
     $p^{p^{s - 1} e_1 + 2(p^{s - 1} - 1)/(p - 1)} \mathbb{Z} \subseteq S(G_0 \times \mathbb{Z}_{p^s})$
     for every $s \ge 2$.

2. **`MixedQuotientFourierReduction.lean`** — *Level-1 Quotient-Pullback Fourier Reduction
   $\mathbb{Z}_{p^t} \times \mathbb{Z}_p \to \mathbb{Z}_p \times \mathbb{Z}_p$*:
   - Proves characteristic-zero character-product diagonalization `groupDet_prod_zmod_eq_prod_fourier`
     on $\mathbb{Z}_N \times \mathbb{Z}_M$ for arbitrary positive $N, M$.
   - Defines `mixedPullbackVec p t F` representing $(1 - X) + \pi^*(F)$ on
     $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$ and `mixedCompanionRank2Vec p t F` representing
     $(1 - X) + p^{t - 1} F$ on $\mathbb{Z}_p \times \mathbb{Z}_p$, proving augmentation
     preservation (`sum_mixedPullbackVec`, `sum_mixedCompanionRank2Vec`) and the block-Fourier
     determinant reduction `groupDet_mixedPullbackVec_eq`:
     $\Theta(\mathrm{mixedPullbackVec}\ p\ t\ F) = p^{(t - 1)p} \Theta(\mathrm{mixedCompanionRank2Vec}\ p\ t\ F)$.

3. **`FrobeniusGroupRingLinearization.lean`** — *Level-1 Frobenius Slope Linearization and Pointwise
   Lucas-Absorption Realization ($p \ge 5$)*:
   - Formalizes the group ring `CycGroupRing p` ($\mathbb{Z}[\mathbb{Z}_p]$) and proves the
     group-ring Frobenius binomial expansion `CycGroupRing.frobenius_pow_iter` and $p^{t - 1}$-linearization
     `CycGroupRing.linearize_pow_exp`: for $w_0 = 1 + p d_0$, $w_0^{p^{t - 1}} = 1 + p^{t - 1}(w_0 - 1) + p^t r_t(d_0)$.
   - Constructs the single-generator norm-$1$, augmentation-$1$ unit `baseSlopeUnit`
     ($g_0 = (1 + X)^{p - 1} - q_p(2) \sum_{j = 0}^{p - 1} X^j \in \mathbb{Z}[\mathbb{Z}_p]$ with
     $q_p(2) = (2^{p - 1} - 1)/p$, proving `cycAug_baseSlopeUnit` and `prod_cycEval_baseSlopeUnit`)
     and its Witt quotient `baseSlopeDeriv`, avoiding dependence on the irregular Bernoulli index
     $r_p$ for all primes $p \ge 5$.
   - Proves `exists_frobenius_slope_family`, `exists_mixed_zmod5_vec`, and `exists_mixed_zmod_ge7_vec`.

4. **`LevelTwoCyclotomicTelescoping.lean`** — *Level-$s$ Quotient Pullback and Universal Two-Level
   Cyclotomic Fourier Telescoping on $\mathbb{Z}_{p^2} \times \mathbb{Z}_p$*:
   - Constructs functorial ring homomorphisms `CycGroupRing.evalRingHom`,
     `CycGroupRing.mapAddMonoidHom`, `projLevel2RingHom p : CycGroupRing (p^2) →+* CycGroupRing p`,
     and Galois endomorphisms `CycGroupRing.galoisConj`.
   - Generalizes `MixedQuotientFourierReduction.lean` to arbitrary intermediate quotient levels
     $1 \le s \le t$ (`mixedLevelPullbackVec`, `mixedLevelCompanionVec`, `sum_mixedLevelPullbackVec`,
     `groupDet_mixedLevelPullbackVec_eq`:
     $\Theta(\mathrm{mixedLevelPullbackVec}\ p\ t\ s\ F) = p^{(t - s)p} \Theta(\mathrm{mixedLevelCompanionVec}\ p\ t\ s\ F)$).
   - Proves the universal two-level Fourier telescoping formula `fourier_twoLevelNumerator` and
     augmentation identity `sum_twoLevelNumerator` on $\mathbb{Z}_{p^2} \times \mathbb{Z}_p$ for
     `twoLevelNumerator p U Q₁ Q₂` under the per-$b$ coefficient-sum condition
     $\forall b \in \mathbb{Z}_p,\ \sum_{z \in \mathbb{Z}_p} (Q_1\,b).\mathrm{fn}\,z = 0$, decoupling
     the order-$p^2$ character strata $\{\alpha \not\equiv 0 \pmod p\}$ (`Q₂`), the intermediate
     order-$p$ horizontal strata $\{(p c, \beta) : c \ne 0\}$ (`Q₁`, with exact cancellation of
     $\pi_{p^2 \to p}(Q_2)$), and the vertical stratum $\{(0, \beta)\}$ (`U`).

5. **`PrimeThreeAndZMod25Telescoping.lean`** — *Prime-$3$ All-$t$ Level-2 Frobenius Linearization
   and $\mathbb{Z}_{25} \times \mathbb{Z}_5$ Two-Level Cyclotomic Telescoping*:
   - **Prime $3$ ($t \ge 3$)**: Defines the level-2 cyclotomic circular unit
     $G_9 = 1 + X^3 - X^4 + X^5 - X^6 + X^7 - X^8 \in \mathbb{Z}[\mathbb{Z}_9]$ (`baseUnit9`),
     proving $\pi_{9 \to 3}(G_9) = 1$ (`projLevel2RingHom_baseUnit9`),
     $\prod_{u \in (\mathbb{Z}/9\mathbb{Z})^\times} \sigma_u(G_9) = 1$ in $\mathbb{Z}[\mathbb{Z}_9]$
     (`prod_galoisConj_baseUnit9_eq_one`, `prod_evalRingHom_baseUnit9_eq_one`), and the exact cube
     linearization $G_9^3 = 1 + 3 \cdot \mathrm{baseDeriv9}$ (`baseUnit9_cubed_eq`). Bridges
     `CycGroupRing 9` to `AddMonoidAlgebra ℤ (ZMod 9)` and applies
     `TruthMines.Core.GroupTheory.addMonoidAlgebra_frobenius_pow_iter` ($3^{t - 3}$-Frobenius linearization) to
     $G_9^{3 b \cdot 3^{t - 3}} = 1 + 3^{t - 2} d_{t, b}$ with $\pi_{9 \to 3}(d_{t, b}) = 0$,
     proving `exists_mixed_zmod3_vec` ($\sum v = 3^t k$ and $\Theta(v) = 3^{6 t - 1} k$ on
     $\mathbb{Z}_{3^t} \times \mathbb{Z}_3$ for all $t \ge 3$ and $k \in \mathbb{Z}$).
   - **$\mathbb{Z}_{25} \times \mathbb{Z}_5$**: Combines the level-1 symmetric unit
     $w_1 = [3, 1, -2, -2, 1] \in \mathbb{Z}[\mathbb{Z}_5]$ (`w1Sym5`) with real level-2 circular
     units $X^s(1 + X + \dots + X^{a - 1}) \in \mathbb{Z}[\mathbb{Z}_{25}]$ and their explicit
     cyclotomic inverses (`vPos25`, `vInv25`) inside `twoLevelNumerator 5`, proving exact mod-$25$
     divisibility across all $125$ group elements (`twoLevelNumerator_z25z5_dvd`) via structural
     pure-`Nat` fuel reduction (`0 native_decide`) and establishing
     `exists_zmod25_prod_zmod5_telescoping_vec` ($\sum v = 125 k$ and $\Theta(v) = 5^{16} k$).

6. **`MixedAbelianFullTailBounds.lean`** — *Sub-Mossinghoff–Pinner Full-Tail Theorems*:
   - Rank-$2$ mixed bounds: `zmod_pow_prod_zmod_full_tail_three`, `zmod27_prod_zmod3_full_tail`,
     `zmod25_prod_zmod5_full_tail_sixteen`, `zmod_pow_prod_zmod_full_tail_five`,
     `exists_zmod_pow_prod_zmod_witness_five`, `zmod_pow_prod_zmod_full_tail_ge_7`, and
     `exists_zmod_pow_prod_zmod_witness_ge_7`.
   - Two-factor $\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ ($p \ge 5,\ 2 \le s \le t$) bounds:
     `zmod_pow_prod_zmod_pow_full_tail_ge_7`, `twoFactorExponent_ge7_lt_mossinghoffPinner`, and
     `zmod_pow_prod_zmod25_full_tail_five`.
   - Higher-rank $\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n - 1}$ ($p \ge 5,\ n \ge 3$) bounds:
     `zmodPowProdElemAbelianSplitAddEquiv`, `zmod_pow_prod_elemAbelian_full_tail_ge_7`,
     `mixedElemAbelianGe7Exponent_lt_eq22`, `zmod_pow_prod_elemAbelian_full_tail_five`,
     `elemAbelian5FullTailFloor`, `mixedElemAbelian5Exponent_n3_lt_eq22`,
     `mixedElemAbelian5Exponent_ge4_lt_eq22`, and `mixedElemAbelian5Exponent_lt_eq22`.

7. **`Statement.lean` / `Solution.lean`** — *Public `Claim.*` Specifications and Proofs*:
   - Exposes all 11 public `Claim.*` specifications and kernel-checked proofs, including
     `Claim.zmod25ProdZ5FullTailImprovementQuestion` ($e = 16 < 19$),
     `Claim.zmod27ProdZ3FullTailImprovementQuestion` ($e = 17 < 20$), and the nine parametric
     full-tail theorems above.
   - Remaining open threshold directions outside the formalized claims: linear-slope full-tail
     exponents, $e < 16$ for $\mathbb{Z}_{25} \times \mathbb{Z}_5$ (externally, Mossinghoff–Pinner
     Theorem 3.2(ii), proved under $t \ge 2$ for $p \ge 5$ and $t \ge 3$ for $p = 3$ and not
     formalized here, shows $5^{13} \notin S_0(\mathbb{Z}_{25} \times \mathbb{Z}_5)$, so $e \ge 14$),
     and $e < 17$ for $\mathbb{Z}_{27} \times \mathbb{Z}_3$ (externally, Theorem 3.2(ii) at
     $p = 3, t = 3$ shows $3^{12} \notin S_0(\mathbb{Z}_{27} \times \mathbb{Z}_3)$, so $e \ge 13$).

## Verification

```bash
lake build TruthMines.Results.MixedAbelianGroupDeterminants.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/MixedAbelianGroupDeterminants/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers
```
