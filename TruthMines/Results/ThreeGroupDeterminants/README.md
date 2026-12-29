# Sub-Transfer Full-Tail Determinant Bounds for Elementary and Mixed `3`-Groups

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) directly improving four full-tail upper bounds on
integer group determinant sets $S(G)$ of elementary and non-elementary abelian $3$-groups from:

- **Michael J. Mossinghoff and Christopher Pinner**, *The integer group determinants for
  $\mathbb{Z}_p^n$*, `arXiv:2609.21224v1` (September 18, 2026), `https://arxiv.org/abs/2609.21224`
  (complementing their complete order-$27$ classification in *The integer group determinants for
  the abelian groups of order 27*, `arXiv:2611.32806v1`, November 24, 2026).

## Main Results & Comparison with `arXiv:2609.21224v1`

Let `groupDetSet G` denote the set $S(G) = \{\det(v(g - h))_{g, h \in G} : v \in \mathbb{Z}^G\}$
of genuine integer group determinants of a finite additive group $G$ (which satisfies
$S(G) \subseteq S_0(G)$, so every full-tail inclusion $3^e \mathbb{Z} \subseteq S(G)$ also holds
for $S_0(G)$).

| Group $G$ | Prior bound (`arXiv:2609.21224v1`) | New bound (`TruthMines.Results.ThreeGroupDeterminants`) | Exponent gain |
| :--- | :--- | :--- | :--- |
| $\mathbb{Z}_3^n$ ($n \ge 4$) | $3^{3^n - 7}\mathbb{Z} \subseteq S_0(\mathbb{Z}_3^n)$ (Thm 5.1(iii) + Thm 2.3) | $3^{22 \cdot 3^{n - 3} - 1}\mathbb{Z} \subseteq S(\mathbb{Z}_3^n)$ (`higher_rank_full_tail_prime_3`) | $5 \cdot 3^{n - 3} - 6 \ge 9$ ($65 < 74$ at $n = 4$, $197 < 236$ at $n = 5$) |
| $\mathbb{Z}_9 \times \mathbb{Z}_3^{n - 1}$ ($n \ge 3$) | $3^{5 \cdot 3^{n - 1} - 3}\mathbb{Z} \subseteq S_0(\mathbb{Z}_9 \times \mathbb{Z}_3^{n - 1})$ (**Thm 3.2(iv) / Eq. (13)**) | $3^{13 \cdot 3^{n - 2} - 1}\mathbb{Z} \subseteq S(\mathbb{Z}_9 \times \mathbb{Z}_3^{n - 1})$ (`zmod9_prod_elemAbelian3_full_tail`) | $2 \cdot 3^{n - 2} - 2 \ge 4$ ($38 < 42$ at $n = 3$, $116 < 132$ at $n = 4$) |
| $\mathbb{Z}_9 \times \mathbb{Z}_9$ | $3^{40}\mathbb{Z} \subseteq S_0(\mathbb{Z}_9 \times \mathbb{Z}_9)$ (**Thm 3.3 / Eq. (14)**, $p = 3, s = t = 2$) | $3^{38}\mathbb{Z} \subseteq S(\mathbb{Z}_9 \times \mathbb{Z}_9)$ (`zmod9_sq_full_tail`) | $2$ ($38 < 40$) |
| $(\mathbb{Z}_9 \times \mathbb{Z}_9) \times \mathbb{Z}_3^m$ ($m \ge 0$) | $3^{81 \cdot 3^m - 41}\mathbb{Z} \subseteq S_0((\mathbb{Z}_9 \times \mathbb{Z}_9) \times \mathbb{Z}_3^m)$ (Eq. (14) + Thm 2.3) | $3^{39 \cdot 3^m - 1}\mathbb{Z} \subseteq S((\mathbb{Z}_9 \times \mathbb{Z}_9) \times \mathbb{Z}_3^m)$ (`zmod9_sq_prod_elemAbelian3_full_tail`) | $42 \cdot 3^m - 40 \ge 2$ ($116 < 202$ at $m = 1$, $350 < 688$ at $m = 2$) |

## Module Architecture

1. **`Cyclotomic9Fourier.lean`** — *Pure-Kernel $\mathbb{Z}[\zeta_9]$ Fourier Diagonalization and
   Arbitrary-Base Augmentation-Matched Inductive Transfer*:
   - Constructs the rank-$6$ cyclotomic ring `Cyc9` ($\mathbb{Z}[\zeta_9] \cong \mathbb{Z}[\zeta]/(\zeta^6 + \zeta^3 + 1)$)
     with its verified `CommRing` instance and proves `groupDet_eq_prod_fourier_cyc9`,
     specializing to `groupDet_z3Cube_eq_prod_fourier` on `ElemAbelianGroup 3 3`,
     `groupDet_z9Z3_eq_prod_fourier` on `ZMod 9 × ZMod 3`, and
     `groupDet_z9Sq_eq_prod_fourier` on `ZMod 9 × ZMod 9`.
   - Generalizes `TruthMines.Results.VandiverBernoulliGroupDeterminants.AugmentationMatchedTransfer` from
     $C_p^2$ bases to any finite `AddGroup G₀` admitting an augmentation-matched witness
     $\sum_{g \in G_0} v_0(g) = |G_0|$ with $\Theta_{G_0}(v_0) = p^{e_0}$, proving
     `exists_augmentation_matched_witness_prod_elemAbelian` and
     `full_tail_prod_elemAbelian_of_witness` ($p^{p^m e_0 + 2(p^m - 1)/(p - 1)} \mathbb{Z} \subseteq S(G_0 \times C_p^m)$
     for every odd prime $p$ and every $m \ge 1$).

2. **`WitnessesAndQuotientPullback.lean`** — *Augmentation-Matched Base Witnesses and
   $\mathbb{Z}_9 \times \mathbb{Z}_9$ Quotient-Pullback Family*:
   - `witnessZ3Cube : ElemAbelianGroup 3 3 → ℤ`: proves `sum_witnessZ3Cube` ($\sum v = 27$) and
     `groupDet_witnessZ3Cube` ($\Theta(v) = 3^{21}$).
   - `witnessZ9Z3 : ZMod 9 × ZMod 3 → ℤ`: proves `sum_witnessZ9Z3` ($\sum v = 27$) and
     `groupDet_witnessZ9Z3` ($\Theta(v) = 3^{12}$).
   - `witnessZ9Sq (k : ℤ) : ZMod 9 × ZMod 9 → ℤ`: realizes the $y \mapsto 3y$ quotient-pullback
     family $A_2(x, y^3) + \Sigma_9(x)\Phi_9(y)(1 - y + k \Phi_3(y))$, proving
     `sum_witnessZ9Sq_one` ($\sum v_1 = 81$), `groupDet_witnessZ9Sq_one` ($\Theta(v_1) = 3^{38}$),
     and `groupDet_witnessZ9Sq` ($\Theta(v_k) = 3^{38} k$ for every $k \in \mathbb{Z}$).

3. **`HigherRankThreeGroupBounds.lean`** — *Sub-Transfer Full-Tail Theorems and Strict Exponent
   Comparisons*:
   - Proves `higherRankTransferExponent_three` ($\mathrm{higherRankTransferExponent}\ 3\ e_0\ m = (e_0 + 1) \cdot 3^m - 1$),
     `higher_rank_full_tail_prime_3`, `elemAbelian3Exponent_lt_mossinghoffPinner`,
     `zmod9_prod_elemAbelian3_full_tail`, `zmod9ElemAbelian3Exponent_lt_mossinghoffPinner`,
     `zmod9_sq_full_tail`, `zmod9_sq_prod_elemAbelian3_full_tail`, and
     `zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner`.

4. **`Statement.lean` / `Solution.lean`** — *Public `Claim.*` Specifications and Proofs*:
   - Exposes the 7 public `Claim.*` specifications and kernel-checked proofs
     (`Claim.higher_rank_full_tail_prime_3`, `Claim.elemAbelian3Exponent_lt_mossinghoffPinner`,
     `Claim.zmod9_prod_elemAbelian3_full_tail`, `Claim.zmod9ElemAbelian3Exponent_lt_mossinghoffPinner`,
     `Claim.zmod9_sq_full_tail`, `Claim.zmod9_sq_prod_elemAbelian3_full_tail`, and
     `Claim.zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner`).
   - Remaining open full-tail threshold gaps below these bounds: $e(\mathbb{Z}_3^4) < 65$ vs. lower
     bound $56$, $e(\mathbb{Z}_9 \times \mathbb{Z}_3^2) < 38$ vs. lower bound $27$, and
     $e(\mathbb{Z}_9 \times \mathbb{Z}_9) < 38$ vs. lower bound $21$.

## Verification

```bash
LEAN_NUM_THREADS=4 lake build TruthMines.Results.ThreeGroupDeterminants.Solution
python3 -E -B tools/verify_lean.py --compiled TruthMines/Results/ThreeGroupDeterminants/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers
```
