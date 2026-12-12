# Multi-Center Hermite–Padé Determinant Estimates, Grid-Restriction Rank Analysis, and `EffectiveSubspace` Local-Product Identities

## Overview

In the single-center Pasten–Stewart–Yu Hermite–Padé determinant method for the `abc` inequality over number fields (`TruthMines.NumberFieldSubexponentialAbc`; `TruthMines.AbcSingleCenterPadeBarrier`), a square elimination determinant expands around a single approximation center (controlling one cusp at a time via `S`-unit shifts) and faces an $\Omega(W / \log W)$ trade-off between the $1/(m+1)$ simplex volume factor and the exponential Taylor-cone row budget. Connecting `abc` determinant methods to Levent Alpöge's open effective Diophantine approximation frontier (`EffectiveSubspace.lean` and `EffectiveRoth.lean`, December 7, 2026), this package analyzes multi-center Hasse–Schmidt Taylor-cone row reduction across $k$ distinct centers (such as Möbius images of `{0, 1, ∞}`) inside a shared base row space `rowA`:

1. **Full-Grid (`MCGrid`) Multi-Center Hasse–Schmidt Jet Independence and Additive Exponential Row Budget (`MultiCenterHasseRowBudget.lean`)**:
   - `pow_X_sub_C_dvd_iff_hasseDeriv_eval_eq_zero` & `multicenter_coprime_jet_dvd`: Over any commutative ring `R`, `(X - C z₀) ^ M ∣ P` iff all Hasse–Schmidt derivatives `(P.hasseDeriv r).eval z₀` vanish for `r < M`; over any field `K`, pairwise distinct centers `z : Fin k → K` (`Function.Injective z`) satisfy `(∏ j : Fin k, (X - C (z j)) ^ (M j)) ∣ P` and `P ≠ 0 → ∑ j : Fin k, M j ≤ P.natDegree`.
   - `multicenter_hasseJet_linearIndependent`, `multicenter_taylorCone_rows_linearIndependent`, & `multicenter_rowSpan_card_ge_sum_cones`: Unconditionally on the full multi-center monomial grid `MCGrid k m q = Fin (k * (m + 1)) × (Fin m → Fin (paramD m q))` (`1 ≤ q`), all multi-center Taylor-cone jet rows `(j, p) ↦ mcJetRow k m q (z j) p` (`p ∈ minimalTaylorCone m q (Bset j)`) are `K`-linearly independent (characteristic-free). Any base row family `rowA : ιA → Grid → K` spanning those jet rows on the full grid along `emb : MCGrid k m q → Grid` satisfies
     $$\sum_{j \in \mathrm{Fin}\, k} \#\mathrm{minimalTaylorCone}(m, q, B_j) \le \#\iota_A.$$
   - `zeroOrderTaylorCone_card_ge`, `minimalTaylorCone_card_ge`, & `multicenter_rowReduction_additive_row_budget`: Under `1 ≤ m`, `2 ≤ q`, `(Bset j).card = N₁ ≥ 1`, and `∀ β ∈ Bset j, ∑ i, β i < paramD m q`, already the order-zero (`r = 0`) slice `zeroOrderTaylorCone(m, q, B_j)` satisfies `#zeroOrderTaylorCone(m, q, B_j) ≥ (α_j / 4) \exp(\alpha_j m / 3) N_1` where `\alpha_j = avgValuationGain m q (Bset j) ∈ (0, 1]`, yielding under full-grid `MCGrid` spanning (`hSpan`) the unconditional additive row-ratio lower bound
     $$\sum_{j \in \mathrm{Fin}\, k} \frac{\alpha_j}{4} \exp\!\left(\frac{\alpha_j m}{3}\right) \le \frac{\#\iota_A}{N_1}.$$

2. **`gridS` vs. `MCGrid` Rank-Drop Witness and Unconditional `gridS` Order-Zero Column-Rank Bounds for Nonzero Centers (`MultiCenterPadeDeterminantObstruction.lean`, `MultiCenterGridSRankAndConditionalObstructions.lean`)**:
   - `gridS_twoCenter_fullCone_rank_drop_witness`: Because `multiCenterSubmatrix` selects columns in `PastenCol m q v_vec` (`gridS m q v_vec`), restricting from `MCGrid k m q` to `gridS m q v_vec` can lower the rank of the full `r ≤ m` Taylor cones. Explicitly, over `ℚ` at `k = m = q = 2`, `v_vec = ![0, 1]`, centers `![1, -1]`, and `Bset _ = {0}`, on every column `s ∈ gridS 2 2 ![0, 1]` the shifted exponent `n = shiftedX 2 2 s` satisfies `2 ≤ n ≤ 6` and the six full-cone rows `(±1, (r, 0))` (`r = 0, 1, 2`) obey
     $$15 R(1,(0,0)) - 7 R(1,(1,0)) + 2 R(1,(2,0)) = 15 R(-1,(0,0)) + 7 R(-1,(1,0)) + 2 R(-1,(2,0)) = (n - 3)(n - 5),$$
     proving `¬ LinearIndependent ℚ` on `PastenCol 2 2 ![0, 1]`. Thus the full `k`-center sum `∑_j #minimalTaylorCone(B_j) ≤ #ιA` requires independent full-grid `MCGrid` spanning.
   - `gridS_zeroOrderCone_single_linearIndependent`, `gridS_zeroOrderCone_pair_linearIndependent`, & `gridS_rowReduction_nonzero_row_budget`: Directly on the actual determinant columns `PastenCol m q v_vec` (`gridS m q v_vec`, `2 ≤ m`, `2 ≤ q`, `∀ i, 2 * |v_vec i| ≤ m * q`), for injective **nonzero** centers `z : Fin k → K` (`∀ j, z j ≠ 0`), the `r = 0` slices `zeroOrderTaylorCone m q (Bset j)` remain unconditionally `K`-linearly independent for every center and jointly across every distinct pair `j₁ ≠ j₂` (using the two consecutive shifted exponents `(n₀, n₀ + 1)` in `gridS = gridV ∪ (gridV + (1, 0))`). Under `gridS`-only spanning (`hSpanGrid`), every center satisfies `(\alpha_j / 4) \exp(\alpha_j m / 3) \le \#\iota_A / N_1` and every distinct pair `j₁ ≠ j₂` satisfies `(\alpha_{j_1} / 4) \exp(\alpha_{j_1} m / 3) + (\alpha_{j_2} / 4) \exp(\alpha_{j_2} m / 3) \le \#\iota_A / N_1`.

3. **Adelic Gain Partition, Finite-Place & Product-Formula Determinant Estimates, Certified Cost Envelopes, and Conditional Saddle-Point Implications (`MultiCenterPadeDeterminantObstruction.lean`, `MultiCenterGridSRankAndConditionalObstructions.lean`)**:
   - `moebiusThreeCusps_injective`, `threeCusp_local_gain_partition_nonarch`, & `separated_centers_adelic_gain_partition`: Unconditional `{0, 1, ∞}` local gain disjointness and `1`-separated adelic gain partition `(∀ j, 0 ≤ G j) ∧ ∑ j : Fin k, G j ≤ G_tot`.
   - `det_reducedMultiCenterSubmatrix_eq`, `multiCenter_finitePlace_det_le_outside`, `multiCenter_finitePlace_det_le_active`, & `multiCenter_adelic_determinant_balance`: Unconditional non-archimedean determinant bounds outside and inside `S_fin` on `gridS m q v_vec`; assuming the archimedean determinant bound `hArchBound` together with `hSpanGrid` and `Δ = (multiCenterSubmatrix ...).det ≠ 0`, the Number Field Product Formula establishes the weighted-gain **upper** bound
     $$\sum_{j \in \mathrm{Fin}\, k} \alpha_j G_j \le \frac{[K : \mathbb{Q}] \log C_{\mathrm{arch}}}{D N_1} + \frac{k \cdot \mathrm{logHeight}(\Psi)}{D}.$$
   - `multiCenter_certifiedUpperBound_obstruction`, `gridS_certifiedUpperBound_obstruction`, `multiCenter_pade_family_saddle_point_obstruction`, & `gridS_pade_family_saddle_point_obstruction`: Unconditional `min(1/6, c₀/4) W / log W` lower bounds on the cost envelope `(W / (m + 1) + c₀ (#ιA / N₁)) / α_{j_max}` (under full-grid `MCGrid` spanning `hSpan`, or on `gridS` under `hSpanGrid` for injective nonzero centers), together with **conditional** fixed-cost implications deriving `min(1/6, c₀/4) W / log W ≤ G_tot` when `W ≤ t + G_tot` (`16 ≤ W`, `0 < c₀`) and the explicit reverse-balance lower-bound hypothesis `hContra : (t + G_tot) / (m + 1) + c₀ * (#ιA / N₁) ≤ ∑ j, α_j * G_j` is assumed.

4. **Exact `EffectiveSubspace` Local-Product Identities and Single-Point Galois Jet Barrier (`SubspaceLocalProductAndGaloisJetBarrier.lean`)**:
   - Formalizes Alpöge's `EffectiveSubspaceStatement` (`EffectiveSubspace.lean`) and `EffectiveRothStatement` (`EffectiveRoth.lean`) verbatim, together with `affineHeight_eq_logHeight_div`.
   - `threeCusp_subspace_nonarch_local_product_and_gain_eq`, `baseField_subspace_rational_exponent_collapse`, `baseField_subspace_roth_form_leftHandSide_collapse`, & `single_point_galois_jet_exponent_barrier`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `MultiCenterHasseRowBudget.lean` | Hasse–Schmidt Taylor jet vanishing, `multicenter_coprime_jet_dvd`, full-grid `MCGrid` Taylor-cone independence, `zeroOrderTaylorCone_card_ge`, and `multicenter_rowReduction_additive_row_budget` |
| `MultiCenterPadeDeterminantObstruction.lean` | `{0, 1, ∞}` and `1`-separated gain partition, unipotent row reduction, unconditional finite-place determinant bounds, and Product-Formula weighted-gain upper bound (`hArchBound`) |
| `MultiCenterGridSRankAndConditionalObstructions.lean` | `gridS` full-cone rank-drop witness (`k = m = q = 2`), unconditional `gridS` `r = 0` column-rank bounds for nonzero centers, certified cost envelopes, and conditional fixed-cost saddle-point implications |
| `SubspaceLocalProductAndGaloisJetBarrier.lean` | Verbatim `EffectiveSubspaceStatement` & `EffectiveRothStatement`, `{0, 1, ∞}` local-product/gain identity, base-field rational `leftHandSide` identity, and `single_point_galois_jet_exponent_barrier` |
| `Questions.lean` | 5 settled `@[open_question]` structural/conditional theorems and 2 open Alpöge frontier statements (`AlpogeEffectiveSubspaceQuestion`, `AlpogeEffectiveRothThresholdQuestion`) |

## Primary References

- Levent Alpöge, *41 Lean 4 formal problem statements* (`EffectiveSubspace.lean`, `EffectiveRoth.lean`), released December 7, 2026:
  - Dataset: `https://huggingface.co/datasets/nielsr/alpoge-lean-statements`
  - Compiled statements: `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf`
  - Structural analysis note: `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf`
- Hector Pasten, *Subexponential bounds in the abc conjecture via Hermite–Padé approximations* (December 2026), `arXiv:2612.02284`.
- Merged Truth Mines packages `TruthMines.NumberFieldSubexponentialAbc` and `TruthMines.AbcSingleCenterPadeBarrier`.
