# Multi-Center Hermite–Padé Determinant Barriers and `EffectiveSubspace` Local-Product Identities

## Overview

In the single-center Pasten–Stewart–Yu Hermite–Padé determinant method for the `abc` inequality over number fields (`TruthMines.NumberFieldSubexponentialAbc`; `TruthMines.AbcSingleCenterPadeBarrier`), a square elimination determinant expands around a single approximation center (controlling one cusp at a time via `S`-unit shifts) and hits an unconditional $\Omega(W / \log W)$ saddle-point barrier between the $1/(m+1)$ simplex volume factor and the exponential Taylor-cone row budget. A natural question—connecting `abc` determinant methods to Levent Alpöge's open effective Diophantine approximation frontier (`EffectiveSubspace.lean` and `EffectiveRoth.lean`, December 7, 2026)—is whether evaluating Hasse–Schmidt Taylor-cone jets simultaneously across $k$ distinct centers (such as Möbius images of the three projective cusps $\{0, 1, \infty\}$) inside a single shared base row space `rowA : ιA → Grid → K` can pool valuation gains across all $k$ centers while sharing the base row budget `#ιA`, thereby escaping the sub-exponential $W / \log W$ barrier.

This package proves unconditionally in pure-kernel Lean 4 that **Chinese-Remainder jet divisibility (`multicenter_coprime_jet_dvd`) blocks multi-center row sharing across every specified $k$-center Hermite–Padé determinant family** satisfying the Hasse–Schmidt Taylor-cone span, `1`-separated center proximity, and Product-Formula adelic determinant balance hypotheses below:

1. **Characteristic-Free Multi-Center Hasse–Schmidt Jet Independence and Additive Exponential Row Budget (`MultiCenterHasseRowBudget.lean`)**:
   - `pow_X_sub_C_dvd_iff_hasseDeriv_eval_eq_zero` & `multicenter_coprime_jet_dvd`: Over any commutative ring `R`, `(X - C z₀) ^ M ∣ P` iff all Hasse–Schmidt derivatives `(P.hasseDeriv r).eval z₀` vanish for `r < M`; over any field `K`, pairwise distinct centers `z : Fin k → K` (`Function.Injective z`) satisfy `(∏ j : Fin k, (X - C (z j)) ^ (M j)) ∣ P` and `P ≠ 0 → ∑ j : Fin k, M j ≤ P.natDegree`.
   - `multicenter_hasseJet_linearIndependent`, `multicenter_taylorCone_rows_linearIndependent`, & `multicenter_rowSpan_card_ge_sum_cones`: On the multi-center monomial grid `MCGrid k m q = Fin (k * (m + 1)) × (Fin m → Fin (paramD m q))` (`1 ≤ q`), all multi-center Taylor-cone jet rows `(j, p) ↦ mcJetRow k m q (z j) p` (`p ∈ minimalTaylorCone m q (Bset j)`) are `K`-linearly independent (characteristic-free). Consequently, any base row family `rowA : ιA → Grid → K` spanning those jet rows along any grid embedding `emb : MCGrid k m q → Grid` satisfies
     $$\sum_{j \in \mathrm{Fin}\, k} \#\mathrm{minimalTaylorCone}(m, q, B_j) \le \#\iota_A.$$
   - `minimalTaylorCone_card_ge` & `multicenter_rowReduction_additive_row_budget`: Under `1 ≤ m`, `2 ≤ q`, `(Bset j).card = N₁ ≥ 1`, and `∀ β ∈ Bset j, ∑ i, β i < paramD m q`, each center cone satisfies `#minimalTaylorCone(m, q, B_j) ≥ (α_j / 4) \exp(\alpha_j m / 3) N_1` where `\alpha_j = avgValuationGain m q (Bset j) ∈ (0, 1]`, yielding the unconditional **additive** row-ratio lower bound
     $$\sum_{j \in \mathrm{Fin}\, k} \frac{\alpha_j}{4} \exp\!\left(\frac{\alpha_j m}{3}\right) \le \frac{\#\iota_A}{N_1}.$$

2. **Three-Cusp / `1`-Separated Adelic Gain Partition, Global Product-Formula Determinant Balance, and Unconditional $W / \log W$ Saddle-Point Obstruction (`MultiCenterPadeDeterminantObstruction.lean`)**:
   - `moebiusThreeCusps_injective`, `threeCusp_local_gain_partition_nonarch`, & `separated_centers_adelic_gain_partition`: Injective Möbius images of `{0, 1, ∞}` in `K`, exact non-archimedean local gain disjointness `g_0 + g_1 + g_∞ = max(max(g_0, g_1), g_∞)` on `K \ {0, 1}`, and the general `1`-separated adelic gain partition `(∀ j, 0 ≤ G j) ∧ ∑ j : Fin k, G j ≤ G_tot` over any number field `K` whenever distinct centers satisfy `1 ≤ v(z_i - z_j)` at active finite places `v ∈ S_fin` (with `g_fin_c j v` supported on `v(z_tilde - z_j) < 1`) and `1 ≤ w(z_i - z_j)` at infinite places `w` (with `g_arch_c j w` supported on `w(z_tilde - z_j) < 1/2`).
   - `det_reducedMultiCenterSubmatrix_eq`, `multiCenter_finitePlace_det_le_outside`, `multiCenter_finitePlace_det_le_active`, & `multiCenter_adelic_determinant_balance`: Explicit square Hermite–Padé elimination matrix `multiCenterSubmatrix` on `MultiCenterRow ιA Bset = ιA ⊕ (Fin k × Fin N₁)` over any number field `K` (`2 ≤ m`, `2 ≤ q`, `1 ≤ N₁`), unipotent Hasse–Schmidt row reduction preserving `.det`, ultrametric finite-place valuation decay `exp(-D N₁ ∑_j α_j g_{j,v})` at active places `v ∈ S_fin`, and the global Number Field Product Formula determinant balance for any non-singular `Δ = (multiCenterSubmatrix ...).det ≠ 0`:
     $$\sum_{j \in \mathrm{Fin}\, k} \alpha_j G_j \le \frac{[K : \mathbb{Q}] \log C_{\mathrm{arch}}}{D N_1} + \frac{k \cdot \mathrm{logHeight}(\Psi)}{D}.$$
   - `multiCenter_certifiedUpperBound_obstruction` & `multiCenter_pade_family_saddle_point_obstruction`: Discharging **both** the gain partition inequality and the additive exponential row-budget inequality via the proved theorems above (under `1 ≤ k`, `1 ≤ m`, `2 ≤ q`, `1 ≤ N₁`, `16 ≤ W`, `0 < c₀`), every such $k$-center Hermite–Padé family satisfies
     $$\min\!\left(\frac{1}{6},\, \frac{c_0}{4}\right) \frac{W}{\log W} \le \frac{\frac{W}{m + 1} + c_0 \frac{\#\iota_A}{N_1}}{\alpha_{j_{\max}}}$$
     and, whenever `W ≤ t + G_tot` and `(t + G_tot) / (m + 1) + c₀ * (#ιA / N₁) ≤ ∑ j, α_j * G_j`,
     $$\min\!\left(\frac{1}{6},\, \frac{c_0}{4}\right) \frac{W}{\log W} \le G_{\mathrm{tot}}.$$

3. **Exact `EffectiveSubspace` Local-Product Identities and Single-Point Galois Jet Barrier (`SubspaceLocalProductAndGaloisJetBarrier.lean`)**:
   - Formalizes Alpöge's `EffectiveSubspaceStatement` (`EffectiveSubspace.lean`) and `EffectiveRothStatement` (`EffectiveRoth.lean`) verbatim, together with the exact Mathlib height bridge `affineHeight_eq_logHeight_div`.
   - `threeCusp_subspace_nonarch_local_product_and_gain_eq`: At every finite place `v` of `K` and every `z ∈ K \ {0, 1}`, the adaptive `{0, 1, ∞}` frame `threeCuspFiniteFrame z v` on `threeCuspForms = ![![1, 0], ![0, 1], ![1, -1]]` selects a `K`-linearly independent pair whose normalized local Subspace product equals `min (v z) (min (v (z - 1)) ((v z)⁻¹))`, and whose negative logarithm equals the exact `{0, 1, ∞}` cusp proximity gain sum `max 0 (-log (v z)) + max 0 (-log (v (z - 1))) + max 0 (-log (v z⁻¹))`.
   - `baseField_subspace_rational_exponent_collapse` & `baseField_subspace_roth_form_leftHandSide_collapse`: Diagonally embedding coprime rationals `x_K = ![(p : K), (q : K)]` (`0 < q`, `Nat.Coprime p.natAbs q`) into `K` preserves `affineHeight x_K = log max(|p|, q)` while evaluating `rothBaseForms α` (`α ∈ K`) with `T = ∅` and `rothBaseFrame w₀` yields the exact closed-form `leftHandSide` product `(min(|p|, q) / max(|p|, q)) ^ ([K : ℚ] - w₀.mult) * ((q / max(|p|, q)) ^ 2 * w₀(p / q - α)) ^ w₀.mult` (requiring `c₀ ^ ([K : ℚ] + 1) * w₀(p / q - α) ≤ max(|p|, q) ^ (-[K : ℚ] * (2 + 1 / (n + 1)))` when `w₀.mult = 1` and `c₀ * max(|p|, q) ≤ min(|p|, q)`).
   - `galois_irreducible_pow_dvd_of_rootMultiplicity` & `single_point_galois_jet_exponent_barrier`: For irreducible `f ∈ ℚ[X]` with real root `α ∈ ℝ` and any `G ∈ ℤ[X]` of degree `≤ D_rem` vanishing at `α` to multiplicity `≥ M_rem ≥ 1` with `G(p / q) ≠ 0` (`1 ≤ q`), Galois divisibility `f ^ M_rem ∣ G.map (Int.castRingHom ℚ)` forces `f.natDegree * M_rem ≤ D_rem`, `(f.natDegree : ℝ) ≤ D_rem / M_rem`, and `q ^ (-D_rem) ≤ |G(p / q)|`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `MultiCenterHasseRowBudget.lean` | Hasse–Schmidt Taylor jet vanishing, `multicenter_coprime_jet_dvd`, characteristic-free multi-center Taylor-cone row independence, and `multicenter_rowReduction_additive_row_budget` |
| `MultiCenterPadeDeterminantObstruction.lean` | `{0, 1, ∞}` and `1`-separated adelic gain partition, unipotent multi-center determinant reduction, `multiCenter_adelic_determinant_balance`, and `multiCenter_pade_family_saddle_point_obstruction` |
| `SubspaceLocalProductAndGaloisJetBarrier.lean` | Verbatim `EffectiveSubspaceStatement` & `EffectiveRothStatement`, `{0, 1, ∞}` local-product/gain identity, base-field rational `leftHandSide` identity, and `single_point_galois_jet_exponent_barrier` |
| `Questions.lean` | 4 settled `@[open_question]` structural theorems and 2 open Alpöge frontier statements (`AlpogeEffectiveSubspaceQuestion`, `AlpogeEffectiveRothThresholdQuestion`) |

## Primary References

- Levent Alpöge, *41 Lean 4 formal problem statements* (`EffectiveSubspace.lean`, `EffectiveRoth.lean`), released December 7, 2026:
  - Dataset: `https://huggingface.co/datasets/nielsr/alpoge-lean-statements`
  - Compiled statements: `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf`
  - Structural analysis note: `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf`
- Hector Pasten, *Subexponential bounds in the abc conjecture via Hermite–Padé approximations* (December 2026), `arXiv:2612.02284`.
- Merged Truth Mines packages `TruthMines.NumberFieldSubexponentialAbc` and `TruthMines.AbcSingleCenterPadeBarrier`.
