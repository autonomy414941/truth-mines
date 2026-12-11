import TruthMines.Frontier
import TruthMines.MultiCenterPadeDeterminantBarriers.MultiCenterHasseRowBudget
import TruthMines.MultiCenterPadeDeterminantBarriers.MultiCenterPadeDeterminantObstruction
import TruthMines.MultiCenterPadeDeterminantBarriers.MultiCenterGridSRankAndConditionalObstructions
import TruthMines.MultiCenterPadeDeterminantBarriers.SubspaceLocalProductAndGaloisJetBarrier

/-!
# Named Questions and Frontier for Multi-Center Hermite–Padé Determinant Barriers

This module registers the verified full-grid and `gridS` structural theorems, finite-place and
Product-Formula determinant estimates, and conditional fixed-cost saddle-point implications for
multi-center `{0, 1, ∞}` and `k`-center Hermite–Padé determinant families alongside Alpöge's open
effective Diophantine approximation frontier statements (`EffectiveSubspace.lean` and
`EffectiveRoth.lean`, 2026-12-07):

## Settled Structural Results, Grid-Restriction Analysis & Conditional Implications

1. **`MultiCenterHasseJetIndependenceAndAdditiveRowBudget`**:
   Over any field `K` (`K : Type`, `[Field K]`), Chinese-Remainder jet divisibility
   (`multicenter_coprime_jet_dvd`) makes all multi-center Hasse–Schmidt Taylor-cone jet rows
   `K`-linearly independent on the full monomial grid `MCGrid k m q` across injective centers
   `z : Fin k → K`, forcing any shared base row family `rowA : ιA → Grid → K` spanning all `k`
   center Taylor cones along an embedding `emb : MCGrid k m q → Grid` (`1 ≤ m`, `2 ≤ q`,
   `#(Bset j) = N₁ ≥ 1`, `∀ β ∈ Bset j, ∑ i, β i < paramD m q`) to obey the additive exponential
   row-budget lower bound
   `∑ j : Fin k, (avgValuationGain m q (Bset j) / 4) * exp (avgValuationGain m q (Bset j) * m / 3) ≤ #ιA / N₁`.
2. **`MultiCenterGridSRankDropAndNonzeroColumnRankBound`**:
   Restricting from `MCGrid k m q` to the actual determinant columns `PastenCol m q v_vec`
   (`gridS m q v_vec`) can lower the rank of the full `r ≤ m` Taylor cones: over `ℚ` at
   `k = m = q = 2`, `v_vec = ![0, 1]`, `z = ![1, -1]`, and `Bset _ = {0}`, the six full-cone rows
   `(±1, (r, 0))` (`r = 0, 1, 2`) satisfy
   `15 R(1,0) - 7 R(1,1) + 2 R(1,2) = 15 R(-1,0) + 7 R(-1,1) + 2 R(-1,2) = (n - 3)(n - 5)` on
   `gridS 2 2 ![0, 1]` and are linearly dependent (`gridS_twoCenter_fullCone_rank_drop_witness`).
   Conversely, for injective **nonzero** centers `z : Fin k → K` (`∀ j, z j ≠ 0`) under
   `gridS`-only spanning `hSpanGrid` (`2 ≤ m`, `2 ≤ q`, `1 ≤ N₁`), the `r = 0` slices
   `zeroOrderTaylorCone m q (Bset j)` remain unconditionally linearly independent on `gridS` for
   every center and jointly across every distinct pair `j₁ ≠ j₂`
   (`gridS_rowReduction_nonzero_row_budget`).
3. **`MultiCenterPadeAdelicBalanceAndSaddlePointObstruction`**:
   Over any algebraic number field `K` (`[Field K] [NumberField K]`), combining the unconditional
   `1`-separated adelic gain partition (`separated_centers_adelic_gain_partition`) with the
   full-grid additive exponential row budget (`multicenter_rowReduction_additive_row_budget`) yields
   the **conditional** fixed-cost implication `min (1 / 6) (c₀ / 4) * (W / log W) ≤ G_tot` under
   full-grid `MCGrid` spanning `hSpan`, `W ≤ t + G_tot` (`16 ≤ W`, `0 < c₀`), and the explicit
   reverse-balance lower-bound hypothesis
   `hContra : (t + G_tot) / (m + 1) + c₀ * (#ιA / N₁) ≤ ∑ j, avgValuationGain m q (Bset j) * G j`
   (see also `multiCenter_adelic_determinant_balance` for the Product-Formula weighted-gain upper
   bound under `hArchBound`, and `gridS_pade_family_saddle_point_obstruction` for the `gridS`
   nonzero-center conditional counterpart).
4. **`EffectiveSubspaceThreeCuspAndBaseFieldProductIdentities`**:
   Over any algebraic number field `K`, the adaptive `{0, 1, ∞}` non-archimedean Subspace frame
   `threeCuspFiniteFrame` decomposes `-log` of the local normalized Subspace factor identically into
   the sum of the `{0, 1, ∞}` cusp proximity gains (`threeCusp_subspace_nonarch_local_product_and_gain_eq`),
   while diagonally embedding coprime rationals `![(p : K), (q : K)]` under `rothBaseForms α` yields
   the exact `[K : ℚ]`-scaled closed-form `leftHandSide` product (`baseField_subspace_roth_form_leftHandSide_collapse`).
5. **`SinglePointGaloisJetExponentBarrier`**:
   For any irreducible `f ∈ ℚ[X]` with real root `α ∈ ℝ` and any integer polynomial jet `G ∈ ℤ[X]`
   of degree `≤ D_rem` vanishing at `α` to multiplicity `≥ M_rem ≥ 1` and non-vanishing at `p / q`
   (`1 ≤ q`), Galois divisibility `f ^ M_rem ∣ G.map (Int.castRingHom ℚ)` forces
   `f.natDegree * M_rem ≤ D_rem`, `(f.natDegree : ℝ) ≤ D_rem / M_rem`, and `q ^ (-D_rem) ≤ |G(p / q)|`.

## Open Frontier Questions

* **`AlpogeEffectiveSubspaceQuestion`**: verbatim `EffectiveSubspace.Statement` (`EffectiveSubspace.lean`).
* **`AlpogeEffectiveRothThresholdQuestion`**: verbatim `EffectiveRoth.Statement` (`EffectiveRoth.lean`).
-/

set_option autoImplicit false

namespace TruthMines.MultiCenterPadeDeterminantBarriers

open scoped Classical Finset BigOperators NumberField Matrix Polynomial
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Settled questions -/

/-- **Full-Grid (`MCGrid`) Additive Multi-Center Hasse–Schmidt Taylor-Cone Row-Budget Theorem**:
For every field `K` (`[Field K]`), `1 ≤ m`, `2 ≤ q`, `1 ≤ N₁`, injective centers `z : Fin k → K`,
per-center shift families `Bset : Fin k → Finset (Fin m → ℕ)` with `(Bset j).card = N₁` and
`∑ i, β i < paramD m q` for all `β ∈ Bset j`, and any finite row family `rowA : ιA → Grid → K`
spanning all multi-center Taylor-cone jet rows `mcJetRow k m q (z j) p`
(`p ∈ minimalTaylorCone m q (Bset j)`) on the full monomial grid `MCGrid k m q` along
`emb : MCGrid k m q → Grid`, both `#ιA ≥ ∑ j, #(minimalTaylorCone m q (Bset j))` and
`∑ j : Fin k, (avgValuationGain m q (Bset j) / 4) * Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3) ≤ (#ιA : ℝ) / (N₁ : ℝ)`
hold unconditionally. -/
@[open_question, search_keys "Hermite Pade" "multicenter" "Hasse derivative" "Taylor cone" "row budget"]
def MultiCenterHasseJetIndependenceAndAdditiveRowBudget : Prop :=
  ∀ (K Grid ιA : Type) [Field K] [Fintype ιA]
    (k m q N₁ : ℕ), 1 ≤ m → 2 ≤ q → 1 ≤ N₁ →
    ∀ (z : Fin k → K), Function.Injective z →
      ∀ (Bset : Fin k → Finset (Fin m → ℕ)),
        (∀ j : Fin k, (Bset j).card = N₁) →
        (∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q) →
        ∀ (emb : MCGrid k m q → Grid) (rowA : ιA → Grid → K),
          (∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
            p ∈ minimalTaylorCone m q (Bset j) →
            ∃ c : ιA → K, ∀ s : MCGrid k m q,
              ∑ a : ιA, c a * rowA a (emb s) = mcJetRow k m q (z j) p s) →
          (∑ j : Fin k, (minimalTaylorCone m q (Bset j)).card) ≤ Fintype.card ιA ∧
            (∑ j : Fin k,
              (avgValuationGain m q (Bset j) / 4) *
                Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3)) ≤
              (Fintype.card ιA : ℝ) / (N₁ : ℝ)

theorem multiCenterHasseJetIndependenceAndAdditiveRowBudget_proved :
    MultiCenterHasseJetIndependenceAndAdditiveRowBudget := by
  intro K Grid ιA _ _ k m q N₁ hm hq hN₁ z hz Bset hB_card hB_lt emb rowA hSpan
  exact ⟨multicenter_rowSpan_card_ge_sum_cones (by omega) hz Bset emb rowA hSpan,
    multicenter_rowReduction_additive_row_budget hm hq hN₁ hz Bset hB_card hB_lt emb rowA hSpan⟩

/-- **`gridS` Full-Cone Rank-Drop Witness and Nonzero-Center `r = 0` Column-Rank Bounds**:
On `PastenCol 2 2 ![0, 1]` (`gridS 2 2 ![0, 1]`) over `ℚ`, the full two-center Taylor-cone family
for centers `![1, -1]` and `Bset _ = {0}` fails to be linearly independent because all shifted
exponents satisfy `2 ≤ shiftedX 2 2 s ≤ 6` (`15 R(1,0) - 7 R(1,1) + 2 R(1,2) = 15 R(-1,0) +
7 R(-1,1) + 2 R(-1,2)`). Conversely, over any field `K` (`2 ≤ m`, `2 ≤ q`, `1 ≤ N₁`,
`∀ i, 2 * |v_vec i| ≤ m * q`), for injective **nonzero** centers `z : Fin k → K` (`∀ j, z j ≠ 0`),
spanning the cones on `gridS m q v_vec` alone (`hSpanGrid`) forces both single-center and pairwise
two-center exponential row-budget lower bounds via `zeroOrderTaylorCone` independence. -/
@[open_question, search_keys "gridS rank drop" "PastenCol" "zeroOrderTaylorCone" "column rank" "multicenter Pade"]
def MultiCenterGridSRankDropAndNonzeroColumnRankBound : Prop :=
  (¬ LinearIndependent ℚ
    (fun idx : Fin 2 × {p // p ∈ minimalTaylorCone 2 2 {(0 : Fin 2 → ℕ)}} =>
      fun s : PastenCol 2 2 (![0, 1] : Fin 2 → ℤ) =>
        mcCenterHasseGridRow 2 2 (![(1 : ℚ), -1] idx.1) idx.2.1 s.1)) ∧
  (∀ (K ιA : Type) [Field K] [Fintype ιA]
    (k m q N₁ : ℕ), 2 ≤ m → 2 ≤ q → 1 ≤ N₁ →
    ∀ (v_vec : Fin m → ℤ), (∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ)) →
      ∀ (z : Fin k → K), Function.Injective z → (∀ j : Fin k, z j ≠ 0) →
        ∀ (Bset : Fin k → Finset (Fin m → ℕ)),
          (∀ j : Fin k, (Bset j).card = N₁) →
          (∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q) →
          ∀ (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
            (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K),
            (∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
              p ∈ minimalTaylorCone m q (Bset j) →
              ∀ s ∈ gridS m q v_vec,
                ∑ a : ιA, X_coeff j p a * rowA a s = mcCenterHasseGridRow m q (z j) p s) →
            (∀ j : Fin k,
              (avgValuationGain m q (Bset j) / 4) *
                Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3) ≤
                  (Fintype.card ιA : ℝ) / (N₁ : ℝ)) ∧
            (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
              (avgValuationGain m q (Bset j₁) / 4) *
                Real.exp (avgValuationGain m q (Bset j₁) * (m : ℝ) / 3) +
              (avgValuationGain m q (Bset j₂) / 4) *
                Real.exp (avgValuationGain m q (Bset j₂) * (m : ℝ) / 3) ≤
                  (Fintype.card ιA : ℝ) / (N₁ : ℝ)))

theorem multiCenterGridSRankDropAndNonzeroColumnRankBound_proved :
    MultiCenterGridSRankDropAndNonzeroColumnRankBound := by
  refine ⟨gridS_twoCenter_fullCone_rank_drop_witness.2.2, ?_⟩
  intro K ιA _ _ k m q N₁ hm hq hN₁ v_vec hv z hz hz_nz Bset hB_card hB_lt rowA X_coeff hSpanGrid
  obtain ⟨h1, h2⟩ :=
    gridS_rowReduction_nonzero_row_budget hm hq hN₁ hv hz hz_nz Bset hB_card hB_lt
      rowA X_coeff hSpanGrid
  exact ⟨fun j => (h1 j).2, fun j₁ j₂ hj12 => (h2 j₁ j₂ hj12).2⟩

/-- **Conditional Fixed-Cost Reverse-Balance Saddle-Point Implication under Full-Grid `MCGrid`
Spanning and `1`-Separated Gain Partition**:
Over every algebraic number field `K`, for injective `1`-separated centers `z : Fin k → K` (`1 ≤ k`),
per-center shift sets `Bset : Fin k → Finset (Fin m → ℕ)` (`1 ≤ m`, `2 ≤ q`, `#(Bset j) = N₁ ≥ 1`,
`∑ i, β i < paramD m q`), and any shared base row family `rowA : ιA → Grid → K` spanning all
multi-center Taylor-cone jets on the full monomial grid `MCGrid k m q` along
`emb : MCGrid k m q → Grid`, combining the unconditional adelic gain partition `∑ j, G j ≤ G_tot`
and full-grid additive exponential row budget conditionally implies
`min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_tot` whenever `W ≤ t + G_tot` (`16 ≤ W`, `0 < c₀`) and
the reverse-balance lower-bound hypothesis
`(t + G_tot) / (m + 1) + c₀ * (#ιA / N₁) ≤ ∑ j, avgValuationGain m q (Bset j) * G j` holds. -/
@[open_question, search_keys "multicenter Hermite Pade" "adelic determinant" "saddle point obstruction" "abc barrier" "Pasten 2026"]
def MultiCenterPadeAdelicBalanceAndSaddlePointObstruction : Prop :=
  ∀ (K Grid ιA : Type) [Field K] [NumberField K] [Fintype ιA]
    (c₀ W t : ℝ), 0 < c₀ → 16 ≤ W →
    ∀ (k m q N₁ : ℕ), 1 ≤ k → 1 ≤ m → 2 ≤ q → 1 ≤ N₁ →
      ∀ (z : Fin k → K), Function.Injective z →
        ∀ (z_tilde : K) (Bset : Fin k → Finset (Fin m → ℕ)),
          (∀ j : Fin k, (Bset j).card = N₁) →
          (∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q) →
          ∀ (emb : MCGrid k m q → Grid) (rowA : ιA → Grid → K),
            (∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
              p ∈ minimalTaylorCone m q (Bset j) →
              ∃ c : ιA → K, ∀ s : MCGrid k m q,
                ∑ a : ιA, c a * rowA a (emb s) = mcJetRow k m q (z j) p s) →
            ∀ (S_fin : Finset (NumberField.FinitePlace K))
              (g_fin : NumberField.FinitePlace K → ℝ)
              (g_arch : NumberField.InfinitePlace K → ℝ)
              (g_fin_c : Fin k → NumberField.FinitePlace K → ℝ)
              (g_arch_c : Fin k → NumberField.InfinitePlace K → ℝ),
              (∀ v ∈ S_fin, ∀ i j : Fin k, i ≠ j → 1 ≤ v (z i - z j)) →
              (∀ (w : NumberField.InfinitePlace K) (i j : Fin k), i ≠ j → 1 ≤ w (z i - z j)) →
              (∀ v ∈ S_fin, 0 ≤ g_fin v) →
              (∀ w : NumberField.InfinitePlace K, 0 ≤ g_arch w) →
              (∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → 0 ≤ g_fin_c j v) →
              (∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → g_fin_c j v ≤ g_fin v) →
              (∀ (j : Fin k) (v : NumberField.FinitePlace K),
                v ∈ S_fin → 0 < g_fin_c j v → v (z_tilde - z j) < 1) →
              (∀ (j : Fin k) (w : NumberField.InfinitePlace K), 0 ≤ g_arch_c j w) →
              (∀ (j : Fin k) (w : NumberField.InfinitePlace K), g_arch_c j w ≤ g_arch w) →
              (∀ (j : Fin k) (w : NumberField.InfinitePlace K),
                0 < g_arch_c j w → w (z_tilde - z j) < 1 / 2) →
              W ≤ t + ((∑ v ∈ S_fin, g_fin v) +
                ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) →
              (t + ((∑ v ∈ S_fin, g_fin v) +
                  ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) / ((m : ℝ) + 1) +
                c₀ * ((Fintype.card ιA : ℝ) / (N₁ : ℝ)) ≤
                ∑ j : Fin k,
                  avgValuationGain m q (Bset j) *
                    ((∑ v ∈ S_fin, g_fin_c j v) +
                      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w) →
              min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
                (∑ v ∈ S_fin, g_fin v) +
                  ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w

theorem multiCenterPadeAdelicBalanceAndSaddlePointObstruction_proved :
    MultiCenterPadeAdelicBalanceAndSaddlePointObstruction := by
  intro K Grid ιA _ _ _ c₀ W t hc₀ hW k m q N₁ hk hm hq hN₁ z hz z_tilde Bset hB_card hB_lt
    emb rowA hSpan S_fin g_fin g_arch g_fin_c g_arch_c hsep_fin hsep_arch hg_fin_nn hg_arch_nn
    hfc_nn hfc_le hfc_supp hac_nn hac_le hac_supp hW_tot hContra
  exact multiCenter_pade_family_saddle_point_obstruction hc₀ hW hk hm hq hN₁ hz z_tilde Bset
    hB_card hB_lt emb rowA hSpan S_fin g_fin g_arch g_fin_c g_arch_c hsep_fin hsep_arch
    hg_fin_nn hg_arch_nn hfc_nn hfc_le hfc_supp hac_nn hac_le hac_supp hW_tot hContra

/-- **Exact `{0, 1, ∞}` Three-Cusp Local Gain Identity and Base-Field `EffectiveSubspace`
`leftHandSide` Product Formula**:
Over any algebraic number field `K`, the non-archimedean `{0, 1, ∞}` Subspace frame
`threeCuspFiniteFrame z v` (`z ∈ K \ {0, 1}`) yields an exact identity between `-log` of the local
normalized Subspace product and the sum of the `{0, 1, ∞}` cusp proximity gains, while diagonally
embedding coprime rationals `![(p : K), (q : K)]` under `rothBaseForms α` yields the exact closed-form
`leftHandSide` product `(min |p| q / max |p| q) ^ ([K : ℚ] - w₀.mult) * ((q / max |p| q) ^ 2 * w₀(p / q - α)) ^ w₀.mult`. -/
@[open_question, search_keys "EffectiveSubspace" "three cusps" "local product formula" "leftHandSide" "Alpoge 2026"]
def EffectiveSubspaceThreeCuspAndBaseFieldProductIdentities : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ (v : NumberField.FinitePlace K) (z : K), z ≠ 0 → z ≠ 1 →
      -Real.log (∏ i : Fin 2,
          v ((threeCuspForms : Fin 3 → Fin 2 → K) (threeCuspFiniteFrame z v i) ⬝ᵥ ![z, 1]) /
            finiteNorm v ![z, 1]) =
        max 0 (-Real.log (v z)) + max 0 (-Real.log (v (z - 1))) +
          max 0 (-Real.log (v z⁻¹))) ∧
    (∀ (α : K) (w₀ : NumberField.InfinitePlace K) (p : ℤ) (q : ℕ),
      0 < q → Nat.Coprime p.natAbs q →
      let x_K : Fin 2 → K := ![(p : K), (q : K)]
      let M : ℝ := max (p.natAbs : ℝ) (q : ℝ)
      let m : ℝ := min (p.natAbs : ℝ) (q : ℝ)
      leftHandSide (rothBaseForms α) ∅ (rothBaseFrame w₀) (fun _ => ![0, 1]) x_K =
        (m / M) ^ (Module.finrank ℚ K - w₀.mult) *
          (((q : ℝ) / M) ^ 2 * w₀ ((p : K) / (q : K) - α)) ^ w₀.mult)

theorem effectiveSubspaceThreeCuspAndBaseFieldProductIdentities_proved :
    EffectiveSubspaceThreeCuspAndBaseFieldProductIdentities := by
  intro K _ _
  refine ⟨fun v z hz0 hz1 =>
      (threeCusp_subspace_nonarch_local_product_and_gain_eq v hz0 hz1).2.2,
    fun α w₀ p q hq hcop =>
      (baseField_subspace_roth_form_leftHandSide_collapse K α w₀ 0 hq hcop).2.1⟩

/-- **Single-Point Galois–Liouville Jet Exponent Barrier**:
For every irreducible `f ∈ ℚ[X]` with real root `α ∈ ℝ` and every integer polynomial `G ∈ ℤ[X]`
of degree `≤ D_rem` satisfying `1 ≤ M_rem ≤ (G.map (Int.castRingHom ℝ)).rootMultiplicity α` and
`G(p / q) ≠ 0` (`1 ≤ q`), Galois divisibility forces `f.natDegree * M_rem ≤ D_rem`,
`(f.natDegree : ℝ) ≤ D_rem / M_rem`, and `(q : ℝ) ^ (-D_rem) ≤ |G(p / q)|`. -/
@[open_question, search_keys "EffectiveRoth" "Galois conjugacy" "rootMultiplicity" "Liouville barrier" "Wronskian jet"]
def SinglePointGaloisJetExponentBarrier : Prop :=
  ∀ (f : ℚ[X]), Irreducible f →
    ∀ (α : ℝ), Polynomial.aeval α f = 0 →
      ∀ (G : ℤ[X]) (D_rem M_rem : ℕ),
        1 ≤ M_rem → G.natDegree ≤ D_rem →
        M_rem ≤ (G.map (Int.castRingHom ℝ)).rootMultiplicity α →
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
          Polynomial.aeval ((p : ℝ) / (q : ℝ)) G ≠ 0 →
          f.natDegree * M_rem ≤ D_rem ∧
            (f.natDegree : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ) ∧
            (q : ℝ) ^ (-(D_rem : ℝ)) ≤ |Polynomial.aeval ((p : ℝ) / (q : ℝ)) G|

theorem singlePointGaloisJetExponentBarrier_proved :
    SinglePointGaloisJetExponentBarrier := by
  intro f hf α hα G D_rem M_rem hM hdeg hmult p q hq hne
  exact single_point_galois_jet_exponent_barrier hf hα hM hdeg hmult hq hne

/-! ## Open frontier questions -/

/-- **Alpöge's Effective Subspace Theorem (`EffectiveSubspace.lean`, 2026-12-07)**:
Verbatim open frontier proposition `EffectiveSubspaceStatement` (`exists_hyperplane_of_singleBound`). -/
@[open_question, search_keys "EffectiveSubspace" "Subspace Theorem" "singleBound" "Alpoge 2026"]
def AlpogeEffectiveSubspaceQuestion : Prop :=
  EffectiveSubspaceStatement

/-- **Alpöge's Effective Roth Theorem (`EffectiveRoth.lean`, 2026-12-07)**:
Verbatim open frontier proposition `EffectiveRothStatement` (`lt_abs_sub_of_log_le`). -/
@[open_question, search_keys "EffectiveRoth" "Roth Theorem" "rothExplicitThreshold" "Alpoge 2026"]
def AlpogeEffectiveRothThresholdQuestion : Prop :=
  EffectiveRothStatement

end TruthMines.MultiCenterPadeDeterminantBarriers
