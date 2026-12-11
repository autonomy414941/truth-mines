import TruthMines.Frontier
import TruthMines.AbcSingleCenterPadeBarrier.SimplicialAndTorusGeometry
import TruthMines.AbcSingleCenterPadeBarrier.SingleCenterPadeBarrier
import TruthMines.AbcSingleCenterPadeBarrier.SparseValuationReduction

/-!
# Named Questions and Frontier for Single-Center Taylor–Padé Barriers and Sparse-Valuation `abc` Reductions

This module registers the formally verified obstructions and strict non-weakening reductions for the
sub-exponential `abc` method of Zhang (Nov 2026) and Pasten (`arXiv:2612.02284`, Dec 2026) and its
number-field lift `TruthMines.NumberFieldSubexponentialAbc`:

## Settled obstructions and strict reductions

* `WeightedTorusL1EntropyBarrier`:
  Any Baker-free partition of `[-1/2, 1/2)^r` of `w`-weighted `ℓ¹` diameter `≤ D_diam` (`w_i ≥ w₀ > 0`)
  requires at least `r * log (r * w₀ / (2 * e * D_diam)) ≤ log B` logarithmic buckets.
* `SingleCenterTaylorPadeSaddlePointBarrier`:
  For any `m ≥ 1`, `q ≥ 2`, nonempty `Bset ⊆ {β | ∑ β_i < paramD m q}`, and `Aset` satisfying cone
  inclusion `minimalTaylorCone m q Bset ⊆ Aset` (established by
  `minimalTaylorCone_subset_of_row_reduction` for `Aset ⊆ AIndex m q` cancelling the `< paramD m q`
  Taylor truncation of `pastenRowC` across the full shift grid `gridV m q v`), any fixed-`c₀ > 0`
  determinantal balance `(t + G_net) / (m + 1) + c₀ * (#Aset / #Bset) ≤ avgValuationGain m q Bset * G_net`
  with `W ≤ t + G_net` (`16 ≤ W`) implies `min (1/6) (c₀/4) * (W / log W) ≤ G_net`.
* `NumberFieldAbcLogDenominatorSubquadraticReduction`:
  Over every algebraic number field `K` (`[Field K] [NumberField K]`, zero class-number or unit-rank
  assumptions), tightening the unconditional log-valuation baseline
  `abcLogValuationSum ≤ C_uncond(K) * (W^2 * log log W / (log W)^2)` by merely `(log log W)^2` to
  `abcLogValuationSum ≤ κ_K * (W^2 / ((log W)^2 * log log W))` strictly implies
  `NumberFieldAbcLogDenominatorQuestion`.

## Open frontier questions

* `NumberFieldSubquadraticLogValuationQuestion`:
  The strictly smaller open remainder isolated by `NumberFieldAbcLogDenominatorSubquadraticReduction`
  over general algebraic number fields `K`.
* `MultiCenterOrbitSubLogDenominatorAbcQuestion`:
  Achieving an `o(W / log W)` double-logarithmic height bound over `ℚ` (for which simultaneous
  multi-center approximations across `{0, 1, ∞}` are one candidate route beyond the cone-including,
  fixed-`c₀` single-center determinant family bounded in `SingleCenterTaylorPadeSaddlePointBarrier`).
-/

set_option autoImplicit false

namespace TruthMines.AbcSingleCenterPadeBarrier

open TruthMines.NumberFieldSubexponentialAbc

/-! ## Settled obstructions and reductions -/

/-- **Weighted `ℓ¹` Torus Fractional-Part Covering Entropy Barrier**:
Every partition `Φ : (Fin r → ℝ) → Fin B` (`r ≥ 1`) of `[-1/2, 1/2)^r` whose fibers have
`w`-weighted `ℓ¹` diameter at most `D_diam > 0` (with `w_i ≥ w₀ > 0`) satisfies `1 ≤ B` and
`r * log (r * w₀ / (2 * e * D_diam)) ≤ log B`. -/
@[open_question, search_keys "abc inequality" "torus covering entropy" "fractional part pigeonhole" "Baker free"]
def WeightedTorusL1EntropyBarrier : Prop :=
  ∀ (r B : ℕ), 1 ≤ r →
    ∀ (w : Fin r → ℝ) (w₀ D_diam : ℝ), 0 < w₀ → (∀ i : Fin r, w₀ ≤ w i) →
      0 < D_diam →
      ∀ (Φ : (Fin r → ℝ) → Fin B),
        (∀ x y : Fin r → ℝ,
          (∀ i : Fin r, -1 / 2 ≤ x i ∧ x i < 1 / 2) →
          (∀ i : Fin r, -1 / 2 ≤ y i ∧ y i < 1 / 2) →
          Φ x = Φ y →
          ∑ i : Fin r, w i * |x i - y i| ≤ D_diam) →
        1 ≤ B ∧
          (r : ℝ) * Real.log ((r : ℝ) * w₀ / (2 * Real.exp 1 * D_diam)) ≤ Real.log (B : ℝ)

theorem weightedTorusL1EntropyBarrier_proved : WeightedTorusL1EntropyBarrier :=
  fun _ _ hr w _ _ hw₀ hw_ge hD Φ hdiam =>
    weighted_torus_l1_partition_log_card_ge hr w hw₀ hw_ge hD Φ hdiam

/-- **Saddle-Point `Ω(W / log W)` Obstruction Under Cone Inclusion and Fixed-Cost Determinant Balance**:
For every `m ≥ 1`, `q ≥ 2`, nonempty `Bset ⊆ {β : Fin m → ℕ | ∑ β_i < paramD m q}`, and row set
`Aset` satisfying `minimalTaylorCone m q Bset ⊆ Aset`, any fixed-`c₀ > 0` determinantal balance
`(t + G_net) / (m + 1) + c₀ * (#Aset / #Bset) ≤ avgValuationGain m q Bset * G_net` with
`W ≤ t + G_net` (`W ≥ 16`, `t ≥ 0`, `G_net > 0`) implies
`min (1 / 6) (c₀ / 4) * (W / log W) ≤ G_net`. -/
@[open_question, search_keys "abc conjecture" "Pasten 2026" "Zhang 2026" "Pade barrier" "saddle point obstruction"]
def SingleCenterTaylorPadeSaddlePointBarrier : Prop :=
  ∀ (c₀ W t G_net : ℝ), 0 < c₀ → 16 ≤ W → 0 ≤ t → 0 < G_net → W ≤ t + G_net →
    ∀ (m q : ℕ), 1 ≤ m → 2 ≤ q →
      ∀ (Bset : Finset (Fin m → ℕ)), Bset.Nonempty →
        (∀ β ∈ Bset, ∑ i : Fin m, β i < paramD m q) →
        ∀ (Aset : Finset (ℕ × (Fin m → ℕ))),
          minimalTaylorCone m q Bset ⊆ Aset →
          (t + G_net) / ((m : ℝ) + 1) + c₀ * ((Aset.card : ℝ) / (Bset.card : ℝ)) ≤
            avgValuationGain m q Bset * G_net →
          min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤ G_net

theorem singleCenterTaylorPadeSaddlePointBarrier_proved :
    SingleCenterTaylorPadeSaddlePointBarrier :=
  fun _ _ _ _ hc₀ hW ht hG hW_tot _ _ hm hq _ hB_ne hB_lt _ hA_cone hcontra =>
    single_center_saddle_point_barrier hc₀ hW ht hG hW_tot hm hq hB_ne hB_lt hA_cone hcontra

/-- **Strict Sub-Quadratic Log-Valuation Reduction for `NumberFieldAbcLogDenominatorQuestion`**:
Over all algebraic number fields `K` (`[Field K] [NumberField K]`), sub-quadratic log-valuation
growth `abcLogValuationSum hx0 hx1 ≤ κ_K * (W ^ 2 / ((log W) ^ 2 * log (log W)))` implies the pure
`W / log W` height bound `NumberFieldAbcLogDenominatorQuestion`. -/
@[open_question, search_keys "abc inequality" "number field" "log R / log log R" "sparse valuation reduction"]
def NumberFieldAbcLogDenominatorSubquadraticReduction : Prop :=
  (∀ (K : Type) [Field K] [NumberField K],
    ∃ κ_K : ℝ, 0 < κ_K ∧
      ∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1),
        let W := max (logarithmicRadical x) 16
        abcLogValuationSum hx0 hx1 ≤
          κ_K * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))) →
    NumberFieldAbcLogDenominatorQuestion

theorem numberFieldAbcLogDenominatorSubquadraticReduction_proved :
    NumberFieldAbcLogDenominatorSubquadraticReduction :=
  numberFieldAbcLogDenominator_of_subquadratic_log_valuations

/-! ## Open frontier questions -/

/-- **Sub-Quadratic Log-Valuation Bound over Arbitrary Algebraic Number Fields**:
Does every algebraic number field `K : Type` (`[Field K] [NumberField K]`) admit `κ_K > 0` such
that for all `x ∈ K \ {0, 1}` with `W = max (logarithmicRadical x) 16`,
`abcLogValuationSum hx0 hx1 ≤ κ_K * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))`?
By `numberFieldAbcLogDenominator_of_subquadratic_log_valuations`, an affirmative answer immediately
settles `NumberFieldAbcLogDenominatorQuestion`, while `unconditional_abcLogValuationSum_le` already
establishes `O_K(W ^ 2 * log (log W) / (log W) ^ 2)` unconditionally and
`abcConjecture_implies_linear_abcLogValuationSum` shows `NumberFieldAbcConjecture` implies `O_K(W)`. -/
@[open_question, search_keys "abc inequality" "number field" "valuation product" "Pasten Shimura" "Gyory Yu"]
def NumberFieldSubquadraticLogValuationQuestion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ κ_K : ℝ, 0 < κ_K ∧
      ∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1),
        let W := max (logarithmicRadical x) 16
        abcLogValuationSum hx0 hx1 ≤
          κ_K * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))

/-- **Sub-`W / log W` Double-Logarithmic `abc` Bound over `ℚ` (`o(W / log W)`)**:
For every `η > 0`, does there exist `C > 0` such that for all `x ∈ ℚ \ {0, 1}` with
`W = max (logarithmicRadical x) 16`,
`Real.posLog (absoluteLogHeight x) ≤ η * (W / Real.log W) + C`?
Multi-center simultaneous approximations across `{0, 1, ∞}` represent one candidate route toward
this bound outside the cone-including, fixed-`c₀` Pasten-type determinant family analyzed in
`SingleCenterTaylorPadeSaddlePointBarrier`. -/
@[open_question, search_keys "abc conjecture" "sub-log-denominator" "multi-center Pade" "Pasten 2026"]
def MultiCenterOrbitSubLogDenominatorAbcQuestion : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 < C ∧
      ∀ x : ℚ, x ≠ 0 → x ≠ 1 →
        let W := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤ η * (W / Real.log W) + C

end TruthMines.AbcSingleCenterPadeBarrier
