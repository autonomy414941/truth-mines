import TruthMines.Frontier
import TruthMines.CalibratedTuranSystems.CoveringCodeApplications

/-!
# Settled Theorems and Open Frontier Question for Calibrated Turán `(r + ρ, r)`-Systems

Registers the machine-checked advances of `TruthMines.CalibratedTuranSystems` together with an open
frontier question from the extremal hypergraph Turán literature:

* `CalibratedOddShiftTuranImprovement` (settled): non-recursive closed-form finite and asymptotic
  refinement of the symmetric two-block order-statistic bound
  `2 / (1 + C(⌊(r + ρ) / 2⌋, ρ))` of Gao, Kuang, Pikhurko, and Wang (`arXiv:2608.23967v1`,
  Theorem 1.1 and Proposition 5.1) whenever `r + ρ` is odd (`r ≥ ρ + 1`, `ρ ≥ 1`, `n ≥ r + ρ`).
  At `ρ = 1` (even `r`), this refines `4 / (r + 2)` by a lower-order `O(1 / r^2)` term while
  preserving the leading constant `4` (for small `r`, specialized finite constructions such as
  Giraud's `t(5, 4) ≤ 5 / 16` give tighter values); for fixed `ρ ≥ 2`, optimizing the unequal block
  ratio yields the strict leading-constant improvement `muStar ρ` below.
* `CalibratedUniversalAsymptoticTuranDominance` (settled): universal asymptotic upper bound
  `muStar ρ` (`(w_ρ + 1)^(ρ + 1) / w_ρ^ρ`, `exp(w_ρ - 1) = w_ρ^ρ`, `w_ρ > ρ`) strictly beating
  both Gao–Kuang–Pikhurko–Wang (`2^(ρ + 1)`) and Pikhurko (*Adv. Math.* **464**, 2025,
  `muPikhurko ρ`) for every fixed shift `ρ ≥ 2`, with rational records `muStar 2 < 931 / 125`,
  `muStar 3 < 117 / 10`, `muStar 4 < 821 / 50`, `muStar 5 < 1073 / 50`, and `muStar 6 < 669 / 25`.
* `CalibratedGrowingShiftTuranSharpening` (settled): growing-shift bound
  `C(r + ρ, ρ) * turanRatio n (r + ρ) r ≤ exp((1 + ε) ρ^2 / r) (1 + ε) ρ ln ρ` valid for all
  `ρ ≥ ρ₀`, `ρ ≤ δ * r`, and `n ≥ r + ρ`, sharpening the `exp(18 ρ^2 / r)` factor of Liu and
  Pikhurko (*Electron. J. Combin.* **33**(1), 2026, #P1.4, Theorem 2(ii)) to `exp((1 + ε) ρ^2 / r)`
  in the moderate growing-shift regime `ρ^2 / r = O(ln ρ)` (for faster-growing shifts
  `ρ^2 / r ≫ ln ρ`, Liu–Pikhurko Theorem 2(i) and Sidorenko's bound dominate).
* `CalibratedCoveringCodeRecords` (settled): improved asymptotic upper bounds for asymmetric binary
  covering codes `K^+(n, ρ) ≤ (ρ! * 2^ρ * muStar ρ + ε) * 2^n / n^ρ` (giving `(7448 / 125 + ε)` at
  `ρ = 2` vs. GKPW `64`, and `(2808 / 5 + ε)` at `ρ = 3` vs. Pikhurko `≈ 673.71`) and
  `(r + ρ, r)`-insertion covering codes for every `ρ ≥ 2`.
* `ScaledFixedShiftTuranLimitQuestion` (open): whether the normalized fixed-shift limit
  `lim_{r → ∞} C(r + ρ, ρ) * t(r + ρ, r)` exists for every fixed `ρ ≥ 2`. By de Caen's general
  lower bound `t(s, r) ≥ 1 / C(s - 1, r - 1)` (*Ars Combin.* **16**, 1983, 5–10; cf. Pikhurko,
  *Adv. Math.* **464**, 2025, `arXiv:2406.07443`), `C(r + ρ, ρ) * t(r + ρ, r) ≥ (r + ρ) / r =
  1 + ρ / r → 1` as `r → ∞`, while `turanDensity_le_muStar` gives the best known asymptotic upper
  bound `limsup_{r → ∞} C(r + ρ, ρ) * t(r + ρ, r) ≤ muStar ρ` (note also that de Caen's 1990s
  codimension-`1` divergence conjecture `r * t(r + 1, r) → ∞` was disproved by Pikhurko 2025 and
  bounded by `(r + 2) * t(r + 1, r) ≤ 4` in Gao–Kuang–Pikhurko–Wang 2026).
-/

set_option autoImplicit false

namespace TruthMines.CalibratedTuranSystems

open Filter Topology
open TruthMines.Core.OrderStatisticTuran

/-- **Odd-Total-Order Refinement of the Symmetric Two-Block Bound of Gao–Kuang–Pikhurko–Wang**:
for every `ρ ≥ 1`, `r ≥ ρ + 1`, and `n ≥ r + ρ` with `r + ρ` odd, asymmetric block splitting
`(k₁, k₂) = (k + 1, k)` makes both `turanRatio n (r + ρ) r` and `turanDensity (r + ρ) r` strictly
smaller than the symmetric two-block formula `2 / (1 + C((r + ρ) / 2, ρ))` of Gao, Kuang, Pikhurko,
and Wang (`arXiv:2608.23967v1`, Theorem 1.1 and Proposition 5.1; a lower-order `O(1 / r^2)` gain at
`ρ = 1`). -/
@[open_question, search_keys "Turán systems" "Turan (r+1, r)-systems" "2608.23967"
  "Gao Kuang Pikhurko Wang" "calibratedDensity" "odd r + rho"]
def CalibratedOddShiftTuranImprovement : Prop :=
  ∀ ⦃n r ρ : ℕ⦄, r + ρ ≤ n → 1 ≤ ρ → ρ + 1 ≤ r → (r + ρ) % 2 = 1 →
    turanRatio n (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ)) ∧
    turanDensity (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ))

theorem calibratedOddShiftTuranImprovement_proved :
    CalibratedOddShiftTuranImprovement :=
  fun _ _ _ hn hρ hr hodd =>
    ⟨turanRatio_lt_gkpw_of_odd hn hρ hr hodd, turanDensity_lt_gkpw_of_odd hρ hr hodd⟩

/-- **Universal Asymptotic Turán `(r + ρ, r)`-System Dominance (`ρ ≥ 2`)**:
for every fixed `ρ ≥ 2`, the calibrated variational constant `muStar ρ` satisfies
`muStar ρ < muPikhurko ρ` (Pikhurko, *Adv. Math.* **464**, 2025, `2406.07443`) and
`muStar ρ < 2^(ρ + 1)` (Gao–Kuang–Pikhurko–Wang, `2608.23967`), bounds
`C(r + ρ, ρ) * turanRatio n (r + ρ) r ≤ muStar ρ + ε` for all `ε > 0`, large `r`, and `n ≥ r + ρ`,
and satisfies explicit rational upper bounds for `2 ≤ ρ ≤ 6`. -/
@[open_question, search_keys "Turán (r+rho, r)-systems" "Oleg Pikhurko" "2406.07443"
  "2608.23967" "turanDensity" "muStar" "931/125"]
def CalibratedUniversalAsymptoticTuranDominance : Prop :=
  (∀ ⦃ρ : ℕ⦄, 2 ≤ ρ →
    muStar ρ < muPikhurko ρ ∧
    muStar ρ < (2 : ℝ) ^ (ρ + 1) ∧
    (∀ ⦃ε : ℝ⦄, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ r + ρ,
      ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤ muStar ρ + ε) ∧
    (∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ r + ρ,
      turanRatio n (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ)))) ∧
  muStar 2 < 931 / 125 ∧
  muStar 3 < 117 / 10 ∧
  muStar 4 < 821 / 50 ∧
  muStar 5 < 1073 / 50 ∧
  muStar 6 < 669 / 25

theorem calibratedUniversalAsymptoticTuranDominance_proved :
    CalibratedUniversalAsymptoticTuranDominance :=
  ⟨fun _ hρ =>
    ⟨muStar_lt_pikhurko hρ,
     muStar_lt_gkpw hρ,
     fun _ hε => turanRatio_le_muStar hρ hε,
     eventually_turanRatio_lt_gkpw hρ⟩,
   muStar_2_lt, muStar_3_lt, muStar_4_lt, muStar_5_lt, muStar_6_lt⟩

/-- **Growing-Shift Turán Exponent Sharpening in the Liu–Pikhurko Theorem 2(ii) Regime**:
for every `ε > 0`, there exist `ρ₀ : ℕ` and `δ > 0` such that for all `ρ ≥ ρ₀`, `ρ ≤ δ * r`,
and `n ≥ r + ρ`, `C(r + ρ, ρ) * turanRatio n (r + ρ) r ≤ exp((1 + ε) ρ^2 / r) (1 + ε) ρ ln ρ`,
sharpening the `exp(18 ρ^2 / r)` factor of Liu and Pikhurko (*Electron. J. Combin.* **33**(1),
2026, #P1.4, Theorem 2(ii), `2501.15457`) to `exp((1 + ε) ρ^2 / r)` in the moderate growing-shift
regime `ρ^2 / r = O(ln ρ)`. -/
@[open_question, search_keys "Xizhi Liu" "Oleg Pikhurko" "2501.15457"
  "growing-shift Turán systems" "18 R^2 / r"]
def CalibratedGrowingShiftTuranSharpening : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ (ρ₀ : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ ⦃ρ r n : ℕ⦄, ρ₀ ≤ ρ → (ρ : ℝ) ≤ δ * (r : ℝ) → r + ρ ≤ n →
        ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
          Real.exp ((1 + ε) * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε) * (ρ : ℝ) * Real.log (ρ : ℝ)

theorem calibratedGrowingShiftTuranSharpening_proved :
    CalibratedGrowingShiftTuranSharpening :=
  fun _ hε => growing_shift_turan_bound hε

/-- **Asymmetric Binary and Insertion Covering Code Asymptotic Records (`ρ ≥ 2`)**:
for every `ρ ≥ 2` and `ε > 0`, asymmetric binary covering codes satisfy
`K^+(n, ρ) ≤ (ρ! * 2^ρ * muStar ρ + ε) * 2^n / n^ρ` eventually in `n` (yielding
`K^+(n, 2) ≤ (7448 / 125 + ε) * 2^n / n^2` and `K^+(n, 3) ≤ (2808 / 5 + ε) * 2^n / n^3`), and
`(r + ρ, r)`-insertion covering codes satisfy
`minInsertionCoveringCodeSize n (r + ρ) r / n^r < (muStar ρ + ε) / C(r + ρ, ρ)` for large `r`
and large `n`. -/
@[open_question, search_keys "asymmetric covering codes" "insertion covering codes"
  "Cooper Ellis Kahng" "2409.06425" "2608.23967" "7448/125" "K^+(n, 2)"]
def CalibratedCoveringCodeRecords : Prop :=
  (∀ ⦃ρ : ℕ⦄, 2 ≤ ρ → ∀ ⦃ε : ℝ⦄, 0 < ε →
    (∀ᶠ n : ℕ in atTop,
      (minAsymmetricCoveringCodeSize n ρ : ℝ) ≤
        (Nat.factorial ρ * (2 : ℝ) ^ ρ * muStar ρ + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ ρ) ∧
    (∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ ⦃r : ℕ⦄, r₀ ≤ r → ∀ᶠ n : ℕ in atTop,
      (minInsertionCoveringCodeSize n (r + ρ) r : ℝ) / (n : ℝ) ^ r <
        (muStar ρ + ε) / ((r + ρ).choose ρ : ℝ))) ∧
  (∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (minAsymmetricCoveringCodeSize n 2 : ℝ) ≤ (7448 / 125 + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ 2) ∧
  (∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (minAsymmetricCoveringCodeSize n 3 : ℝ) ≤ (2808 / 5 + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ 3)

theorem calibratedCoveringCodeRecords_proved :
    CalibratedCoveringCodeRecords :=
  ⟨fun _ hρ _ hε => ⟨asymmetricCoveringCode_le_muStar hρ hε, insertionCoveringDensity_lt_muStar hρ hε⟩,
   fun _ hε => asymmetricCoveringCode_rho2_le hε,
   fun _ hε => asymmetricCoveringCode_rho3_le hε⟩

/-- **Existence of Normalized Fixed-Shift Turán Density Limits** (`ρ ≥ 2`):
whether `C(r + ρ, ρ) * t(r + ρ, r)` converges to a definite real limit as `r → ∞` for every
fixed shift `ρ ≥ 2` (currently bracketed asymptotically between `1`, from de Caen's lower bound
`C(r + ρ, ρ) * t(r + ρ, r) ≥ (r + ρ) / r = 1 + ρ / r`, and the calibrated upper bound `muStar ρ` of
`turanDensity_le_muStar`). -/
@[open_question, search_keys "Turán (r+rho, r)-systems" "turanDensity limit"
  "2406.07443" "de Caen lower bound" "Oleg Pikhurko"]
def ScaledFixedShiftTuranLimitQuestion : Prop :=
  ∀ ρ : ℕ, 2 ≤ ρ →
    ∃ c : ℝ, Tendsto (fun r : ℕ => ((r + ρ).choose ρ : ℝ) * turanDensity (r + ρ) r) atTop (𝓝 c)

end TruthMines.CalibratedTuranSystems
