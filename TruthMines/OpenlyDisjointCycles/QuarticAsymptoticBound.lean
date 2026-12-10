import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.OpenlyDisjointCycles.UncappedTwoSidedDigraph

/-!
# Sharp Quartic Asymptotic Constant for Openly Disjoint Cycles in Regular Digraphs

This module determines the infimum `C* = quarticConstant` of the certified separator ratios of the uncapped
transitive-chain regular digraph family `D*(b, l)` from `UncappedTwoSidedDigraph.lean` and proves
that Seymour's openly disjoint cycles number `c_r = seymourNumber r` satisfies:

1. **Exact quartic root and 9-digit enclosure (`existsUnique_quarticRoot`,
   `quarticConstant_enclosure`, `quarticConstant_lt_three_sub_sqrt_five`)**:
   The quartic envelope
   `Φ(w) = (w⁴ + 4 w³ - 2 w² + 4 w + 1) / (8 w)` on `(0, 1)` attains its unique strict global
   minimum over `(0, ∞)` at the unique positive root `w* ≈ 0.5499264735` of
   `3 w⁴ + 8 w³ - 2 w² - 1 = 0`, with
   `761819594 / 10^9 < C* < 761819595 / 10^9 < 536321 / 704000 < 38091 / 50000 < 3 - √5`.
2. **Exact family optimality (`quarticConstant_lt_uncappedRatio`)**:
   Every admissible member `D*(b, l)` satisfies
   `C* < (uncappedBound b l : ℝ) / (uncappedDegree b l : ℝ)`, so `C*` is the sharp infimum of the
   separator ratios for the uncapped family `D*(b, l)` (strictly below the sharp infimum `3 - √5 ≈ 0.7639320225` of the
   capped family `D(b, l)`).
3. **Asymptotic upper bound for Seymour's / Steiner's Problem 2 / Chen–Wu–Chen's Problem 1.5
   (`eventually_seymourNumber_div_lt_quarticConstant`)**:
   For every `ε > 0`, there exists `R : ℕ` such that for all `r ≥ R`,
   `(seymourNumber r : ℝ) / (r : ℝ) < C* + ε`.
-/

set_option autoImplicit false

namespace TruthMines.OpenlyDisjointCycles

/-! ## Section 1: The Quartic Envelope `Φ(w)`, Unique Positive Root, and 9-Digit Enclosure -/

/-- The asymptotic rational envelope `Φ(w) = (w⁴ + 4 w³ - 2 w² + 4 w + 1) / (8 w)` of `D*(b, l)`,
parameterized by `w = 1 - 2 b / l ∈ (0, 1)`. -/
noncomputable def quarticEnvelope (w : ℝ) : ℝ :=
  (w ^ 4 + 4 * w ^ 3 - 2 * w ^ 2 + 4 * w + 1) / (8 * w)

/-- Stationary-point quartic `P(w) = 3 w⁴ + 8 w³ - 2 w² - 1` (`8 w² Φ'(w) = P(w)`). -/
def quarticPoly (w : ℝ) : ℝ :=
  3 * w ^ 4 + 8 * w ^ 3 - 2 * w ^ 2 - 1

/-- The sharp asymptotic constant `C* = inf_{w ∈ (0, 1)} Φ(w)` of `D*(b, l)`. -/
noncomputable def quarticConstant : ℝ :=
  sInf (quarticEnvelope '' Set.Ioo (0 : ℝ) 1)

theorem quarticPoly_left_neg : quarticPoly (5499264734 / 10000000000 : ℝ) < 0 := by
  unfold quarticPoly
  norm_num

theorem quarticPoly_right_pos : 0 < quarticPoly (5499264735 / 10000000000 : ℝ) := by
  unfold quarticPoly
  norm_num

theorem continuous_quarticPoly : Continuous quarticPoly := by
  unfold quarticPoly
  continuity

/-- Existence of a root `w*` of `quarticPoly` inside `[0.5499264734, 0.5499264735]`. -/
theorem exists_quarticRoot_Icc :
    ∃ ws : ℝ, (5499264734 / 10000000000 : ℝ) ≤ ws ∧ ws ≤ (5499264735 / 10000000000 : ℝ) ∧
      quarticPoly ws = 0 := by
  have hab : (5499264734 / 10000000000 : ℝ) ≤ 5499264735 / 10000000000 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (quarticPoly (5499264734 / 10000000000))
      (quarticPoly (5499264735 / 10000000000)) :=
    ⟨le_of_lt quarticPoly_left_neg, le_of_lt quarticPoly_right_pos⟩
  have hmem := intermediate_value_Icc hab continuous_quarticPoly.continuousOn h0
  rcases hmem with ⟨ws, ⟨h1, h2⟩, hroot⟩
  exact ⟨ws, h1, h2, hroot⟩

/-- Derivative-free strict monotonicity / injectivity of `P(w) / w²` on `(0, ∞)`. -/
theorem quarticPoly_unique_pos {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h₁ : quarticPoly w₁ = 0) (h₂ : quarticPoly w₂ = 0) : w₁ = w₂ := by
  have hid : w₁ ^ 2 * quarticPoly w₂ - w₂ ^ 2 * quarticPoly w₁ =
      (w₂ - w₁) * (3 * w₁ ^ 2 * w₂ ^ 2 * (w₂ + w₁) + 8 * w₁ ^ 2 * w₂ ^ 2 + w₂ + w₁) := by
    unfold quarticPoly
    ring
  rw [h₁, h₂] at hid
  simp only [mul_zero, sub_self] at hid
  have hpos : 0 < 3 * w₁ ^ 2 * w₂ ^ 2 * (w₂ + w₁) + 8 * w₁ ^ 2 * w₂ ^ 2 + w₂ + w₁ := by
    positivity
  have hsub : w₂ - w₁ = 0 := by
    rcases mul_eq_zero.mp hid.symm with h | h
    · exact h
    · linarith
  linarith

/-- Unique positive root `w* ∈ (0, 1)` of `3 w⁴ + 8 w³ - 2 w² - 1 = 0`. -/
theorem existsUnique_quarticRoot :
    ∃! ws : ℝ, 0 < ws ∧ quarticPoly ws = 0 := by
  rcases exists_quarticRoot_Icc with ⟨ws, hlo, _hhi, hroot⟩
  have hpos : 0 < ws := by linarith
  refine ⟨ws, ⟨hpos, hroot⟩, ?_⟩
  rintro w ⟨hw_pos, hw_root⟩
  exact (quarticPoly_unique_pos hpos hw_pos hroot hw_root).symm

/-- Exact derivative-free algebraic factorization of `Φ(w) - Φ(w*)`. -/
theorem quarticEnvelope_sub_identity {w ws : ℝ} (hw : w ≠ 0) (hws : ws ≠ 0) :
    8 * w * ws * (quarticEnvelope w - quarticEnvelope ws) + (ws - w) * quarticPoly ws =
      ws * (w - ws) ^ 2 * (w ^ 2 + 2 * w * ws + 4 * w + 3 * ws ^ 2 + 8 * ws - 2) := by
  unfold quarticEnvelope quarticPoly
  field_simp
  ring

/-- Strict global optimality of `Φ(w*)` over all `w > 0`: `Φ(w*) ≤ Φ(w)`, with strict inequality
whenever `w ≠ w*`. -/
theorem quarticEnvelope_root_le {w ws : ℝ} (hw : 0 < w) (hws : 0 < ws)
    (hroot : quarticPoly ws = 0) :
    quarticEnvelope ws ≤ quarticEnvelope w := by
  have hid := quarticEnvelope_sub_identity (ne_of_gt hw) (ne_of_gt hws)
  rw [hroot, mul_zero, add_zero] at hid
  have hquad_pos : 0 < 3 * ws ^ 2 + 8 * ws - 2 := by
    have hp : ws ^ 2 * (3 * ws ^ 2 + 8 * ws - 2) = 1 := by
      unfold quarticPoly at hroot
      linarith [show 3 * ws ^ 4 + 8 * ws ^ 3 - 2 * ws ^ 2 =
        ws ^ 2 * (3 * ws ^ 2 + 8 * ws - 2) by ring]
    have hws2 : 0 < ws ^ 2 := by positivity
    nlinarith
  have hrhs_nonneg : 0 ≤ ws * (w - ws) ^ 2 *
      (w ^ 2 + 2 * w * ws + 4 * w + 3 * ws ^ 2 + 8 * ws - 2) := by
    have hfactor : 0 < w ^ 2 + 2 * w * ws + 4 * w + 3 * ws ^ 2 + 8 * ws - 2 := by
      have : 0 < w ^ 2 + 2 * w * ws + 4 * w := by positivity
      linarith
    exact mul_nonneg (mul_nonneg (le_of_lt hws) (sq_nonneg _)) (le_of_lt hfactor)
  have hprod_pos : 0 < 8 * w * ws := by positivity
  nlinarith

theorem quarticEnvelope_root_lt_of_ne {w ws : ℝ} (hw : 0 < w) (hws : 0 < ws)
    (hroot : quarticPoly ws = 0) (hne : w ≠ ws) :
    quarticEnvelope ws < quarticEnvelope w := by
  have hid := quarticEnvelope_sub_identity (ne_of_gt hw) (ne_of_gt hws)
  rw [hroot, mul_zero, add_zero] at hid
  have hquad_pos : 0 < 3 * ws ^ 2 + 8 * ws - 2 := by
    have hp : ws ^ 2 * (3 * ws ^ 2 + 8 * ws - 2) = 1 := by
      unfold quarticPoly at hroot
      linarith [show 3 * ws ^ 4 + 8 * ws ^ 3 - 2 * ws ^ 2 =
        ws ^ 2 * (3 * ws ^ 2 + 8 * ws - 2) by ring]
    have hws2 : 0 < ws ^ 2 := by positivity
    nlinarith
  have hsq_pos : 0 < (w - ws) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hfactor : 0 < w ^ 2 + 2 * w * ws + 4 * w + 3 * ws ^ 2 + 8 * ws - 2 := by
    have : 0 < w ^ 2 + 2 * w * ws + 4 * w := by positivity
    linarith
  have hrhs_pos : 0 < ws * (w - ws) ^ 2 *
      (w ^ 2 + 2 * w * ws + 4 * w + 3 * ws ^ 2 + 8 * ws - 2) := by positivity
  have hprod_pos : 0 < 8 * w * ws := by positivity
  nlinarith

/-- `quarticConstant` equals `Φ(w*)` at the unique positive root `w* ∈ (0, 1)`. -/
theorem quarticConstant_eq_of_root {ws : ℝ} (hws0 : 0 < ws) (hws1 : ws < 1)
    (hroot : quarticPoly ws = 0) :
    quarticConstant = quarticEnvelope ws := by
  unfold quarticConstant
  apply le_antisymm
  · apply csInf_le
    · refine ⟨quarticEnvelope ws, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      exact quarticEnvelope_root_le hw.1 hws0 hroot
    · exact ⟨ws, ⟨hws0, hws1⟩, rfl⟩
  · apply le_csInf
    · exact ⟨quarticEnvelope ws, ws, ⟨hws0, hws1⟩, rfl⟩
    · rintro y ⟨w, hw, rfl⟩
      exact quarticEnvelope_root_le hw.1 hws0 hroot

/-- Explicit quadratic upper bound `Φ(w) ≤ C* + 8 (w - w*)²` on `[1/2, 1]`. -/
theorem quarticEnvelope_le_quarticConstant_add_sq {w ws : ℝ}
    (hw_lo : (1 / 2 : ℝ) ≤ w) (hw_hi : w ≤ 1)
    (hws_lo : (1 / 2 : ℝ) ≤ ws) (hws_hi : ws ≤ 1) (hroot : quarticPoly ws = 0) :
    quarticEnvelope w ≤ quarticConstant + 8 * (w - ws) ^ 2 := by
  have hw0 : 0 < w := by linarith
  have hws0 : 0 < ws := by linarith
  have hws1 : ws < 1 := by
    rcases lt_or_eq_of_le hws_hi with hlt | rfl
    · exact hlt
    · exfalso; unfold quarticPoly at hroot; norm_num at hroot
  rw [quarticConstant_eq_of_root hws0 hws1 hroot]
  have hid := quarticEnvelope_sub_identity (ne_of_gt hw0) (ne_of_gt hws0)
  rw [hroot, mul_zero, add_zero] at hid
  have hfac_le : w ^ 2 + 2 * w * ws + 4 * w + 3 * ws ^ 2 + 8 * ws - 2 ≤ 16 := by
    nlinarith
  have hrhs_le : ws * (w - ws) ^ 2 *
      (w ^ 2 + 2 * w * ws + 4 * w + 3 * ws ^ 2 + 8 * ws - 2) ≤ 16 * ws * (w - ws) ^ 2 := by
    have hnn : 0 ≤ ws * (w - ws) ^ 2 := mul_nonneg (le_of_lt hws0) (sq_nonneg _)
    nlinarith
  have hdenom : 4 * ws ≤ 8 * w * ws := by nlinarith
  have hdiff_nn : 0 ≤ quarticEnvelope w - quarticEnvelope ws := by
    have := quarticEnvelope_root_le hw0 hws0 hroot; linarith
  have h4ws : 4 * ws * (quarticEnvelope w - quarticEnvelope ws) ≤
      16 * ws * (w - ws) ^ 2 := by nlinarith
  nlinarith

/-- Nine-digit rational enclosure `0.761819594 < C* < 0.761819595`, together with
`C* < 536321 / 704000 < 38091 / 50000 < 3 - √5`. -/
theorem quarticConstant_enclosure :
    (761819594 / 1000000000 : ℝ) < quarticConstant ∧
    quarticConstant < (761819595 / 1000000000 : ℝ) ∧
    (761819595 / 1000000000 : ℝ) < (536321 / 704000 : ℝ) ∧
    (536321 / 704000 : ℝ) < (38091 / 50000 : ℝ) ∧
    (38091 / 50000 : ℝ) < 3 - Real.sqrt 5 := by
  rcases exists_quarticRoot_Icc with ⟨ws, hlo, hhi, hroot⟩
  have hws0 : 0 < ws := by linarith
  have hws1 : ws < 1 := by linarith
  rw [quarticConstant_eq_of_root hws0 hws1 hroot]
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · -- Lower bound on Φ(ws) across ws ∈ [a, b]
    unfold quarticEnvelope
    rw [lt_div_iff₀ (by positivity)]
    have ha_pos : (0 : ℝ) < 5499264734 / 10000000000 := by norm_num
    have hpow2_lo : (5499264734 / 10000000000 : ℝ) ^ 2 ≤ ws ^ 2 :=
      pow_le_pow_left₀ (le_of_lt ha_pos) hlo 2
    have hpow2_hi : ws ^ 2 ≤ (5499264735 / 10000000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hws0) hhi 2
    have hpow3_lo : (5499264734 / 10000000000 : ℝ) ^ 3 ≤ ws ^ 3 :=
      pow_le_pow_left₀ (le_of_lt ha_pos) hlo 3
    have hpow4_lo : (5499264734 / 10000000000 : ℝ) ^ 4 ≤ ws ^ 4 :=
      pow_le_pow_left₀ (le_of_lt ha_pos) hlo 4
    linarith [show (761819594 / 1000000000 : ℝ) * (8 * (5499264735 / 10000000000 : ℝ)) <
      (5499264734 / 10000000000 : ℝ) ^ 4 + 4 * (5499264734 / 10000000000 : ℝ) ^ 3 -
        2 * (5499264735 / 10000000000 : ℝ) ^ 2 + 4 * (5499264734 / 10000000000 : ℝ) + 1 by
      norm_num]
  · -- Upper bound via Φ(ws) ≤ Φ(5499264734 / 10^10) < 761819595 / 10^9
    calc quarticEnvelope ws
        ≤ quarticEnvelope (5499264734 / 10000000000 : ℝ) :=
            quarticEnvelope_root_le (by norm_num) hws0 hroot
      _ < 761819595 / 1000000000 := by
            unfold quarticEnvelope; norm_num
  · -- 38091 / 50000 < 3 - √5 ⇔ √5 < 111909 / 50000
    have hsq : Real.sqrt 5 < (111909 / 50000 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 111909 / 50000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- **Exact Family Optimality (`C* < t*(b, l) / r(b, l)`)**: Every admissible member `D*(b, l)`
has separator-to-degree ratio strictly greater than `quarticConstant`. -/
theorem quarticConstant_lt_uncappedRatio {b l : ℕ} (hadm : AdmissibleUncapped b l) :
    quarticConstant < (uncappedBound b l : ℝ) / (uncappedDegree b l : ℝ) := by
  rcases exists_quarticRoot_Icc with ⟨ws, hlo, hhi, hroot⟩
  have hws0 : 0 < ws := by linarith
  have hws1 : ws < 1 := by linarith
  rw [quarticConstant_eq_of_root hws0 hws1 hroot]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hadm.b_pos
  have hl_ge : 2 * (b : ℝ) ≤ (l : ℝ) := by exact_mod_cast hadm.two_b_le_l
  have hk_pos : (0 : ℝ) < (uncappedHeads b l : ℝ) := Nat.cast_pos.mpr hadm.heads_pos
  have hr_pos : (0 : ℝ) < (uncappedDegree b l : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hadm.l_pos hadm.l_le_deg)
  -- Step 1: uncappedBound b l ≥ k + b + A / k
  have hbound_ge : (uncappedHeads b l : ℝ) + (b : ℝ) +
      (uncappedOwnArcs b l : ℝ) / (uncappedHeads b l : ℝ) ≤ (uncappedBound b l : ℝ) := by
    have hmax : uncappedHeads b l + b + uncappedHeadOwnIn b l ≤ uncappedBound b l :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hmax_r : (uncappedHeads b l : ℝ) + (b : ℝ) + (uncappedHeadOwnIn b l : ℝ) ≤
        (uncappedBound b l : ℝ) := by exact_mod_cast hmax
    have hceil : (uncappedOwnArcs b l : ℝ) / (uncappedHeads b l : ℝ) ≤
        (uncappedHeadOwnIn b l : ℝ) := by
      rw [div_le_iff₀ hk_pos]
      unfold uncappedHeadOwnIn
      rcases Nat.eq_zero_or_pos (uncappedOwnArcs b l) with hA0 | hAp
      · simp [hA0]; positivity
      · have hle_nat : uncappedOwnArcs b l ≤
            ((uncappedOwnArcs b l + uncappedHeads b l - 1) / uncappedHeads b l) *
              uncappedHeads b l := by
          have hdiv := Nat.div_add_mod (uncappedOwnArcs b l + uncappedHeads b l - 1)
            (uncappedHeads b l)
          have hmod := Nat.mod_lt (uncappedOwnArcs b l + uncappedHeads b l - 1) hadm.heads_pos
          have hcomm : uncappedHeads b l *
              ((uncappedOwnArcs b l + uncappedHeads b l - 1) / uncappedHeads b l) =
              ((uncappedOwnArcs b l + uncappedHeads b l - 1) / uncappedHeads b l) *
                uncappedHeads b l := Nat.mul_comm _ _
          omega
        exact_mod_cast hle_nat
    linarith
  -- Step 2: Compare (k + b + A / k) / r with Φ(w_eff) where w_eff = 1 - 2b / (l + 1) > 0
  let d : ℝ := (l : ℝ) - 2 * (b : ℝ)
  have hd_nn : 0 ≤ d := by dsimp [d]; linarith
  have hl_eq : (l : ℝ) = 2 * (b : ℝ) + d := by dsimp [d]; ring
  let w_eff : ℝ := 1 - 2 * (b : ℝ) / ((l : ℝ) + 1)
  have hw_eff_pos : 0 < w_eff := by
    dsimp [w_eff]
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hr_eq : (uncappedDegree b l : ℝ) = (l : ℝ) * ((l : ℝ) + 1) / (2 * (b : ℝ)) := by
    have hmul : 2 * (b : ℝ) * (uncappedDegree b l : ℝ) = (l : ℝ) * ((l : ℝ) + 1) := by
      exact_mod_cast hadm.two_b_mul_deg
    rw [eq_div_iff (by positivity)]
    linarith
  have hk_eq : (uncappedHeads b l : ℝ) = (uncappedDegree b l : ℝ) - (l : ℝ) := by
    have hadd : (uncappedDegree b l : ℝ) = (l : ℝ) + (uncappedHeads b l : ℝ) := by
      exact_mod_cast hadm.deg_eq_add
    linarith
  have hA_eq : (uncappedOwnArcs b l : ℝ) = ((l : ℝ) - (b : ℝ)) * ((l : ℝ) - (b : ℝ) + 1) / 2 := by
    have hA2 : 2 * (uncappedOwnArcs b l : ℝ) =
        ((l : ℝ) - (b : ℝ)) * ((l : ℝ) - (b : ℝ) + 1) := by
      unfold uncappedOwnArcs
      have hbl : b ≤ l := by have := hadm.two_b_le_l; omega
      have htri : (2 * triStep (l - b) : ℝ) = (((l - b) * (l - b + 1) : ℕ) : ℝ) := by
        exact_mod_cast two_mul_triStep (l - b)
      push_cast at htri
      rw [Nat.cast_sub hbl] at htri
      linarith
    linarith
  have hk_flat : (uncappedHeads b l : ℝ) = (2 * (b : ℝ) + d) * (d + 1) / (2 * (b : ℝ)) := by
    rw [hk_eq, hr_eq, hl_eq]
    field_simp
    ring
  have hw_flat : w_eff = (d + 1) / (2 * (b : ℝ) + d + 1) := by
    dsimp [w_eff]
    rw [hl_eq]
    field_simp
    ring
  have hA_flat : (uncappedOwnArcs b l : ℝ) = ((b : ℝ) + d) * ((b : ℝ) + d + 1) / 2 := by
    rw [hA_eq, hl_eq]
    ring
  have hr_flat : (uncappedDegree b l : ℝ) =
      (2 * (b : ℝ) + d) * (2 * (b : ℝ) + d + 1) / (2 * (b : ℝ)) := by
    rw [hr_eq, hl_eq]
  have hstrict : quarticEnvelope w_eff <
      ((uncappedHeads b l : ℝ) + (b : ℝ) +
        (uncappedOwnArcs b l : ℝ) / (uncappedHeads b l : ℝ)) / (uncappedDegree b l : ℝ) := by
    have hdiff_eq : ((uncappedHeads b l : ℝ) + (b : ℝ) +
          (uncappedOwnArcs b l : ℝ) / (uncappedHeads b l : ℝ)) / (uncappedDegree b l : ℝ) -
        quarticEnvelope w_eff =
        2 * (b : ℝ) ^ 2 *
          (6 * (b : ℝ) ^ 2 * d + 5 * (b : ℝ) ^ 2 + 7 * (b : ℝ) * d ^ 2 + 10 * (b : ℝ) * d +
            3 * (b : ℝ) + 2 * d ^ 3 + 4 * d ^ 2 + 2 * d) /
          ((2 * (b : ℝ) + d) ^ 2 * (d + 1) * (2 * (b : ℝ) + d + 1) ^ 3) := by
      unfold quarticEnvelope
      rw [hk_flat, hr_flat, hA_flat, hw_flat]
      have hden1 : (b : ℝ) ≠ 0 := by positivity
      have hden2 : 2 * (b : ℝ) + d + 1 ≠ 0 := by positivity
      have hden3 : 2 * (b : ℝ) + d ≠ 0 := by positivity
      have hden4 : d + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hpos_rhs : 0 < 2 * (b : ℝ) ^ 2 *
        (6 * (b : ℝ) ^ 2 * d + 5 * (b : ℝ) ^ 2 + 7 * (b : ℝ) * d ^ 2 + 10 * (b : ℝ) * d +
          3 * (b : ℝ) + 2 * d ^ 3 + 4 * d ^ 2 + 2 * d) /
        ((2 * (b : ℝ) + d) ^ 2 * (d + 1) * (2 * (b : ℝ) + d + 1) ^ 3) := by
      positivity
    linarith
  calc quarticEnvelope ws
      ≤ quarticEnvelope w_eff := quarticEnvelope_root_le hw_eff_pos hws0 hroot
    _ < ((uncappedHeads b l : ℝ) + (b : ℝ) +
          (uncappedOwnArcs b l : ℝ) / (uncappedHeads b l : ℝ)) / (uncappedDegree b l : ℝ) := hstrict
    _ ≤ (uncappedBound b l : ℝ) / (uncappedDegree b l : ℝ) :=
          div_le_div_of_nonneg_right hbound_ge (le_of_lt hr_pos)

/-! ## Section 2: Dyadic Rays and Asymptotic Upper Bound `limsup c_r / r ≤ C*` -/

/-- Bézout congruence step: when `Nat.Coprime a q` and `0 < q`, there exists `m₀ > 0` such that
`q ∣ (a * (m₀ + q * t) + 1)` for every `t : ℕ`. -/
theorem exists_mul_add_one_dvd_of_coprime {a q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ t : ℕ, q ∣ (a * (m₀ + q * t) + 1) := by
  let qz : ℤ := (q : ℤ)
  have hqz_pos : 0 < qz := by dsimp [qz]; exact_mod_cast hq
  let r₀ : ℤ := (-Nat.gcdA a q) % qz
  have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg (-Nat.gcdA a q) (ne_of_gt hqz_pos)
  let m₀ : ℕ := r₀.toNat + q
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; omega
  have hm₀_cast : (m₀ : ℤ) = r₀ + qz := by
    dsimp [m₀, qz]
    rw [Int.toNat_of_nonneg hr₀_nn]
  refine ⟨m₀, hm₀_pos, fun t => ?_⟩
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have hbez := Nat.gcd_eq_gcd_ab a q
  rw [hcop.gcd_eq_one] at hbez
  simp only [Nat.cast_one] at hbez
  have hdiv_mod := Int.mul_ediv_add_emod (-Nat.gcdA a q) qz
  let kdiv : ℤ := (-Nat.gcdA a q) / qz
  have hr₀_eq : r₀ = -Nat.gcdA a q - qz * kdiv := by
    dsimp [r₀, kdiv]; linarith
  refine ⟨Nat.gcdB a q - (a : ℤ) * kdiv + (a : ℤ) + (a : ℤ) * (t : ℤ), ?_⟩
  rw [hm₀_cast, hr₀_eq]
  dsimp [qz] at hbez ⊢
  linear_combination hbez

/-- Every ray `(b, l) = (q * m, 2 * p₀ * m)` with `0 < q`, `0 < m`, `2 * q ≤ p₀`, and
`q ∣ (2 * p₀ * m + 1)` is admissible for `D*(b, l)` and satisfies
`uncappedBound (q * m) (2 * p₀ * m) = k + b + ⌈A / k⌉`. -/
theorem admissible_coprime_ray {p₀ q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hpq : 2 * q ≤ p₀) (hdvd : q ∣ (2 * p₀ * m + 1)) :
    AdmissibleUncapped (q * m) (2 * p₀ * m) := by
  have hb_pos : 0 < q * m := Nat.mul_pos hq hm
  have h2b_le_l : 2 * (q * m) ≤ 2 * p₀ * m := by
    have : 2 * q ≤ 2 * p₀ := by omega
    calc 2 * (q * m) = (2 * q) * m := by ring
      _ ≤ (2 * p₀) * m := Nat.mul_le_mul_right m this
      _ = 2 * p₀ * m := rfl
  have hdvd_deg : 2 * (q * m) ∣ (2 * p₀ * m) * (2 * p₀ * m + 1) := by
    rcases hdvd with ⟨s, hs⟩
    refine ⟨p₀ * s, ?_⟩
    rw [hs]
    ring
  refine ⟨hb_pos, h2b_le_l, hdvd_deg, ?_⟩
  -- Show l - b ≤ k, i.e., 2 * l ≤ r + b, by multiplying by 2 * b:
  unfold uncappedHeads
  have hmul : 2 * (q * m) * uncappedDegree (q * m) (2 * p₀ * m) =
      (2 * p₀ * m) * (2 * p₀ * m + 1) := Nat.mul_div_cancel' hdvd_deg
  have h4b_le_l : 4 * (q * m) ≤ 2 * p₀ * m := by
    calc 4 * (q * m) = (2 * (2 * q)) * m := by ring
      _ ≤ (2 * p₀) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hpq)
      _ = 2 * p₀ * m := rfl
  have h2l_le_r : 2 * (2 * p₀ * m) ≤ uncappedDegree (q * m) (2 * p₀ * m) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * (q * m) by omega)
    rw [hmul]
    calc 2 * (q * m) * (2 * (2 * p₀ * m))
        = (2 * p₀ * m) * (4 * (q * m)) := by ring
      _ ≤ (2 * p₀ * m) * (2 * p₀ * m + 1) :=
            Nat.mul_le_mul_left _ (by omega)
  omega

theorem uncappedBound_coprime_ray_eq {p₀ q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hpq : 2 * q ≤ p₀) (hdvd : q ∣ (2 * p₀ * m + 1)) :
    uncappedBound (q * m) (2 * p₀ * m) =
      uncappedHeads (q * m) (2 * p₀ * m) + q * m +
        uncappedHeadOwnIn (q * m) (2 * p₀ * m) := by
  have hadm := admissible_coprime_ray hq hm hpq hdvd
  let b := q * m
  let l := 2 * p₀ * m
  change max (max (uncappedHeads b l + b + uncappedHeadOwnIn b l) (uncappedHeads b l + 2 * b))
    (uncappedJoints b l) = uncappedHeads b l + b + uncappedHeadOwnIn b l
  have hb_le_own : b ≤ uncappedHeadOwnIn b l := by
    unfold uncappedHeadOwnIn
    rw [Nat.le_div_iff_mul_le hadm.heads_pos]
    have hA := hadm.ownArcs_eq_omit_add_mul
    have hk := hadm.heads_pos
    dsimp only [b, l] at *
    omega
  have hl_le_k : l ≤ uncappedHeads b l := by
    unfold uncappedHeads
    have hmul := hadm.two_b_mul_deg
    have h4b : 4 * b ≤ l := by
      dsimp [b, l]
      calc 4 * (q * m) = (2 * (2 * q)) * m := by ring
        _ ≤ (2 * p₀) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hpq)
        _ = 2 * p₀ * m := rfl
    have h2l : 2 * l ≤ uncappedDegree b l := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * b by have := hadm.b_pos; omega)
      rw [hmul]
      calc 2 * b * (2 * l) = l * (4 * b) := by ring
        _ ≤ l * (l + 1) := Nat.mul_le_mul_left l (by omega)
    omega
  have hG_le : uncappedJoints b l ≤ uncappedHeads b l + 2 * b := by
    unfold uncappedJoints uncappedHalfSides
    have hle : 2 * b * ((l + 2 * b - 1) / (2 * b)) ≤ l + 2 * b - 1 :=
      Nat.mul_div_le (l + 2 * b - 1) (2 * b)
    omega
  omega

/-- Quantitative ray approximation: along `(b, l) = (q * m, 2 * p₀ * m)` with `2 * q ≤ p₀`,
the separator-to-degree ratio is at most `Φ(1 - q / p₀) + 15 / m`. -/
theorem uncappedRatio_coprime_ray_le {p₀ q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hpq : 2 * q ≤ p₀) (hdvd : q ∣ (2 * p₀ * m + 1)) :
    (uncappedBound (q * m) (2 * p₀ * m) : ℝ) /
        (uncappedDegree (q * m) (2 * p₀ * m) : ℝ) ≤
      quarticEnvelope (1 - (q : ℝ) / (p₀ : ℝ)) + 15 / (m : ℝ) := by
  have hadm := admissible_coprime_ray hq hm hpq hdvd
  rw [uncappedBound_coprime_ray_eq hq hm hpq hdvd]
  let b := q * m
  let l := 2 * p₀ * m
  have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpq_r : 2 * (q : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hpq
  have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
  have hp_sub_pos : (0 : ℝ) < (p₀ : ℝ) - (q : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hadm.b_pos
  have hk_pos : (0 : ℝ) < (uncappedHeads b l : ℝ) := Nat.cast_pos.mpr hadm.heads_pos
  have hr_pos : (0 : ℝ) < (uncappedDegree b l : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hadm.l_pos hadm.l_le_deg)
  -- Step 1: ⌈A / k⌉ ≤ A / k + 1
  have hown_le : (uncappedHeadOwnIn b l : ℝ) ≤
      (uncappedOwnArcs b l : ℝ) / (uncappedHeads b l : ℝ) + 1 := by
    unfold uncappedHeadOwnIn
    have hnat : ((uncappedOwnArcs b l + uncappedHeads b l - 1) / uncappedHeads b l) *
        uncappedHeads b l ≤ uncappedOwnArcs b l + uncappedHeads b l := by
      have hle := Nat.div_mul_le_self (uncappedOwnArcs b l + uncappedHeads b l - 1)
        (uncappedHeads b l)
      omega
    have hreal : (((uncappedOwnArcs b l + uncappedHeads b l - 1) / uncappedHeads b l : ℕ) : ℝ) *
        (uncappedHeads b l : ℝ) ≤ (uncappedOwnArcs b l : ℝ) + (uncappedHeads b l : ℝ) := by
      exact_mod_cast hnat
    rw [← div_add_same (ne_of_gt hk_pos), le_div_iff₀ hk_pos]
    exact hreal
  have hnum_le : ((uncappedHeads b l + (q * m) + uncappedHeadOwnIn b l : ℕ) : ℝ) /
      (uncappedDegree b l : ℝ) ≤
      ((uncappedHeads b l : ℝ) + (b : ℝ) +
        (uncappedOwnArcs b l : ℝ) / (uncappedHeads b l : ℝ) + 1) / (uncappedDegree b l : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hr_pos)
    dsimp [b]
    push_cast
    linarith
  -- Step 2: Substitute b = q m, l = 2 p₀ m into r, k, A
  have hb_eq : (b : ℝ) = (q : ℝ) * (m : ℝ) := by dsimp [b]; push_cast; ring
  have hl_eq : (l : ℝ) = 2 * (p₀ : ℝ) * (m : ℝ) := by dsimp [l]; push_cast; ring
  have hr_eq : (uncappedDegree b l : ℝ) =
      (p₀ : ℝ) * (2 * (m : ℝ) * (p₀ : ℝ) + 1) / (q : ℝ) := by
    have hmul : 2 * (b : ℝ) * (uncappedDegree b l : ℝ) = (l : ℝ) * ((l : ℝ) + 1) := by
      exact_mod_cast hadm.two_b_mul_deg
    rw [hb_eq, hl_eq] at hmul
    rw [eq_div_iff (by positivity)]
    nlinarith
  have hk_eq : (uncappedHeads b l : ℝ) =
      (p₀ : ℝ) * (2 * (m : ℝ) * ((p₀ : ℝ) - (q : ℝ)) + 1) / (q : ℝ) := by
    have hadd : (uncappedDegree b l : ℝ) = (l : ℝ) + (uncappedHeads b l : ℝ) := by
      exact_mod_cast hadm.deg_eq_add
    rw [hr_eq, hl_eq] at hadd
    rw [eq_div_iff (by positivity)]
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have h1 : (p₀ : ℝ) * (2 * (m : ℝ) * (p₀ : ℝ) + 1) =
        (2 * (p₀ : ℝ) * (m : ℝ) + (uncappedHeads b l : ℝ)) * (q : ℝ) := by
      rw [← hadd]; field_simp
    linarith
  have hA_eq : (uncappedOwnArcs b l : ℝ) =
      (m : ℝ) * (2 * (p₀ : ℝ) - (q : ℝ)) * (2 * (m : ℝ) * (p₀ : ℝ) - (m : ℝ) * (q : ℝ) + 1) / 2 := by
    unfold uncappedOwnArcs
    have hbl : b ≤ l := by have := hadm.two_b_le_l; omega
    have htri : (2 * triStep (l - b) : ℝ) = (((l - b) * (l - b + 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_triStep (l - b)
    push_cast at htri
    rw [Nat.cast_sub hbl, hb_eq, hl_eq] at htri
    linarith
  -- Step 3: Exact rational difference with Φ(1 - q / p₀)
  let den : ℝ := 8 * (p₀ : ℝ) ^ 3 * ((p₀ : ℝ) - (q : ℝ)) *
      (2 * (m : ℝ) * (p₀ : ℝ) + 1) * (2 * (m : ℝ) * ((p₀ : ℝ) - (q : ℝ)) + 1)
  let num : ℝ := (m : ℝ) * (32 * (p₀ : ℝ) ^ 4 * (q : ℝ) - 80 * (p₀ : ℝ) ^ 3 * (q : ℝ) ^ 2 +
        60 * (p₀ : ℝ) ^ 2 * (q : ℝ) ^ 3 - 16 * (p₀ : ℝ) * (q : ℝ) ^ 4 + 2 * (q : ℝ) ^ 5) +
      (16 * (p₀ : ℝ) ^ 3 * (q : ℝ) - 24 * (p₀ : ℝ) ^ 2 * (q : ℝ) ^ 2 +
        8 * (p₀ : ℝ) * (q : ℝ) ^ 3 - (q : ℝ) ^ 4)
  have hden_pos : 0 < den := by dsimp [den]; positivity
  have hw_flat : 1 - (q : ℝ) / (p₀ : ℝ) = ((p₀ : ℝ) - (q : ℝ)) / (p₀ : ℝ) := by
    field_simp
  have hdiff : ((uncappedHeads b l : ℝ) + (b : ℝ) +
        (uncappedOwnArcs b l : ℝ) / (uncappedHeads b l : ℝ) + 1) / (uncappedDegree b l : ℝ) -
      quarticEnvelope (1 - (q : ℝ) / (p₀ : ℝ)) = num / den := by
    unfold quarticEnvelope
    rw [hk_eq, hr_eq, hA_eq, hb_eq, hw_flat]
    dsimp [num, den]
    have hne1 : (q : ℝ) ≠ 0 := by positivity
    have hne2 : (p₀ : ℝ) ≠ 0 := by positivity
    have hne3 : (p₀ : ℝ) - (q : ℝ) ≠ 0 := by positivity
    have hne4 : 2 * (m : ℝ) * (p₀ : ℝ) + 1 ≠ 0 := by positivity
    have hne5 : 2 * (m : ℝ) * ((p₀ : ℝ) - (q : ℝ)) + 1 ≠ 0 := by positivity
    field_simp
    ring
  -- Bound num ≤ 120 * m * p₀ ^ 6 and den ≥ 8 * p₀ ^ 6 * m ^ 2
  have hq_le_p0 : (q : ℝ) ≤ (p₀ : ℝ) := by linarith
  have hp0_ge2 : (2 : ℝ) ≤ (p₀ : ℝ) := by linarith
  have hnum_ub : num ≤ 120 * (m : ℝ) * (p₀ : ℝ) ^ 6 := by
    dsimp [num]
    have hq3 : (q : ℝ) ^ 3 ≤ (p₀ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hq_le_p0 3
    have hq5 : (q : ℝ) ^ 5 ≤ (p₀ : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hq_le_p0 5
    have h1 : (p₀ : ℝ) ^ 4 * (q : ℝ) ≤ (p₀ : ℝ) ^ 5 := by
      calc (p₀ : ℝ) ^ 4 * (q : ℝ) ≤ (p₀ : ℝ) ^ 4 * (p₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hq_le_p0 (by positivity)
        _ = (p₀ : ℝ) ^ 5 := by ring
    have h2 : (p₀ : ℝ) ^ 2 * (q : ℝ) ^ 3 ≤ (p₀ : ℝ) ^ 5 := by
      calc (p₀ : ℝ) ^ 2 * (q : ℝ) ^ 3 ≤ (p₀ : ℝ) ^ 2 * (p₀ : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hq3 (by positivity)
        _ = (p₀ : ℝ) ^ 5 := by ring
    have h4 : (p₀ : ℝ) ^ 3 * (q : ℝ) ≤ (p₀ : ℝ) ^ 5 := by
      calc (p₀ : ℝ) ^ 3 * (q : ℝ) ≤ (p₀ : ℝ) ^ 3 * (p₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hq_le_p0 (by positivity)
        _ = (p₀ : ℝ) ^ 4 * 1 := by ring
        _ ≤ (p₀ : ℝ) ^ 4 * (p₀ : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (p₀ : ℝ) ^ 5 := by ring
    have h5 : (p₀ : ℝ) * (q : ℝ) ^ 3 ≤ (p₀ : ℝ) ^ 5 := by
      calc (p₀ : ℝ) * (q : ℝ) ^ 3 ≤ (p₀ : ℝ) * (p₀ : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hq3 (by positivity)
        _ = (p₀ : ℝ) ^ 4 * 1 := by ring
        _ ≤ (p₀ : ℝ) ^ 4 * (p₀ : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (p₀ : ℝ) ^ 5 := by ring
    have hm_sum : (m : ℝ) * (32 * ((p₀ : ℝ) ^ 4 * (q : ℝ)) + 60 * ((p₀ : ℝ) ^ 2 * (q : ℝ) ^ 3) +
        2 * (q : ℝ) ^ 5) ≤ 94 * (m : ℝ) * (p₀ : ℝ) ^ 5 := by
      have hlin : 32 * ((p₀ : ℝ) ^ 4 * (q : ℝ)) + 60 * ((p₀ : ℝ) ^ 2 * (q : ℝ) ^ 3) +
          2 * (q : ℝ) ^ 5 ≤ 94 * (p₀ : ℝ) ^ 5 := by linarith
      calc (m : ℝ) * (32 * ((p₀ : ℝ) ^ 4 * (q : ℝ)) + 60 * ((p₀ : ℝ) ^ 2 * (q : ℝ) ^ 3) +
              2 * (q : ℝ) ^ 5)
          ≤ (m : ℝ) * (94 * (p₀ : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hlin (le_of_lt hm_pos)
        _ = 94 * (m : ℝ) * (p₀ : ℝ) ^ 5 := by ring
    have hc_sum : 16 * ((p₀ : ℝ) ^ 3 * (q : ℝ)) + 8 * ((p₀ : ℝ) * (q : ℝ) ^ 3) ≤
        24 * (m : ℝ) * (p₀ : ℝ) ^ 5 := by
      have hlin : 16 * ((p₀ : ℝ) ^ 3 * (q : ℝ)) + 8 * ((p₀ : ℝ) * (q : ℝ) ^ 3) ≤
          24 * (p₀ : ℝ) ^ 5 := by linarith
      calc 16 * ((p₀ : ℝ) ^ 3 * (q : ℝ)) + 8 * ((p₀ : ℝ) * (q : ℝ) ^ 3)
          ≤ 1 * (24 * (p₀ : ℝ) ^ 5) := by linarith
        _ ≤ (m : ℝ) * (24 * (p₀ : ℝ) ^ 5) := mul_le_mul_of_nonneg_right hm_r (by positivity)
        _ = 24 * (m : ℝ) * (p₀ : ℝ) ^ 5 := by ring
    have hp56 : (m : ℝ) * (p₀ : ℝ) ^ 5 ≤ (m : ℝ) * (p₀ : ℝ) ^ 6 := by
      calc (m : ℝ) * (p₀ : ℝ) ^ 5 = ((m : ℝ) * (p₀ : ℝ) ^ 5) * 1 := by ring
        _ ≤ ((m : ℝ) * (p₀ : ℝ) ^ 5) * (p₀ : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (m : ℝ) * (p₀ : ℝ) ^ 6 := by ring
    have hn1 : 0 ≤ (m : ℝ) * (80 * (p₀ : ℝ) ^ 3 * (q : ℝ) ^ 2 +
        16 * (p₀ : ℝ) * (q : ℝ) ^ 4) := by positivity
    have hn2 : 0 ≤ 24 * (p₀ : ℝ) ^ 2 * (q : ℝ) ^ 2 + (q : ℝ) ^ 4 := by positivity
    have h118 : 118 * (m : ℝ) * (p₀ : ℝ) ^ 6 ≤ 120 * (m : ℝ) * (p₀ : ℝ) ^ 6 := by
      have : (0 : ℝ) ≤ (m : ℝ) * (p₀ : ℝ) ^ 6 := by positivity
      linarith
    have hexp : (m : ℝ) * (32 * (p₀ : ℝ) ^ 4 * (q : ℝ) - 80 * (p₀ : ℝ) ^ 3 * (q : ℝ) ^ 2 +
          60 * (p₀ : ℝ) ^ 2 * (q : ℝ) ^ 3 - 16 * (p₀ : ℝ) * (q : ℝ) ^ 4 + 2 * (q : ℝ) ^ 5) +
        (16 * (p₀ : ℝ) ^ 3 * (q : ℝ) - 24 * (p₀ : ℝ) ^ 2 * (q : ℝ) ^ 2 +
          8 * (p₀ : ℝ) * (q : ℝ) ^ 3 - (q : ℝ) ^ 4) =
        (m : ℝ) * (32 * ((p₀ : ℝ) ^ 4 * (q : ℝ)) + 60 * ((p₀ : ℝ) ^ 2 * (q : ℝ) ^ 3) +
          2 * (q : ℝ) ^ 5) +
        (16 * ((p₀ : ℝ) ^ 3 * (q : ℝ)) + 8 * ((p₀ : ℝ) * (q : ℝ) ^ 3)) -
        (m : ℝ) * (80 * (p₀ : ℝ) ^ 3 * (q : ℝ) ^ 2 + 16 * (p₀ : ℝ) * (q : ℝ) ^ 4) -
        (24 * (p₀ : ℝ) ^ 2 * (q : ℝ) ^ 2 + (q : ℝ) ^ 4) := by ring
    rw [hexp]
    linarith
  have hden_lb : 8 * (p₀ : ℝ) ^ 6 * (m : ℝ) ^ 2 ≤ den := by
    dsimp [den]
    have half_p : (p₀ : ℝ) / 2 ≤ (p₀ : ℝ) - (q : ℝ) := by linarith
    have f1 : 4 * (p₀ : ℝ) ^ 4 ≤ 8 * (p₀ : ℝ) ^ 3 * ((p₀ : ℝ) - (q : ℝ)) := by
      calc 4 * (p₀ : ℝ) ^ 4 = 8 * (p₀ : ℝ) ^ 3 * ((p₀ : ℝ) / 2) := by ring
        _ ≤ 8 * (p₀ : ℝ) ^ 3 * ((p₀ : ℝ) - (q : ℝ)) :=
            mul_le_mul_of_nonneg_left half_p (by positivity)
    have f2 : 2 * (m : ℝ) * (p₀ : ℝ) ≤ 2 * (m : ℝ) * (p₀ : ℝ) + 1 := by linarith
    have f3 : (m : ℝ) * (p₀ : ℝ) ≤ 2 * (m : ℝ) * ((p₀ : ℝ) - (q : ℝ)) + 1 := by
      have : (m : ℝ) * (p₀ : ℝ) = 2 * (m : ℝ) * ((p₀ : ℝ) / 2) := by ring
      have : 2 * (m : ℝ) * ((p₀ : ℝ) / 2) ≤ 2 * (m : ℝ) * ((p₀ : ℝ) - (q : ℝ)) :=
        mul_le_mul_of_nonneg_left half_p (by positivity)
      linarith
    have f12 : 8 * (m : ℝ) * (p₀ : ℝ) ^ 5 ≤
        (8 * (p₀ : ℝ) ^ 3 * ((p₀ : ℝ) - (q : ℝ))) * (2 * (m : ℝ) * (p₀ : ℝ) + 1) := by
      have hm1 := mul_le_mul f1 f2 (by positivity) (by positivity)
      linarith [show (4 * (p₀ : ℝ) ^ 4) * (2 * (m : ℝ) * (p₀ : ℝ)) =
        8 * (m : ℝ) * (p₀ : ℝ) ^ 5 by ring]
    have hm2 := mul_le_mul f12 f3 (by positivity) (by positivity)
    linarith [show (8 * (m : ℝ) * (p₀ : ℝ) ^ 5) * ((m : ℝ) * (p₀ : ℝ)) =
      8 * (p₀ : ℝ) ^ 6 * (m : ℝ) ^ 2 by ring]
  have hfrac : num / den ≤ 15 / (m : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hnm : num * (m : ℝ) ≤ 120 * (p₀ : ℝ) ^ 6 * (m : ℝ) ^ 2 := by
      calc num * (m : ℝ) ≤ (120 * (m : ℝ) * (p₀ : ℝ) ^ 6) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_ub (le_of_lt hm_pos)
        _ = 120 * (p₀ : ℝ) ^ 6 * (m : ℝ) ^ 2 := by ring
    linarith
  linarith

theorem nat_cast_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith

theorem coprime_two_pow_odd (k a : ℕ) : Nat.Coprime (2 ^ k) (2 * a + 1) := by
  have hbase : Nat.Coprime 2 (2 * a + 1) := by
    rw [Nat.Coprime, Nat.gcd_rec]
    have hmod : (2 * a + 1) % 2 = 1 := by omega
    rw [hmod, Nat.gcd_one_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul_left hbase

/-- **Main Asymptotic Theorem (`limsup_{r → ∞} c_r / r ≤ C*`)**:
For every `ε > 0`, there exists `R : ℕ` such that for all `r ≥ R`,
`(seymourNumber r : ℝ) / (r : ℝ) < quarticConstant + ε`. -/
theorem eventually_seymourNumber_div_lt_quarticConstant :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (seymourNumber r : ℝ) / (r : ℝ) < quarticConstant + ε := by
  intro ε hε
  rcases exists_quarticRoot_Icc with ⟨ws, hws_lo, hws_hi, hroot⟩
  have hws_half : (1 / 2 : ℝ) ≤ ws := by linarith
  have hws_one : ws ≤ 1 := by linarith
  -- Step 1: Choose dyadic scale p₀ = 2 ^ s with 8 / p₀ ^ 2 < ε / 3 and s ≥ 5
  let s : ℕ := Nat.ceil (24 / ε) + 5
  have hs_ge5 : 5 ≤ s := by dsimp [s]; omega
  let p₀ : ℕ := 2 ^ s
  have hp0_cast : (p₀ : ℝ) = (2 : ℝ) ^ s := by dsimp [p₀]; push_cast; rfl
  have hp0_pos_r : (0 : ℝ) < (p₀ : ℝ) := by rw [hp0_cast]; positivity
  have hs_gt : 24 / ε < (p₀ : ℝ) ^ 2 := by
    have hceil : 24 / ε ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil (24 / ε)
    have hs_cast : (Nat.ceil (24 / ε) : ℝ) + 5 = (s : ℝ) := by dsimp [s]; push_cast; ring
    have hle_pow : (s : ℝ) ≤ (p₀ : ℝ) := by rw [hp0_cast]; exact nat_cast_le_two_pow s
    have hp0_ge5 : (5 : ℝ) ≤ (p₀ : ℝ) := by
      have : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge5
      linarith
    have hp0_lt_sq : (p₀ : ℝ) < (p₀ : ℝ) ^ 2 := by nlinarith
    linarith
  have hdyadic_err : 8 / (p₀ : ℝ) ^ 2 < ε / 3 := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : (24 / ε) * ε < (p₀ : ℝ) ^ 2 * ε :=
      mul_lt_mul_of_pos_right hs_gt hε
    rw [div_mul_cancel₀ 24 (ne_of_gt hε)] at hmul
    linarith
  -- Step 2: Choose odd numerator q = 2 a + 1 approximating (1 - ws) p₀ within 1
  have hp0_double : (p₀ : ℝ) = 2 * ((2 : ℝ) ^ (s - 1)) := by
    rw [hp0_cast]
    have hs_split : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hs_split]
    rw [pow_succ]
    ring
  have hpow_sm1_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by
    have h4 : 4 ≤ s - 1 := by omega
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (s - 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h4
  let x : ℝ := (1 - ws) * ((2 : ℝ) ^ (s - 1))
  have hx_nn : 0 ≤ x := by dsimp [x]; exact mul_nonneg (by linarith) (by positivity)
  let a : ℕ := Nat.floor x
  let q : ℕ := 2 * a + 1
  have hq_pos : 0 < q := by dsimp [q]; omega
  have ha_le : (a : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
  have hq_cast : (q : ℝ) = 2 * (a : ℝ) + 1 := by dsimp [q]; push_cast; ring
  have h2q_le_p0 : 2 * q ≤ p₀ := by
    suffices hreal : (2 * q : ℝ) ≤ (p₀ : ℝ) by exact_mod_cast hreal
    have h1mw : 1 - ws ≤ 46 / 100 := by linarith
    have hx_ub : x ≤ (46 / 100 : ℝ) * ((2 : ℝ) ^ (s - 1)) := by
      dsimp [x]
      exact mul_le_mul_of_nonneg_right h1mw (by positivity)
    rw [hq_cast, hp0_double]
    linarith
  let w : ℝ := 1 - (q : ℝ) / (p₀ : ℝ)
  have hw_lo : (1 / 2 : ℝ) ≤ w := by
    dsimp [w]
    have h2qr : 2 * (q : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast h2q_le_p0
    rw [le_sub_comm, div_le_iff₀ hp0_pos_r]
    linarith
  have hw_hi : w ≤ 1 := by
    dsimp [w]
    have hnn : 0 ≤ (q : ℝ) / (p₀ : ℝ) := by positivity
    linarith
  have hw_sq : (w - ws) ^ 2 ≤ 1 / (p₀ : ℝ) ^ 2 := by
    have hdiff_mul : (w - ws) * (p₀ : ℝ) = (1 - ws) * (p₀ : ℝ) - (q : ℝ) := by
      dsimp [w]
      field_simp
      ring
    have h1mw_p0 : (1 - ws) * (p₀ : ℝ) = 2 * x := by
      dsimp [x]; rw [hp0_double]; ring
    have hbd1 : -(1 : ℝ) ≤ (w - ws) * (p₀ : ℝ) := by
      rw [hdiff_mul, h1mw_p0, hq_cast]; linarith
    have hbd2 : (w - ws) * (p₀ : ℝ) ≤ 1 := by
      rw [hdiff_mul, h1mw_p0, hq_cast]; linarith
    have hsq_mul : ((w - ws) * (p₀ : ℝ)) ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith [show (w - ws) ^ 2 * (p₀ : ℝ) ^ 2 = ((w - ws) * (p₀ : ℝ)) ^ 2 by ring]
  have hPhi_lt : quarticEnvelope w < quarticConstant + ε / 3 := by
    have hquad := quarticEnvelope_le_quarticConstant_add_sq hw_lo hw_hi hws_half hws_one hroot
    have h8 : 8 * (w - ws) ^ 2 ≤ 8 / (p₀ : ℝ) ^ 2 := by
      calc 8 * (w - ws) ^ 2 ≤ 8 * (1 / (p₀ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sq (by norm_num)
        _ = 8 / (p₀ : ℝ) ^ 2 := by ring
    linarith
  -- Step 3: Choose ray multiplier m = m₀ + q * t with 2 p₀ coprime to q and 15 / m < ε / 3
  have hcop : Nat.Coprime (2 * p₀) q := by
    have h2p0 : 2 * p₀ = 2 ^ (s + 1) := by dsimp [p₀]; rw [pow_succ]; ring
    rw [h2p0]
    exact coprime_two_pow_odd (s + 1) a
  rcases exists_mul_add_one_dvd_of_coprime hq_pos hcop with ⟨m₀, hm₀_pos, hm₀_dvd⟩
  let t : ℕ := Nat.ceil (45 / ε) + 1
  let m : ℕ := m₀ + q * t
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_err : 15 / (m : ℝ) < ε / 3 := by
    have ht_gt : 45 / ε < (t : ℝ) := by
      have hc := Nat.le_ceil (45 / ε)
      have hcast : (t : ℝ) = (Nat.ceil (45 / ε) : ℝ) + 1 := by dsimp [t]; push_cast; ring
      linarith
    have hm_ge_t : (t : ℝ) ≤ (m : ℝ) := by
      have hnat : t ≤ m := by
        dsimp [m]
        have : 1 * t ≤ q * t := Nat.mul_le_mul_right t hq_pos
        omega
      exact_mod_cast hnat
    have hm_gt : 45 / ε < (m : ℝ) := lt_of_lt_of_le ht_gt hm_ge_t
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [div_lt_iff₀ hm_pos_r]
    have hmul : (45 / ε) * ε < (m : ℝ) * ε := mul_lt_mul_of_pos_right hm_gt hε
    rw [div_mul_cancel₀ 45 (ne_of_gt hε)] at hmul
    linarith
  -- Step 4: Scale D*(q m, 2 p₀ m) to all r ≥ R via Good.mul_ceil
  have hadm := admissible_coprime_ray hq_pos hm_pos h2q_le_p0 (hm₀_dvd t)
  have hray_le := uncappedRatio_coprime_ray_le hq_pos hm_pos h2q_le_p0 (hm₀_dvd t)
  let r₀ : ℕ := uncappedDegree (q * m) (2 * p₀ * m)
  let t₀ : ℕ := uncappedBound (q * m) (2 * p₀ * m)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hadm.l_pos hadm.l_le_deg
  have hr₀_pos_r : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀_pos
  have hratio_lt : (t₀ : ℝ) / (r₀ : ℝ) < quarticConstant + 2 * ε / 3 := by
    dsimp [t₀, r₀, w] at hray_le hPhi_lt ⊢
    linarith
  let R : ℕ := Nat.ceil (3 * (t₀ : ℝ) / ε) + 1
  refine ⟨R, fun r hr => ?_⟩
  have hr_pos : 0 < r := by dsimp [R] at hr; omega
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hseym := seymourNumber_le_uncapped_mul_ceil hadm r
  change seymourNumber r ≤ t₀ * ((r + r₀ - 1) / r₀) at hseym
  have hceil_nat : ((r + r₀ - 1) / r₀) * r₀ ≤ r + r₀ := by
    have hle := Nat.div_mul_le_self (r + r₀ - 1) r₀
    omega
  have hceil_r : (((r + r₀ - 1) / r₀ : ℕ) : ℝ) ≤ (r : ℝ) / (r₀ : ℝ) + 1 := by
    rw [← div_add_same (ne_of_gt hr₀_pos_r), le_div_iff₀ hr₀_pos_r]
    exact_mod_cast hceil_nat
  have hseym_r : (seymourNumber r : ℝ) ≤ (t₀ : ℝ) * ((r : ℝ) / (r₀ : ℝ) + 1) := by
    calc (seymourNumber r : ℝ)
        ≤ (t₀ : ℝ) * (((r + r₀ - 1) / r₀ : ℕ) : ℝ) := by exact_mod_cast hseym
      _ ≤ (t₀ : ℝ) * ((r : ℝ) / (r₀ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hceil_r (by positivity)
  have hdiv_r : (seymourNumber r : ℝ) / (r : ℝ) ≤ (t₀ : ℝ) / (r₀ : ℝ) + (t₀ : ℝ) / (r : ℝ) := by
    rw [div_le_iff₀ hr_pos_r]
    have hident : ((t₀ : ℝ) / (r₀ : ℝ) + (t₀ : ℝ) / (r : ℝ)) * (r : ℝ) =
        (t₀ : ℝ) * ((r : ℝ) / (r₀ : ℝ) + 1) := by
      field_simp
    linarith
  have htail_lt : (t₀ : ℝ) / (r : ℝ) < ε / 3 := by
    have hR_gt : 3 * (t₀ : ℝ) / ε < (r : ℝ) := by
      have hc := Nat.le_ceil (3 * (t₀ : ℝ) / ε)
      have hR_cast : (R : ℝ) = (Nat.ceil (3 * (t₀ : ℝ) / ε) : ℝ) + 1 := by
        dsimp [R]; push_cast; ring
      have hr_ge : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    rw [div_lt_iff₀ hr_pos_r]
    have hmul : (3 * (t₀ : ℝ) / ε) * ε < (r : ℝ) * ε := mul_lt_mul_of_pos_right hR_gt hε
    rw [div_mul_cancel₀ (3 * (t₀ : ℝ)) (ne_of_gt hε)] at hmul
    linarith
  linarith

/-- Explicit eventual strict improvement below `38091 / 50000 < 3 - √5`. -/
theorem eventually_seymourNumber_div_lt_three_sub_sqrt_five :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (seymourNumber r : ℝ) / (r : ℝ) < (38091 / 50000 : ℝ) ∧
      (38091 / 50000 : ℝ) < 3 - Real.sqrt 5 := by
  have hencl := quarticConstant_enclosure
  have hgap : 0 < (38091 / 50000 : ℝ) - quarticConstant := by
    linarith [hencl.2.1, hencl.2.2.1, hencl.2.2.2.1]
  rcases eventually_seymourNumber_div_lt_quarticConstant
      ((38091 / 50000 : ℝ) - quarticConstant) hgap with ⟨R, hR⟩
  refine ⟨R, fun r hr => ⟨?_, hencl.2.2.2.2⟩⟩
  have hlt := hR r hr
  linarith

end TruthMines.OpenlyDisjointCycles
