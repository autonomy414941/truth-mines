/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Core.Combinatorics.OrderStatisticTuran
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions and Claims for Calibrated Turán `(r + ρ, r)`-Systems and Covering Codes

Declares `calibratedRoot`, `muStar`, `pikhurkoRoot`, `muPikhurko`, `IsAsymmetricCoveringCode`,
`minAsymmetricCoveringCodeSize`, `IsInsertionCoveringCode`, `minInsertionCoveringCodeSize`,
and the four settled headline claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CalibratedTuranSystems

open scoped BigOperators
open Filter Topology
open TruthMines.Core.Combinatorics.OrderStatisticTuran

noncomputable section

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma calibrated_root_exists_unique (ρ : ℕ) (hρ : 2 ≤ ρ) :
    ∃! w : ℝ, (ρ : ℝ) < w ∧ Real.exp (w - 1) = w ^ ρ := by
  have hρR : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
  let h : ℝ → ℝ := fun w => w - 1 - (ρ : ℝ) * Real.log w
  have hh_cont : ContinuousOn h (Set.Icc (ρ : ℝ) (4 * (ρ : ℝ) ^ 2)) := by
    refine (continuous_id.sub continuous_const).continuousOn.sub ?_
    refine continuousOn_const.mul (Real.continuousOn_log.mono ?_)
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hρ_pos hx.1)
  have hh_lo : h (ρ : ℝ) < 0 := by
    dsimp only [h]
    rcases eq_or_lt_of_le hρ with rfl | hρ3
    · have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        exact exp_half_lt_two
      push_cast
      linarith
    · have h3le : (3 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ3
      have h1_lt_log : 1 < Real.log (ρ : ℝ) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
        exact lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3le
      nlinarith
  have hh_hi : 0 < h (4 * (ρ : ℝ) ^ 2) := by
    dsimp only [h]
    have hlog_le : Real.log (2 * (ρ : ℝ)) ≤ 2 * (ρ : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_sq : Real.log (4 * (ρ : ℝ) ^ 2) = 2 * Real.log (2 * (ρ : ℝ)) := by
      have h4 : (4 : ℝ) * (ρ : ℝ) ^ 2 = (2 * (ρ : ℝ)) ^ 2 := by ring
      rw [h4, Real.log_pow]
      norm_num
    rw [hlog_sq]
    nlinarith
  have hle_iv : (ρ : ℝ) ≤ 4 * (ρ : ℝ) ^ 2 := by nlinarith
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hle_iv hh_cont ⟨le_of_lt hh_lo, le_of_lt hh_hi⟩
  have hw_gt : (ρ : ℝ) < w := by
    rcases eq_or_lt_of_le hw_mem.1 with rfl | hlt
    · exact absurd hw_eq (ne_of_lt hh_lo)
    · exact hlt
  have hh_strict : StrictMonoOn h (Set.Ici (ρ : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (ρ : ℝ)) ?_ ?_
    · refine (continuous_id.sub continuous_const).continuousOn.sub ?_
      refine continuousOn_const.mul (Real.continuousOn_log.mono ?_)
      intro x hx
      exact ne_of_gt (lt_of_lt_of_le hρ_pos hx)
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : (0 : ℝ) < x := lt_trans hρ_pos hx
      have hderiv : HasDerivAt h (1 - (ρ : ℝ) / x) x := by
        have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
        have h2 : HasDerivAt (fun t : ℝ => (ρ : ℝ) * Real.log t) ((ρ : ℝ) * x⁻¹) x :=
          (Real.hasDerivAt_log (ne_of_gt hx_pos)).const_mul (ρ : ℝ)
        have hsub : HasDerivAt (fun t : ℝ => t - 1 - (ρ : ℝ) * Real.log t) (1 - (ρ : ℝ) * x⁻¹) x := by
          convert h1.sub h2 using 1
        simpa [h, div_eq_mul_inv] using hsub
      rw [hderiv.deriv]
      rw [sub_pos, div_lt_one hx_pos]
      exact hx
  have hw_exp : Real.exp (w - 1) = w ^ ρ := by
    have hw_pos : 0 < w := lt_trans hρ_pos hw_gt
    have : w - 1 = (ρ : ℝ) * Real.log w := sub_eq_zero.mp hw_eq
    rw [this, ← Real.rpow_natCast w ρ, Real.rpow_def_of_pos hw_pos, mul_comm]
  refine ⟨w, ⟨hw_gt, hw_exp⟩, ?_⟩
  intro w' ⟨hw'_gt, hw'_exp⟩
  have hw'_pos : 0 < w' := lt_trans hρ_pos hw'_gt
  have hw'_eq : h w' = 0 := by
    dsimp only [h]
    have hlog_eq : Real.log (Real.exp (w' - 1)) = Real.log (w' ^ ρ) := congrArg Real.log hw'_exp
    rw [Real.log_exp, Real.log_pow] at hlog_eq
    linarith
  have hw_eq0 : h w = 0 := hw_eq
  rcases lt_trichotomy w' w with hlt | heq | hgt
  · exact absurd (hh_strict (le_of_lt hw'_gt) (le_of_lt hw_gt) hlt) (by rw [hw'_eq, hw_eq0]; exact lt_irrefl 0)
  · exact heq
  · exact absurd (hh_strict (le_of_lt hw_gt) (le_of_lt hw'_gt) hgt) (by rw [hw'_eq, hw_eq0]; exact lt_irrefl 0)

/-- The calibrated asymptotic aspect-ratio root `w_ρ > ρ` solving `exp(w - 1) = w^ρ`. -/
def calibratedRoot (ρ : ℕ) : ℝ :=
  if hρ : 2 ≤ ρ then Classical.choose (calibrated_root_exists_unique ρ hρ) else 2


/-- Universal calibrated Turán constant `μ_ρ^* = (w_ρ + 1)^(ρ + 1) / w_ρ^ρ` for `ρ ≥ 2`. -/
def muStar (ρ : ℕ) : ℝ :=
  (calibratedRoot ρ + 1) ^ (ρ + 1) / (calibratedRoot ρ) ^ ρ

lemma pikhurko_root_exists_unique (ρ : ℕ) (hρ : 1 ≤ ρ) :
    ∃! c : ℝ, 0 < c ∧ Real.exp c = (c + 1) ^ (ρ + 1) := by
  have hρR : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  let h : ℝ → ℝ := fun c => c - ((ρ : ℝ) + 1) * Real.log (c + 1)
  have hh_cont : ContinuousOn h (Set.Icc (ρ : ℝ) (16 * ((ρ : ℝ) + 1) ^ 2)) := by
    refine continuousOn_id.sub (continuousOn_const.mul
      (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_))
    intro x hx; exact ne_of_gt (by linarith [hx.1, hρR])
  have hh_lo : h (ρ : ℝ) < 0 := by
    dsimp only [h]
    have hexp : Real.exp ((ρ : ℝ) / ((ρ : ℝ) + 1)) < (ρ : ℝ) + 1 := by
      have hlt1 : (ρ : ℝ) / ((ρ : ℝ) + 1) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have hexp1 : Real.exp ((ρ : ℝ) / ((ρ : ℝ) + 1)) < Real.exp 1 := Real.exp_lt_exp.mpr hlt1
      have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rcases eq_or_lt_of_le hρ with rfl | hρ2
      · norm_num
        exact exp_half_lt_two
      · have : (3 : ℝ) ≤ (ρ : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ ρ + 1)
        linarith
    have hlog : (ρ : ℝ) / ((ρ : ℝ) + 1) < Real.log ((ρ : ℝ) + 1) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
      exact hexp
    have hmul := mul_lt_mul_of_pos_left hlog (by linarith : (0 : ℝ) < (ρ : ℝ) + 1)
    rw [mul_div_cancel₀ _ (by linarith)] at hmul
    linarith
  have hh_hi : 0 < h (16 * ((ρ : ℝ) + 1) ^ 2) := by
    dsimp only [h]
    have hle_sub : 16 * ((ρ : ℝ) + 1) ^ 2 + 1 ≤ (5 * ((ρ : ℝ) + 1)) ^ 2 := by nlinarith
    have hlog1 : Real.log (16 * ((ρ : ℝ) + 1) ^ 2 + 1) ≤ Real.log ((5 * ((ρ : ℝ) + 1)) ^ 2) :=
      Real.log_le_log (by positivity) hle_sub
    have hlog2 : Real.log ((5 * ((ρ : ℝ) + 1)) ^ 2) = 2 * Real.log (5 * ((ρ : ℝ) + 1)) := by
      rw [Real.log_pow]; norm_num
    have hlog3 : Real.log (5 * ((ρ : ℝ) + 1)) ≤ 5 * ((ρ : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    nlinarith
  have hle_iv : (ρ : ℝ) ≤ 16 * ((ρ : ℝ) + 1) ^ 2 := by nlinarith
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hle_iv hh_cont ⟨le_of_lt hh_lo, le_of_lt hh_hi⟩
  have hc_gt_ρ : (ρ : ℝ) < c := by
    rcases eq_or_lt_of_le hc_mem.1 with rfl | hlt
    · exact absurd hc_eq (ne_of_lt hh_lo)
    · exact hlt
  have hc_pos : 0 < c := lt_trans (by linarith) hc_gt_ρ
  have hh_deriv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt h (1 - ((ρ : ℝ) + 1) / (x + 1)) x := by
    intro x hx
    have h1 := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ => ((ρ : ℝ) + 1) * Real.log (t + 1))
        (((ρ : ℝ) + 1) * (x + 1)⁻¹) x := by
      have hlog := (Real.hasDerivAt_log (by linarith : x + 1 ≠ 0)).comp x ((hasDerivAt_id x).add_const 1)
      simpa using hlog.const_mul ((ρ : ℝ) + 1)
    have hsub : HasDerivAt (fun t : ℝ => t - ((ρ : ℝ) + 1) * Real.log (t + 1)) (1 - ((ρ : ℝ) + 1) * (x + 1)⁻¹) x := by
      convert h1.sub h2 using 1; all_goals (try ext t; simp)
    simpa [h, div_eq_mul_inv] using hsub
  have hh_anti : StrictAntiOn h (Set.Icc 0 (ρ : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (ρ : ℝ)) ?_ ?_
    · refine continuousOn_id.sub (continuousOn_const.mul
        (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_))
      intro x hx; exact ne_of_gt (by linarith [hx.1])
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hh_deriv x (le_of_lt hx.1)).deriv, sub_neg, one_lt_div (by linarith [hx.1])]
      linarith [hx.2]
  have hh_mono : StrictMonoOn h (Set.Ici (ρ : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (ρ : ℝ)) ?_ ?_
    · refine continuousOn_id.sub (continuousOn_const.mul
        (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_))
      intro x hx; exact ne_of_gt (by linarith [Set.mem_Ici.mp hx, hρR])
    · intro x hx
      rw [interior_Ici] at hx
      have hx_gt : (ρ : ℝ) < x := hx
      rw [(hh_deriv x (by linarith)).deriv, sub_pos, div_lt_one (by linarith)]
      linarith
  have hc_exp : Real.exp c = (c + 1) ^ (ρ + 1) := by
    have hce : c = ((ρ : ℝ) + 1) * Real.log (c + 1) := sub_eq_zero.mp hc_eq
    conv_lhs => rw [hce]
    rw [← Real.rpow_natCast (c + 1) (ρ + 1), Real.rpow_def_of_pos (by linarith)]
    push_cast; ring_nf
  refine ⟨c, ⟨hc_pos, hc_exp⟩, ?_⟩
  intro c' ⟨hc'_pos, hc'_exp⟩
  have hc'_eq : h c' = 0 := by
    dsimp only [h]
    have hlog := congrArg Real.log hc'_exp
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  by_cases hc'_le : c' ≤ (ρ : ℝ)
  · have h0 : h 0 = 0 := by simp [h]
    exact absurd (hh_anti (Set.left_mem_Icc.mpr (by linarith)) ⟨le_of_lt hc'_pos, hc'_le⟩ hc'_pos)
      (by rw [h0, hc'_eq]; exact lt_irrefl 0)
  · have hc'_gt : (ρ : ℝ) < c' := lt_of_not_ge hc'_le
    rcases lt_trichotomy c' c with hlt | heq | hgt
    · exact absurd (hh_mono (le_of_lt hc'_gt) (le_of_lt hc_gt_ρ) hlt)
        (by rw [hc'_eq, hc_eq]; exact lt_irrefl 0)
    · exact heq
    · exact absurd (hh_mono (le_of_lt hc_gt_ρ) (le_of_lt hc'_gt) hgt)
        (by rw [hc'_eq, hc_eq]; exact lt_irrefl 0)

/-- Pikhurko's (2025) positive root `c_0(ρ) > 0` solving `exp(c) = (c + 1)^(ρ + 1)`. -/
def pikhurkoRoot (ρ : ℕ) : ℝ :=
  if hρ : 1 ≤ ρ then Classical.choose (pikhurko_root_exists_unique ρ hρ) else 1

/-- Pikhurko's (2025, *Adv. Math.* **464**, Theorem 1.2) asymptotic Turán constant
`μ_ρ^{Pik} = (c_0 + 1)^(ρ + 1) / c_0^ρ`. -/
def muPikhurko (ρ : ℕ) : ℝ :=
  (pikhurkoRoot ρ + 1) ^ (ρ + 1) / (pikhurkoRoot ρ) ^ ρ

/-- A binary code `D ⊆ (Fin n → Fin 2)` is an asymmetric covering code of
radius `ρ` if every binary vector `y` covers some codeword `x ∈ D` with
`x ≤ y` coordinatewise and Hamming weight difference at most `ρ` (i.e.,
`supp(x) ⊆ supp(y)` and `|supp(y) \ supp(x)| ≤ ρ`).

Note on orientation equivalence: Cooper–Ellis–Kahng (2002) and
Gao–Kuang–Pikhurko–Wang (`arXiv:2608.23967v1`, Section 2) write the dual
inclusion where every vector `z` is covered by some codeword `c` with `z ≤ c`
coordinatewise and `wt(c) ≤ wt(z) + ρ`. Bitwise complementation (`v ↦ 1^n ⊕ v`)
is an involution on `Fin n → Fin 2` reversing coordinatewise order and
preserving Hamming weight differences, giving a cardinality-preserving bijection
between codes under the two conventions; hence `minAsymmetricCoveringCodeSize n ρ`
equals `K^+(n, ρ)` identically. -/
def IsAsymmetricCoveringCode (n ρ : ℕ) (D : Finset (Fin n → Fin 2)) : Prop :=
  ∀ y : Fin n → Fin 2, ∃ x ∈ D,
    (∀ i : Fin n, x i ≤ y i) ∧ (∑ i : Fin n, (y i : ℕ)) ≤ (∑ i : Fin n, (x i : ℕ)) + ρ

/-- The minimum cardinality `K^+(n, ρ)` of a binary asymmetric covering code of
length `n` and radius `ρ`. -/
noncomputable def minAsymmetricCoveringCodeSize (n ρ : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : Finset (Fin n → Fin 2), IsAsymmetricCoveringCode n ρ D ∧ D.card = m}

def IsInsertionCoveringCode (n s r : ℕ) (C : Finset (Fin r → Fin n)) : Prop :=
  ∀ y : Fin s → Fin n, ∃ x ∈ C, List.Sublist (List.ofFn x) (List.ofFn y)

/-- Minimum cardinality `K_n(s, r)` of an `(s, r)`-insertion covering code over `[n]`. -/
noncomputable def minInsertionCoveringCodeSize (n s r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ C : Finset (Fin r → Fin n), IsInsertionCoveringCode n s r C ∧ C.card = m}


/-- **Odd-Total-Order Refinement of the Symmetric Two-Block Bound of Gao–Kuang–Pikhurko–Wang**. -/
def CalibratedOddShiftTuranImprovement : Prop :=
  ∀ ⦃n r ρ : ℕ⦄, r + ρ ≤ n → 1 ≤ ρ → ρ + 1 ≤ r → (r + ρ) % 2 = 1 →
    turanRatio n (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ)) ∧
    turanDensity (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ))

/-- **Universal Asymptotic Turán `(r + ρ, r)`-System Dominance (`ρ ≥ 2`)**. -/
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

/-- **Growing-Shift Turán Exponent Sharpening in the Liu–Pikhurko Theorem 2(ii) Regime**. -/
def CalibratedGrowingShiftTuranSharpening : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ (ρ₀ : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ ⦃ρ r n : ℕ⦄, ρ₀ ≤ ρ → (ρ : ℝ) ≤ δ * (r : ℝ) → r + ρ ≤ n →
        ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
          Real.exp ((1 + ε) * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε) * (ρ : ℝ) * Real.log (ρ : ℝ)

/-- **Asymmetric Binary and Insertion Covering Code Asymptotic Records (`ρ ≥ 2`)**. -/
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

/-! ## Claims -/

def Claim.calibratedOddShiftTuranImprovement : Prop :=
  CalibratedOddShiftTuranImprovement

def Claim.calibratedUniversalAsymptoticTuranDominance : Prop :=
  CalibratedUniversalAsymptoticTuranDominance

def Claim.calibratedGrowingShiftTuranSharpening : Prop :=
  CalibratedGrowingShiftTuranSharpening

def Claim.calibratedCoveringCodeRecords : Prop :=
  CalibratedCoveringCodeRecords

end

end TruthMines.Results.CalibratedTuranSystems
