module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Real beta integrals and the fundamental theorem on open intervals -/

@[expose] public section

open scoped BigOperators
open MeasureTheory Filter Set Topology

namespace TruthMines.Core.Analysis.BetaIntegral

/-- Fundamental theorem of calculus on a bounded open interval `(a, b)` for functions with
one-sided limits at the endpoints and integrable derivative on `(a, b)`. -/
lemma integral_Ioo_of_hasDerivAt_of_tendsto {a b l₁ l₂ : ℝ} (hab : a < b) {F F' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hint : IntegrableOn F' (Set.Ioo a b))
    (hl₁ : Tendsto F (𝓝[>] a) (𝓝 l₁))
    (hl₂ : Tendsto F (𝓝[<] b) (𝓝 l₂)) :
    (∫ x in Set.Ioo a b, F' x) = l₂ - l₁ := by
  let δ : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 3)
  let an : ℕ → ℝ := fun n ↦ a + δ n
  let bn : ℕ → ℝ := fun n ↦ b - δ n
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos (by linarith) (by positivity)
  have hδ_small : ∀ n : ℕ, 2 * δ n < b - a := by
    intro n
    dsimp only [δ]
    have hden : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < (n : ℝ) + 3 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith
  have han_gt : ∀ n : ℕ, a < an n := fun n ↦ by dsimp only [an]; linarith [hδ_pos n]
  have hbn_lt : ∀ n : ℕ, bn n < b := fun n ↦ by dsimp only [bn]; linarith [hδ_pos n]
  have hab_n : ∀ n : ℕ, an n < bn n := fun n ↦ by
    dsimp only [an, bn]; linarith [hδ_small n]
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [δ] using tendsto_const_nhds.div_atTop h1
  have han_tendsto : Tendsto an atTop (𝓝[>] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall han_gt⟩
    simpa [an] using tendsto_const_nhds.add hδ_zero
  have hbn_tendsto : Tendsto bn atTop (𝓝[<] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hbn_lt⟩
    simpa [bn] using tendsto_const_nhds.sub hδ_zero
  have hRHS : Tendsto (fun n : ℕ ↦ F (bn n) - F (an n)) atTop (𝓝 (l₂ - l₁)) :=
    (hl₂.comp hbn_tendsto).sub (hl₁.comp han_tendsto)
  have hFTC : ∀ n : ℕ, (∫ x in Set.Ioo (an n) (bn n), F' x) = F (bn n) - F (an n) := by
    intro n
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt (hab_n n))]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro x hx
      rw [Set.uIcc_of_le (le_of_lt (hab_n n))] at hx
      exact hderiv x ⟨lt_of_lt_of_le (han_gt n) hx.1, lt_of_le_of_lt hx.2 (hbn_lt n)⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt (hab_n n))]
      exact hint.mono_set fun x hx ↦ ⟨lt_trans (han_gt n) hx.1, lt_trans hx.2 (hbn_lt n)⟩
  -- Apply dominated convergence on `volume.restrict (Ioo a b)` to indicator functions.
  let g : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioo (an n) (bn n)).indicator F'
  have hg_int_eq : ∀ n : ℕ, (∫ x in Set.Ioo a b, g n x) = F (bn n) - F (an n) := by
    intro n
    dsimp only [g]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Set.Ioo a b ∩ Set.Ioo (an n) (bn n) = Set.Ioo (an n) (bn n) :=
      Set.inter_eq_right.mpr fun x hx ↦ ⟨lt_trans (han_gt n) hx.1, lt_trans hx.2 (hbn_lt n)⟩
    rw [hinter, hFTC n]
  have hLHS : Tendsto (fun n : ℕ ↦ ∫ x in Set.Ioo a b, g n x) atTop (𝓝 (∫ x in Set.Ioo a b, F' x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖F' x‖)
      (fun n ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo)
      hint.norm (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · dsimp only [g]
      by_cases hx : x ∈ Set.Ioo (an n) (bn n)
      · simp [hx]
      · simp [hx]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1 : ∀ᶠ n : ℕ in atTop, an n < x :=
        (han_tendsto.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hx.1)
      have h2 : ∀ᶠ n : ℕ in atTop, x < bn n :=
        (hbn_tendsto.mono_right nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hx.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1, h2] with n h1n h2n
      dsimp only [g]
      rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨h1n, h2n⟩)]
  simp_rw [hg_int_eq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

lemma integrableOn_rpow_Ioo_zero_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ r) (Set.Ioo (0 : ℝ) 1) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h

lemma integrableOn_one_sub_rpow_Ioo_zero_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ r) (Set.Ioo (0 : ℝ) 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr).comp_sub_left 1
  have h' : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ r) volume 0 1 := by
    simpa using h.symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h'

lemma integrableOn_beta_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) := by
  let C1 : ℝ := max 1 ((2 : ℝ) ^ (1 - v))
  let C2 : ℝ := max 1 ((2 : ℝ) ^ (1 - u))
  have hdom : IntegrableOn (fun s : ℝ ↦ C1 * s ^ (u - 1) + C2 * (1 - s) ^ (v - 1))
      (Set.Ioo (0 : ℝ) 1) :=
    ((integrableOn_rpow_Ioo_zero_one (by linarith : -1 < u - 1)).const_mul C1).add
      ((integrableOn_one_sub_rpow_Ioo_zero_one (by linarith : -1 < v - 1)).const_mul C2)
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    have h1ms : (1 : ℝ) - s ≠ 0 := by linarith [hs.2]
    refine ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hs.1))).mul
      (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
        (Or.inl h1ms))).continuousWithinAt
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 < s := hs.1
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  have hnn : 0 ≤ s ^ (u - 1) * (1 - s) ^ (v - 1) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hs0) _) (Real.rpow_nonneg (le_of_lt h1ms) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hrpow_bd : ∀ {x r : ℝ}, (1 / 2 : ℝ) ≤ x → x ≤ 1 → x ^ r ≤ max 1 ((2 : ℝ) ^ (-r)) := by
    intro x r hx1 hx2
    by_cases hr0 : 0 ≤ r
    · exact le_trans (Real.rpow_le_one (by linarith) hx2 hr0) (le_max_left _ _)
    · push Not at hr0
      have hinv : (2 : ℝ) ^ (-r) = (1 / 2 : ℝ) ^ r := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num)]
      have hle : x ^ r ≤ (1 / 2 : ℝ) ^ r :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx1 (le_of_lt hr0)
      rw [← hinv] at hle
      exact le_trans hle (le_max_right _ _)
  rcases le_or_gt s (1 / 2 : ℝ) with hle | hgt
  · have hbd1 : (1 - s) ^ (v - 1) ≤ C1 := by
      have := hrpow_bd (r := v - 1) (by linarith : (1 / 2 : ℝ) ≤ 1 - s) (by linarith)
      simpa [C1, neg_sub] using this
    have hC2_nn : 0 ≤ C2 * (1 - s) ^ (v - 1) :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (le_of_lt h1ms) _)
    calc s ^ (u - 1) * (1 - s) ^ (v - 1)
        ≤ s ^ (u - 1) * C1 := mul_le_mul_of_nonneg_left hbd1 (Real.rpow_nonneg (le_of_lt hs0) _)
      _ = C1 * s ^ (u - 1) := mul_comm _ _
      _ ≤ C1 * s ^ (u - 1) + C2 * (1 - s) ^ (v - 1) := le_add_of_nonneg_right hC2_nn
  · have hbd2 : s ^ (u - 1) ≤ C2 := by
      have := hrpow_bd (r := u - 1) (le_of_lt hgt) (le_of_lt hs.2)
      simpa [C2, neg_sub] using this
    have hC1_nn : 0 ≤ C1 * s ^ (u - 1) :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (le_of_lt hs0) _)
    calc s ^ (u - 1) * (1 - s) ^ (v - 1)
        ≤ C2 * (1 - s) ^ (v - 1) :=
          mul_le_mul_of_nonneg_right hbd2 (Real.rpow_nonneg (le_of_lt h1ms) _)
      _ ≤ C1 * s ^ (u - 1) + C2 * (1 - s) ^ (v - 1) := le_add_of_nonneg_left hC1_nn

/-- Real Beta integral identity from Mathlib's `Complex.betaIntegral_eq_Gamma_mul_div`. -/
lemma real_betaIntegral_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hC := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ)
    (by simpa using hu) (by simpa using hv)
  have hLHS : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ s in Set.Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hclm := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (integrableOn_beta_Ioo hu hv)
    change _ = Complex.ofRealCLM (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1))
    rw [← hclm]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have h1ms : 0 ≤ 1 - s := by linarith [hs.2]
    change (s : ℂ) ^ ((u : ℂ) - 1) * (1 - (s : ℂ)) ^ ((v : ℂ) - 1) =
      ((s ^ (u - 1) * (1 - s) ^ (v - 1) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hs0, Complex.ofReal_cpow h1ms]
    push_cast
    rfl
  have hRHS : Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ) / Complex.Gamma ((u : ℂ) + (v : ℂ)) =
      ((Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hLHS, hRHS] at hC
  exact Complex.ofReal_injective hC

end TruthMines.Core.Analysis.BetaIntegral
