module

public import TruthMines.Results.AngularLehmer.Comparison

/-!
# A quantitative gap from a bound on angular moments
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

/-- The arithmetic input. Matching the first N power sums requires
unbounded total squared binomial multiplicities. -/
def Crosses (U : Series) :=
  ∀ T : ℝ, 1 ≤ T → ∃ N e, 0 < N ∧ fits U e N ∧ cost e (N-1) ≤ T ∧ T < cost e N

theorem gap {U A : Series} {m T : ℝ} {R : ℕ} (h : Scale R T)
    (hu : Crosses U) (ctrl : Controlled U A m) (hm : 0 ≤ m)
    (ha : ∀ N, 32 * level R ^ 2 * mass (Icc 1 N) (sample A) ≤ T) :
    1 < 20000 * m * level R ^ 4 * T := by
  by_contra! tiny
  obtain ⟨N,e,hn,hf,hp,hb⟩ := hu T h.base
  have ht := h.base
  have hl := level_one h.pos
  have pos := zero_lt_one.trans_le hl
  have h₀ : fits U e (N-1) :=
    fun i hi => hf i ((Icc_subset_Icc_right (Nat.sub_le N 1)) hi)
  have hc : ((active e (N-1)).card : ℝ) ≤ 2*T := (card_active ..).trans (by linarith)
  have h₁ : ((active e N).card : ℝ) ≤ 2*T := (last_card hn e).trans (by linarith)
  have h₂ := (forward_mass h h₀ hc).trans (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 4 * level R ^ 2))
  have h₃ : mass (Icc 1 N) (sample A) ≤ T := by
    refine le_trans ?_ (ha N)
    exact le_mul_of_one_le_left (mass_pos ..) (by nlinarith)
  have approx := fun n hn => ctrl.close h hm tiny h₂ h₃ (n := n) hn
  have est := backward_mass h hf h₁ (by positivity) approx
  rw [show level R ^ 2 * (1 / (10 * level R))^2 = 1/100 by field_simp; ring] at est
  linarith only [ha N,est,hb,ht]

/-- Convenient choice of cutoff. -/
def cutoff (k : ℕ) := k^8
def threshold (k : ℕ) := (k:ℝ)^2 * level (cutoff k)^2

theorem log_cost (k : ℕ) : level (cutoff k) ≤ 8 * (1 + Real.log k) := by
  rw [level,cutoff,Nat.cast_pow,Real.log_pow]
  norm_num; linarith

theorem scale_of_large {k : ℕ} (hk : 2000 ≤ k) : Scale (cutoff k) (threshold k) := by
  have hx : (2000 : ℝ) ≤ k := by exact_mod_cast hk
  have hv : 1 ≤ (k:ℝ) := by linarith
  have hp : 1 ≤ cutoff k := one_le_pow₀ (by omega : 1 ≤ k)
  refine ⟨hp,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hv) (one_le_pow₀ (level_one hp)),?_⟩
  have ht : level (cutoff k) ≤ 8 * k := by
    linarith only [log_cost k,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hv)]
  have he : 400 * level (cutoff k)^4 ≤ (k:ℝ)^6 := by
    have hu := pow_le_pow_left₀ (zero_le_one.trans (level_one hp)) ht 4
    have hz : (2000:ℝ)^2 ≤ (k:ℝ)^2 := by gcongr
    linarith only [hu,mul_le_mul_of_nonneg_right hz (show (0:ℝ) ≤ k^4 by positivity),
      show (0:ℝ) ≤ k^4 by positivity]
  unfold threshold
  conv_rhs => rw [cutoff,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (k:ℝ))]

theorem quantitative {U A : Series} {m : ℝ} {k : ℕ} (hk : 2000 ≤ k)
    (hu : Crosses U) (ctrl : Controlled U A m) (hm : 0 ≤ m)
    (ha : ∀ N, 32 * mass (Icc 1 N) (sample A) ≤ (k:ℝ)^2) :
    1 < 20000 * m * (k:ℝ)^2 * (8 * (1 + Real.log k))^6 := by
  have sc := scale_of_large hk
  have bound (N : ℕ) : 32 * level (cutoff k)^2 * mass (Icc 1 N) (sample A) ≤ threshold k := by
    unfold threshold
    linarith only [mul_le_mul_of_nonneg_right (ha N) (sq_nonneg (level (cutoff k)))]
  have he := gap sc hu ctrl hm bound
  unfold threshold at he
  have hh := pow_le_pow_left₀ (zero_le_one.trans (level_one sc.pos)) (log_cost k) 6
  linarith only [he,mul_le_mul_of_nonneg_left hh (show 0 ≤ m * (k:ℝ)^2 by positivity)]

end TruthMines.Results.AngularLehmer
