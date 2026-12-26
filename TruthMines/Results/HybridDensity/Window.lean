module

public import TruthMines.Results.HybridDensity.Weight
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A smooth logarithmic cutoff and its inverse Fourier representation

The factor `2π` in the cutoff cancels the Fourier normalization. Thus the
frequency parameter for the unshifted logarithm of an integer is `t / L`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open Complex MeasureTheory
open scoped FourierTransform SchwartzMap

/-- Inner and outer radii on the scale of the logarithm. -/
structure Cutoff where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

namespace Cutoff

variable {L : ℝ}

def bump (P : Cutoff) : ContDiffBump (0 : ℝ) :=
  ⟨P.a / (2 * Real.pi), P.b / (2 * Real.pi), div_pos P.pos (by positivity),
    (div_lt_div_iff_of_pos_right (by positivity)).mpr P.lt⟩

def profile (P : Cutoff) : SchwartzMap ℝ ℂ :=
  let f := bump P
  have h : HasCompactSupport (Complex.ofRealCLM ∘ f) := f.hasCompactSupport.comp_left rfl
  h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contDiff)

def window (P : Cutoff) (L : ℝ) (n : ℕ) : ℂ :=
  profile P (Real.log n / (2 * Real.pi * L))

theorem norm_window (P : Cutoff) (L : ℝ) (n : ℕ) : ‖window P L n‖ ≤ 1 := by
  change ‖((bump P (Real.log n / (2 * Real.pi * L)) : ℝ):ℂ)‖ ≤ 1
  rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (bump P).nonneg]
  exact (bump P).le_one

private theorem log_dist {n : ℕ} (hL : 0 < L) (hn : n ≠ 0) :
    dist (Real.log n / (2 * Real.pi * L)) 0 = Real.log n / L / (2 * Real.pi) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hn') (by positivity)),
    div_div, mul_comm L]

theorem window_flat (P : Cutoff) (hL : 0 < L) {n : ℕ} (hn : n ≠ 0)
    (hl : Real.log n ≤ P.a * L) : window P L n = 1 := by
  change ((bump P (Real.log n / (2 * Real.pi * L)) : ℝ):ℂ) = 1
  rw [(bump P).one_of_mem_closedBall, ofReal_one]
  rw [Metric.mem_closedBall,log_dist hL hn]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hL).mpr hl) (by positivity)

theorem window_zero (P : Cutoff) (hL : 0 < L) {n : ℕ} (hn : n ≠ 0)
    (hl : P.b * L ≤ Real.log n) : window P L n = 0 := by
  change ((bump P (Real.log n / (2 * Real.pi * L)) : ℝ):ℂ) = 0
  rw [(bump P).zero_of_le_dist, ofReal_zero]
  rw [log_dist hL hn]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hL).mpr hl) (by positivity)

def transform (P : Cutoff) : SchwartzMap ℝ ℂ := 𝓕 (profile P)

theorem window_fourier (P : Cutoff) (hL : 0 < L) (n : ℕ) :
    window P L n = ∫ t : ℝ, transform P t * phase (t / L) n := by
  let x := Real.log n / (2 * Real.pi * L)
  have he : (𝓕⁻ (transform P)) x = window P L n := by
    rw [transform, FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [← he, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  have hp : -2 * Real.pi * t * (-x) = t / L * Real.log n := by
    unfold x
    field_simp [Real.pi_ne_zero]
  rw [hp,smul_eq_mul,mul_comm _ I,mul_comm,phase]

theorem integrable_phase (P : Cutoff) (L : ℝ) (n : ℕ) :
    Integrable (fun t : ℝ => transform P t * phase (t / L) n) := by
  refine (transform P).integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · apply Continuous.aestronglyMeasurable
    exact (transform P).continuous.mul (by unfold phase; fun_prop)
  · simp

theorem integrable_transform (P : Cutoff) (m : ℕ) :
    Integrable (fun t : ℝ => ‖transform P t‖ * (1 + |t|) ^ m) := by
  let f := transform P
  have h := (f.integrable.norm.add (f.integrable_pow_mul volume m)).const_mul ((2:ℝ)^m)
  refine h.mono' (Continuous.aestronglyMeasurable
    (f.continuous.norm.mul ((continuous_const.add continuous_id'.abs).pow m))) ?_
  filter_upwards with t
  change ‖‖f t‖ * (1 + |t|)^m‖ ≤ 2^m * (‖f t‖ + ‖t‖^m * ‖f t‖)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs]
  have hp : 1 + |t| ≤ 2 * max 1 |t| := by
    linarith [le_max_left (1:ℝ) |t|,le_max_right (1:ℝ) |t|]
  have hm : (max 1 |t|)^m ≤ 1 + |t|^m := by
    rcases le_total 1 |t| with hl|hl
    · rw [max_eq_right hl]; linarith
    · rw [max_eq_left hl,one_pow]; exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ‖f t‖ * (2 * max 1 |t|)^m := by gcongr
    _ = ‖f t‖ * (2^m * (max 1 |t|)^m) := by rw [mul_pow]
    _ ≤ ‖f t‖ * (2^m * (1 + |t|^m)) := by gcongr
    _ = _ := by ring

end Cutoff

variable {a L : ℝ}

def doubleCut (ha : 0 < a) : Cutoff := ⟨a, 2*a, ha, by linarith⟩

def bump (ha : 0 < a) : ContDiffBump (0 : ℝ) := (doubleCut ha).bump
def profile (ha : 0 < a) : SchwartzMap ℝ ℂ := (doubleCut ha).profile
def window (ha : 0 < a) (L : ℝ) (n : ℕ) : ℂ := (doubleCut ha).window L n

theorem norm_window (ha : 0 < a) (L : ℝ) (n : ℕ) : ‖window ha L n‖ ≤ 1 :=
  (doubleCut ha).norm_window L n

theorem window_flat (ha : 0 < a) (hL : 0 < L) {n : ℕ} (hn : n ≠ 0)
    (hl : Real.log n ≤ a * L) : window ha L n = 1 :=
  (doubleCut ha).window_flat hL hn hl

theorem window_zero (ha : 0 < a) (hL : 0 < L) {n : ℕ} (hn : n ≠ 0)
    (hl : 2*a * L ≤ Real.log n) : window ha L n = 0 :=
  (doubleCut ha).window_zero hL hn hl

def transform (ha : 0 < a) : SchwartzMap ℝ ℂ := (doubleCut ha).transform

theorem window_fourier (ha : 0 < a) (hL : 0 < L) (n : ℕ) :
    window ha L n = ∫ t : ℝ, transform ha t * phase (t / L) n :=
  (doubleCut ha).window_fourier hL n

theorem integrable_phase (ha : 0 < a) (L : ℝ) (n : ℕ) :
    Integrable (fun t : ℝ => transform ha t * phase (t / L) n) :=
  (doubleCut ha).integrable_phase L n

theorem integrable_transform (ha : 0 < a) (m : ℕ) :
    Integrable (fun t : ℝ => ‖transform ha t‖ * (1 + |t|) ^ m) :=
  (doubleCut ha).integrable_transform m

end TruthMines.Results.HybridDensity.LogFree
