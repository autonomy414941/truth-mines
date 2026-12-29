module

public import TruthMines.Results.ZetaMultiplicity.Taper
import Mathlib.Tactic.Linarith

/-! # A short Dirichlet polynomial for the local counting bound -/

@[expose] public noncomputable section

open Finset Real Filter

namespace TruthMines.ZetaMultiplicity

/-- Only indices up to `exp (32 N)` are retained. -/
def cutoff (N : ℕ) : Finset ℕ := Icc 1 ⌊exp (32 * N)⌋₊

theorem mem_cutoff {N m : ℕ} : m ∈ cutoff N ↔ 0 < m ∧ (m : ℝ) ≤ exp (32 * N) := by
  rw [cutoff, mem_Icc, Nat.le_floor_iff (exp_pos _).le]
  rfl

theorem cutoff_size (N : ℕ) : ((cutoff N).card : ℝ) ≤ exp (32 * N) := by
  rw [cutoff, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos _).le

theorem cutoff_log {N m : ℕ} (hm : m ∈ cutoff N) : log m ≤ 32 * (N : ℝ) := by
  obtain ⟨hl, hu⟩ := mem_cutoff.mp hm
  exact (log_le_iff_le_exp (by positivity)).mpr hu

/-- Real coefficients evaluated on a vertical line. -/
def poly (S : Finset ℕ) (b : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ S, (b m : ℂ) * phase (log m) t

variable (K : Type) [Field K] [NumberField K]

theorem truncate (N : ℕ) (t : ℝ) :
    |jetDifference K N (linePoint t)| ≤
      ‖poly (cutoff N) (sampleCoeff K N) t‖ + N * mass K (9 / 8) := by
  let f (m : ℕ) := sampleCoeff K N m * (phase (log m) t).re
  let g (m : ℕ) := if m ∈ cutoff N then f m else 0
  let P := poly (cutoff N) (sampleCoeff K N) t
  have hg : HasSum g P.re := by
    have h : HasSum g (∑ m ∈ cutoff N, g m) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by simp [g, hm]
    convert h using 1
    unfold P poly
    rw [Complex.re_sum]
    exact sum_congr rfl fun m hm => by simp [g, hm, f]
  have he : ‖-jetDifference K N (linePoint t) - P.re‖ ≤ N * mass K (9 / 8) := by
    apply ((sample_sum K N t).sub hg).norm_le_of_bounded
      ((mass_sum K (show (1 : ℝ) < 9/8 by norm_num)).mul_left (N : ℝ))
    intro m
    by_cases hm : m ∈ cutoff N
    · simp only [g, hm, ↓reduceIte, f, sub_self, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mangoldt_nonneg K m) (exp_pos _).le)
    simp only [g, hm, ↓reduceIte, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sampleCoeff_nonneg K)]
    refine (mul_le_of_le_one_right (sampleCoeff_nonneg K)
      ((Complex.abs_re_le_norm _).trans_eq (phase_norm _ _))).trans ?_
    by_cases h : m = 0
    · simp [h, sampleCoeff, mangoldt_zero]
    rw [mem_cutoff] at hm
    exact sampleCoeff_tail K ((log_exp _).symm.le.trans (log_le_log (exp_pos _)
      (le_of_not_ge fun h' => hm ⟨Nat.pos_of_ne_zero h, h'⟩)))
  rw [Real.norm_eq_abs] at he
  have hh := Complex.abs_re_le_norm P
  change _ ≤ ‖P‖ + _
  linarith [abs_neg (jetDifference K N (linePoint t)), abs_sub_abs_le_abs_sub
    (-jetDifference K N (linePoint t)) P.re]

private lemma coeff_sq {N m : ℕ} (hN : 0 < N) (hm : m ∈ cutoff N) :
    sampleCoeff K N m ^ 2 ≤
      (N : ℝ)^2 * (Module.finrank ℚ K * (32 * N : ℝ)) * exp 32 *
        (mangoldt K m * exp (-(1 + 1 / (N : ℝ)) * log m)) := by
  have h := mangoldt_nonneg K m
  have hlog := cutoff_log hm
  have hm' := (mangoldt_bound K m).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  have he : exp (-log m) ≤ exp 32 * exp (-(1 + 1/(N:ℝ)) * log m) := by
    rw [← exp_add, exp_le_exp]
    field_simp
    linarith
  calc
    _ ≤ ((N : ℝ) * mangoldt K m * exp (-(1/2) * log m))^2 :=
      pow_le_pow_left₀ (sampleCoeff_nonneg K) (sampleCoeff_le K) _
    _ = ((N:ℝ)^2 * mangoldt K m) * mangoldt K m * exp (-log m) := by
      rw [mul_pow, sq (exp _), ← exp_add, show -(1/2) * log m + -(1/2) * log m =
        -log m by ring]
      ring
    _ ≤ ((N:ℝ)^2 * mangoldt K m) * (Module.finrank ℚ K * (32*N:ℝ)) *
        (exp 32 * exp (-(1 + 1/(N:ℝ)) * log m)) := by gcongr
    _ = _ := by ring

/-- The factor `N^4` exactly cancels the square of the height of the kernel. -/
theorem sum_coeff_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ cutoff N, sampleCoeff K N m ^ 2 ≤ C * (N:ℝ)^4 := by
  refine ⟨64 * Module.finrank ℚ K * exp 32, by positivity, ?_⟩
  filter_upwards [mass_le K, eventually_gt_atTop 0] with N h hN
  have hm := mass_sum K (show (1:ℝ) < 1 + 1/N by simp; positivity)
  have he := (hm.summable.sum_le_tsum (cutoff N) fun m _ =>
    mul_nonneg (mangoldt_nonneg K m) (exp_pos _).le).trans (hm.tsum_eq.le.trans h)
  refine (sum_le_sum (fun m h' => coeff_sq K hN h')).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

end TruthMines.ZetaMultiplicity
