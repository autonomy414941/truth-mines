module

public import TruthMines.Results.Quantization.Similarity

/-!
# Removing the Gaussian offsets

Multiplying the smoothed objective by r makes the offset noise order r.
The error bound is independent of the original codebook.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable [Nontrivial ι]

omit [BorelSpace E] in
theorem scaled_value {r : ℝ} (hr : 0 < r) (c : ι → E) :
    value (fun i => r • c i) = r * ∫ x, peak (score r c x) ∂γ := by
  rw [value, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have he := peak_affine (score r c x) hr.le 0
  rw [sub_zero] at he
  refine Eq.trans ?_ he
  apply congrArg peak
  ext i
  simp only [score, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem smooth_sandwich (r : ℝ) (c : ι → E) :
    (∫ x, peak (score r c x) ∂γ) - Fintype.card ι ≤ objective r c ∧
    objective r c ≤ (∫ x, peak (score r c x) ∂γ) + (Fintype.card ι:ℝ)^2 := by
  have hp := peak_int r c
  have hl := integral_mono (hp.sub (integrable_const (Fintype.card ι : ℝ))) (smooth_int r c)
    (fun x => smooth_lower _)
  have hu := integral_mono (smooth_int r c)
    (hp.fun_add (integrable_const ((Fintype.card ι:ℝ)^2))) (fun x => smooth_upper _)
  simp only [Pi.sub_apply] at hl
  rw [integral_sub hp (integrable_const _)] at hl
  rw [integral_add hp (integrable_const _)] at hu
  simpa [objective] using And.intro hl hu

theorem large_dimension (hd : Fintype.card ι < Module.finrank ℝ E) (b : ι → E) :
    value b ≤ optimum ι := by
  by_contra! h
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n; positivity
  let r := (value b - optimum ι) / (n^2+n+1)
  have hr : 0 < r := div_pos (sub_pos.mpr h) (by positivity)
  have he : r * (n^2+n+1) = value b - optimum ι := div_mul_cancel₀ _ (by positivity)
  obtain ⟨c, hc⟩ := exists_best (E := E) (ι := ι) hr
  have hh : Best r c := hc
  have H := ((hh.regular hr hd).scale r).value_le
  rw [scaled_value hr] at H
  let d : ι → E := fun i => r⁻¹ • b i
  have hb : value b = r * ∫ x, peak (score r d x) ∂γ := by
    simpa only [d, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using scaled_value hr d
  have hs : (∫ x, peak (score r d x) ∂γ) - n ≤ (∫ x, peak (score r c x) ∂γ) + n^2 :=
    (smooth_sandwich r d).1.trans ((hc d).trans (smooth_sandwich r c).2)
  linarith [mul_le_mul_of_nonneg_left hs hr.le]

/-- Sharp bound on the Gaussian improvement for every array, in any dimension. -/
theorem value_le (b : ι → E) : value b ≤ optimum ι := by
  let m := Module.finrank ℝ E + Fintype.card ι + 1
  let F := EuclideanSpace ℝ (Fin m)
  have he : Module.finrank ℝ F = m := by rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨L⟩ := embedding (show Module.finrank ℝ E ≤ Module.finrank ℝ F by rw [he]; unfold m; omega)
  rw [← isometry_value L b]
  exact large_dimension (by rw [he]; unfold m; omega) _

end TruthMines.Results.Quantization
