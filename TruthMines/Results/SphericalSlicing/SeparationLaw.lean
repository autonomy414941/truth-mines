module

public import TruthMines.Results.SphericalSlicing.Inverse

/-!
# Separation for arbitrary Borel probabilities

The dual metric detects both components of the characteristic function.
This gives a direct check of injectivity for the distance used here.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

local notation "S" => sphere (0 : E) 1
variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] in
private lemma ridge_gap (hc : chord μ ν = 0) (t : E) {f : ℝ → ℝ}
    (hm : Measurable f) (hb : ∀ s, |f s| ≤ 1) (hl : ∀ s t, |f s - f t| ≤ |s-t|) :
    (∫ x, f ⟪(x:E),t⟫ ∂μ) = ∫ x, f ⟪(x:E),t⟫ ∂ν := by
  let g (x : E) := f ⟪x,t⟫ - f 0
  have H := gap_le_transport μ ν (X := fun x => (x:E)) (by simp) (f := g)
    (show 0 < 1+‖t‖ by positivity) (by simp [g]) (by
      intro x y
      unfold g
      rw [sub_sub_sub_cancel_right]
      refine (hl _ _).trans ?_
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm ..).trans (by nlinarith [norm_nonneg (x-y)]))
  change |gap μ ν (fun x => g x)| ≤ (1+‖t‖) * chord μ ν at H
  rw [hc, mul_zero] at H
  have hi (ρ : Measure (S)) [IsProbabilityMeasure ρ] :
      Integrable (fun x : S => f ⟪(x:E),t⟫) ρ :=
    int_bounded (hm.comp (by fun_prop)) (K := 1) fun _ => hb _
  have he := abs_nonpos_iff.mp H
  simp only [gap, g] at he
  rw [integral_sub (hi μ) (integrable_const _),
    integral_sub (hi ν) (integrable_const _)] at he
  simpa using sub_eq_zero.mp he

lemma chord_eq_zero : chord μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hc
    apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0:E)) (ε := 1)).measurableSet).map_injective
    apply Measure.ext_of_charFun
    ext1 t
    rw [charFun_apply, charFun_apply, integral_map measurable_subtype_coe.aemeasurable
      (by fun_prop), integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
    have hi (ρ : Measure (S)) [IsProbabilityMeasure ρ] :
        Integrable (fun x : S => Complex.exp ((⟪(x:E),t⟫:ℂ) * Complex.I)) ρ :=
      (integrable_const (1:ℝ)).mono' (by fun_prop)
        (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    apply Complex.ext
    · change RCLike.re (K := ℂ) _ = RCLike.re (K := ℂ) _
      rw [← integral_re (hi μ), ← integral_re (hi ν)]
      simpa only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] using
        ridge_gap μ ν hc t measurable_cos abs_cos_le_one abs_cos_sub_cos_le
    · change RCLike.im (K := ℂ) _ = RCLike.im (K := ℂ) _
      rw [← integral_im (hi μ), ← integral_im (hi ν)]
      simpa only [RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im] using
        ridge_gap μ ν hc t measurable_sin abs_sin_le_one abs_sin_sub_sin_le
  · rintro rfl
    exact le_antisymm (transport_le _ _ fun _ => by simp [gap]) (chord_nonneg μ μ)

theorem sliced_eq_zero {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n) :
    sliced μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hs
    have H := inverse μ ν hd hn
    rw [hs, mul_zero] at H
    exact (chord_eq_zero μ ν).mp (eq_zero_of_pow_eq_zero
      (le_antisymm H (pow_nonneg (chord_nonneg μ ν) _)))
  · rintro rfl
    have h (p : E × E) : sliceDist μ μ p = 0 :=
      le_antisymm (transport_le _ _ fun _ => by simp [gap]) (sliceDist_nonneg μ μ _)
    simp [sliced, h]

end TruthMines.SphericalSlicing
