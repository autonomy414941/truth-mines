module

public import TruthMines.Results.NeumannCount.Statement
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Plane waves and their overlap

We need Plancherel for the *pointwise* Fourier integral of an indicator. Identify
it with the Hilbert space transform by testing on smooth functions of compact support.
The convention here has `2π` in the exponent, so Plancherel has no prefactor.
-/

open MeasureTheory FourierTransform ComplexConjugate
open scoped Real ContDiff

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {d : ℕ}

/-- The trial states use the same sign as the forward Fourier transform. -/
def wave (p x : Space d) : ℂ :=
  Complex.exp ((↑(-2 * π * inner ℝ x p) : ℂ) * Complex.I)

/-- Fourier transform of the indicator of the spatial set. -/
def overlap (Ω : Set (Space d)) : Space d → ℂ :=
  𝓕 (Ω.indicator fun _ => (1 : ℂ))

variable {Ω : Set (Space d)}

theorem overlap_eq (hΩ : MeasurableSet Ω) (z : Space d) :
    overlap Ω z = ∫ x in Ω, wave z x := by
  rw [overlap, Real.fourier_eq', ← integral_indicator hΩ]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω <;> simp [hx, wave]

theorem overlap_zero (hΩ : MeasurableSet Ω) :
    overlap Ω 0 = (volume.real Ω : ℂ) := by
  rw [overlap_eq hΩ]
  simp [wave]

private lemma fourier_cont {f : Space d → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private lemma indicator_int (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) :
    Integrable (Ω.indicator fun _ => (1 : ℂ)) :=
  (integrable_indicator_iff hΩ).mpr (integrableOn_const hv)

theorem overlap_continuous (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) :
    Continuous (overlap Ω) := fourier_cont (indicator_int hΩ hv)

private lemma fourier_agree {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (fun x : Space d => (𝓕 (hf₂.toLp f) : Lp (α := Space d) ℂ 2 volume) x) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (fourier_cont hf).locallyIntegrable
  intro g hgs hgc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hc.toSchwartzMap hs
  calc
    _ = Lp.toTemperedDistribution (𝓕 (hf₂.toLp f)) G := by
      simp [Lp.toTemperedDistribution_apply, G]
    _ = ∫ x, (𝓕 G) x • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
          Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, G x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ (Space d)) Real.continuous_fourierChar continuous_inner G.integrable hf
    _ = _ := by simp [G]

private lemma sq_int {f : Space d → ℂ} (h : MemLp f 2) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using h) (by decide)

theorem overlap_integrable (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) :
    Integrable (fun z => ‖overlap Ω z‖ ^ 2) := by
  have hm := memLp_indicator_const 2 (hΩ.nullMeasurableSet (μ := volume)) (1 : ℂ) (.inr hv)
  have h := (Lp.memLp (𝓕 (hm.toLp _))).ae_eq (fourier_agree (indicator_int hΩ hv) hm)
  exact sq_int h

theorem overlap_plancherel (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) :
    (∫ z, ‖overlap Ω z‖ ^ 2) = volume.real Ω := by
  have hm := memLp_indicator_const 2 (hΩ.nullMeasurableSet (μ := volume)) (1 : ℂ) (.inr hv)
  let f := hm.toLp _
  apply Complex.ofReal_injective
  calc
    _ = inner ℂ (𝓕 f) (𝓕 f) := by
      rw [← integral_complex_ofReal, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fourier_agree (indicator_int hΩ hv) hm] with x hx
      change ((‖overlap Ω x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (𝓕 f x) (𝓕 f x)
      change 𝓕 f x = overlap Ω x at hx
      rw [hx, inner_self_eq_norm_sq_to_K]
      simp
    _ = inner ℂ f f := Lp.inner_fourier_eq f f
    _ = _ := by
      rw [L2.inner_def, ← integral_indicator_one hΩ, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      change f x = _ at hx
      rw [hx]
      by_cases h : x ∈ Ω <;> simp [h]

end TruthMines.Results.NeumannCount
