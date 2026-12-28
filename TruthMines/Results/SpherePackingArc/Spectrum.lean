module

public import TruthMines.Results.SpherePackingArc.Measures
public import TruthMines.Results.SpherePackingArc.Waves

/-!
# Fourier-side positivity and crossing

The dual measure uses *all* pairs, including the diagonal. Its density
before the radial map is a square, with no subtraction.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ComplexConjugate RealInnerProductSpace
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spectrum (X : ι → E) (u : ι → ℝ) (w : E) : ℝ :=
  ‖∑ i, (u i : ℂ) * Complex.exp (2 * π * Complex.I * ⟪X i, w⟫)‖ ^ 2

private lemma spectrum_wave (X : ι → E) (u : ι → ℝ) (w : E) (t : ℝ) :
    spectrum X u w * gauss t w = ‖wave t (fun _ => 0) X u w‖ ^ 2 := by
  have h : wave t (fun _ => 0) X u w =
      (∑ i, (u i : ℂ) * Complex.exp (2 * π * Complex.I * ⟪X i,w⟫)) *
        ↑(gauss (t/2) w) := by
    rw [wave, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [packet, sub_zero, Complex.exp_add, gauss, Complex.ofReal_exp]
    ring
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, gauss_sq,
    show 2 * (t/2) = t by ring]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma spectral_integral {m : ℕ} (hd : Module.finrank ℝ E = 2*m)
    (X : ι → E) (u : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ w, spectrum X u w * gauss t w) = t⁻¹ ^ m * energy X t⁻¹ u := by
  simp_rw [spectrum_wave]
  let f := wave t (fun _ => 0) X u
  have he (w : E) : ((‖f w‖ ^ 2 : ℝ) : ℂ) = f w * conj (f w) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change (∫ w : E, ‖f w‖ ^ 2) = _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  unfold f
  rw [wave_pair hd ht ht, energy]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [packet_pair hd ht (r := 1/2) (by ring) (by ring)]
  simp only [smul_zero, add_zero, inner_zero_right, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, sub_self, show ∀ r : ℝ, gauss r (0 : E) = 1 from fun _ => by simp [gauss],
    Complex.ofReal_one, Complex.ofReal_mul]
  ring

/-- Push the full squared Fourier sum forward by the radial energy map. -/
lemma dual_measure {m : ℕ} (hm : 0 < m) (hd : Module.finrank ℝ E = 2*m)
    (X : ι → E) (u : ι → ℝ) :
    ∃ ν : Measure ℝ, ν (Iio 0) = 0 ∧
      (∀ t : ℝ, 0 < t → Integrable (lap m t) ν) ∧
      ∀ t : ℝ, 0 < t → (∫ x, lap m t x ∂ν) = t⁻¹ ^ m * energy X t⁻¹ u := by
  have hf : Measurable (spectrum X u) := by
    have hc : Continuous (spectrum X u) := by unfold spectrum; fun_prop
    exact hc.measurable
  have h0 (w : E) : 0 ≤ spectrum X u w := sq_nonneg _
  have hr : Measurable (radialEnergy m : E → ℝ) := by unfold radialEnergy; fun_prop
  refine ⟨imageMass volume (spectrum X u) (radialEnergy m),
    imageMass_support _ _ hr ?_, ?_, ?_⟩
  · intro a ha
    have hn : 0 ≤ radialEnergy m a := by unfold radialEnergy; positivity
    exact (ha.not_ge hn).elim
  · intro t ht
    rw [imageMass, integrable_map_measure (continuous_lap m t).aestronglyMeasurable hr.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul, Function.comp_apply,
      lap_radial hm, spectrum_wave]
    exact wave_sq_integrable hd ht _ _ _
  · intro t ht
    rw [imageMass_lap _ hf h0 hr]
    simp_rw [lap_radial hm]
    exact spectral_integral hd X u ht

end SpherePackingArc
