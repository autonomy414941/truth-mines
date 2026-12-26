module

public import TruthMines.Results.PhaseOverlap.Gram

/-!
# The cost of changing from Gaussian to orthonormal coordinates

The derivative from the Gaussian slope to the orthonormal slope is
the ratio of the first radius to the orthogonal remainder's radius.
Its mean is (d−1)/(d−2) and it separates from every frame statistic.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

lemma mean_radius {n : ℕ} (hd : Module.finrank ℝ E = n+1) :
    (∫⁻ h : E, ENNReal.ofReal ‖h‖ ∂stdGaussian E) = ENNReal.ofReal (J (n+1) / J n) := by
  have he : Module.finrank ℝ E - 1 = n := by omega
  rw [mean_radial (k := n+1) (f := fun t => t) (by omega : 0 < Module.finrank ℝ E)
    (fun _ ht => ht) (by intro t _; rw [he, pow_succ]), he]

private lemma mean_inv_perp {n : ℕ} (hd : Module.finrank ℝ E = n+3)
    {h : E} (hh : h ≠ 0) :
    (∫⁻ g, ENNReal.ofReal ‖perp (h,g)‖⁻¹ ∂stdGaussian E) =
      ENNReal.ofReal (J n / J (n+1)) := by
  let V := (ℝ ∙ NormedSpace.normalize h)ᗮ
  have he : Module.finrank ℝ V = n+2 := dim_perp hd hh
  have hm : Measurable (fun x : V => ENNReal.ofReal ‖x‖⁻¹) := by fun_prop
  have hf : Module.finrank ℝ V - 1 = n+1 := by omega
  have h₀ : (∫⁻ x : V, ENNReal.ofReal ‖x‖⁻¹ ∂stdGaussian V) =
      ENNReal.ofReal (J n / J (n+1)) := by
    refine (mean_radial (k := n) (f := fun t => t⁻¹) (by omega : 0 < Module.finrank ℝ V)
      (fun _ ht => inv_nonneg.mpr ht) ?_).trans (by rw [hf])
    intro t ht
    rw [hf, pow_succ, mul_inv_cancel_right₀ ht.ne']
  rw [← h₀, ← projection_map, lintegral_map hm V.orthogonalProjectionOnto.continuous.measurable]
  apply lintegral_congr
  intro g
  rw [perp_eq hh]
  rfl

variable {n : ℕ} (hd : Module.finrank ℝ E = n+3)
include hd

lemma mean_scale :
    (∫⁻ p, ENNReal.ofReal (scale p) ∂G) = ENNReal.ofReal ((n+2:ℝ) / (n+1:ℝ)) := by
  have hm := measurable_scale (E := E) |>.ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  have he : (∫⁻ h, ∫⁻ g, ENNReal.ofReal (scale (h,g)) ∂stdGaussian E ∂stdGaussian E) =
      ∫⁻ h : E, ENNReal.ofReal ‖h‖ * ENNReal.ofReal (J n / J (n+1)) ∂stdGaussian E := by
    apply lintegral_congr_ae
    filter_upwards [gaussian_ne_zero (by omega : 0 < Module.finrank ℝ E)] with h hh
    simp only [scale, div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mean_inv_perp hd hh, div_eq_mul_inv]
  rw [he, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mean_radius (n := n+2) hd,
    ← ENNReal.ofReal_mul (div_pos (J_pos _) (J_pos _)).le,
    J_succ (n+1), J_succ n, Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp [(J_pos n).ne', (J_pos (n+1)).ne']
  ring

lemma scaled_frame {F : E × E → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, ENNReal.ofReal (scale p) * F (gram p) ∂G) =
      ENNReal.ofReal ((n+2:ℝ) / (n+1:ℝ)) * ∫⁻ q, F q ∂law E := by
  obtain ⟨p, hp⟩ := (ae_good (n := n+1) hd).exists
  rw [orbit_factor measurable_scale.ennreal_ofReal (fun u p => congrArg _ (scale_act u p))
    measurable_gram gram_act (ae_good (n := n+1) hd) hf hp, mean_scale hd, law,
    lintegral_map hf measurable_gram,
    orbit_mean measurable_gram gram_act (ae_good (n := n+1) hd) hf hp]

end TruthMines.PhaseOverlap.Frame
