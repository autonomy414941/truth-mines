module

public import TruthMines.Results.NewtonResistance.Model
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polar comparison. The one-dimensional bound is stated for the integrand
already multiplied by the radius. The comparison may be singular at zero. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace TruthMines.Results.NewtonResistance

private theorem slice_integral (G : ℝ → ℝ) :
    (∫ x in disk, G ‖x‖ / ‖x‖) = 2 * π * ∫ r in (0 : ℝ)..1, G r := by
  let f := fun r : ℝ => G r / r
  have he : disk.indicator (fun x => G ‖x‖ / ‖x‖) =
      fun x : ℂ => (Iio (1 : ℝ)).indicator f ‖x‖ := by
    ext x
    simp [indicator, f]
  rw [← integral_indicator disk_measurable, he,
    integral_fun_norm_addHaar volume ((Iio (1 : ℝ)).indicator f), Complex.finrank_real_complex]
  have hd : volume.real (ball (0 : ℂ) 1) = π := area_disk
  simp only [hd, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show (fun r : ℝ => r * (Iio (1 : ℝ)).indicator f r) =
          (Iio (1 : ℝ)).indicator (fun r : ℝ => r * f r) by
        ext x
        by_cases hx : x < 1 <;> simp [hx],
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    setIntegral_congr_fun (g := G) measurableSet_Ioo (by
      intro r hr
      exact mul_div_cancel₀ _ (ne_of_gt hr.1)),
    setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le zero_le_one]
  ring

private theorem slice_integrable {G : ℝ → ℝ} (hG : IntervalIntegrable G volume 0 1) :
    IntegrableOn (fun x => G ‖x‖ / ‖x‖) disk := by
  apply (integrableOn_fun_norm_addHaar volume (f := fun r => G r / r)).mpr
  rw [Complex.finrank_real_complex, integrableOn_congr_fun (g := G) _ measurableSet_Ioo]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hG
  · intro r hr
    simp only [Nat.reduceSub, pow_one, smul_eq_mul]
    exact mul_div_cancel₀ _ (ne_of_gt hr.1)

private theorem norm_pos_ae : ∀ᵐ x : ℂ ∂volume.restrict disk, 0 < ‖x‖ := by
  apply ae_restrict_of_ae
  simp [ae_iff, norm_pos_iff]

variable {f : ℂ → ℝ} {G : ℝ → ℝ}

theorem polar_upper (hf : IntegrableOn f disk) (hG : IntervalIntegrable G volume 0 1)
    (h : ∀ x ∈ disk, 0 < ‖x‖ → ‖x‖ * f x ≤ G ‖x‖) :
    (∫ x in disk, f x) ≤ 2 * π * ∫ r in (0 : ℝ)..1, G r := by
  rw [← slice_integral G]
  apply integral_mono_ae hf (slice_integrable hG)
  filter_upwards [ae_restrict_mem disk_measurable, norm_pos_ae] with x hx hx'
  rw [le_div_iff₀ hx', mul_comm]
  exact h x hx hx'

theorem polar_lower (hf : IntegrableOn f disk) (hG : IntervalIntegrable G volume 0 1)
    (h : ∀ x ∈ disk, 0 < ‖x‖ → G ‖x‖ ≤ ‖x‖ * f x) :
    2 * π * (∫ r in (0 : ℝ)..1, G r) ≤ ∫ x in disk, f x := by
  rw [← slice_integral G]
  apply integral_mono_ae (slice_integrable hG) hf
  filter_upwards [ae_restrict_mem disk_measurable, norm_pos_ae] with x hx hx'
  rw [div_le_iff₀ hx', mul_comm]
  exact h x hx hx'

end TruthMines.Results.NewtonResistance
