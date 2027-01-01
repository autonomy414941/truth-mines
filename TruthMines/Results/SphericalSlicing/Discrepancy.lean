module

public import TruthMines.Results.SphericalSlicing.Statement
public import TruthMines.Results.SphericalSlicing.Relative
public import TruthMines.Results.SphericalSlicing.Reconstruction
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Controlling both reconstruction errors by spherical slices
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

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

open scoped TruthMines.PhaseOverlap.Frame

local notation "O" => E ≃ₗᵢ[ℝ] E
local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

local notation "S" => sphere (0 : E) 1
variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma inverseMoment_pos (n : ℕ) : 0 < inverseMoment n := div_pos (J_pos _) (J_pos _)

lemma mean_inverse {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n) :
    (∫ h, radial h ∂γ) = inverseMoment n := by
  have H := mean_radial (E := E) (k := n-2) (f := fun t => (t^2)⁻¹) (by omega)
    (by intros; positivity) (by
      intro t ht
      rw [show Module.finrank ℝ E - 1 = (n-2) + 2 by omega, pow_add]
      field_simp)
  simp only [hd, Nat.add_sub_cancel] at H
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ radial_nonneg)
    measurable_radial.aestronglyMeasurable]
  unfold radial
  rw [H, ENNReal.toReal_ofReal (div_pos (J_pos _) (J_pos _)).le]
  rfl

private lemma average {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n)
    (b : E → (S) → ℝ)
    {r : E × E → ℂ} (hr : Measurable r) (ha : ∀ (u : O) p, r (act u p) = r p)
    (hu : ∀ p, r p = 0 ∨ ‖r p‖ = 1)
    (hc : ∀ p : E × E, p.1 ≠ 0 → perp p ≠ 0 →
      count μ ν (r p) (gram p) = discrepancy μ ν (b p.2) p.1)
    {d : E → ℝ} (hm : Measurable d) (hi : Integrable d γ) (hp : ∀ g, 0 ≤ d g)
    (hi' : ∀ (u : O) g, d (u g) = d g) :
    (∫ g, d g * hemispheres μ ν (b g) ∂γ) ≤
      inverseMoment n * (∫ g, d g ∂γ) * (arcCost * sliced μ ν) := by
  have hdim : Module.finrank ℝ E = (n-1)+2 := by omega
  have hD := (integrable_radial (E := E) (by omega)).mul_prod hi
  have H := invariant_average hdim ((measurable_radial.comp measurable_fst).mul
    (hm.comp measurable_snd)) hD (fun z => mul_nonneg (radial_nonneg _) (hp _))
    (by simp [act, radial, hi']) hr ha (count_measurable μ ν) (count_bound μ ν)
    (fun p => count_average μ ν hdim (hu p))
  simp only [Pi.mul_apply, Function.comp_apply, integral_prod_mul, mean_inverse hd hn] at H
  refine le_trans (le_of_eq ?_) H
  have hj : Integrable (fun p : E × E => radial p.1 * d p.2 * count μ ν (r p) (gram p)) G :=
    hD.mul_bdd ((count_measurable μ ν).comp (hr.prodMk measurable_gram)).aestronglyMeasurable
      (c := 2) (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact count_bound ..)
  have he : (fun p : E × E => radial p.1 * d p.2 * count μ ν (r p) (gram p)) =ᵐ[G]
      (fun p => d p.2 * (radial p.1 * discrepancy μ ν (b p.2) p.1)) := by
    filter_upwards [ae_regular hdim] with p hh
    rw [hc p hh.1 hh.2]
    ring
  rw [integral_congr_ae he, integral_prod_symm _ (hj.congr he)]
  simp only [integral_const_mul, hemispheres]

lemma hemispheres_le {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n) :
    hemispheres μ ν (fun _ => 1) ≤ inverseMoment n * (arcCost * sliced μ ν) := by
  simpa using average μ ν hd hn (fun _ _ => 1)
    (measurable_const (a := 0)) (fun _ _ => rfl) (fun _ => Or.inl rfl)
    (fun p _ _ => count_zero μ ν p) (measurable_const (a := 1)) (integrable_const _)
    (fun _ => zero_le_one) (fun _ _ => rfl)

lemma wedges_le {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n) :
    wedges μ ν ≤ inverseMoment n * meanRadius n * (arcCost * sliced μ ν) := by
  have H := average μ ν hd hn hemi relative_measurable relative_act relative_range
    (fun _ => count_relative μ ν) measurable_norm IsGaussian.integrable_id.norm norm_nonneg
    (fun u g => u.norm_map g)
  simpa only [mean_radius hd, wedges] using H

end TruthMines.SphericalSlicing
