module

public import TruthMines.Results.SphericalSlicing.Gap

/-!
# Weighted hemisphere discrepancy

An arbitrary bounded multiplier lets the same inversion argument recover
odd tests on the original measures and on their restrictions by a second
hemisphere.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

def hemi (h : E) (x : S) := Real.sign ⟪(x:E),h⟫

lemma hemi_bound (h : E) (x : S) : |hemi h x| ≤ 1 := sign_bound _

def radial (h : E) : ℝ := (‖h‖^2)⁻¹

omit [InnerProductSpace ℝ E] in
lemma radial_nonneg (h : E) : 0 ≤ radial h := by unfold radial; positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
@[fun_prop] lemma measurable_radial : Measurable (radial (E := E)) := by unfold radial; fun_prop

omit [FiniteDimensional ℝ E] in
@[fun_prop] lemma measurable_hemi (h : E) : Measurable (hemi h) := by unfold hemi; fun_prop

open TruthMines.PhaseOverlap.Frame

lemma integrable_radial (hd : 3 ≤ Module.finrank ℝ E) : Integrable radial γ := by
  refine ⟨measurable_radial.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ radial_nonneg)).mpr ?_⟩
  have H := mean_radial (E := E) (k := Module.finrank ℝ E - 3)
    (f := fun t => (t^2)⁻¹) (by omega) (by intros; positivity) (by
      intro t ht
      rw [show Module.finrank ℝ E - 1 = (Module.finrank ℝ E - 3) + 2 by omega, pow_add]
      field_simp)
  exact H.trans_lt ENNReal.ofReal_lt_top

structure Multiplier (b : S → ℝ) : Prop where
  meas : Measurable b
  bound : ∀ x, |b x| ≤ 1

def discrepancy (μ ν : Measure (S)) (b : S → ℝ) (h : E) :=
  |gap μ ν (fun x => b x * hemi h x)|

def hemispheres (μ ν : Measure (S)) (b : S → ℝ) :=
  ∫ h, radial h * discrepancy μ ν b h ∂γ

variable (μ ν : Measure ((sphere (0 : E) 1))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b : (sphere (0 : E) 1) → ℝ} (hb : Multiplier (E := E) b)

omit [BorelSpace E] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma hemispheres_nonneg (b : S → ℝ) : 0 ≤ hemispheres μ ν b :=
  integral_nonneg fun _ => mul_nonneg (radial_nonneg _) (abs_nonneg _)

namespace Multiplier

include hb

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma disc_bound (h : E) : discrepancy μ ν b h ≤ 2 := by
  rw [← mul_one (2:ℝ)]
  apply gap_bound
  intro x
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb.bound x)).trans (hemi_bound h x)

lemma disc_measurable : Measurable (discrepancy μ ν b) := by
  have := hb.meas
  unfold discrepancy
  simp_rw [← Real.norm_eq_abs]
  apply Measurable.norm
  apply measurable_gap
  unfold Function.uncurry hemi
  fun_prop

lemma disc_integrable (hd : 3 ≤ Module.finrank ℝ E) :
    Integrable (fun h => radial h * discrepancy μ ν b h) γ :=
  (integrable_radial hd).mul_bdd (hb.disc_measurable μ ν).aestronglyMeasurable
    (c := 2) (ae_of_all _ fun h => by
      rw [Real.norm_eq_abs, discrepancy, abs_abs]
      exact hb.disc_bound μ ν h)

lemma product_integrable {g : E → ℝ} (hg : Integrable g γ) (hm : Measurable g) :
    Integrable (fun p : (S) × E => b p.1 * (g p.2 * hemi p.2 p.1)) (μ.prod γ) := by
  have := hb.meas
  refine (hg.abs.comp_snd μ).mono'
    (by apply Measurable.aestronglyMeasurable; unfold hemi; fun_prop)
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hb.bound _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hemi_bound ..))

lemma dual_bound (hd : 3 ≤ Module.finrank ℝ E) {g : E → ℝ}
    (hg : Integrable g γ) (hm : Measurable g) {K : ℝ}
    (hk : ∀ h, h ≠ 0 → |g h| ≤ K * radial h) :
    |gap μ ν (fun x => b x * ∫ h, g h * hemi h x ∂γ)| ≤ K * hemispheres μ ν b := by
  have h := gap_integral (F := fun x h => b x * (g h * hemi h x))
    (hb.product_integrable μ hg hm) (hb.product_integrable ν hg hm)
  simp_rw [integral_const_mul] at h
  rw [h, hemispheres, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hb.disc_integrable μ ν hd).const_mul K) ?_
  filter_upwards [gaussian_ne_zero (show 0 < Module.finrank ℝ E by omega)] with h hh
  simp_rw [mul_left_comm _ (g h), gap_smul]
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hk _ hh) (abs_nonneg _)

end Multiplier

end TruthMines.SphericalSlicing
