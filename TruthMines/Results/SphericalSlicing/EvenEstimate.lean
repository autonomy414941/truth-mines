module

public import TruthMines.Results.SphericalSlicing.Statement
public import TruthMines.Results.SphericalSlicing.Parts
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Recovering the even part with wedges

For an independent Gaussian g, multiply the even test by the linear
coordinate along g, then use the sign of that coordinate as multiplier.
Averaging recovers a constant multiple of the even test.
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

open TruthMines.PhaseOverlap.Frame

lemma meanRadius_pos (n : ℕ) : 0 < meanRadius n := div_pos (J_pos _) (J_pos _)

lemma mean_radius {n : ℕ} (hd : Module.finrank ℝ E = n+1) :
    (∫ g, ‖g‖ ∂γ) = meanRadius n := by
  have H := mean_radial (E := E) (k := n+1) (f := id) (by omega)
    (fun _ h => h) (by intro t _; simp [hd, pow_succ])
  simp only [id_eq, hd, Nat.add_sub_cancel] at H
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ norm_nonneg)
    (by fun_prop), H, ENNReal.toReal_ofReal (div_pos (J_pos _) (J_pos _)).le]
  rfl

omit [FiniteDimensional ℝ E] in
lemma hemi_multiplier (g : E) : Multiplier (hemi g) := ⟨measurable_hemi _, hemi_bound _⟩

private lemma twist_integrable (f : Tests E) :
    Integrable (fun p : (S) × E => |⟪(p.1:E),p.2⟫| * evenPart f p.1) (μ.prod γ) := by
  refine (IsGaussian.integrable_id.norm.comp_snd μ).mono'
    (by unfold evenPart; fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((even_bound f _).trans (by simp))).trans
    ((abs_real_inner_le_norm ..).trans (by simp))

lemma even_recovery (f : Tests E) :
    moment * gap μ ν (fun x => evenPart f x) =
      ∫ g, ‖g‖ * pair μ ν (hemi g) (extendUnit (twist f g)) ∂γ := by
  have H := gap_integral (F := fun (x : S) g => |⟪(x:E),g⟫| * evenPart f x)
    (twist_integrable μ f) (twist_integrable ν f)
  simp_rw [integral_mul_const, abs_inner, show ∀ x : (S), ‖(x : E)‖ = 1 by simp, one_mul,
    gap_smul] at H
  refine H.trans (integral_congr_ae (ae_of_all _ fun g => ?_))
  dsimp only [pair]
  rw [← gap_smul]
  exact gap_congr _ _ fun x => (twist_product f g x).symm

def wedges (μ ν : Measure (S)) :=
  ∫ g, ‖g‖ * hemispheres μ ν (hemi g) ∂γ

lemma wedge_measurable : Measurable (fun g : E => hemispheres μ ν (hemi g)) := by
  have h : Measurable (fun p : E × E =>
      gap μ ν (fun x => hemi p.1 x * hemi p.2 x)) := by
    apply measurable_gap
    unfold Function.uncurry hemi
    fun_prop
  unfold hemispheres
  apply measurable_integral
  unfold Function.uncurry discrepancy
  simp_rw [← Real.norm_eq_abs]
  exact (measurable_radial.comp measurable_snd).mul h.norm

lemma wedge_integrable (hd : 3 ≤ Module.finrank ℝ E) :
    Integrable (fun g => ‖g‖ * hemispheres μ ν (hemi g)) γ := by
  refine IsGaussian.integrable_id.norm.mul_bdd (wedge_measurable μ ν).aestronglyMeasurable
    (c := ∫ h, radial h * 2 ∂γ) (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hemispheres_nonneg ..)]
  exact integral_mono ((hemi_multiplier g).disc_integrable μ ν hd)
    ((integrable_radial hd).mul_const _) fun h =>
      mul_le_mul_of_nonneg_left ((hemi_multiplier g).disc_bound μ ν h) (radial_nonneg _)

lemma even_estimate (f : Tests E) {n : ℕ} (hd : Module.finrank ℝ E = n+1)
    (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) :
    ε^n * (moment * |gap μ ν (fun x => evenPart f x)|) ≤
      loss n * ε * (meanRadius n * ε^n + wedges μ ν) := by
  have hi := ((IsGaussian.integrable_id.norm.mul_const (ε^n)).add
    (wedge_integrable μ ν (by omega))).const_mul (loss n * ε)
  rw [← abs_of_pos moment_pos, ← abs_mul, even_recovery, ← abs_of_pos (pow_pos he n),
    ← abs_mul, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun g => ?_)).trans ?_
  swap
  · rw [integral_const_mul, integral_add' (IsGaussian.integrable_id.norm.mul_const _)
      (wedge_integrable μ ν (by omega)), integral_mul_const]
    simp only [id_eq, mean_radius hd, abs_of_pos (pow_pos he n), wedges, le_refl]
  · have H := (hemi_multiplier g).odd_estimate μ ν (twist_test f g) hd hn he hε
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos he n), abs_norm, id_eq, Pi.add_apply]
    rw [mul_left_comm (ε^n)]
    exact (mul_le_mul_of_nonneg_left H (norm_nonneg g)).trans (le_of_eq (by ring))

end TruthMines.SphericalSlicing
