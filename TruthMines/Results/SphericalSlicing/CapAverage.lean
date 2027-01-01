module

public import TruthMines.Results.SphericalSlicing.CapMass
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The angular average has order ε to the power n−1

Replace the fixed unit pole by a standard Gaussian. At least half the
radii are bounded by twice the mean. This avoids any coordinate formula
for the Haar measure of a tube.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

lemma away_act (u : E ≃ₗᵢ[ℝ] E) (p : E × E) (x : E) :
    away (act u p) (u x) = u (away p x) := by
  simp [away, raw, lift, act, u.inner_map_map]

lemma away_smul (t : ℝ) (p : E × E) (x : E) : away p (t • x) = t • away p x := by
  simp [away, lift, real_inner_smul_left, smul_sub, smul_add, smul_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def angleMean (n : ℕ) (ε : ℝ) (x : E) := ∫ p, cap n ε ‖away p x‖ ∂law E

lemma angleMean_nonneg (n : ℕ) (ε : ℝ) (x : E) : 0 ≤ angleMean n ε x :=
  integral_nonneg fun _ => cap_nonneg ..

lemma angleMean_mono {n : ℕ} (a : S) {ε R : ℝ} (he : 0 < ε) (hR : 0 < R)
    {x : E} (hx : ‖x‖ ≤ R) : angleMean n ε (a:E) ≤ angleMean n (R*ε) x := by
  let u := (ℝ ∙ (‖x‖ • (a:E) - x))ᗮ.reflection
  have hu : u (‖x‖ • (a:E)) = x := Submodule.reflection_sub (by simp [norm_smul])
  have hi (y : E) (r : ℝ) : Integrable (fun p => cap n r ‖away p y‖) (law E) :=
    cap_integrable (by unfold away lift raw; fun_prop) _ _
  have hm : Measurable (act u) := by unfold act; fun_prop
  unfold angleMean
  conv_rhs => rw [← act_law u, integral_map hm.aemeasurable (by
    apply Measurable.aestronglyMeasurable; unfold cap away lift raw; fun_prop)]
  refine integral_mono (hi _ _) (cap_integrable (by unfold away act lift raw; fun_prop) _ _) ?_
  intro p
  have hh : ‖away (act u p) x‖ = ‖x‖ * ‖away p a‖ := by
    conv_lhs => rw [← hu, away_act, LinearIsometryEquiv.norm_map, away_smul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  simp only [hh, cap, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right
    (pow_le_pow_left₀ (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) he]
      nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ ‖away p a‖ * ε from by positivity)]) 2) _) _

def angleCost (n : ℕ) := 2 * capMass n * (2 * meanRadius n)^(n-1)

lemma angleCost_nonneg (n : ℕ) : 0 ≤ angleCost n := by
  have := meanRadius_pos n
  have := capMass_nonneg n
  unfold angleCost
  positivity

theorem angle_average {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 1 ≤ n)
    (a : S) {ε : ℝ} (he : 0 < ε) :
    angleMean n ε (a:E) ≤ angleCost n * ε^(n-1) := by
  let R := 2 * meanRadius n
  have hr := meanRadius_pos n
  have hR : 0 < R := by unfold R; positivity
  let M := angleMean n ε (a:E)
  have hM : 0 ≤ M := angleMean_nonneg ..
  have h (x : E) : R*M ≤ ‖x‖ * M + R * angleMean n (R*ε) x := by
    rcases le_total ‖x‖ R with hx|hx
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (angleMean_mono a he hR hx) hR.le)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hx hM)
      (mul_nonneg hR.le (angleMean_nonneg ..))
  have hi : Integrable (fun x => ‖x‖ * M) γ :=
    IsGaussian.integrable_id.norm.mul_const _
  have hj : Integrable (fun z : E × (E × E) => cap n (R*ε) ‖away z.2 z.1‖)
      (Measure.prod γ (law E)) := cap_integrable (by unfold away lift raw; fun_prop) _ _
  have hk : Integrable (fun x : E => R * angleMean n (R*ε) x) γ :=
    hj.integral_prod_left.const_mul _
  have H := integral_mono (integrable_const _) (hi.add hk) h
  simp only [Pi.add_apply] at H
  rw [integral_const, probReal_univ, one_smul, integral_add hi hk, integral_mul_const,
    mean_radius hd, integral_const_mul] at H
  have H' : (∫ x, angleMean n (R*ε) x ∂γ) ≤ capMass n * (R*ε)^(n-1) :=
    double_average hd hn (mul_pos hR he)
  rw [mul_pow] at H'
  change M ≤ 2 * capMass n * R^(n-1) * ε^(n-1)
  apply le_of_mul_le_mul_left _ hr
  unfold R at *
  linarith only [H, mul_le_mul_of_nonneg_left H' hr.le]

end TruthMines.SphericalSlicing.Sharp
