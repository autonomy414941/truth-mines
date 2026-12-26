module

public import TruthMines.Results.SphericalSlicing.Transverse
public import TruthMines.Results.SphericalSlicing.Smoothing

/-!
# Integrating the angular decay over a Gaussian pole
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

open ReciprocalIsotropy

def capMass (n : ℕ) :=
  (∫ z : Model (n-1), ((1+‖z‖^2)^n)⁻¹) / ∫ z : Model (n-1), bell z

lemma capMass_nonneg (n : ℕ) : 0 ≤ capMass n :=
  div_nonneg (integral_nonneg (fun _ => by positivity)) bell_pos.le

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem pole_average {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 1 ≤ n)
    {p : E × E} (hp : Good p) {ε : ℝ} (he : 0 < ε) :
    (∫ x, cap n ε ‖away p x‖ ∂γ) ≤ capMass n * ε^(n-1) := by
  have hb := bell_pos (E := Model (n-1))
  have hi := integrable_decay (k := n) (E := Model (n-1))
    (by rw [finrank_euclideanSpace_fin]; omega)
  rw [transverse hd hn hp (f := cap n ε) (by unfold cap; fun_prop), scale_gaussian he,
    finrank_euclideanSpace_fin, capMass]
  simp only [cap, norm_smul, Real.norm_eq_abs, abs_of_pos he, mul_div_cancel_left₀ _ he.ne']
  conv_rhs => rw [div_mul_eq_mul_div, mul_comm _ (ε^_), ← div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (exp_pos _).le
    (by positivity)) hi (ae_of_all _ fun x => ?_)
  exact mul_le_of_le_one_left (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))

lemma cap_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : Measurable f) (n : ℕ) (ε : ℝ) :
    Integrable (fun x => cap n ε (f x)) μ := by
  refine int_bounded (by unfold cap; fun_prop) (K := 1) (fun x => ?_)
  rw [abs_of_nonneg (cap_nonneg ..)]
  exact cap_le_one ..

theorem double_average {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 1 ≤ n)
    {ε : ℝ} (he : 0 < ε) :
    (∫ x, ∫ p, cap n ε ‖away p x‖ ∂law E ∂γ) ≤ capMass n * ε^(n-1) := by
  have h : Integrable (fun z : E × (E × E) => cap n ε ‖away z.2 z.1‖) (Measure.prod γ (law E)) :=
    cap_integrable (by unfold away lift raw; fun_prop) _ _
  rw [integral_integral_swap h]
  refine (integral_mono_ae h.integral_prod_right (integrable_const (capMass n * ε^(n-1))) ?_).trans (by simp)
  filter_upwards [law_good (E := E) (by omega)] with p hp
  exact pole_average hd hn hp he

end TruthMines.SphericalSlicing.Sharp
