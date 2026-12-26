module

public import TruthMines.Results.PhaseOverlap.Transport

/-!
# Sharp quadratic testing in orthonormal slope coordinates

To test the orthonormal chart with F, test the Gaussian chart with
F composed with the affine change of slope, multiplied by its derivative.
The linear and quadratic terms then have the same scaling.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def liftTest (F : (E × E) × ℝ → ℝ≥0∞) (z : (E × E) × ℝ) :=
  ENNReal.ofReal (scale z.1) * F (gram z.1, change z.1 z.2)

lemma affine_integral {p : E × E} (hp : p.1 ≠ 0 ∧ perp p ≠ 0) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y, f y) = ∫⁻ t, ENNReal.ofReal (scale p) * f (change p t) := by
  have hs := scale_pos hp
  have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (change p) (scale p) univ t := by
    intro t _
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (scale p)).sub_const
      (offset p)).hasDerivWithinAt (s := univ)
  have hi : Function.Injective (change p) := by
    intro s t he
    exact mul_left_cancel₀ hs.ne' (sub_left_inj.mp he)
  have hr : Function.Surjective (change p) := fun y =>
    ⟨(y + offset p) / scale p, by rw [change, mul_div_cancel₀ _ hs.ne', add_sub_cancel_right]⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hi.injOn
    f
  rw [image_univ, hr.range_eq, setLIntegral_univ, setLIntegral_univ] at h
  simpa only [abs_of_pos hs] using h

private lemma lifted_cost {p : E × E} (hp : p.1 ≠ 0 ∧ perp p ≠ 0)
    (F : (E × E) × ℝ → ℝ≥0∞) :
    cost (liftTest F) p = ENNReal.ofReal (scale p) * cost F (gram p) := by
  have h := affine_integral hp (fun t => F (gram p,t)^2)
  rw [cost, cost, h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  simp only [liftTest]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

variable {F : (E × E) × ℝ → ℝ≥0∞} {n : ℕ} (hd : Module.finrank ℝ E = n+3)
include hd

private lemma observe_lifted (hf : Measurable F) {ρ : E × E → Measure ℝ}
    (hm : Measurable (observe ρ F)) (ht : ∀ᵐ p ∂G, (ρ p).map (change p) = ρ (gram p)) :
    (∫⁻ p, observe ρ (liftTest F) p ∂G) =
      ENNReal.ofReal ((n+2:ℝ) / (n+1:ℝ)) * ∫⁻ p, observe ρ F p ∂law E := by
  rw [← scaled_frame hd hm]
  apply lintegral_congr_ae
  filter_upwards [ht] with p hp
  have hf' : Measurable (fun t => F (gram p,t)) := hf.comp measurable_prodMk_left
  have hd' : Measurable (change p) := measurable_change.comp measurable_prodMk_left
  rw [observe, observe, ← hp, lintegral_map hf' hd']
  simp only [liftTest]
  exact lintegral_const_mul' (μ := ρ p) (ENNReal.ofReal (scale p)) (fun t => F (gram p, change p t)) ENNReal.ofReal_ne_top

def correction (n : ℕ) := ENNReal.ofReal ((n+1:ℝ) / (n+2:ℝ))

omit hd in
lemma cancel (a : ℝ≥0∞) (k : ℕ) :
    correction k * (ENNReal.ofReal ((k+2:ℝ) / (k+1:ℝ)) * a) = a := by
  rw [correction, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    div_mul_div_cancel₀ (by positivity), div_self (by positivity), ENNReal.ofReal_one, one_mul]

omit hd in
lemma measurable_liftTest (hf : Measurable F) : Measurable (liftTest F) :=
    (measurable_scale.ennreal_ofReal.comp measurable_fst).mul
      (hf.comp ((measurable_gram.comp measurable_fst).prodMk measurable_change))

lemma cost_lifted (hf : Measurable F) : (∫⁻ p, cost (liftTest F) p ∂G) =
      ENNReal.ofReal ((n+2:ℝ) / (n+1:ℝ)) * ∫⁻ p, cost F p ∂law E := by
  rw [← scaled_frame hd (measurable_cost hf)]
  exact lintegral_congr_ae ((ae_regular (n := n+1) hd).mono fun _ hp => lifted_cost hp _)

theorem frame_tests (μ ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (l r : Label (sphere (0 : E) 1)) (hf : Measurable F) :
    2 * (∫⁻ p, observe (common μ ν) F p ∂law E) ≤
      2 * (∫⁻ p, observe (paid μ ν l r) F p ∂law E) +
        (∫⁻ p, cost F p ∂law E) + correction n * averageEnergy μ ν l r := by
  have hm := measurable_liftTest hf
  have hs : ∀ᵐ p ∂G, (common μ ν p).map (change p) = common μ ν (gram p) ∧
      (paid μ ν l r p).map (change p) = paid μ ν l r (gram p) := by
    filter_upwards [ae_regular (n := n+1) hd, typical_admissible μ, typical_admissible ν]
      with p hp h₁ h₂
    exact transport_change l r hp h₁ h₂
  have h := mul_le_mul_right (gaussian_tests μ ν l r hm) (correction n)
  rw [observe_lifted hd hf (measurable_observe μ ν hf) (hs.mono fun _ h => h.1),
    observe_lifted hd hf (measurable_payment μ ν l r hf) (hs.mono fun _ h => h.2),
    cost_lifted hd hf, mul_add, mul_add, mul_left_comm (correction n) 2,
    mul_left_comm (correction n) 2, cancel, cancel, cancel] at h
  exact h

end TruthMines.PhaseOverlap.Frame
