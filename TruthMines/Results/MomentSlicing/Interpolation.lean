module

public import TruthMines.Results.MomentSlicing.WeakEndpoint

/-!
# Strong estimates from two weak power bounds
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
  {a b p A B : ℝ}

lemma scale_interpolation (ha : a < p) (hb : p < b) (hA : 0 < A) (hB : 0 < B) :
    let r := (B/A)^((b-a)⁻¹)
    p/(p-a) * A * r^(p-a) + p/(b-p) * B * r^(p-b) =
      (p/(p-a) + p/(b-p)) * A^((b-p)/(b-a)) * B^((p-a)/(b-a)) := by
  intro r
  have he : b-a ≠ 0 := by linarith
  have h₁ : 1 - (p-a)/(b-a) = (b-p)/(b-a) := by field_simp; ring
  have h₂ : (p-b)/(b-a) = (p-a)/(b-a)-1 := by field_simp; ring
  have h₃ : A * r^(p-a) = A^((b-p)/(b-a)) * B^((p-a)/(b-a)) := by
    rw [← h₁,Real.rpow_sub hA,Real.rpow_one]
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity),inv_mul_eq_div,Real.div_rpow hB.le hA.le]
    ring
  have h₄ : B * r^(p-b) = A * r^(p-a) := by
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
      inv_mul_eq_div,inv_mul_eq_div,h₂,Real.rpow_sub (by positivity),Real.rpow_one]
    field_simp
  rw [mul_assoc,mul_assoc (p/(b-p)),h₄,h₃]
  ring

lemma interpolate_powers (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hp : 0 < p) (ha : a < p) (hb : p < b) (hA : Weak μ f a A) (hB : Weak μ f b B) :
    Integrable (fun x => f x ^ p) μ ∧ ∫ x, f x ^ p ∂μ ≤
      (p/(p-a) + p/(b-p)) * A^((b-p)/(b-a)) * B^((p-a)/(b-a)) := by
  have hz (h : f =ᵐ[μ] 0) : ∫ x, f x ^ p ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with x hx
    simp [hx,Real.zero_rpow hp.ne']
  have hu := sub_pos.mpr ha
  have hv := sub_pos.mpr hb
  have h₁ := hA.nonneg
  have h₂ := hB.nonneg
  refine ⟨(interpolate hf hn hp ha hb hA hB one_pos).1,?_⟩
  rcases h₁.eq_or_lt with h|h
  · subst A
    rw [hz (hA.zero hn)]
    positivity
  rcases h₂.eq_or_lt with h'|h'
  · subst B
    rw [hz (hB.zero hn)]
    positivity
  exact (interpolate hf hn hp ha hb hA hB (by positivity : 0 < (B/A)^((b-a)⁻¹))).2.trans_eq
    (scale_interpolation ha hb h h')

lemma small_powers {μ : Measure X} [IsProbabilityMeasure μ] (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hp : 0 < p) (hb : p < b) (hB : Weak μ f b B) :
    Integrable (fun x => f x ^ p) μ ∧ ∫ x, f x ^ p ∂μ ≤ b/(b-p) * B^(p/b) := by
  have h := interpolate_powers hf hn hp hp hb (Weak.trivial μ f) hB
  have he : 1 + p/(b-p) = b/(b-p) := by
    have := sub_pos.mpr hb
    field_simp
    ring
  simpa only [sub_zero,div_self hp.ne',Real.one_rpow,mul_one,he] using h

/-- A bound for the ordinary moment implies the tail hypothesis. -/
lemma Tails.of_moment {d : ℕ} {ρ : Measure (Space d)} [IsProbabilityMeasure ρ]
    (hp : 0 < p) (hf : Integrable (fun x : Space d => ‖x‖^p) ρ) (hA : ∫ x, ‖x‖^p ∂ρ ≤ A) :
    Tails ρ p A := by
  intro t ht
  have hn : 0 ≤ᵐ[ρ] fun x : Space d => ‖x‖^p := ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg x) _
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg hn hf (t^p)).trans hA)
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hx =>
    Real.rpow_le_rpow ht.le hx hp.le)) (by positivity)

end TruthMines.MomentSlicing
