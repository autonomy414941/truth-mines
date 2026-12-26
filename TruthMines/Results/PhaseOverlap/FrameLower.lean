module

public import TruthMines.Results.PhaseOverlap.GaussianLower

/-!
# The reverse inequality in orthonormal coordinates

A majorant of the phase laws pulls back to one of the Gaussian slope
laws. Its squared norm picks up exactly the same scale factor as the
testing cost.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap.Frame

lemma pull_bound {α : Measure ℝ} {M N : ℝ → ℝ≥0∞} {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hi : Function.LeftInverse g f)
    (ht : α.map f ≤ volume.withDensity M)
    (hc : ∀ F : ℝ → ℝ≥0∞, Measurable F →
      (∫⁻ y, M y * F y) = ∫⁻ t, N t * F (f t)) :
    α ≤ volume.withDensity N := by
  apply Measure.le_iff.mpr
  intro S hs
  have he : f ⁻¹' (g ⁻¹' S) = S := by rw [← preimage_comp, hi.id, preimage_id]
  have h := ht (g ⁻¹' S)
  rw [Measure.map_apply hf (hg hs), he, withDensity_apply _ (hg hs)] at h
  refine h.trans_eq ?_
  have eq := hc ((g ⁻¹' S).indicator (fun _ => 1)) (measurable_const.indicator (hg hs))
  rw [withDensity_apply _ hs, ← lintegral_indicator (hg hs), ← lintegral_indicator hs]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply lintegral_congr
    intro y
    by_cases hy : y ∈ g ⁻¹' S <;> simp only [indicator, hy, ↓reduceIte, mul_one, mul_zero]
  apply lintegral_congr
  intro t
  have hft : f t ∈ g ⁻¹' S ↔ t ∈ S := by rw [mem_preimage, hi t]
  by_cases ht : t ∈ S
  · rw [indicator_of_mem (hft.mpr ht), indicator_of_mem ht, mul_one]
  rw [indicator_of_notMem (mt hft.mp ht), indicator_of_notMem ht, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma affine_majorant {α : Measure ℝ} {p : E × E}
    (hp : p.1 ≠ 0 ∧ perp p ≠ 0) {M : ℝ → ℝ≥0∞}
    (ht : α.map (change p) ≤ volume.withDensity M) :
    α ≤ volume.withDensity (fun t => ENNReal.ofReal (scale p) * M (change p t)) := by
  refine pull_bound (f := change p) (g := fun y => (y + offset p) / scale p)
    (by unfold change; fun_prop) (by fun_prop) (fun t => ?_) ht (fun F _ => ?_)
  · dsimp only
    rw [change, sub_add_cancel, mul_div_cancel_left₀ _ (scale_pos hp).ne']
  rw [affine_integral hp (fun t => M t * F t)]
  simp only [mul_assoc]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]

local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

theorem frame_lower {n : ℕ} (hd : Module.finrank ℝ E = n+3)
    {F : (E × E) × ℝ → ℝ≥0∞} (hf : Measurable F)
    (ht : ∀ᵐ p ∂law E, μ.map (phase p.1 p.2) ≤ volume.withDensity (fun t => F (p,t))) :
    correction n * averageEnergy μ μ 0 0 ≤ ∫⁻ p, cost F p ∂law E := by
  have ht' : ∀ᵐ p ∂G, μ.map (phase (gram p).1 (gram p).2) ≤
      volume.withDensity (fun t => F (gram p,t)) := ae_of_ae_map measurable_gram.aemeasurable ht
  have h : ∀ᵐ p ∂G, μ.map (phase p.1 p.2) ≤
      volume.withDensity (fun t => liftTest F (p,t)) := by
    filter_upwards [ht', ae_regular (n := n+1) hd, typical_admissible μ] with p ha hp hm
    have he := (transport_change 0 0 hp hm hm).1
    rw [common_self, common_self] at he
    exact affine_majorant (α := μ.map (phase p.1 p.2)) (M := fun t => F (gram p,t)) hp
      (he.trans_le ha)
  have hc := mul_le_mul_right (gaussian_lower (measurable_liftTest hf) h) (correction n)
  rwa [cost_lifted hd hf, cancel] at hc

end TruthMines.PhaseOverlap.Frame
