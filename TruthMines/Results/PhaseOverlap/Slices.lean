module

public import TruthMines.Results.PhaseOverlap.Chart
public import TruthMines.Results.PhaseOverlap.Inverse

/-!
# Singularity of typical phase measures

Translate along h and use Tonelli to pass the reciprocal condition to
inverse-distance integrals on the line. This works for every fixed
chart whose denominator is nonzero almost surely.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

open ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1
local notation "V" => (volume : Measure E)

variable {μ : Measure (sphere (0 : E) 1)} {h : E}

omit [FiniteDimensional ℝ E] in
private lemma phase_integral (hh : ∀ᵐ a : S ∂μ, ⟪(a : E),h⟫ ≠ 0)
    {g : E} {t : ℝ} (hi : reciprocal μ (g - t • h) < ∞) :
    (∫⁻ y, inverse (dist y t) ∂μ.map (phase h g)) < ∞ := by
  rw [lintegral_map (show Measurable (fun y => inverse (dist y t)) by unfold inverse; fun_prop)
    (measurable_phase h g)]
  refine inverse_compare_ae (f := ReciprocalCapacity.gap (g - t • h))
    (show 0 < ‖h‖ + 1 by positivity) ?_ hi
  filter_upwards [hh] with a ha
  have he : ⟪(a : E),g - t • h⟫ = ⟪(a : E),h⟫ * (phase h g a - t) := by
    rw [inner_sub_right, real_inner_smul_right, phase, mul_sub, mul_div_cancel₀ _ ha, mul_comm t]
  rw [ReciprocalCapacity.gap, he, abs_mul, Real.dist_eq]
  exact mul_le_mul_of_nonneg_right ((unit_inner (unit_norm a) h).trans (by linarith)) (abs_nonneg _)

variable [IsFiniteMeasure μ]

private lemma shift_ae (hi : ∀ᵐ x ∂V, reciprocal μ x < ∞) (h : E) :
    ∀ᵐ g ∂V, ∀ᵐ t : ℝ ∂volume, reciprocal μ (g - t • h) < ∞ := by
  let p (z : ℝ × E) := reciprocal μ (z.2 - z.1 • h) < ∞
  have hp : MeasurableSet {z | p z} :=
    measurableSet_lt ((measurable_reciprocal μ).comp
      (measurable_snd.sub (measurable_fst.smul measurable_const))) measurable_const
  have ht : ∀ᵐ z ∂(volume : Measure ℝ).prod V, p z := by
    rw [Measure.ae_prod_iff_ae_ae hp]
    refine ae_of_all _ fun t => ?_
    have he := (ae_map_iff (μ := V) (f := fun x => x + -(t • h)) (by fun_prop)
      (p := fun x => reciprocal μ x < ∞)
      (measurableSet_lt (measurable_reciprocal μ) measurable_const))
    rw [map_add_right_eq_self] at he
    simpa only [p, sub_eq_add_neg] using he.mp hi
  rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable hp] at ht
  exact Measure.ae_ae_of_ae_prod ht

theorem phase_singular (hi : ∀ᵐ x ∂V, reciprocal μ x < ∞)
    (hh : ∀ᵐ a : S ∂μ, ⟪(a : E),h⟫ ≠ 0) :
    ∀ᵐ g ∂V, μ.map (phase h g) ⟂ₘ volume := by
  filter_upwards [shift_ae hi h] with g hg
  exact inverse_singular _ (hg.mono fun _ ht => phase_integral hh ht)

lemma ambient_reciprocal [Nontrivial E]
    (hi : ∀ᵐ a : S ∂(V).toSphere, reciprocal μ (a : E) < ∞) :
    ∀ᵐ x ∂V, reciprocal μ x < ∞ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hm := measurableSet_lt (measurable_reciprocal μ) (measurable_const (a := ∞))
  apply ReciprocalIsotropy.volume_ae_of_conical hu (Or.inr rfl) hm
    (fun x _ h => reciprocal_smul μ h x)
  rw [ReciprocalIsotropy.surface, ae_map_iff measurable_subtype_coe.aemeasurable hm]
  exact hi

end TruthMines.PhaseOverlap
