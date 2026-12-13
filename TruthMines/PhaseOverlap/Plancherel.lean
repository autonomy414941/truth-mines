module

public import TruthMines.PhaseOverlap.PhaseLower

/-!
# Plancherel formula for projective phases

For any finite positive measure on the sphere the phase transform has
a jointly square-integrable density exactly when the explicit angular
energy is finite. Whenever a density exists the identity holds in the
extended reals.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

private lemma inf_empty (α : Measure ℝ) : α ⊓ 0 = 0 :=
  inf_eq_right.mpr fun _ => zero_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 3 ≤ Module.finrank ℝ E) (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ]

local notation "L" => Frame.law E
local notation "U" => cauchyMeasure 0 1

/-- Interaction with the diagonal and antidiagonal assigned infinite cost. -/
def angularEnergy :=
  dimensionalFactor (Module.finrank ℝ E) * ∫⁻ z, angularKernel z ∂μ.prod μ

def IsPhaseDensity (H : (E × E) × ℝ → ℝ≥0∞) : Prop :=
  Measurable H ∧ ∀ᵐ p ∂L, μ.map (phase p.1 p.2) = (U).withDensity (fun t => H (p,t))

include hd

theorem finite_iff_phase_l2 :
    angularEnergy μ < ∞ ↔
      ∃ H, IsPhaseDensity μ H ∧ (∫⁻ p, ∫⁻ t, H (p,t)^2 ∂U ∂L) < ∞ := by
  constructor
  · intro h
    have h' := h
    rw [angularEnergy, ← energy_zero] at h'
    obtain ⟨H, hm, hb, he⟩ := phase_overlap hd μ μ 0 0 h'
    refine ⟨H, ⟨hm, ?_⟩, hb.trans_lt h'⟩
    filter_upwards [he] with p hp
    simpa only [common_self, paid_zero, inf_empty, zero_add] using hp
  rintro ⟨H, ⟨hm, he⟩, hb⟩
  exact (phase_lower hd hm (he.mono fun _ h => h.le)).trans_lt hb

/-- Exact identity for any chosen phase density, including infinite values. -/
theorem phase_plancherel {H : (E × E) × ℝ → ℝ≥0∞} (h : IsPhaseDensity μ H) :
    (∫⁻ p, ∫⁻ t, H (p,t)^2 ∂U ∂L) = angularEnergy μ := by
  obtain ⟨hm, he⟩ := h
  refine le_antisymm ?_ (phase_lower hd hm (he.mono fun _ ht => ht.le))
  rcases eq_or_lt_of_le (le_top : angularEnergy μ ≤ ∞) with ht|ht
  · rw [ht]; exact le_top
  rw [angularEnergy, ← energy_zero] at ht
  obtain ⟨J, hj, hc, ha⟩ := phase_overlap hd μ μ 0 0 ht
  rw [energy_zero] at hc
  refine le_trans (lintegral_mono_ae ?_) hc
  filter_upwards [ha, he] with p hp hq
  have ep : μ.map (phase p.1 p.2) = (U).withDensity (fun t => J (p,t)) := by
    simpa only [common_self, paid_zero, inf_empty, zero_add] using hp
  have mh : Measurable (fun t => H (p,t)) := hm.comp measurable_prodMk_left
  have mj : Measurable (fun t => J (p,t)) := hj.comp measurable_prodMk_left
  have e := (withDensity_eq_iff_of_sigmaFinite mh.aemeasurable mj.aemeasurable).mp (hq.symm.trans ep)
  exact (lintegral_congr_ae (e.mono fun _ h => congrArg (· ^ 2) h)).le

end TruthMines.PhaseOverlap
