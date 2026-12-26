module

public import TruthMines.Results.PhaseOverlap.KernelDual
public import TruthMines.Results.PhaseOverlap.PhaseTests

/-!
# Sharp overlap estimate on real projective space

After charging the two label measures against the common part, the
entire remainder has a square-integrable density in uniform angle.
The bound uses the interaction of *cross-pairs* only.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L" => Frame.law E
local notation "d" => Module.finrank ℝ E
local notation "U" => cauchyMeasure 0 1

variable (hd : 3 ≤ Module.finrank ℝ E) (μ ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (l r : Label (sphere (0 : E) 1))

include hd in
theorem phase_overlap (hb : dimensionalFactor d * energy μ ν l r angularKernel < ∞) :
    ∃ H : (E × E) × ℝ → ℝ≥0∞, Measurable H ∧
      (∫⁻ p, ∫⁻ t, H (p,t)^2 ∂U ∂L) ≤ dimensionalFactor d * energy μ ν l r angularKernel ∧
      ∀ᵐ p ∂L, common μ ν p =
        (common μ ν p ⊓ paid μ ν l r p) + (U).withDensity (fun t => H (p,t)) := by
  let κ := meet (views μ joint_phase) (views ν joint_phase)
  let η := views (μ.withDensity l) joint_phase + views (ν.withDensity r) joint_phase
  have he (p : E × E) : κ p = common μ ν p := meet_apply _ _ _
  simp_rw [← he]
  exact kernel_duality (κ := κ) (η := η) («U» := U) («L» := L) (by
    intro F hF
    simp_rw [he]
    exact phase_tests hd μ ν l r hF) hb

include hd in
theorem phase_cancellation :
    (∫⁻ p, (common μ ν p univ - ((∫⁻ x, l x ∂μ) + (∫⁻ y, r y ∂ν))) ^ 2 ∂L) ≤
      dimensionalFactor d * energy μ ν l r angularKernel := by
  rcases eq_or_lt_of_le (le_top : dimensionalFactor d * energy μ ν l r angularKernel ≤ ∞)
    with h|h
  · rw [h]; exact le_top
  obtain ⟨H, hm, hc, he⟩ := phase_overlap hd μ ν l r h
  refine le_trans (lintegral_mono_ae ?_) hc
  filter_upwards [he] with p hp
  have hh : Measurable (fun t => H (p,t)) := hm.comp measurable_prodMk_left
  have h := integral_sq_le U _ hh
  rw [measure_univ, one_mul] at h
  refine le_trans (pow_le_pow_left₀ zero_le ?_ 2) h
  rw [tsub_le_iff_left]
  have hle : common μ ν p ≤ paid μ ν l r p + (U).withDensity (fun t => H (p,t)) :=
    hp.trans_le (add_le_add_left inf_le_right _)
  have he' := hle univ
  simp only [paid, charge, Measure.add_apply, Measure.map_apply (measurable_phase _ _)
    MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at he'
  exact he'

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
lemma common_self (p : E × E) : common μ μ p = μ.map (phase p.1 p.2) := inf_idem _

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
lemma paid_zero (p : E × E) : paid μ ν 0 0 p = 0 := by
  simp [paid, charge, show (0 : Label (sphere (0 : E) 1)).val = 0 from rfl]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] in
lemma energy_zero {K : sphere (0 : E) 1 × sphere (0 : E) 1 → ℝ≥0∞} :
    energy μ ν 0 0 K = ∫⁻ p, K p ∂μ.prod ν := by simp [energy, shortfall]

end TruthMines.PhaseOverlap
