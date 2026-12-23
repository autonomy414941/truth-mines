module

public import TruthMines.ThermalPressure.Power
public import TruthMines.ThermalPressure.Short
public import TruthMines.ThermalPressure.Fast
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TransferMeasure

/-!
# A bulk pressure criterion for the OS spectrum of a plaquette
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.YangMills4DPlaquetteCorrelationLength
open Mesoscopic Filter Topology

variable {β a : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig 2)}

theorem split_correlator (hβ : 0 ≤ β) (hμ : IsEvenTimePeriodicLimit 2 β μ)
    (n : ℕ) :
    plaquetteAxialCorrelator β μ n = decaying (plaquetteMeasure hμ hβ) n +
      (plaquetteMeasure hμ hβ).real {1} :=
  (plaquette_moment hμ hβ n).symm.trans (split_moment _ n)

/-- A pressure criterion with no loss in the exponent. If no uniform
lower tail holds at energy a, there exists a periodic limit in which
the ordinary plaquette sees no transfer spectrum in (exp(-a),1).
The possible stationary atom is left intact. -/
theorem pressure_gap (hβ : 0 < β) (ha : 0 < a) (h : ¬ LowerTail β a) :
    ∃ (μ : ProbabilityMeasure (InfiniteGaugeConfig 2)) (hμ : IsEvenTimePeriodicLimit 2 β μ),
      ∀ᵐ t ∂(plaquetteMeasure hμ hβ.le).restrict moving, t.val ≤ Real.exp (-a) := by
  obtain ⟨μ,hμ,hf⟩ := fast_limit hβ.le (Real.exp_pos (-a)).le
    (fun h' => h (lowerTail_of_band hβ ha h'))
  let ν := plaquetteMeasure hμ hβ.le
  refine ⟨μ,hμ,support_of_power (B := β^2) (Real.exp_pos _) _ ?_⟩
  intro n
  have ht : Tendsto (fun k : ℕ => n+1+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k (n+1)) tendsto_id
  have hl := ((tending_to_zero ν).comp ht).const_sub (decaying ν (n+1))
  rw [sub_zero] at hl
  apply le_of_tendsto hl
  refine Eventually.of_forall fun k => ?_
  have hd := hf n k
  rw [split_correlator hβ.le hμ, split_correlator hβ.le hμ, add_sub_add_right_eq_sub] at hd
  exact hd

/-- This yields a multiplicative estimate even across small time steps,
with no prefactor and with the stationary part removed. -/
theorem delay_contraction (hβ : 0 ≤ β) (hμ : IsEvenTimePeriodicLimit 2 β μ)
    (h : ∀ᵐ t ∂(plaquetteMeasure hμ hβ).restrict moving, t.val ≤ Real.exp (-a))
    (n k : ℕ) :
    plaquetteAxialCorrelator β μ (n+k) - (plaquetteMeasure hμ hβ).real {1} ≤
      Real.exp (-a)^k *
        (plaquetteAxialCorrelator β μ n - (plaquetteMeasure hμ hβ).real {1}) := by
  rw [split_correlator hβ hμ, split_correlator hβ hμ, add_sub_cancel_right, add_sub_cancel_right]
  let ν := (plaquetteMeasure hμ hβ).restrict moving
  have hi (m : ℕ) : Integrable (fun t : unitInterval => t.val^m) ν :=
    (continuous_subtype_val.pow m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold decaying
  rw [← integral_const_mul]
  refine integral_mono_ae (hi _) ((hi n).const_mul _) ?_
  filter_upwards [h] with t ht
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.property.1 ht k)
    (pow_nonneg t.property.1 _)

end TruthMines.ThermalPressure
