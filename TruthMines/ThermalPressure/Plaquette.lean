module

public import TruthMines.ThermalPressure.Data
public import TruthMines.WilsonWeakCoupling.Slice
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.SliceObs
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer

/-!
# Physical plaquette weights in a compact interval of positive energies
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open WilsonTransfer WilsonThermal SU2WilsonBessel WilsonWeakCoupling
open scoped InnerProductSpace

variable {L : ℕ} [NeZero L]

/-- The unrenormalized half trace on one spatial face. -/
def loop (f : Face L) : SliceObs (cube L) 2 := by
  refine ⟨⟨fun V => (halfTrace (plaquetteHolonomy (sliceLift V) f.1) : ℂ), ?_⟩, ?_⟩
  · exact Complex.continuous_ofReal.comp (continuous_halfTrace.comp
      ((continuous_plaquetteHolonomy f.1).comp continuous_sliceLift))
  · intro g V
    have he (e : Link4D (sliceLengths (cube L))) (hne : e.2 ≠ 0) :
        sliceLift (sliceGauge g V) e = gaugeTransform g (sliceLift V) e := by
      simp only [sliceLift, dite_eq_left hne]
      rfl
    have hp : plaquetteHolonomy (sliceLift (sliceGauge g V)) f.1 =
        plaquetteHolonomy (gaugeTransform g (sliceLift V)) f.1 := by
      obtain ⟨⟨⟨x,i,j⟩,hij⟩,hi⟩ := f
      change i ≠ 0 at hi
      have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hij).ne'
      unfold plaquetteHolonomy
      rw [he (x,i) hi, he (shiftSite x i,j) hj, he (shiftSite x j,i) hi, he (x,j) hj]
    simp only [ContinuousMap.coe_mk, hp, halfTrace, trace_plaquetteHolonomy_gaugeTransform]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The ordered pair is (source, target). -/
def intervalMass (T : ThermalTransfer H) (p : ℕ) (r q : ℝ) (A : H →L[ℂ] H) : ℝ :=
  ∑' ij : T.Index × T.Index, if r * T.value ij.1 ≤ T.value ij.2 ∧
    T.value ij.2 ≤ q * T.value ij.1 then T.weight p 0 0 A ij else 0

/-- Total spectral mass of spatial plaquettes, summed over the three orientations
and all sites of the periodic spatial cube. -/
def magneticMass (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (p : ℕ) (r q : ℝ) : ℝ :=
  ∑ f : Face L, intervalMass (transfer 2 (cube L) hβ) p r q (loop f).M

/-- Rényi entropy of order `t/p` of the normalized transfer power at period `p`. -/
def thermalCost (T : ThermalTransfer H) (t p : ℕ) : ℝ :=
  (p * Real.log (T.Z t) - t * Real.log (T.Z p)) / ((p : ℝ) - t)

end TruthMines.ThermalPressure
