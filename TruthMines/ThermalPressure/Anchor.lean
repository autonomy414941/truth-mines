module

public import TruthMines.ThermalPressure.PairTime
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.YangMills4DPlaquetteCorrelationLength.PeriodicInfiniteVolumeLimit

/-!
# Transport of elementary plaquette pairs to any spatial anchor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.YangMills4DPlaquetteCorrelationLength

variable {L p : ℕ}

def face12 (x : Site L) : Face L :=
  ⟨⟨(siteEquiv L x, 1, 2), show (1 : Fin 4) < 2 by decide⟩, show (1 : Fin 4) ≠ 0 by decide⟩

theorem face12_injective (L : ℕ) : Function.Injective (face12 (L := L)) := by
  intro x y h
  exact (siteEquiv L).injective (congrArg (fun f : Face L => f.1.1.1) h)

/-- Restore a time coordinate to a site of a single spatial slice. -/
private def placed (t : ZMod p) (z : Point L) : Site4D (slabShape p L) :=
  Fin.cons (α := fun j => ZMod (slabShape p L j)) t (fun j => z j.succ)

private theorem placed_shift (t : ZMod p) (z : Point L) (i : Fin 4) (hi : i ≠ 0) :
    placed t (shiftSite z i) = shiftSite (placed t z) i := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · conv_rhs => rw [shiftSite, Function.update_of_ne hi.symm]
    rfl
  by_cases h : k.succ = i
  · subst i
    change shiftSite z k.succ k.succ = shiftSite (placed t z) k.succ k.succ
    simp only [shiftSite, Function.update_self]
    rfl
  change shiftSite z i k.succ = shiftSite (placed t z) i k.succ
  simp only [shiftSite, Function.update_of_ne h]
  rfl

private theorem placed_add (t : ZMod p) (z : Point L) :
    timeShiftSite t (0 : Site4D (slabShape p L)) + placed 0 z = placed t z := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Pi.add_apply, timeShiftSite, Function.update_self, Pi.zero_apply]
    change (0 : ZMod p) + t + 0 = t
    simp
  simp only [Pi.add_apply, timeShiftSite, Function.update_of_ne (Fin.succ_ne_zero k), Pi.zero_apply,
    zero_add]
  rfl

private def plane (z : Site4D (slabShape p L)) : Plaquette4D (slabShape p L) :=
  ⟨(z, 1, 2), show (1 : Fin 4) < 2 by decide⟩

private theorem lift12 (t : ZMod p) (x : Site L) (U : GaugeConfig 2 (slabShape p L)) :
    plaquetteHolonomy (sliceLift (spatialSliceAt U t)) (face12 x).1 =
      plaquetteHolonomy U (plane (placed t (siteEquiv L x))) := by
  refine (face_formula (spatialSliceAt U t) (face12 x)).trans ?_
  let z := siteEquiv L x
  change U (placed t z,1) * U (placed t (shiftSite z 1),2) *
      (U (placed t (shiftSite z 2),1))⁻¹ * (U (placed t z,2))⁻¹ = _
  rw [placed_shift _ _ 1 (by decide), placed_shift _ _ 2 (by decide)]
  rfl

private theorem magnetic_translate (x : Site L) (t : ZMod p) (U : GaugeConfig 2 (slabShape p L)) :
    magnetic (face12 x) (spatialSliceAt U t) =
      zeroSliceSpatialPlaquette 0 (timeShiftConfig t
        (translateConfig (placed (0 : ZMod p) (siteEquiv L x)) U)) := by
  let a := placed (0 : ZMod p) (siteEquiv L x)
  have ht : plaquetteHolonomy (timeShiftConfig t (translateConfig a U)) (zeroSlicePlaquette12 0) =
      plaquetteHolonomy (translateConfig a U) (plane (timeShiftSite t 0)) := by
    have he : Function.update (0 : Site4D (slabShape p L)) 0 0 = 0 := by
      funext i
      by_cases h : i = 0
      · subst i; simp
      simp [h]
    simp only [zeroSlicePlaquette12, he, plane, plaquetteHolonomy,
      timeShiftConfig_apply t (translateConfig a U), timeShiftSite_shiftSite (L := slabShape p L) t]
  rw [plaquetteHolonomy_translateConfig] at ht
  have ha : translatePlaquetteEquiv a (plane (timeShiftSite t 0)) =
      plane (placed t (siteEquiv L x)) := congrArg plane (placed_add t (siteEquiv L x))
  rw [ha] at ht
  refine (congrArg halfTrace ((lift12 t x U).trans ht.symm)).trans ?_
  rw [zeroSliceSpatialPlaquette, halfTrace, Nat.cast_ofNat]

variable [NeZero L] [NeZero p]

/-- Any spatial anchor of a 12 plaquette gives the canonical axial
correlation, with the same disconnected term for all delays. -/
theorem canonical_pair {β : ℝ} (hβ : 0 ≤ β) (x : Site L) {n : ℕ} (hn : n+1 < p) :
    plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure 2 (slabShape p L) β) (n+1) =
      β^2 * (((transfer 2 (cube L) hβ).pair p 0 (n+1) (loop (face12 x)).M).re -
        wilsonExpectation 2 (slabShape p L) β (zeroSliceSpatialPlaquette 0)^2) := by
  have hc := continuous_zeroSliceSpatialPlaquette (N := 2) (0 : Site4D (slabShape p L))
  rw [plaquetteAxialCorrelator_wilsonPeriodicProbMeasure, sliceConnectedCorrelator_eq_sub_sq β hc,
    pair_magnetic hβ _ hn]
  have hh := wilsonExpectation_translateConfig β (placed (0 : ZMod p) (siteEquiv L x))
    (hc.mul (hc.comp (continuous_timeShiftConfig (↑(n+1 : ℕ) : ZMod p))))
  simp only [Pi.mul_apply, Function.comp_apply] at hh
  apply congrArg (β^2 * ·)
  apply congrArg (· - wilsonExpectation 2 (slabShape p L) β (zeroSliceSpatialPlaquette 0)^2)
  symm
  refine Eq.trans ?_ hh
  congr 1
  funext U
  have hz := magnetic_translate x (0 : ZMod p) U
  refine congrArg₂ (· * ·) (hz.trans ?_) (magnetic_translate x (↑(n+1:ℕ) : ZMod p) U)
  exact congrArg (zeroSliceSpatialPlaquette 0)
    (timeShiftConfig_zero (translateConfig (placed (0 : ZMod p) (siteEquiv L x)) U))

end TruthMines.ThermalPressure
