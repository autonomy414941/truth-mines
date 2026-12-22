module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.PeriodicInfiniteVolumeLimit

/-!
# Geometric time reflection and translations on the actual infinite Wilson lattice

The old finite-periodic symmetries commute exactly with periodic lifting. Temporal
links are based one unit earlier after site reflection and are inverted.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory

variable {N : ℕ}

theorem lift_timeSite (L : Fin 4 → ℕ) (j : ℤ) (x : SiteZ4) :
    periodicLiftSite L (timeSite j x) = timeShiftSite (j : ZMod (L 0)) (periodicLiftSite L x) := by
  ext i
  by_cases h : i = 0
  · subst h; simp [timeSite, periodicLiftSite, timeShiftSite]
  · simp [timeSite, periodicLiftSite, timeShiftSite, Function.update_of_ne h]

theorem lift_reflectSite (L : Fin 4 → ℕ) (x : SiteZ4) :
    periodicLiftSite L (reflectSite x) = siteReflect (periodicLiftSite L x) := by
  ext i
  by_cases h : i = 0
  · subst h; simp [reflectSite, periodicLiftSite, siteReflect]
  · simp [reflectSite, periodicLiftSite, siteReflect, Function.update_of_ne h]

theorem translate_lift {L : Fin 4 → ℕ} (j : ℤ) (U : GaugeConfig N L) :
    translate j (periodicLiftConfig U) = periodicLiftConfig (timeShiftConfig (j : ZMod (L 0)) U) := by
  funext e
  change U (periodicLiftSite L (timeSite j e.1),e.2) =
    timeShiftConfig (j : ZMod (L 0)) U (periodicLiftSite L e.1,e.2)
  rw [timeShiftConfig_apply, lift_timeSite]

theorem reflection_lift {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    reflection (periodicLiftConfig U) = periodicLiftConfig (siteReflectConfig U) := by
  funext e
  by_cases h : e.2 = 0
  · have hsite : periodicLiftSite L (timeSite (-1) (reflectSite e.1)) =
        siteReflectShift (periodicLiftSite L e.1) := by
      rw [lift_timeSite, lift_reflectSite]
      ext i
      by_cases hi : i = 0
      · subst hi; simp [timeShiftSite, siteReflect, siteReflectShift, sub_eq_add_neg]
      · simp [timeShiftSite, siteReflect, siteReflectShift, Function.update_of_ne hi]
    simp [reflection, periodicLiftConfig, siteReflectConfig, reflectPartnerLink, h, hsite]
  · simp [reflection, periodicLiftConfig, siteReflectConfig, reflectPartnerLink, h, lift_reflectSite]

theorem gauge_lift {L : Fin 4 → ℕ} (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    gaugeTransformZ4 (g ∘ periodicLiftSite L) (periodicLiftConfig U) = periodicLiftConfig (gaugeTransform g U) := by
  funext e
  simp [gaugeTransformZ4, periodicLiftConfig, gaugeTransform, periodicLiftSite_shiftSiteZ4]

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
