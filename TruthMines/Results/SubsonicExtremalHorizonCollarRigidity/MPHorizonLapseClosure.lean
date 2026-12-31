/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonSpecializationAssembly
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonLapseComparison

/-!
# Automatic all-spin lapse calibration

The actual periodic Ricci equations determine the second radial
lapse from the zeroth angular metric and first twist alone. This
closes the internal reference comparison for every arbitrary
collar in the frozen positive-spin Myers-Perry specialization.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem mpExtremal_to_subsonic {a b Ω r₀ : ℝ} {g : MetricField}
    (ha : 0<a) (hb : 0<b) (hΩ : Ω≠0)
    (hg : ExtremalMPHorizonCollarVacuum a b Ω r₀ g) :
    SubsonicExtremalCollarVacuum (mpShell r₀ hg.rad_pos hg.rad_lt_one) Ω g
      (mpCalGamma a b) (mpCalK a b) (mpMargin a b) := by
  apply mpExtremal_to_subsonic_of_lapse ha hb hg
  intro q hq
  have hg₀ := mpExtremal_gaussianNull hg
  have hRef : GaussianNullVacuumData4 (mpShell r₀ hg.rad_pos hg.rad_lt_one) Ω (referenceMP a b) :=
    mpExtremal_gaussianNull (referenceMP_Extremal ha hb hg.rad_pos hg.rad_lt_one)
  have hm := mpExtremal_sectionMatch hg
  have ht := mpExtremal_twistMatch hg
  have he := horizon_radial_lapse_comparison hg₀ hRef hΩ hm ht q hq
  have hk := mpCalK_tangent a b r₀ hg.rad_lt_one hq.1
  rw [he,hm q hq _ _ hk hk]
  exact mpShell_lapse_ref ha hb hq

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
