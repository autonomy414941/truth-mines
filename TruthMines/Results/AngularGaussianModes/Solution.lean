module

public import TruthMines.Results.AngularGaussianModes.Statement
import TruthMines.Results.AngularGaussianModes.SphereExtrema

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.AngularGaussianModes

public theorem angularGaussianModesClassification_proved :
    Claim.angularGaussianModesClassification_proved := by
  refine ⟨?_, fun _ _ hd hα ↦ exists_esagParams hd hα,
    fun _ _ hd hα ↦ exists_supercritical_esagParams hd hα⟩
  intro d α e V hp
  exact ⟨criticalThreshold_bounds hp.dim_ge_two hp.alpha_pos,
    ⟨isMaxOn_of_isLocalMaxOn hp, isMinOn_of_isLocalMinOn hp⟩,
    ⟨maximizers_eq_northPole_iff hp,
      maximizers_eq_latitudeSphere_of_gt hp,
      minimizers_eq_southPole_iff hp,
      minimizers_eq_latitudeSphere_of_lt hp⟩,
    ⟨(northPole_not_isLocalMinOn hp).1, northPole_saddle_of_supercritical hp⟩⟩

end TruthMines.Results.AngularGaussianModes
