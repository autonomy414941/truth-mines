module

public import TruthMines.InformationTheory.JensenRenyiConvexity.Statement
import TruthMines.InformationTheory.JensenRenyiConvexity.Proof.JointConvexity
import TruthMines.InformationTheory.JensenRenyiConvexity.Proof.FailureSize

set_option autoImplicit false

namespace TruthMines.InformationTheory.JensenRenyiConvexity

public theorem jensenRenyiJointConvexityClassification_proved :
    Claim.jensenRenyiJointConvexityClassification_proved :=
  fun _ _ hι _ hα => jensenRenyi_convexOn_iff hα hι

public theorem benHamzaKrimConvexityRefuted_proved :
    Claim.benHamzaKrimConvexityRefuted_proved :=
  fun _ _ _ hι _ hα0 hα1 =>
    ⟨exists_not_convexOn_jensenRenyi_fixed_left hα0 hα1 hι,
      exists_gt_jensenRenyi_point_masses hα0 hα1 hι⟩

public theorem jensenRenyiConvexityDefectBounds_proved :
    Claim.jensenRenyiConvexityDefectBounds_proved :=
  fun _ _ hd _ =>
    ⟨fun hα0 hα1 => ⟨maxConvexityDefect_bounds_of_lt_one hα0 hα1 hd,
      maxJensenRenyi_bounds_of_lt_one hα0 hα1 hd⟩,
    fun hα1 => maxConvexityDefect_bounds_of_one_lt hα1 hd⟩

public theorem jensenRenyiConvexityDefectAsymptotics_proved :
    Claim.jensenRenyiConvexityDefectAsymptotics_proved :=
  fun _ hα0 hα1 => by
    obtain ⟨C, hC⟩ := exists_abs_maxConvexityDefect_sub_le hα0 hα1
    exact ⟨C, fun ι _ hd => hC ι hd⟩

end TruthMines.InformationTheory.JensenRenyiConvexity
