module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.NativeSlowRotationCone

@[expose] public noncomputable section

namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

universe u

theorem areaMetricEstimates : Claim.areaMetricEstimates.{u} := by
  intro X _ _ _ g D c F shift u v a μ Λ J hm hΛ S shiftEq every us vs as ys ss U V A
    uvp ur vr ar yr sr strut0 strutπ Yaxis
  obtain ⟨Ab,Ac,sep,bounds⟩ :=
    Comparison.native_all_J_apriori hm hΛ S shiftEq every us vs as ys ss U V A
      uvp ur vr ar yr sr strut0 strutπ Yaxis
  refine ⟨Ab,Ac,sep,bounds,?_⟩
  intro slow
  exact Comparison.native_slow_rotation_cone hm hΛ S shiftEq every us vs as ys ss U V A
    uvp ur vr ar yr sr strut0 strutπ Yaxis slow

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
