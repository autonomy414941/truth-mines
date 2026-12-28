module

public import TruthMines.Results.WeylBlackLens.Statement
import TruthMines.Results.WeylBlackLens.FromMetric
import TruthMines.Results.WeylBlackLens.ConeSlopeControl
import TruthMines.Results.WeylBlackLens.RotationExterior

namespace TruthMines.Results.WeylBlackLens

public theorem vacuumLens : Claim.vacuumLens := by
  intro punctured
  constructor
  · cases punctured
    · exact ⟨_,_,Tangherlini.exterior,by simp [Tangherlini.rods,sphericalPattern],Tangherlini.shape⟩
    · exact ⟨_,_,ExtremeMP.exterior,by simp [ExtremeMP.rods,sphericalPattern],ExtremeMP.shape⟩
  · rintro s ⟨w,e,h,_,rfl⟩
    exact h.rigidity

end TruthMines.Results.WeylBlackLens
