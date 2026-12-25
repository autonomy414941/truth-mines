module

public import TruthMines.Results.PostnikovStanley.Statement
import TruthMines.Results.PostnikovStanley.Pattern4231

set_option autoImplicit false

namespace TruthMines.Results.PostnikovStanley

public theorem postnikovStanley4231NonSCNP : Claim.postnikovStanley4231NonSCNP :=
  fun _ _ h => exists_not_hasSCNP_of_contains_4231 h

public theorem postnikovStanley1324NonSCNP : Claim.postnikovStanley1324NonSCNP :=
  fun _ _ h => exists_not_hasSCNP_of_contains_1324 h

public theorem frozenEntrySCNPInheritance : Claim.frozenEntrySCNPInheritance :=
  fun _ q v _ _ hle hlg =>
    let D := insertPermFrozenData q v hlg
    ⟨⟨D.chainFromReduced hle.some⟩, D.not_hasSCNP, D.not_hasSupportSCNP⟩

end TruthMines.Results.PostnikovStanley
