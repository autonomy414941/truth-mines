module

public import TruthMines.Results.PadicDynamics.Statement
import TruthMines.Results.PadicDynamics.Morphic

/-!
# Solution: Symbolic complexity and morphic transcendence for p-adic affine dynamics
-/

noncomputable section

namespace TruthMines.Results.PadicDynamics

open TruthMines.PadicDynamics

public theorem coding_complexity : Claim.coding_complexity :=
  fun h ha hz => Coding.complexity h ha hz

public theorem affineOrbit_complexity : Claim.affineOrbit_complexity :=
  fun H ha hn => AffineOrbit.complexity H ha hn

public theorem collatz_complexity : Claim.collatz_complexity :=
  fun ha hn => TruthMines.PadicDynamics.collatz_complexity ha hn

public theorem collatz_automatic : Claim.collatz_automatic :=
  fun hq ha hn => TruthMines.PadicDynamics.collatz_automatic hq ha hn

public theorem coding_morphic : Claim.coding_morphic :=
  fun H hg he => Coding.morphic H hg he

public theorem affineOrbit_morphic : Claim.affineOrbit_morphic :=
  fun H hg he hn => AffineOrbit.morphic H hg he hn

public theorem residueMap_morphic : Claim.residueMap_morphic :=
  ResidueMap.morphic

public theorem collatz_morphic : Claim.collatz_morphic :=
  fun hg he hn => TruthMines.PadicDynamics.collatz_morphic hg he hn

public theorem residueMap_realizes : Claim.residueMap_realizes :=
  fun T e => ResidueMap.realizes T e

public theorem shortcut_apply : Claim.shortcut_apply :=
  fun hm x => TruthMines.PadicDynamics.shortcut_apply hm x

end TruthMines.Results.PadicDynamics
