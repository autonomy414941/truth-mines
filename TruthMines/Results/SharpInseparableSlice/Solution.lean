/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Statement
import TruthMines.Results.SharpInseparableSlice.Lower

namespace TruthMines.Results.SharpInseparableSlice

open Module

public theorem main : Claim.main := by
  intro K _ p r d _ _ _ hd hr
  let E := AlgebraicClosure K
  letI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  exact ⟨Volume.tail_pos (NeZero.pos d),Upper.upper (E:=E) hd hr,Lower.lower (E:=E) hd hr⟩

end TruthMines.Results.SharpInseparableSlice
