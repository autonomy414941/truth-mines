/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Statement
import TruthMines.Results.SharpInseparableSlice.Lower
import TruthMines.Results.SharpInseparableSlice.Padding

namespace TruthMines.Results.SharpInseparableSlice

open Module

public theorem main : Claim.main := by
  intro K _ p r d _ _ _ hd hr
  let E := AlgebraicClosure K
  letI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  refine ⟨Volume.tail_pos (NeZero.pos d),?_,Lower.lower (E:=E) hd hr⟩
  intro I _ W
  rw [Rectangular.padding_rank W,Rectangular.padding_rank (Rectangular.changeSpace E W)]
  rw [show Rectangular.padSpace (Rectangular.changeSpace E W) =
    changeSpace E (Rectangular.padSpace W) from Rectangular.change_padSpace W]
  exact Upper.upper (E:=E) hd hr (Σ i,I i) (Rectangular.padSpace W)

end TruthMines.Results.SharpInseparableSlice
