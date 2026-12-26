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
  exact ⟨Volume.tail_pos (NeZero.pos d),Upper.upper (E:=E) hd hr,Lower.lower (E:=E) hd hr⟩

public theorem rectangular : Claim.rectangular := by
  intro K _ p r d _ _ _ hd hr I _ W
  let E := AlgebraicClosure K
  letI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  rw [Rectangular.padding_rank W,Rectangular.padding_rank (Rectangular.changeSpace E W)]
  rw [Rectangular.padSpace,Rectangular.change_padSpace]
  exact Upper.upper (E:=E) hd hr (Σ i,I i) (Rectangular.padSpace W)

end TruthMines.Results.SharpInseparableSlice
