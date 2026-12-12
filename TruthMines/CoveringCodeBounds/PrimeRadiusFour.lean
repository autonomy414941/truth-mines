import TruthMines.CoveringCodeBounds.SystematicSyndromes

/-!
# Length-eight codes with three information symbols

The three columns of each systematic matrix are base-`p` integers.
The information block has only eight possible error supports.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

namespace TruthMines.CoveringCodeBounds.Systematic

open Syndrome (Columns)

def eleven : Columns 11 5 3 := ⟨#v[16105, 144222, 110925].get⟩

def thirteen : Columns 13 5 3 := ⟨#v[30941, 74660, 119809].get⟩

theorem elevenRadiusFour : HasExactCoveringCode 11 8 4 1331 :=
  ⟨_, card_words eleven, cover_of_bitmap eleven 4 (List.finRange 3).sublists
    (by decide) (by decide +kernel)⟩

theorem thirteenCover : IsCoveringCode 4 (Finset.univ.image (word thirteen)) :=
  cover_of_bitmap thirteen 4 (List.finRange 3).sublists
    (by decide) (by decide +kernel)

theorem thirteenRadiusFour : HasExactCoveringCode 13 8 4 2197 :=
  ⟨_, card_words thirteen, thirteenCover⟩

end TruthMines.CoveringCodeBounds.Systematic
