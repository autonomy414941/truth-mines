module

public import TruthMines.Results.CoveringCodeBounds.SystematicSyndromes

/-!
# Length-eight codes with three information symbols

The three columns of each systematic matrix are base-`p` integers.
The information block has only eight possible error supports.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds.Systematic

open Syndrome (Columns)

def columns11 : Columns 11 5 3 := ⟨#v[16105, 144222, 110925].get⟩

def columns13 : Columns 13 5 3 := ⟨#v[30941, 74660, 119809].get⟩

theorem radius4_q11 : HasExactCoveringCode 11 8 4 1331 :=
  ⟨_, card_words columns11, cover_of_bitmap columns11 4 (List.finRange 3).sublists
    (by decide) (by decide +kernel)⟩

theorem cover13 : IsCoveringCode 4 (Finset.univ.image (word columns13)) :=
  cover_of_bitmap columns13 4 (List.finRange 3).sublists
    (by decide) (by decide +kernel)

theorem radius4_q13 : HasExactCoveringCode 13 8 4 2197 :=
  ⟨_, card_words columns13, cover13⟩

end TruthMines.Results.CoveringCodeBounds.Systematic
