module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarEvaluator

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def unitLetterSizes : BST (Nat) := (@BST.node (Nat) 6 1 (@BST.node (Nat) 3 1 (@BST.node (Nat) 1 1 (@BST.node (Nat) 0 1 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.node (Nat) 2 1 (@BST.empty (Nat)) (@BST.empty (Nat)))) (@BST.node (Nat) 5 1 (@BST.node (Nat) 4 1 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat)))) (@BST.node (Nat) 9 2 (@BST.node (Nat) 8 2 (@BST.node (Nat) 7 2 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat))) (@BST.node (Nat) 11 2 (@BST.node (Nat) 10 2 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat)))))

noncomputable def unitLetterSepByA : BST (BST Nat) := (@BST.node (BST Nat) 6 (@BST.node Nat 0 0x50f (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 3 (@BST.node Nat 0 0x872 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 1 (@BST.node Nat 0 729 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 0 (@BST.node Nat 0 102 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat))) (@BST.node (BST Nat) 2 (@BST.node Nat 0 0xa71 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat)))) (@BST.node (BST Nat) 5 (@BST.node Nat 0 0x49d (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 4 (@BST.node Nat 0 302 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat))) (@BST.empty (BST Nat)))) (@BST.node (BST Nat) 9 (@BST.node Nat 0 6 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 8 (@BST.node Nat 0 80 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 7 (@BST.node Nat 0 34 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat))) (@BST.empty (BST Nat))) (@BST.node (BST Nat) 11 (@BST.node Nat 0 12 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 10 (@BST.node Nat 0 96 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat))) (@BST.empty (BST Nat)))))

noncomputable def unitLetterRowsList : List (List Nat) :=
  [[4], [0], [6], [5], [3], [1], [2], [3, 5], [0, 5], [2, 4], [4, 6], [1, 3]]

noncomputable def unitLetterSizesList : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]

noncomputable def unitLetterSepUpper : BST (Nat) := (@BST.node (Nat) 3 0xc000700060005 (@BST.node (Nat) 1 0xa0008000700050004 (@BST.node (Nat) 0 0x7000600030002 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.node (Nat) 2 0xc000a000700060005 (@BST.empty (Nat)) (@BST.empty (Nat)))) (@BST.node (Nat) 5 0xb0008 (@BST.node (Nat) 4 0x90006 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.node (Nat) 6 0xb0009 (@BST.empty (Nat)) (@BST.empty (Nat)))))

end TruthMines.ShannonCapacitySevenCycle
