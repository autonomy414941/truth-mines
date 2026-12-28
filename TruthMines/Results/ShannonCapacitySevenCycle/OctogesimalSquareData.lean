module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarEvaluator

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def octogesimalSquareSizes : BST (Nat) := (@BST.node (Nat) 1 9101035549123633369908611016236152903424 (@BST.node (Nat) 0 101532244717928125595841244939685311349761 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat)))

noncomputable def octogesimalSquareSepByA : BST (BST Nat) := (@BST.node (BST Nat) 1 (@BST.node Nat 0 1 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 0 (@BST.node Nat 0 2 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat))) (@BST.empty (BST Nat)))

noncomputable def octogesimalSquareRowsPacked : BST (Nat) := (@BST.node (Nat) 1 0x1800200010004 (@BST.node (Nat) 0 0x2800300020002000100050000800600000001 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat)))

noncomputable def octogesimalSquareSepUpper : BST (Nat) := (@BST.node (Nat) 0 2 (@BST.empty (Nat)) (@BST.empty (Nat)))

end TruthMines.ShannonCapacitySevenCycle
