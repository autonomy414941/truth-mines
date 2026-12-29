module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarEvaluator

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def quadragesimalSymmetricSizes : BST (Nat) := (@BST.node (Nat) 3 173866916387792262091 (@BST.node (Nat) 1 26172418934562312832 (@BST.node (Nat) 0 305573526589016759041 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.node (Nat) 2 26172418934562312832 (@BST.empty (Nat)) (@BST.empty (Nat)))) (@BST.node (Nat) 5 75633713857618137766 (@BST.node (Nat) 4 80199504811896594704 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat))))

noncomputable def quadragesimalSymmetricSepByA : BST (BST Nat) := (@BST.node (BST Nat) 3 (@BST.node Nat 0 50 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 1 (@BST.node Nat 0 25 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 0 (@BST.node Nat 0 6 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat))) (@BST.node (BST Nat) 2 (@BST.node Nat 0 33 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat)))) (@BST.node (BST Nat) 5 (@BST.node Nat 0 28 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node (BST Nat) 4 (@BST.node Nat 0 42 (@BST.empty Nat) (@BST.empty Nat)) (@BST.empty (BST Nat)) (@BST.empty (BST Nat))) (@BST.empty (BST Nat))))

noncomputable def quadragesimalSymmetricRowsPacked : BST (Nat) := (@BST.node (Nat) 3 0x480040004800300030002 (@BST.node (Nat) 1 0x263000202618006 (@BST.node (Nat) 0 0x263800302630004026280060262000502610001 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.node (Nat) 2 0x263800202618005 (@BST.empty (Nat)) (@BST.empty (Nat)))) (@BST.node (Nat) 5 0x264800200050003 (@BST.node (Nat) 4 0x264000200050004 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat))))

noncomputable def quadragesimalSymmetricSepUpper : BST (Nat) := (@BST.node (Nat) 2 6 (@BST.node (Nat) 1 0x50004 (@BST.node (Nat) 0 0x30002 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat))) (@BST.node (Nat) 4 6 (@BST.node (Nat) 3 0x60005 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat))))

end TruthMines.ShannonCapacitySevenCycle
