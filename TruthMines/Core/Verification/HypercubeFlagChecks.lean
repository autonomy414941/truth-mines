module

public import TruthMines.Core.Verification.HypercubeMask

/-!
# Pure-kernel flag-table checks

The clean-extension stabilizer check is independent of the selected clean
extension set and Gram table. Its soundness is proved in
`HypercubeMaskSoundness`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Verification.HypercubeMask

def checkStabPreservesCleanGo (cleanBits : Nat) (s : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | em, g :: rest =>
    let inClean := Nat.beq (bit cleanBits em) 1
    let inClean' := Nat.beq (bit cleanBits (extPerm s em)) 1
    let gOk := if inClean then Nat.blt 0 g else Nat.beq g 0
    if (inClean == inClean') && gOk then checkStabPreservesCleanGo cleanBits s (Nat.add em 1) rest
    else false

/-- The original generator check, with the certificate's mask list and exact
index/upper-bound evaluators supplied as data. -/
def checkQ3UbGenInv (cleanMasks : List Nat) (idx ub : Nat → Nat) (count : Nat) : Bool :=
  cleanMasks.all fun m =>
    let c := idx m
    let u := ub c
    q3GenEdgePerms.all fun ep =>
      let c' := idx (permMask m ep)
      Nat.blt c' count && Nat.beq (ub c') u

end TruthMines.Core.Verification.HypercubeMask
