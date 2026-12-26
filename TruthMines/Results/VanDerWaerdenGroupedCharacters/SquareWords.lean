module

public meta import Lean.Elab.Term

/-!
# Packed quadratic residue words

Generate one bit per residue in blocks of 2^22 bits. Fill small words first,
then concatenate them in a binary tree. The generator supplies data only.
The kernel checks the action of a primitive root and all window starts in
the resulting words.
-/

namespace TruthMines.Results.VanDerWaerdenGroupedCharacters

public meta def squareChunks (p : Nat) : List Nat := Id.run do
  let mut ws := Array.replicate ((p+31)/32) (0 : Nat)
  for i in [1:(p+1)/2] do
    let x := i*i % p
    let a := x / 32
    let v := ws[a]!
    ws := ws.set! a (v ||| (1 <<< (x%32)))
  let mut w := 32
  while w < 2^22 do
    let mut next := Array.emptyWithCapacity ((ws.size+1)/2)
    for i in [0:ws.size/2] do
      next := next.push (ws[2*i]! ||| (ws[2*i+1]! <<< w))
    if ws.size%2 == 1 then next := next.push ws.back!
    ws := next
    w := 2*w
  return ws.toList

@[expose] public section

noncomputable def squares22 : List Nat :=
  by_elab return Lean.toExpr (squareChunks 122954173)

noncomputable def squares25 : List Nat :=
  by_elab return Lean.toExpr (squareChunks 1138900957)

end

end TruthMines.Results.VanDerWaerdenGroupedCharacters
