module

import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Evaluation

/-!
# Small-width reconstruction checks

Exercise the actual branch-generating functions at the widths singled out
during early review. The ordered words are compared directly, and the
last fill request must really be a pass-through (cost zero).
-/

set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Prefix

private def inspectFill (n : ℕ) : Bool × ℕ × ℕ × Option ℕ :=
  let raw := (List.range n).map (fun i => [i])
  let paired := pairRequests raw
  let read := Request.read (id : List ℕ → List ℕ) (·++·)
  let grouped := scanFrom [] (paired.map read)
  let fill := fillRequests none raw grouped
  (decide (fill.map read = scanFrom [] raw), (paired.map Request.cost).sum,
    (fill.map Request.cost).sum, fill.getLast?.map Request.cost)

example : [1,2,3,5,8].map inspectFill =
    [(true,0,0,some 0),(true,1,0,some 0),(true,1,0,some 0),
     (true,2,1,some 0),(true,4,3,some 0)] := by decide

end TruthMines.Core.Complexity.DivisionFree.Prefix
