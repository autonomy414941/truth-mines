module

public meta import TruthMines.Results.FivePorts.Formula

/-!
# Elaborator for fixed sets of port diagrams
-/

public meta section

namespace TruthMines.Results.FivePorts.Check

open Lean Meta

open Elab Tactic

elab "check_diagram " r:ident b:ident " [" ts:term,* "]" : tactic => withMainContext do
  let r ← elabTerm r none
  let b ← elabTerm b none
  let hs ← ts.getElems.mapM fun t => do
    let h ← elabTerm t none
    instantiateMVars h
  let gen : M Unit := do
    for h in hs do includeFact r h
    complete r b
  let (_,s) ← gen.run {}
  let proof ← refute s.types s.clauses
  let g ← getMainGoal
  g.assign proof
  replaceMainGoal []

end TruthMines.Results.FivePorts.Check
