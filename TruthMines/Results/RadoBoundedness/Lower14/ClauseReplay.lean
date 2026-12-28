module

public meta import Lean

/-!
# Kernel reconstruction of reverse unit propagation

A signed literal is interpreted relative to a model. Every clause is stored as
a theorem taking the model and one refutation per literal. A chain of unit
premises builds the proof of the next clause by ordinary kernel applications.
-/

set_option autoImplicit false

public meta section

open Lean
namespace TruthMines.RadoBoundedness.Lower14.ClauseReplay

structure Clause where
  lits : Array Int
  name : Name
deriving Inhabited

-- A clause is a function taking the model and one refutation per literal.
private def bindClause (model : Name) (holds : Int → Expr → Expr) (ls : Array Int) (body : Expr) (isProof : Bool) : Expr := Id.run do
  let bind := if isProof then mkLambda else mkForall
  let mut e := body
  for offset in [:ls.size] do
    let i := ls.size - 1 - offset
    e := bind `h .default (holds (-ls[i]!) (mkBVar i)) e
  return bind `m .default (mkConst model) e

def store (model : Name) (holds : Int → Expr → Expr) (base : Name) (ls : Array Int) (id : Nat)
    (body : Expr) : CoreM Clause := do
  let name := base.num id
  addDecl (.thmDecl {
    name
    levelParams := []
    type := bindClause model holds ls (mkConst ``False) false
    value := bindClause model holds ls body true })
  return ⟨ls, name⟩

def derive (model : Name) (holds : Int → Expr → Expr) (base : Name) (tab : Array Clause) (id : Nat)
    (ls : Array Int) (hints : List Nat) : CoreM Clause := do
  -- Level zero is the model. Later levels are assumptions and propagated literals.
  let mut pos : Std.HashMap Int Nat := {}
  for i in [:ls.size] do pos := pos.insert (-ls[i]!) (i+1)
  let mut levels := #[]
  let mut depth := 1 + ls.size
  for h in hints do
    let some premise := tab[h]? | throwError "unknown clause {h}"
    let mut skip := false
    let mut p : Int := 0
    let mut openCount : Nat := 0
    for j in premise.lits do
      if pos.contains j then
        skip := true
        break
      if !pos.contains (-j) then
        openCount := openCount + 1
        p := j
    -- A later literal can satisfy the clause even after two open literals.
    if skip then continue
    if openCount > 1 then throwError "nonunit premise {h} at clause {id}"
    -- For a unit clause we temporarily assume the negation of its last literal.
    let d := if p = 0 then depth-1 else depth
    let mut proof := mkApp (mkConst premise.name) (mkBVar d)
    for lit in premise.lits do
      let arg := if lit = p then mkBVar 0 else mkBVar (d-pos[-lit]!)
      proof := mkApp proof arg
    if p = 0 then
      for (prop, val) in levels.reverse do proof := mkLet `step prop val proof
      return ← store model holds base ls id proof
    let ty := holds p (mkBVar (depth-1))
    let opp := holds (-p) (mkBVar (depth-1))
    proof := mkLambda `contra .default opp proof
    if p > 0 then proof := mkApp2 (mkConst ``Classical.byContradiction) ty proof
    levels := levels.push (ty, proof)
    pos := pos.insert p depth
    depth := depth+1
  throwError "no contradictory premise for clause {id}"

end TruthMines.RadoBoundedness.Lower14.ClauseReplay
