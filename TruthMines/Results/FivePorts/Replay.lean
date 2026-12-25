module

public meta import Lean.Meta.Tactic.BVDecide.LRAT.Cert
public meta import Lean.Meta.Tactic.BVDecide.TacticContext
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Closure

/-!
# From hints to ordinary Lean proofs by unit propagation
-/

public meta section

namespace TruthMines.Results.FivePorts.Check

open Lean Meta

open Std.Tactic.BVDecide.LRAT (IntAction)
open Lean.Meta.Tactic.BVDecide

/-- Literal indices are one-based. A clause proof takes one argument
refuting each literal in order, and returns a proof of False. -/
structure Clause where
  lits : Array Int
  proof : Expr
  deriving Inhabited

def Clause.cnf (c : Clause) : Std.Sat.CNF.Clause Nat :=
  c.lits.foldl (fun u i => u.add (i.natAbs - 1) (0 < i)) .empty

/-- Keep references to earlier proofs opaque while abstracting the local
assumptions of a propagation step. Expand them with sharing afterwards. -/
structure Database where
  types : Array Expr
  rules : Std.HashMap Nat Clause := {}
  refs : Std.HashMap FVarId Expr := {}

def Database.insert (db : Database) (k : Nat) (c : Clause) : MetaM Database := do
  let id ← mkFreshFVarId
  return { db with
    rules := db.rules.insert k ⟨c.lits,mkFVar id⟩
    refs := db.refs.insert id c.proof }

def Database.opposite (db : Database) (x : Int) : Expr :=
  let p := db.types[x.natAbs - 1]!
  if x < 0 then p else mkNot p

/-- To prove a learned clause, assume its literals false. For each hint
apply the indicated clause to refutations already known. With one open
slot, abstraction (and double negation elimination for a positive slot)
gives the new fact. With no open slots this is the desired contradiction. -/
def Database.derive (db : Database) (lits : Array Int) (hints : Array Nat) : MetaM Clause := do
  let mut args := #[]
  let mut facts : Std.HashMap Int Expr := {}
  for x in lits do
    let h := mkFVar (← mkFreshFVarId)
    args := args.push h
    facts := facts.insert x h
  for k in hints do
    let some c := db.rules[k]? | throwError "absent clause {k}"
    let mut e := c.proof
    let mut missing : Int := 0
    for x in c.lits do
      if let some v := facts[x]? then e := mkApp e v
      else
        if missing != 0 && missing != x then throwError "non-unit hint {k}"
        missing := x
        e := mkApp e (mkBVar 0)
    if missing == 0 then
      e := e.abstract args
      for x in lits.reverse do
        e := mkLambda `h .default (db.opposite x) e
      return ⟨lits,e.replace fun t => if t.isFVar then db.refs[t.fvarId!]? else none⟩
    e := mkLambda `h .default (db.opposite missing) e
    if missing > 0 then
      e := mkApp2 (mkConst ``Classical.byContradiction) (db.opposite (-missing)) e
    facts := facts.insert (-missing) e
  throwError "unit propagation did not close the branch"

/-- Cut large or reused derivations into auxiliary theorems so the
kernel need not repeatedly check common subproofs. The thresholds
control proof sharing only. -/
def replay (types : Array Expr) (input : Array Clause) (hints : Array IntAction) :
    MetaM Expr := do
  let mut db : Database := { types }
  for c in input, k in [1:input.size+1] do db ← db.insert k c
  let mut freq : Std.HashMap Nat Nat := {}
  for action in hints do
    match action with
    | .addRup _ _ hs | .addEmpty _ hs =>
      for k in hs do freq := freq.insert k (freq.getD k 0 + 1)
    | _ => pure ()
  let mut weights : Std.HashMap Nat Nat := {}
  for action in hints do
    match action with
    | .addRup k lits hs =>
      let c ← db.derive lits hs
      let weight := hs.foldl (fun w h => w + weights.getD h 1) 1
      if weight > 65 || (freq.getD k 0 > 1 && weight ≥ 7) then
        let type := lits.foldr (fun l t => mkForall `h .default (db.opposite l) t)
          (mkConst ``False)
        let proof ← mkAuxTheorem type c.proof (cache := false)
        db ← db.insert k ⟨lits,proof⟩
      else
        db ← db.insert k c
        weights := weights.insert k weight
    | .addEmpty _ hs =>
      return (← db.derive #[] hs).proof
    | .del _ => continue
    | .addRat .. => throwError "expected only unit propagation"
  throwError "missing contradiction"

/-- Ask Lean's bundled SAT solver for hints, then rebuild a proof term.
The solver's verdict and the hint parser are outside the trust base. -/
def refute (types : Array Expr) (input : Array Clause) : Elab.TermElabM Expr := do
  let cnf : Std.Sat.CNF Nat := ⟨input.map Clause.cnf⟩
  let hints ← IO.FS.withTempFile fun _ path => do
    let ctx ← TacticContext.new path {}
    let res ← runExternal cnf ctx.solver path false 20 true ctx.config.solverMode
    if let .error _ := res then throwError "the clauses are satisfiable"
    LratCert.load path true
  replay types input hints

end TruthMines.Results.FivePorts.Check
