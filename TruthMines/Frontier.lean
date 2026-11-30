import Lean

/-!
# Open questions

`@[open_question]` marks a proposition that the library states without settling it. `#frontier`
lists the marked propositions. For each one it names a theorem that proves or refutes it, when
the library has one.
-/

namespace TruthMines

open Lean Elab Command

/-- Marks a proposition that the library states without settling it. -/
initialize openQuestionAttr : TagAttribute ←
  registerTagAttribute `open_question
    "a proposition that the library states without settling it"

/-- The theorems whose statement is exactly `q` or `¬ q`. -/
def settledBy (env : Environment) (q : Name) : Array Name :=
  let yes := mkConst q
  let no := mkApp (mkConst ``Not) yes
  env.constants.fold (init := #[]) fun found n c =>
    match c with
    | .thmInfo _ => if c.type == yes || c.type == no then found.push n else found
    | _ => found

/-- List the propositions marked `@[open_question]`, each as `open` or `settled`. -/
elab "#frontier" : command => do
  let env ← getEnv
  let questions := env.constants.fold (init := #[]) fun found n _ =>
    if openQuestionAttr.hasTag env n then found.push n else found
  let lines := (questions.qsort Name.lt).map fun q =>
    match (settledBy env q)[0]? with
    | some thm => s!"settled {q} by {thm}"
    | none => s!"open {q}"
  logInfo (String.intercalate "\n" lines.toList)

end TruthMines
