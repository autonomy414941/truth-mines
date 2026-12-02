import Lean

/-!
# Open questions

`@[open_question]` marks a proposition that the library states without settling it. `#frontier`
lists the marked propositions. For each one it names a theorem that proves or refutes it, when
the library has one. `#frontier_json` exports the same checked results with their polarity.

A question that is open in the library can be settled outside it. `@[search_keys "..." "..."]`
gives a question the terms to search for outside, such as the name of its source or a constant
that every solution must mention. `#frontier_json` exports them, so that a tool can look up
every question without a person choosing the terms.
-/

namespace TruthMines

open Lean Elab Command

/-- Marks a proposition that the library states without settling it. -/
initialize openQuestionAttr : TagAttribute ←
  registerTagAttribute `open_question
    "a proposition that the library states without settling it"

/-- `@[search_keys "term" ...]` gives a question the terms to search for outside the library. -/
syntax (name := search_keys) "search_keys " str+ : attr

/-- The terms to search for when checking a question against work outside the library. -/
initialize searchKeysAttr : ParametricAttribute (Array String) ←
  registerParametricAttribute {
    name := `search_keys
    descr := "terms to search for when checking a question against work outside the library"
    getParam := fun _ stx =>
      match stx with
      | `(attr| search_keys $keys*) => pure (keys.map (·.getString))
      | _ => throwUnsupportedSyntax
  }

/-- The axioms that a theorem may depend on when it settles a question. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def frontierEntries : CommandElabM (Array (Name × Array (Name × Bool))) := do
  let env ← getEnv
  let (questionSet, questions) :=
    env.constants.fold (init := (({} : NameSet), (#[] : Array Name))) fun (qset, qs) n _ =>
      if openQuestionAttr.hasTag env n then (qset.insert n, qs.push n) else (qset, qs)
  let candidates :=
    env.constants.fold (init := ({} : NameMap (Array (Name × Bool)))) fun acc n c =>
      match c with
      | .thmInfo _ =>
          match c.type with
          | .const q [] =>
              if questionSet.contains q then
                acc.insert q ((acc.getD q #[]).push (n, true))
              else acc
          | .app (.const fn []) (.const q []) =>
              if fn == ``Not && questionSet.contains q then
                acc.insert q ((acc.getD q #[]).push (n, false))
              else acc
          | _ => acc
      | _ => acc
  let mut entries : Array (Name × Array (Name × Bool)) := #[]
  for q in questions.qsort Name.lt do
    let mut proofs : Array (Name × Bool) := #[]
    for (thm, holds) in (candidates.getD q #[]).qsort (fun a b => Name.lt a.1 b.1) do
      unless proofs.any (fun p => p.2 == holds) do
        let axioms ← collectAxioms thm
        if axioms.all (standardAxioms.contains ·) then
          proofs := proofs.push (thm, holds)
    entries := entries.push (q, proofs)
  return entries

/-- List the propositions marked `@[open_question]`, each as `open` or `settled`. A theorem
settles a question when it states the question or its negation and depends only on the standard
axioms, so a proof by `sorry` settles nothing. -/
elab "#frontier" : command => do
  let lines := (← frontierEntries).map fun (q, proofs) =>
    match proofs[0]? with
    | some (thm, _) => s!"settled {q} by {thm}"
    | none => s!"open {q}"
  logInfo (String.intercalate "\n" lines.toList)

/-- Export named questions, their search keys, and their checked proof or refutation for the
mining tool. A question without search keys exports an empty list. -/
elab "#frontier_json" : command => do
  let env ← getEnv
  let entries := (← frontierEntries).map fun (q, proofs) =>
    Json.mkObj [
      ("claim", Json.str q.toString),
      ("search_keys", Json.arr (((searchKeysAttr.getParam? env q).getD #[]).map Json.str)),
      ("proofs", Json.arr (proofs.map fun (thm, holds) =>
        Json.mkObj [("theorem", Json.str thm.toString), ("holds", Json.bool holds)]))
    ]
  logInfo ("truth-mines-frontier " ++ (Json.arr entries).compress)

end TruthMines
