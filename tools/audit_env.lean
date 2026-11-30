import Lean

open Lean

private def broadImportNames : Array Name :=
  #[`Mathlib, `FormalConjecturesUtil]

private def allowedAxiomNames : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def collectHeaderImports (header : TSyntax `Lean.Parser.Module.header) : Array Name :=
  (Elab.headerToImports header).map (·.module)

private def isLocalUserDecl (n : Name) : Bool :=
  !n.isInternalDetail

private def isPublicTheorem (n : Name) (c : ConstantInfo) : Bool :=
  match c with
  | .thmInfo _ => !isPrivateName n && isLocalUserDecl n
  | _ => false

private def formatDeclType (env : Environment) (c : ConstantInfo) : IO String := do
  let opts := Options.empty
  let coreCtx : Core.Context := { fileName := "<audit>", fileMap := default, options := opts }
  let coreState : Core.State := { env }
  let action : Meta.MetaM String := do
    let fmt ← Meta.ppExpr c.type
    return fmt.pretty 10000
  let (res, _) ← (action.run' {} {}).toIO coreCtx coreState
  return res

private def collectDeclAxioms (env : Environment) (n : Name) : IO (Array Name) := do
  let coreCtx : Core.Context := { fileName := "<audit>", fileMap := default }
  let coreState : Core.State := { env }
  let action : CoreM (Array Name) := Lean.collectAxioms n
  let (axs, _) ← action.toIO coreCtx coreState
  return axs.qsort Name.lt

private def parseArgs (args : List String) :
    Except String (String × String × Bool × Array String) := do
  match args with
  | filePath :: outPath :: rest =>
    let mut allowBroad := false
    let mut theorems : Array String := #[]
    let mut i := rest
    while !i.isEmpty do
      match i with
      | "--allow-broad-mathlib" :: tl =>
        allowBroad := true
        i := tl
      | "--theorem" :: name :: tl =>
        theorems := theorems.push name
        i := tl
      | other :: _ =>
        throw s!"unknown argument: {other}"
      | [] => break
    return (filePath, outPath, allowBroad, theorems)
  | _ =>
    throw "usage: audit_env.lean <file.lean> <out.json> [--allow-broad-mathlib] [--theorem <name>]..."

private def hasSorryWarning (msg : Message) : IO Bool := do
  if msg.severity == .warning then
    let text ← msg.data.toString
    return (text.splitOn "uses 'sorry'").length > 1 || (text.splitOn "uses `sorry`").length > 1
  return false

unsafe def main (args : List String) : IO UInt32 := do
  let (filePath, outPath, allowBroad, requestedTheorems) ←
    match parseArgs args with
    | .ok v => pure v
    | .error err =>
      IO.eprintln err
      return 2

  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile filePath
  let inputCtx := Parser.mkInputContext input filePath
  let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx

  let imports := collectHeaderImports header
  let broadImports := imports.filter (broadImportNames.contains ·)

  if !broadImports.isEmpty && !allowBroad then
    let payload := Json.mkObj [
      ("imports", toJson (imports.map toString)),
      ("broad_imports", toJson (broadImports.map toString)),
      ("compile_ok", toJson false),
      ("has_sorry_warning", toJson false),
      ("theorems", toJson (#[] : Array String)),
      ("types", Json.mkObj []),
      ("axioms", Json.mkObj []),
      ("local_disallowed_axioms", Json.mkObj []),
      ("missing_requested", toJson requestedTheorems),
      ("messages", toJson (#[] : Array String))
    ]
    IO.FS.writeFile outPath (payload.compress ++ "\n")
    return 1

  let opts := Lean.Elab.async.set Options.empty false
  let ctx : Language.ProcessingContext := { toInputContext := inputCtx }
  let setup :
      Elab.HeaderSyntax →
        Language.ProcessingT IO
          (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) :=
    fun stx =>
      pure <| Except.ok {
        mainModuleName := `_audit
        isModule := stx.isModule
        imports := stx.imports
        opts := opts
        trustLevel := 0
        plugins := #[]
      }

  let snap ← Language.Lean.process setup none ctx
  let snaps := Language.toSnapshotTree snap

  let mut msgStrings : Array String := #[]
  let mut hasErrors := false
  let mut sorryWarning := false
  for s in snaps.getAll do
    for msg in s.diagnostics.msgLog.toList do
      if msg.severity == .error then
        hasErrors := true
      if ← hasSorryWarning msg then
        sorryWarning := true
      let text ← msg.toString (includeEndPos := false)
      msgStrings := msgStrings.push text.trimAsciiEnd.toString

  let some cmdState := Language.Lean.waitForFinalCmdState? snap
    | do
      let payload := Json.mkObj [
        ("imports", toJson (imports.map toString)),
        ("broad_imports", toJson (broadImports.map toString)),
        ("compile_ok", toJson false),
        ("has_sorry_warning", toJson sorryWarning),
        ("theorems", toJson (#[] : Array String)),
        ("types", Json.mkObj []),
        ("axioms", Json.mkObj []),
        ("local_disallowed_axioms", Json.mkObj []),
        ("missing_requested", toJson requestedTheorems),
        ("messages", toJson msgStrings)
      ]
      IO.FS.writeFile outPath (payload.compress ++ "\n")
      return 1

  let env := cmdState.env
  let compileOk := !hasErrors && !cmdState.messages.hasErrors
  for msg in cmdState.messages.toList do
    if ← hasSorryWarning msg then
      sorryWarning := true

  -- Audit EVERY local declaration in env.constants.map₂ (theorems, defs, instances, abbrevs,
  -- axioms, private helpers, macros, nonrec, etc.) so nothing in the file can smuggle sorryAx,
  -- custom axioms, or compiler axioms.
  let mut publicTheorems : Array Name := #[]
  let mut localDisallowed : List (String × Json) := []
  let mut localAxiomMap : Std.HashMap Name (Array Name) := {}

  let localDecls := env.constants.map₂.toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (n, c) in localDecls do
    if isPublicTheorem n c then
      publicTheorems := publicTheorems.push n
    match c with
    | .axiomInfo _ =>
      localAxiomMap := localAxiomMap.insert n #[n]
      localDisallowed := localDisallowed ++ [(n.toString, toJson #[n.toString])]
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      let axs ← collectDeclAxioms env n
      localAxiomMap := localAxiomMap.insert n axs
      let bad := axs.filter (fun ax => !allowedAxiomNames.contains ax)
      if !bad.isEmpty then
        localDisallowed := localDisallowed ++ [(n.toString, toJson (bad.map toString))]
    | _ => pure ()

  let targetNames : Array (String × Option Name) :=
    if requestedTheorems.isEmpty then
      publicTheorems.map (fun n => (n.toString, some n))
    else
      requestedTheorems.map fun raw =>
        match localDecls.find? (fun p => p.1.toString == raw && isPublicTheorem p.1 p.2) with
        | some (n, _) => (raw, some n)
        | none => (raw, none)

  let mut reportedTheorems : Array String := #[]
  let mut missingRequested : Array String := #[]
  let mut typeEntries : List (String × Json) := []
  let mut axiomEntries : List (String × Json) := []

  for (label, optName) in targetNames do
    reportedTheorems := reportedTheorems.push label
    match optName with
    | none =>
      missingRequested := missingRequested.push label
    | some n =>
      match env.find? n with
      | none =>
        missingRequested := missingRequested.push label
      | some c =>
        let axs ←
          match localAxiomMap.get? n with
          | some cached => pure cached
          | none => collectDeclAxioms env n
        axiomEntries := axiomEntries ++ [(label, toJson (axs.map toString))]
        let tyStr ← formatDeclType env c
        typeEntries := typeEntries ++ [(label, toJson tyStr)]

  let payload := Json.mkObj [
    ("imports", toJson (imports.map toString)),
    ("broad_imports", toJson (broadImports.map toString)),
    ("compile_ok", toJson compileOk),
    ("has_sorry_warning", toJson sorryWarning),
    ("theorems", toJson reportedTheorems),
    ("types", Json.mkObj typeEntries),
    ("axioms", Json.mkObj axiomEntries),
    ("local_disallowed_axioms", Json.mkObj localDisallowed),
    ("missing_requested", toJson missingRequested),
    ("messages", toJson msgStrings)
  ]
  IO.FS.writeFile outPath (payload.compress ++ "\n")
  return if compileOk then 0 else 1
