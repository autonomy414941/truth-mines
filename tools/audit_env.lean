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

private def textHasSorryWarning (text : String) : Bool :=
  (text.splitOn "uses 'sorry'").length > 1 || (text.splitOn "uses `sorry`").length > 1

private def hasSorryWarning (msg : Message) : IO Bool := do
  if msg.severity == .warning then
    return textHasSorryWarning (← msg.data.toString)
  return false

private inductive ScanMode where
  | code
  | interpStr
  | interpBrace (depth : Nat)
  deriving Inhabited

private structure DirectiveFindings where
  hasSorryDirective : Bool := false
  hasSkipKernelTC : Bool := false
  messages : Array String := #[]

private def rawStringHashes? (chars : Array Char) (i : Nat) : Option Nat := Id.run do
  let n := chars.size
  if i >= n || chars[i]! != 'r' then
    return none
  let mut hashes : Nat := 0
  let mut j := i + 1
  while j < n && chars[j]! == '#' do
    hashes := hashes + 1
    j := j + 1
  if j < n && chars[j]! == '"' then
    return some hashes
  return none

/--
Unconditional raw-text scan (ignoring only whitespace and guillemets `«`/`»`) for
warning- and kernel-suppression directives (`warn.sorry`, `guard_msgs`, `skipKernelTC`).
Because it never skips string or char literals, no lexer edge case (raw strings,
interpolated strings, escaped quotes, `dbg_trace`, etc.) can desynchronize it.
-/
private def scanRawDirectives (input : String) : (Bool × Bool × Bool) := Id.run do
  let chars := input.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  let mut tokens : Array String := #[]
  while i < n do
    let c := chars[i]!
    if c.isWhitespace || c == '«' || c == '»' then
      i := i + 1
    else if c == '.' then
      tokens := tokens.push "."
      i := i + 1
    else if c.isAlphanum || c == '_' then
      let mut buf : Array Char := #[c]
      i := i + 1
      while i < n && (chars[i]!.isAlphanum || chars[i]! == '_') do
        buf := buf.push chars[i]!
        i := i + 1
      tokens := tokens.push (String.ofList buf.toList)
    else
      tokens := tokens.push (String.singleton c)
      i := i + 1

  let m := tokens.size
  let mut hasWarnSorry := false
  let mut hasGuardMsgs := false
  let mut hasSkipKernelTC := false
  for k in [0:m] do
    let tok := tokens[k]!
    if tok == "guard_msgs" then
      hasGuardMsgs := true
    if tok == "skipKernelTC" then
      hasSkipKernelTC := true
    if tok == "warn" && k + 2 < m && tokens[k + 1]! == "." && tokens[k + 2]! == "sorry" then
      hasWarnSorry := true
  return (hasWarnSorry, hasGuardMsgs, hasSkipKernelTC)

/--
Tokenize Lean source outside line comments (`--`), nested block comments (`/- ... -/`),
normal string literals (`"..."`), raw string literals (`r"..."`, `r#"..."#`), interpolated
string literals (`s!"...{...}..."`), and char literals (`'...'`) using Lean's own
identifier predicates (`Lean.isIdFirst`, `Lean.isIdRest`).

Combines the unconditional raw-text check (`scanRawDirectives`) for suppression directives
(`warn.sorry`, `#guard_msgs`, `debug.skipKernelTC`) with comment/string-aware checks for
comment-split directives and bare `sorry` tokens.
-/
private def scanDisallowedDirectives (input : String) : DirectiveFindings := Id.run do
  let (rawWarnSorry, rawGuardMsgs, rawSkipKernelTC) := scanRawDirectives input
  let chars := input.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  let mut tokens : Array String := #[]
  let mut prevWasIdent := false
  let mut modes : Array ScanMode := #[.code]

  while i < n do
    let mode := modes.back!
    match mode with
    | .interpStr =>
      let c := chars[i]!
      if c == '\\' && i + 1 < n then
        i := i + 2
      else if c == '"' then
        i := i + 1
        modes := modes.pop
        if modes.isEmpty then
          modes := #[.code]
        prevWasIdent := false
      else if c == '{' then
        i := i + 1
        modes := modes.push (.interpBrace 1)
        prevWasIdent := false
      else
        i := i + 1
    | .code | .interpBrace _ =>
      let c := chars[i]!
      if c == '-' && i + 1 < n && chars[i + 1]! == '-' then
        prevWasIdent := false
        i := i + 2
        while i < n && chars[i]! != '\n' do
          i := i + 1
      else if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
        prevWasIdent := false
        let mut depth : Nat := 1
        i := i + 2
        while i < n && depth > 0 do
          if chars[i]! == '/' && i + 1 < n && chars[i + 1]! == '-' then
            depth := depth + 1
            i := i + 2
          else if chars[i]! == '-' && i + 1 < n && chars[i + 1]! == '/' then
            depth := depth - 1
            i := i + 2
          else
            i := i + 1
      else if !prevWasIdent && (rawStringHashes? chars i).isSome then
        let hashes := (rawStringHashes? chars i).getD 0
        prevWasIdent := false
        -- Advance past opening `r###"`.
        i := i + 1 + hashes + 1
        while i < n do
          if chars[i]! == '"' then
            let mut k : Nat := 0
            while k < hashes && i + 1 + k < n && chars[i + 1 + k]! == '#' do
              k := k + 1
            if k == hashes then
              i := i + 1 + hashes
              break
            else
              i := i + 1
          else
            i := i + 1
      else if prevWasIdent && c == '"' && !tokens.isEmpty && tokens.back!.endsWith "!" then
        prevWasIdent := false
        i := i + 1
        modes := modes.push .interpStr
      else if c == '"' then
        prevWasIdent := false
        i := i + 1
        while i < n do
          if chars[i]! == '\\' && i + 1 < n then
            i := i + 2
          else if chars[i]! == '"' then
            i := i + 1
            break
          else
            i := i + 1
      else if c == '\'' && !prevWasIdent then
        prevWasIdent := false
        if i + 2 < n && chars[i + 1]! != '\\' && chars[i + 2]! == '\'' then
          i := i + 3
        else if i + 2 < n && chars[i + 1]! == '\\' then
          -- Skip `'\` plus the escaped character (handles `'\''` and `'\"'`) before closing `'`.
          i := i + 3
          let limit := min n (i + 8)
          while i < limit && chars[i]! != '\'' do
            i := i + 1
          if i < n && chars[i]! == '\'' then
            i := i + 1
        else
          tokens := tokens.push "'"
          i := i + 1
      else if c == '{' then
        prevWasIdent := false
        if let .interpBrace d := mode then
          modes := modes.set! (modes.size - 1) (.interpBrace (d + 1))
        tokens := tokens.push "{"
        i := i + 1
      else if c == '}' then
        prevWasIdent := false
        if let .interpBrace d := mode then
          if d <= 1 then
            modes := modes.pop
            if modes.isEmpty then
              modes := #[.code]
          else
            modes := modes.set! (modes.size - 1) (.interpBrace (d - 1))
        tokens := tokens.push "}"
        i := i + 1
      else if c.isWhitespace then
        prevWasIdent := false
        i := i + 1
      else if c == '.' then
        prevWasIdent := false
        tokens := tokens.push "."
        i := i + 1
      else if c == '«' then
        prevWasIdent := true
        i := i + 1
        let mut buf : Array Char := #[]
        while i < n && chars[i]! != '»' do
          buf := buf.push chars[i]!
          i := i + 1
        if i < n && chars[i]! == '»' then
          i := i + 1
        tokens := tokens.push (String.ofList buf.toList)
      else if Lean.isIdFirst c then
        prevWasIdent := true
        let mut buf : Array Char := #[c]
        i := i + 1
        while i < n && Lean.isIdRest chars[i]! do
          buf := buf.push chars[i]!
          i := i + 1
        tokens := tokens.push (String.ofList buf.toList)
      else
        prevWasIdent := false
        tokens := tokens.push (String.singleton c)
        i := i + 1

  let m := tokens.size
  let mut hasWarnSorry := rawWarnSorry
  let mut hasGuardMsgs := rawGuardMsgs
  let mut hasBareSorry := false
  let mut hasSkipKernelTC := rawSkipKernelTC

  for k in [0:m] do
    let tok := tokens[k]!
    if tok == "guard_msgs" then
      hasGuardMsgs := true
    if tok == "sorry" then
      let precededByWarnDot := k >= 2 && tokens[k - 1]! == "." && tokens[k - 2]! == "warn"
      if precededByWarnDot then
        hasWarnSorry := true
      else
        hasBareSorry := true
    if tok == "warn" && k + 2 < m && tokens[k + 1]! == "." && tokens[k + 2]! == "sorry" then
      hasWarnSorry := true
    if tok == "debug" && k + 2 < m && tokens[k + 1]! == "." && tokens[k + 2]! == "skipKernelTC" then
      hasSkipKernelTC := true

  let mut messages : Array String := #[]
  if hasWarnSorry then
    messages := messages.push "setting option warn.sorry is not allowed"
  if hasGuardMsgs then
    messages := messages.push "#guard_msgs is not allowed in audited proof files"
  if hasBareSorry then
    messages := messages.push "bare sorry token is not allowed in audited proof files"
  if hasSkipKernelTC then
    messages := messages.push "setting option debug.skipKernelTC is not allowed"

  return {
    hasSorryDirective := hasWarnSorry || hasGuardMsgs || hasBareSorry
    hasSkipKernelTC := hasSkipKernelTC
    messages := messages
  }

private def formatDeclType (env : Environment) (c : ConstantInfo) : IO String := do
  let opts := Options.empty
  let coreCtx : Core.Context := { fileName := "<audit>", fileMap := default, options := opts }
  let coreState : Core.State := { env }
  let action : Meta.MetaM String := do
    let fmt ← Meta.ppExpr c.type
    return fmt.pretty 10000
  let (res, _) ← (action.run' {} {}).toIO coreCtx coreState
  return res

private def getDirectConstDeps (env : Environment) (c : Name) : (Bool × Array Name) :=
  let info? := (env.checked.get.find? c).orElse fun _ => env.find? c
  match info? with
  | some (.axiomInfo v)  => (true, v.type.getUsedConstants)
  | some (.defnInfo v)   => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.thmInfo v)    => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.opaqueInfo v) => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.quotInfo _)   => (false, #[])
  | some (.ctorInfo v)   => (false, v.type.getUsedConstants)
  | some (.recInfo v)    => (false, v.type.getUsedConstants)
  | some (.inductInfo v) => (false, v.type.getUsedConstants ++ v.ctors.toArray)
  | none                 => (false, #[])

private structure TarjanFrame where
  node : Name
  deps : Array Name
  nextIdx : Nat
  deriving Inhabited

private structure AxiomCache where
  memo : Std.HashMap Name (Array Name) := {}

/--
Iterative Tarjan-SCC memoized transitive axiom collector matching Lean's
`Lean.CollectAxioms.collect` over all `ConstantInfo` constructors, while assigning
every member of a mutual-recursion or inductive-constructor cycle the exact union
of axioms of its SCC.
-/
private def collectAxiomsCached (env : Environment) (cache : AxiomCache) (root : Name) :
    (Array Name × AxiomCache) := Id.run do
  if let some axs := cache.memo.get? root then
    return (axs, cache)

  let mut memo := cache.memo
  let mut nextIndex : Nat := 0
  let mut index : Std.HashMap Name Nat := {}
  let mut lowlink : Std.HashMap Name Nat := {}
  let mut onStack : Std.HashSet Name := {}
  let mut tarjanStack : Array Name := #[]
  let mut nodeInfo : Std.HashMap Name (Bool × Array Name) := {}
  let mut work : Array TarjanFrame := #[]

  let (rootIsAx, rootDeps) := getDirectConstDeps env root
  index := index.insert root 0
  lowlink := lowlink.insert root 0
  nextIndex := 1
  onStack := onStack.insert root
  tarjanStack := tarjanStack.push root
  nodeInfo := nodeInfo.insert root (rootIsAx, rootDeps)
  work := work.push { node := root, deps := rootDeps, nextIdx := 0 }

  while !work.isEmpty do
    let topIdx := work.size - 1
    let frame := work[topIdx]!
    if frame.nextIdx < frame.deps.size then
      let v := frame.deps[frame.nextIdx]!
      work := work.set! topIdx { frame with nextIdx := frame.nextIdx + 1 }
      if memo.contains v then
        pure ()
      else if let some vIdx := index.get? v then
        if onStack.contains v then
          let uLow := lowlink.getD frame.node 0
          if vIdx < uLow then
            lowlink := lowlink.insert frame.node vIdx
      else
        let (vIsAx, vDeps) := getDirectConstDeps env v
        let idx := nextIndex
        nextIndex := nextIndex + 1
        index := index.insert v idx
        lowlink := lowlink.insert v idx
        onStack := onStack.insert v
        tarjanStack := tarjanStack.push v
        nodeInfo := nodeInfo.insert v (vIsAx, vDeps)
        work := work.push { node := v, deps := vDeps, nextIdx := 0 }
    else
      let u := frame.node
      work := work.pop
      if !work.isEmpty then
        let parent := work.back!.node
        let uLow := lowlink.getD u 0
        let pLow := lowlink.getD parent 0
        if uLow < pLow then
          lowlink := lowlink.insert parent uLow
      if lowlink.getD u 0 == index.getD u 0 then
        let mut comp : Array Name := #[]
        while !tarjanStack.isEmpty do
          let w := tarjanStack.back!
          tarjanStack := tarjanStack.pop
          onStack := onStack.erase w
          comp := comp.push w
          if w == u then
            break
        let mut axSet : NameSet := {}
        for w in comp do
          if let some (wIsAx, wDeps) := nodeInfo.get? w then
            if wIsAx then
              axSet := axSet.insert w
            for v in wDeps do
              if let some vAxs := memo.get? v then
                for ax in vAxs do
                  axSet := axSet.insert ax
          nodeInfo := nodeInfo.erase w
        let axs := if axSet.isEmpty then #[] else axSet.toArray.qsort Name.lt
        for w in comp do
          memo := memo.insert w axs

  return (memo.getD root #[], { memo })

private def parseModuleName (s : String) : Name :=
  (s.splitOn ".").foldl (init := Name.anonymous) fun acc part => Name.mkStr acc part

private inductive RunMode where
  | single (filePath : String) (outPath : String)
  | compiledBatch (manifestPath : String) (outPath : String)

private structure CliConfig where
  mode : RunMode
  allowBroad : Bool
  theorems : Array String

private def parseFlags (rest : List String) : Except String (Bool × Array String) := do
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
  return (allowBroad, theorems)

private def parseArgs (args : List String) : Except String CliConfig := do
  match args with
  | "--compiled-batch" :: manifestPath :: outPath :: rest =>
    let (allowBroad, theorems) ← parseFlags rest
    return { mode := .compiledBatch manifestPath outPath, allowBroad, theorems }
  | filePath :: outPath :: rest =>
    let (allowBroad, theorems) ← parseFlags rest
    return { mode := .single filePath outPath, allowBroad, theorems }
  | _ =>
    throw "usage: audit_env.lean [--compiled-batch <manifest.json> | <file.lean>] <out.json> [--allow-broad-mathlib] [--theorem <name>]..."

private def makePayload
    (imports broadImports : Array Name)
    (compileOk hasSorry : Bool)
    (reportedTheorems missingRequested : Array String)
    (typeEntries axiomEntries localDisallowed : List (String × Json))
    (messages : Array String)
    (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([
    ("imports", toJson (imports.map toString)),
    ("broad_imports", toJson (broadImports.map toString)),
    ("compile_ok", toJson compileOk),
    ("has_sorry_warning", toJson hasSorry),
    ("theorems", toJson reportedTheorems),
    ("types", Json.mkObj typeEntries),
    ("axioms", Json.mkObj axiomEntries),
    ("local_disallowed_axioms", Json.mkObj localDisallowed),
    ("missing_requested", toJson missingRequested),
    ("messages", toJson messages)
  ] ++ extra)

private def auditLocalDecls
    (privateEnv : Environment)
    (cache : AxiomCache)
    (localDecls : Array (Name × ConstantInfo))
    (requestedTheorems : Array String) :
    IO (Array String × Array String × List (String × Json) × List (String × Json) × List (String × Json) × AxiomCache) := do
  let mut cache := cache
  let mut publicTheorems : Array Name := #[]
  let mut localDisallowed : List (String × Json) := []
  let mut localAxiomMap : Std.HashMap Name (Array Name) := {}

  for (n, c) in localDecls do
    if isPublicTheorem n c then
      publicTheorems := publicTheorems.push n
    match c with
    | .axiomInfo _ | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
      let (axs, cache') := collectAxiomsCached privateEnv cache n
      cache := cache'
      localAxiomMap := localAxiomMap.insert n axs
      let bad := axs.filter (fun ax => !allowedAxiomNames.contains ax)
      if !bad.isEmpty then
        localDisallowed := localDisallowed ++ [(n.toString, toJson (bad.map toString))]
    | .quotInfo _ => pure ()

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
      match (privateEnv.checked.get.find? n).orElse (fun _ => privateEnv.find? n) with
      | none =>
        missingRequested := missingRequested.push label
      | some c =>
        let (axs, cache') :=
          match localAxiomMap.get? n with
          | some cached => (cached, cache)
          | none => collectAxiomsCached privateEnv cache n
        cache := cache'
        axiomEntries := axiomEntries ++ [(label, toJson (axs.map toString))]
        let tyStr ←
          try
            formatDeclType privateEnv c
          catch _ =>
            pure (toString c.type)
        typeEntries := typeEntries ++ [(label, toJson tyStr)]

  return (reportedTheorems, missingRequested, typeEntries, axiomEntries, localDisallowed, cache)

private unsafe def runSingle
    (filePath outPath : String)
    (allowBroad : Bool)
    (requestedTheorems : Array String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile filePath
  let inputCtx := Parser.mkInputContext input filePath
  let (header, _, _) ← Parser.parseHeader inputCtx

  let imports := collectHeaderImports header
  let broadImports := imports.filter (broadImportNames.contains ·)

  if !broadImports.isEmpty && !allowBroad then
    let payload := makePayload imports broadImports false false #[] requestedTheorems [] [] [] #[]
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

  let directives := scanDisallowedDirectives input
  if directives.hasSorryDirective then
    sorryWarning := true
  if directives.hasSkipKernelTC then
    hasErrors := true
  for m in directives.messages do
    msgStrings := msgStrings.push m

  let some cmdState := Language.Lean.waitForFinalCmdState? snap
    | do
      let payload := makePayload imports broadImports false sorryWarning #[] requestedTheorems [] [] [] msgStrings
      IO.FS.writeFile outPath (payload.compress ++ "\n")
      return 1

  let env := cmdState.env
  let compileOk := !hasErrors && !cmdState.messages.hasErrors
  for msg in cmdState.messages.toList do
    if ← hasSorryWarning msg then
      sorryWarning := true

  -- Audit EVERY local declaration in env.constants.map₂ (theorems, defs, instances, abbrevs,
  -- axioms, inductives, private helpers, macros, nonrec, etc.) so nothing in the file can
  -- smuggle sorryAx, custom axioms, or compiler axioms.
  let privateEnv := env.setExporting false
  let localDecls := env.constants.map₂.toArray.qsort (fun a b => Name.lt a.1 b.1)
  let (reportedTheorems, missingRequested, typeEntries, axiomEntries, localDisallowed, _) ←
    auditLocalDecls privateEnv {} localDecls requestedTheorems

  let payload := makePayload
    imports broadImports compileOk sorryWarning
    reportedTheorems missingRequested typeEntries axiomEntries localDisallowed msgStrings
  IO.FS.writeFile outPath (payload.compress ++ "\n")
  return if compileOk then 0 else 1

private structure BatchEntry where
  filePath : String
  modName : Name
  imports : Array Name
  broadImports : Array Name
  hasTraceErrors : Bool
  hasSorryWarning : Bool
  messages : Array String

private structure TraceAudit where
  valid : Bool
  hasErrors : Bool
  hasSorryWarning : Bool
  messages : Array String

private def inspectTraceFile (tracePath : String) : IO TraceAudit := do
  let content ←
    try
      IO.FS.readFile tracePath
    catch _ =>
      return { valid := false, hasErrors := false, hasSorryWarning := false, messages := #[] }
  let .ok traceJson := Json.parse content
    | return { valid := false, hasErrors := false, hasSorryWarning := false, messages := #[] }
  let .ok isSynthetic := traceJson.getObjValAs? Bool "synthetic"
    | return { valid := false, hasErrors := false, hasSorryWarning := false, messages := #[] }
  if isSynthetic then
    return { valid := false, hasErrors := false, hasSorryWarning := false, messages := #[] }
  let .ok logEntries := traceJson.getObjValAs? (Array Json) "log"
    | return { valid := false, hasErrors := false, hasSorryWarning := false, messages := #[] }

  let mut hasErrors := false
  let mut sorryWarning := false
  let mut messages : Array String := #[]
  for entry in logEntries do
    let .ok level := entry.getObjValAs? String "level"
      | return { valid := false, hasErrors := false, hasSorryWarning := false, messages := #[] }
    let .ok message := entry.getObjValAs? String "message"
      | return { valid := false, hasErrors := false, hasSorryWarning := false, messages := #[] }
    if level == "trace" then
      continue
    if level == "error" then
      hasErrors := true
    if level == "warning" && textHasSorryWarning message then
      sorryWarning := true
    messages := messages.push message.trimAsciiEnd.toString
  return { valid := true, hasErrors, hasSorryWarning := sorryWarning, messages }

private def verifyOleanPathMatches (modName : Name) (expectedOlean : String) : IO Bool := do
  try
    let resolvedFound ← IO.FS.realPath (← findOLean modName)
    let resolvedExpected ← IO.FS.realPath expectedOlean
    return resolvedFound == resolvedExpected
  catch _ =>
    return false

private unsafe def runCompiledBatch
    (manifestPath outPath : String)
    (allowBroad : Bool)
    (requestedTheorems : Array String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let manifestText ← IO.FS.readFile manifestPath
  let .ok manifestJson := Json.parse manifestText
    | do
      IO.eprintln "invalid manifest JSON"
      return 2
  let .ok rawItems := manifestJson.getArr?
    | do
      IO.eprintln "manifest JSON must be an array"
      return 2

  let mut resultsEntries : List (String × Json) := []
  let mut toAudit : Array BatchEntry := #[]

  for item in rawItems do
    let .ok filePath := item.getObjValAs? String "file"
      | do IO.eprintln "manifest item missing 'file'"; return 2
    let .ok modStr := item.getObjValAs? String "module"
      | do IO.eprintln "manifest item missing 'module'"; return 2
    let .ok tracePath := item.getObjValAs? String "trace"
      | do IO.eprintln "manifest item missing 'trace'"; return 2
    let expectedOlean? := (item.getObjValAs? String "olean").toOption

    let input? ←
      try
        pure (some (← IO.FS.readFile filePath))
      catch _ =>
        pure none
    let some input := input?
      | do
        resultsEntries := resultsEntries ++ [(filePath, Json.mkObj [("fallback_to_source", toJson true)])]
        continue

    let inputCtx := Parser.mkInputContext input filePath
    let (header, _, headerMsgs) ← Parser.parseHeader inputCtx
    let imports := collectHeaderImports header
    let broadImports := imports.filter (broadImportNames.contains ·)

    if headerMsgs.hasErrors then
      resultsEntries := resultsEntries ++ [(filePath, Json.mkObj [("fallback_to_source", toJson true)])]
      continue

    if !broadImports.isEmpty && !allowBroad then
      let payload := makePayload
        imports broadImports false false #[] requestedTheorems [] [] [] #[]
        [("fallback_to_source", toJson false)]
      resultsEntries := resultsEntries ++ [(filePath, payload)]
      continue

    let modName := parseModuleName modStr
    if let some expectedOlean := expectedOlean? then
      if !(← verifyOleanPathMatches modName expectedOlean) then
        resultsEntries := resultsEntries ++ [(filePath, Json.mkObj [("fallback_to_source", toJson true)])]
        continue

    let traceAudit ← inspectTraceFile tracePath
    if !traceAudit.valid then
      resultsEntries := resultsEntries ++ [(filePath, Json.mkObj [("fallback_to_source", toJson true)])]
      continue

    let directives := scanDisallowedDirectives input
    let mut sorryWarning := traceAudit.hasSorryWarning || directives.hasSorryDirective
    let mut hasErrors := traceAudit.hasErrors || directives.hasSkipKernelTC
    let mut messages := traceAudit.messages ++ directives.messages

    if hasErrors then
      let payload := makePayload
        imports broadImports false sorryWarning #[] requestedTheorems [] [] [] messages
        [("fallback_to_source", toJson false)]
      resultsEntries := resultsEntries ++ [(filePath, payload)]
      continue

    toAudit := toAudit.push {
      filePath
      modName
      imports
      broadImports
      hasTraceErrors := false
      hasSorryWarning := sorryWarning
      messages
    }

  if !toAudit.isEmpty then
    let importSpecs : Array Import := toAudit.map fun e => { module := e.modName }
    let envResult ←
      try
        let env ← importModules importSpecs {} 0 (loadExts := false)
        pure (Except.ok env)
      catch exc =>
        pure (Except.error (toString exc))

    match envResult with
    | .error errMsg =>
      let payload := Json.mkObj [
        ("batch_error", toJson errMsg),
        ("results", Json.mkObj resultsEntries)
      ]
      IO.FS.writeFile outPath (payload.compress ++ "\n")
      return 3
    | .ok env =>
      let privateEnv := env.setExporting false
      let mut cache : AxiomCache := {}
      for entry in toAudit do
        match env.getModuleIdx? entry.modName with
        | none =>
          resultsEntries := resultsEntries ++ [(entry.filePath, Json.mkObj [("fallback_to_source", toJson true)])]
        | some idx =>
          let md := env.header.moduleData[idx.toNat]!
          let localDecls := (md.constNames.zip md.constants).qsort (fun a b => Name.lt a.1 b.1)
          let (reportedTheorems, missingRequested, typeEntries, axiomEntries, localDisallowed, cache') ←
            auditLocalDecls privateEnv cache localDecls requestedTheorems
          cache := cache'
          let compileOk := !entry.hasTraceErrors
          let payload := makePayload
            entry.imports entry.broadImports compileOk entry.hasSorryWarning
            reportedTheorems missingRequested typeEntries axiomEntries localDisallowed entry.messages
            [("fallback_to_source", toJson false)]
          resultsEntries := resultsEntries ++ [(entry.filePath, payload)]

  let outJson := Json.mkObj [("results", Json.mkObj resultsEntries)]
  IO.FS.writeFile outPath (outJson.compress ++ "\n")
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  let cfg ←
    match parseArgs args with
    | .ok v => pure v
    | .error err =>
      IO.eprintln err
      return 2
  match cfg.mode with
  | .single filePath outPath =>
    runSingle filePath outPath cfg.allowBroad cfg.theorems
  | .compiledBatch manifestPath outPath =>
    runCompiledBatch manifestPath outPath cfg.allowBroad cfg.theorems
