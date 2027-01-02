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
private def scanRawDirectives (chars : Array Char) : (Bool × Bool × Bool) := Id.run do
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

Each returned element is `(token, wasGuillemetQuoted)`.
-/
private def tokenizeLeanSource (input : String) : Array (String × Bool) := Id.run do
  let chars := input.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  let mut tokens : Array (String × Bool) := #[]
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
      else if prevWasIdent && c == '"' && !tokens.isEmpty && tokens.back!.1.endsWith "!" then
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
          tokens := tokens.push ("'", false)
          i := i + 1
      else if c == '{' then
        prevWasIdent := false
        if let .interpBrace d := mode then
          modes := modes.set! (modes.size - 1) (.interpBrace (d + 1))
        tokens := tokens.push ("{", false)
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
        tokens := tokens.push ("}", false)
        i := i + 1
      else if c.isWhitespace then
        prevWasIdent := false
        i := i + 1
      else if c == '.' then
        prevWasIdent := false
        tokens := tokens.push (".", false)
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
        tokens := tokens.push (String.ofList buf.toList, true)
      else if Lean.isIdFirst c then
        prevWasIdent := true
        let mut buf : Array Char := #[c]
        i := i + 1
        while i < n && Lean.isIdRest chars[i]! do
          buf := buf.push chars[i]!
          i := i + 1
        tokens := tokens.push (String.ofList buf.toList, false)
      else
        prevWasIdent := false
        tokens := tokens.push (String.singleton c, false)
        i := i + 1
  return tokens

/--
Combines the unconditional raw-text check (`scanRawDirectives`) for suppression directives
(`warn.sorry`, `#guard_msgs`, `debug.skipKernelTC`) with comment/string-aware checks for
comment-split directives and bare `sorry` tokens.
-/
private def scanDisallowedDirectives (input : String) : DirectiveFindings := Id.run do
  let chars := input.toList.toArray
  let (rawWarnSorry, rawGuardMsgs, rawSkipKernelTC) := scanRawDirectives chars
  let tokens := (tokenizeLeanSource input).map (·.1)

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

private def isIdentToken (tok : String) (quoted : Bool) : Bool :=
  if quoted then
    !tok.isEmpty
  else
    match tok.toList with
    | c :: _ => Lean.isIdFirst c
    | [] => false

private def extractSourceTheoremPaths (input : String) : Array (Array String) := Id.run do
  let tokens := tokenizeLeanSource input
  let m := tokens.size
  let mut paths : Array (Array String) := #[]
  let mut k : Nat := 0
  while k < m do
    let (tok, quoted) := tokens[k]!
    if !quoted && (tok == "theorem" || tok == "lemma") then
      if k + 1 < m then
        let (firstTok, firstQuoted) := tokens[k + 1]!
        if isIdentToken firstTok firstQuoted then
          let mut segs : Array String := #[firstTok]
          let mut j := k + 2
          while j + 1 < m && tokens[j]! == (".", false) && isIdentToken tokens[j + 1]!.1 tokens[j + 1]!.2 do
            segs := segs.push tokens[j + 1]!.1
            j := j + 2
          paths := paths.push segs
          k := j
          continue
    k := k + 1
  return paths

private def nameToStringComponents (n : Name) : Array String :=
  let rec go (cur : Name) (acc : List String) : List String :=
    match cur with
    | .anonymous => acc
    | .str p s => go p (s :: acc)
    | .num p k => go p (toString k :: acc)
  (go n []).toArray

private def nameMatchesDeclPath (n : Name) (declPath : Array String) : Bool :=
  if declPath.isEmpty then
    false
  else
    let userComps := nameToStringComponents (privateToUserName n)
    if userComps.size < declPath.size then
      false
    else
      let offset := userComps.size - declPath.size
      Id.run do
        for i in [0:declPath.size] do
          if userComps[offset + i]! != declPath[i]! then
            return false
        return true

private def formatExpr (env : Environment) (e : Expr) : IO String := do
  let opts := Options.empty
  let coreCtx : Core.Context := { fileName := "<audit>", fileMap := default, options := opts }
  let coreState : Core.State := { env }
  let action : Meta.MetaM String := do
    let fmt ← Meta.ppExpr e
    return fmt.pretty 10000
  let (res, _) ← (action.run' {} {}).toIO coreCtx coreState
  return res

-- A transparent definition of a proposition is vocabulary. A definition
-- whose type *is* a proposition supplies a proof, regardless of its spelling.
private def definitionProvesProp (env : Environment) (type : Expr) : IO Bool := do
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let (result, _) ← ((Meta.isProp type).run' {} {}).toIO ctx { env }
  return result

private def formatDeclType (env : Environment) (c : ConstantInfo) : IO String :=
  formatExpr env c.type

private def lookupConstInfo (env : Environment) (impEnv? : Option Environment) (c : Name) :
    Option ConstantInfo :=
  if env.constants.map₂.contains c then
    (env.checked.get.find? c).orElse fun _ => env.find? c
  else
    match impEnv? with
    | some impEnv =>
      ((impEnv.checked.get.find? c).orElse fun _ => impEnv.find? c).orElse
        fun _ => (env.checked.get.find? c).orElse fun _ => env.find? c
    | none =>
      (env.checked.get.find? c).orElse fun _ => env.find? c

private def getDirectConstDeps (env : Environment) (c : Name)
    (impEnv? : Option Environment := none) : (Bool × Array Name) :=
  let info? := lookupConstInfo env impEnv? c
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
private def collectAxiomsCached (env : Environment) (cache : AxiomCache) (root : Name)
    (impEnv? : Option Environment := none) :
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

  let (rootIsAx, rootDeps) := getDirectConstDeps env root impEnv?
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
        let (vIsAx, vDeps) := getDirectConstDeps env v impEnv?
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
  moduleName? : Option Name := none
  specRole? : Option String := none
  specPkg? : Option String := none

private structure ParsedFlags where
  allowBroad : Bool := false
  theorems : Array String := #[]
  moduleName? : Option Name := none
  specRole? : Option String := none
  specPkg? : Option String := none

private def parseFlags (rest : List String) : Except String ParsedFlags := do
  let mut allowBroad := false
  let mut theorems : Array String := #[]
  let mut moduleName? : Option Name := none
  let mut specRole? : Option String := none
  let mut specPkg? : Option String := none
  let mut i := rest
  while !i.isEmpty do
    match i with
    | "--allow-broad-mathlib" :: tl =>
      allowBroad := true
      i := tl
    | "--theorem" :: name :: tl =>
      theorems := theorems.push name
      i := tl
    | "--module" :: modStr :: tl =>
      moduleName? := some (parseModuleName modStr)
      i := tl
    | "--spec-role" :: role :: tl =>
      specRole? := some role
      i := tl
    | "--spec-pkg" :: pkg :: tl =>
      specPkg? := some pkg
      i := tl
    | other :: _ =>
      throw s!"unknown argument: {other}"
    | [] => break
  return { allowBroad, theorems, moduleName?, specRole?, specPkg? }

private def parseArgs (args : List String) : Except String CliConfig := do
  match args with
  | "--compiled-batch" :: manifestPath :: outPath :: rest =>
    let flags ← parseFlags rest
    return {
      mode := .compiledBatch manifestPath outPath
      allowBroad := flags.allowBroad
      theorems := flags.theorems
      moduleName? := flags.moduleName?
      specRole? := flags.specRole?
      specPkg? := flags.specPkg?
    }
  | filePath :: outPath :: rest =>
    let flags ← parseFlags rest
    return {
      mode := .single filePath outPath
      allowBroad := flags.allowBroad
      theorems := flags.theorems
      moduleName? := flags.moduleName?
      specRole? := flags.specRole?
      specPkg? := flags.specPkg?
    }
  | _ =>
    throw "usage: audit_env.lean [--compiled-batch <manifest.json> | <file.lean>] <out.json> [--allow-broad-mathlib] [--theorem <name>]... [--module <mod>] [--spec-role <role>] [--spec-pkg <pkg>]"

private def makePayload
    (imports broadImports : Array Name)
    (compileOk hasSorry : Bool)
    (reportedTheorems missingRequested : Array String)
    (typeEntries axiomEntries localDisallowed : List (String × Json))
    (messages : Array String)
    (extra : List (String × Json) := [])
    (claimBodyEntries : List (String × Json) := [])
    (claimDefinitions : Array Json := #[])
    (externalDepEntries : List (String × Json) := [])
    (specErrors : Array String := #[]) : Json :=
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
    ("messages", toJson messages),
    ("claim_bodies", Json.mkObj claimBodyEntries),
    ("claim_definitions", toJson claimDefinitions),
    ("external_claim_deps", Json.mkObj externalDepEntries),
    ("spec_errors", toJson specErrors)
  ] ++ extra)

private def collectTransitiveConstClosure (env : Environment) (roots : Array Name)
    (impEnv? : Option Environment := none) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[]
  for r in roots do
    if !visited.contains r then
      visited := visited.insert r
      stack := stack.push r
  while !stack.isEmpty do
    let u := stack.back!
    stack := stack.pop
    let (_, deps) := getDirectConstDeps env u impEnv?
    for v in deps do
      if !visited.contains v then
        visited := visited.insert v
        stack := stack.push v
  return visited

private def trustedModuleRoots : Array String :=
  #["Init", "Std", "Lean", "Batteries", "Qq", "Aesop", "ProofWidgets", "Mathlib"]

private def isTruthMinesModule (modName : Name) : Bool :=
  let comps := nameToStringComponents modName
  !comps.isEmpty && comps[0]! == "TruthMines"

private def isCoreOrStdlibModule (modName : Name) : Bool :=
  let comps := nameToStringComponents modName
  if comps.isEmpty then
    true
  else if trustedModuleRoots.contains comps[0]! then
    true
  else
    comps.size >= 2 && comps[0]! == "TruthMines" && comps[1]! == "Core"

private def isSpecModuleOf (modName : Name) (pkg : String) : Bool :=
  let comps := nameToStringComponents modName
  comps.size >= 4 && comps[0]! == "TruthMines" && comps[1]! == "Results" && comps[2]! == pkg && comps[3]! == "Statement"

private def isSpecSubmoduleOf (modName : Name) (pkg : String) : Bool :=
  let comps := nameToStringComponents modName
  comps.size >= 5 && comps[0]! == "TruthMines" && comps[1]! == "Results" && comps[2]! == pkg && comps[3]! == "Statement"

private def isAnyResultsSpecModule (modName : Name) : Bool :=
  let comps := nameToStringComponents modName
  comps.size >= 4 && comps[0]! == "TruthMines" && comps[1]! == "Results" && comps[3]! == "Statement"

private def isAllowedSpecDepModule (modName : Name) : Bool :=
  isCoreOrStdlibModule modName || isAnyResultsSpecModule modName

private def isConceptStatement (modName : Name) : Bool :=
  let parts := nameToStringComponents modName
  parts.size == 4 && parts[0]! == "TruthMines" && parts[1]! != "Results" &&
    parts[1]! != "Core" && parts[3]! == "Statement"

-- Lean's parser is authoritative for visibility, including in private proof files.
private def conceptHeaderErrors (modName : Name) (header : Elab.HeaderSyntax) : Array String := Id.run do
  let src := nameToStringComponents modName
  if src.size < 4 || src[0]! != "TruthMines" then return #[]
  let legacy := src[1]! == "Core" || src[1]! == "Results"
  if !legacy && !header.isModule then
    return #[s!"Expected a concept module header in {modName}"]
  let mut ownStatement := false
  for imp in Elab.headerToImports header (includeInit := false) do
    let dst := nameToStringComponents imp.module
    let isLocal := dst.size > 0 && dst[0]! == "TruthMines"
    if legacy then
      if isLocal && dst.size >= 4 && dst[1]! != "Core" && dst[1]! != "Results" then
        return #[s!"Cross-layout import of {imp.module}"]
      continue
    if imp.isMeta || imp.importAll then return #[s!"Unsupported import of {imp.module}"]
    if !isLocal then
      if dst.size < 2 || dst[0]! != "Mathlib" || (src[3]! == "Theorem" && imp.isExported) then
        return #[s!"Unsupported external import of {imp.module}"]
      continue
    if dst.size < 4 || dst[1]! == "Core" || dst[1]! == "Results" then
      return #[s!"Cross-layout import of {imp.module}"]
    let same := src[1]! == dst[1]! && src[2]! == dst[2]!
    let statement := dst.size == 4 && dst[3]! == "Statement"
    let proof := dst.size >= 5 && dst[3]! == "Proof"
    let gateway := dst.size == 4 && dst[3]! == "Theorem"
    let allowed := match src[3]! with
      | "Statement" => !same && statement && imp.isExported
      | "Theorem" => if same then (statement && imp.isExported) || (proof && !imp.isExported)
                     else (statement || gateway) && !imp.isExported
      | "Proof" => statement || (!imp.isExported && (if same then proof else gateway))
      | _ => false
    if !allowed then return #[s!"Disallowed concept import of {imp.module} in {modName}"]
    ownStatement := ownStatement || (same && statement && imp.isExported)
  if !legacy && src[3]! == "Theorem" && !ownStatement then
    return #[s!"Missing public Statement import in {modName}"]
  return #[]

private def checkExactUniverseBinding
    (claimParams thmParams : List Name) (appliedLevels : List Level) : Bool :=
  if appliedLevels.length != claimParams.length || thmParams.length != appliedLevels.length then
    false
  else
    let rec go (lvls : List Level) (seen : List Name) : Bool :=
      match lvls with
      | [] => true
      | (.param p) :: rest =>
        if thmParams.contains p && !seen.contains p then
          go rest (p :: seen)
        else
          false
      | _ :: _ => false
    go appliedLevels []

private def isAutoGeneratedDerivedThm (env : Environment) (n : Name) : Bool :=
  (privateToUserName n).isInternalDetail || isAuxRecursor env n || isNoConfusion env n

private def noiseClaimDefSuffixes : Array String :=
  #["casesOn", "recOn", "binductionOn", "brecOn", "below", "ibelow",
    "ctorIdx", "noConfusionType", "noConfusion", "injEq", "inj", "sizeOf_spec", "eq_def"]

private def isNoiseClaimDefName (n : Name) : Bool :=
  let userN := privateToUserName n
  if userN.isInternalDetail then
    true
  else
    let comps := nameToStringComponents userN
    if comps.isEmpty then
      true
    else
      noiseClaimDefSuffixes.contains comps.back!

private def collectModuleDecls (env privateEnv : Environment) (modIdx : ModuleIdx) :
    Array (Name × ConstantInfo) := Id.run do
  let md := env.header.moduleData[modIdx.toNat]!
  let mut decls : Array (Name × ConstantInfo) := #[]
  let mut seen : NameSet := {}
  for (n, c) in md.constNames.zip md.constants do
    seen := seen.insert n
    decls := decls.push (n, c)
  -- Include private declarations from `.olean.private` when present in `privateEnv`.
  for (n, c) in privateEnv.constants.map₁.toArray do
    if !seen.contains n then
      if privateEnv.getModuleIdxFor? n == some modIdx then
        seen := seen.insert n
        decls := decls.push (n, c)
  return decls.qsort (fun a b => Name.lt a.1 b.1)

private def resolveSpecSubmodulePath (statementFilePath : String) (subMod : Name) : Option System.FilePath :=
  let comps := nameToStringComponents subMod
  if comps.size < 5 then
    none
  else
    match (System.FilePath.mk statementFilePath).parent with
    | none => none
    | some pkgDir =>
      let relParts := comps.extract 3 comps.size
      let joined := relParts.foldl (init := pkgDir) fun acc seg => acc / seg
      some (System.FilePath.mk (joined.toString ++ ".lean"))

private def collectModuleDeclsByName
    (env privateEnv : Environment)
    (impEnv? : Option Environment)
    (modName : Name)
    (fallbackIdx : ModuleIdx) : Array (Name × ConstantInfo) :=
  match impEnv? with
  | some impPEnv =>
    match impPEnv.getModuleIdx? modName with
    | some impIdx => collectModuleDecls impPEnv impPEnv impIdx
    | none => collectModuleDecls env privateEnv fallbackIdx
  | none => collectModuleDecls env privateEnv fallbackIdx

private def getConstModuleName?
    (env privateEnv : Environment)
    (impEnv? : Option Environment)
    (selfModName : Name)
    (selfModIdx? : Option ModuleIdx)
    (c : Name) : Option Name :=
  if privateEnv.constants.map₂.contains c then
    some selfModName
  else
    match privateEnv.getModuleIdxFor? c with
    | some idx =>
      if selfModIdx? == some idx then
        some selfModName
      else
        some env.header.moduleNames[idx.toNat]!
    | none =>
      match impEnv? with
      | some impPEnv =>
        match impPEnv.getModuleIdxFor? c with
        | some idx => some impPEnv.header.moduleNames[idx.toNat]!
        | none => none
      | none => none

private def buildClaimDefinitions
    (env privateEnv : Environment)
    (closure : NameSet)
    (skipNames : NameSet)
    (selfModName : Name)
    (selfModIdx? : Option ModuleIdx)
    (impEnv? : Option Environment := none) : IO (Array Json) := do
  let mut items : Array (String × String × Name × ConstantInfo) := #[]
  for c in closure.toArray do
    if skipNames.contains c || isNoiseClaimDefName c || isAutoGeneratedDerivedThm privateEnv c then
      continue
    let modName :=
      (getConstModuleName? env privateEnv impEnv? selfModName selfModIdx? c).getD selfModName
    if isCoreOrStdlibModule modName then
      continue
    let info? := lookupConstInfo privateEnv impEnv? c
    match info? with
    | some info@(.defnInfo _)
    | some info@(.inductInfo _)
    | some info@(.thmInfo _)
    | some info@(.axiomInfo _) =>
      items := items.push (modName.toString, (privateToUserName c).toString, c, info)
    | _ => pure ()

  let sorted := items.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1

  let mut out : Array Json := #[]
  for (modStr, userNameStr, constName, info) in sorted do
    let fmtEnv := if (privateEnv.find? constName).isSome then privateEnv else impEnv?.getD privateEnv
    match info with
    | .defnInfo v =>
      let tyStr ← try formatExpr fmtEnv v.type catch _ => pure (toString v.type)
      let valStr ← try formatExpr fmtEnv v.value catch _ => pure (toString v.value)
      out := out.push <| Json.mkObj [
        ("module", toJson modStr),
        ("name", toJson userNameStr),
        ("kind", toJson "def"),
        ("type", toJson tyStr),
        ("value", toJson valStr)
      ]
    | .inductInfo v =>
      let tyStr ← try formatExpr fmtEnv v.type catch _ => pure (toString v.type)
      let mut ctorObjs : Array Json := #[]
      for ctorName in v.ctors do
        let ctorInfo? := lookupConstInfo privateEnv impEnv? ctorName
        let ctorFmtEnv := if (privateEnv.find? ctorName).isSome then privateEnv else impEnv?.getD privateEnv
        let ctorTyStr ←
          match ctorInfo? with
          | some ci => try formatExpr ctorFmtEnv ci.type catch _ => pure (toString ci.type)
          | none => pure ""
        ctorObjs := ctorObjs.push <| Json.mkObj [
          ("name", toJson (privateToUserName ctorName).toString),
          ("type", toJson ctorTyStr)
        ]
      out := out.push <| Json.mkObj [
        ("module", toJson modStr),
        ("name", toJson userNameStr),
        ("kind", toJson "inductive"),
        ("type", toJson tyStr),
        ("ctors", toJson ctorObjs)
      ]
    | .thmInfo v =>
      let tyStr ← try formatExpr fmtEnv v.type catch _ => pure (toString v.type)
      out := out.push <| Json.mkObj [
        ("module", toJson modStr),
        ("name", toJson userNameStr),
        ("kind", toJson "theorem"),
        ("type", toJson tyStr)
      ]
    | .axiomInfo v =>
      let tyStr ← try formatExpr fmtEnv v.type catch _ => pure (toString v.type)
      out := out.push <| Json.mkObj [
        ("module", toJson modStr),
        ("name", toJson userNameStr),
        ("kind", toJson "axiom"),
        ("type", toJson tyStr)
      ]
    | _ => pure ()
  return out

private def auditSpecRole
    (env privateEnv : Environment)
    (localDecls : Array (Name × ConstantInfo))
    (headerImports : Array Name)
    (filePath input : String)
    (selfModIdx? : Option ModuleIdx)
    (actualModule : Name) (rawRole pkg : String)
    (impEnv? : Option Environment := none) :
    IO (List (String × Json) × Array Json × List (String × Json) × Array String) := do
  let concept := rawRole.startsWith "concept_"
  let specRole := if concept then (rawRole.drop 8).toString else rawRole
  let pkgPrefix := if concept then actualModule.getPrefix else Name.mkStr (Name.mkStr `TruthMines "Results") pkg
  let proofFile := if concept then "Theorem.lean" else "Solution.lean"
  if concept then
    let stmt := Name.mkStr pkgPrefix "Statement"
    let expected := if specRole == "statement" then stmt else Name.mkStr pkgPrefix "Theorem"
    if !isConceptStatement stmt || actualModule != expected ||
       pkgPrefix != parseModuleName ("TruthMines." ++ pkg.replace "/" ".") ||
       (specRole != "statement" && specRole != "solution") then
      return ([], #[], [], #[s!"Concept role mismatch for {actualModule}, {rawRole}, {pkg}"])
  let claimPrefix := Name.mkStr pkgPrefix "Claim"
  let stmtModName := Name.mkStr pkgPrefix "Statement"
  let mut claimBodyEntries : List (String × Json) := []
  let mut claimDefinitions : Array Json := #[]
  let mut externalDepEntries : List (String × Json) := []
  let mut specErrors : Array String := #[]

  if specRole == "statement_sub" then
    for (n, c) in localDecls do
      let userN := privateToUserName n
      if !userN.isInternalDetail then
        if let .opaqueInfo _ := c then
          specErrors := specErrors.push s!"`opaque` declaration `{userN}` is disallowed in Statement submodules"
        if claimPrefix.isPrefixOf userN && userN != claimPrefix then
          specErrors := specErrors.push s!"Claim `{userN}` must be declared directly in `{stmtModName}`, not in `Statement/*` submodules"
    return (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors)

  if specRole == "statement" then
    let mut validClaims : Array (Name × DefinitionVal) := #[]
    for (n, c) in localDecls do
      let userN := privateToUserName n
      if !userN.isInternalDetail then
        if concept then
          if let .defnInfo v := c then
            if !isAutoGeneratedDerivedThm privateEnv n then
              if ← definitionProvesProp privateEnv v.type then
                specErrors := specErrors.push s!"Proof-valued definition `{userN}` is disallowed in a concept Statement"
        if let .opaqueInfo _ := c then
          specErrors := specErrors.push s!"`opaque` declaration `{userN}` is disallowed in Statement.lean"
        if claimPrefix.isPrefixOf userN && userN != claimPrefix then
          if isPrivateName n then
            specErrors := specErrors.push s!"Claim declaration `{userN}` must be public (not private)"
          else if userN.getPrefix != claimPrefix then
            specErrors := specErrors.push s!"Claim `{userN}` must be declared directly under `{claimPrefix}.<name>` without nested sub-namespaces"
          else
            match c with
            | .defnInfo v =>
              if v.type != .sort .zero then
                let tyStr ← try formatExpr privateEnv v.type catch _ => pure (toString v.type)
                specErrors := specErrors.push s!"Claim `{userN}` must have exact type `Prop` (closed proposition with no arguments), got `{tyStr}`"
              else
                validClaims := validClaims.push (n, v)
            | _ =>
              specErrors := specErrors.push s!"Claim `{userN}` must be a transparent `def` of type `Prop`"

    -- Check imported `TruthMines.Results.<pkg>.Statement.*` submodules for opaque or misplaced claims.
    let mut subModIndices : Array (Name × ModuleIdx) := #[]
    for i in [0:env.header.moduleNames.size] do
      let modName := env.header.moduleNames[i]!
      if isSpecSubmoduleOf modName pkg then
        let mIdx : ModuleIdx := i
        subModIndices := subModIndices.push (modName, mIdx)
        let subDecls := collectModuleDeclsByName env privateEnv impEnv? modName mIdx
        for (n, c) in subDecls do
          let userN := privateToUserName n
          if !userN.isInternalDetail then
            if let .opaqueInfo _ := c then
              specErrors := specErrors.push s!"`opaque` declaration `{userN}` is disallowed in `{modName}`"
            if claimPrefix.isPrefixOf userN && userN != claimPrefix then
              specErrors := specErrors.push s!"Claim `{userN}` in `{modName}` must be declared directly in `{stmtModName}`"

    if validClaims.isEmpty then
      specErrors := specErrors.push s!"Statement.lean must declare at least one public transparent closed `def {claimPrefix}.<name> : Prop`"
      return (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors)

    let mut claimNameSet : NameSet := {}
    for (n, v) in validClaims do
      claimNameSet := claimNameSet.insert n
      let bodyStr ←
        try
          formatExpr privateEnv v.value
        catch _ =>
          pure (toString v.value)
      claimBodyEntries := claimBodyEntries ++ [(n.toString, toJson bodyStr)]

    let closure := collectTransitiveConstClosure privateEnv (validClaims.map (·.1)) impEnv?

    -- Reject source-written `theorem`/`lemma` in `Statement.lean` unreachable from any `Claim.*`.
    let stmtSrcPaths := extractSourceTheoremPaths input
    for (n, c) in localDecls do
      if let .thmInfo _ := c then
        if !isAutoGeneratedDerivedThm privateEnv n && stmtSrcPaths.any (nameMatchesDeclPath n ·) then
          if concept then
            specErrors := specErrors.push s!"Proof declaration `{privateToUserName n}` is disallowed in a concept Statement"
          else if !closure.contains n then
            specErrors := specErrors.push s!"Unreachable theorem/lemma `{privateToUserName n}` in `{stmtModName}` is not referenced by any `Claim.*` definition; move proof lemmas out of `Statement` modules."

    -- Reject source-written `theorem`/`lemma` in imported `Statement/*.lean` unreachable from any `Claim.*`.
    for (subMod, subIdx) in subModIndices do
      if let some subPath := resolveSpecSubmodulePath filePath subMod then
        let subInput? ← try pure (some (← IO.FS.readFile subPath)) catch _ => pure none
        if let some subInput := subInput? then
          let subSrcPaths := extractSourceTheoremPaths subInput
          let subDecls := collectModuleDeclsByName env privateEnv impEnv? subMod subIdx
          for (n, c) in subDecls do
            if let .thmInfo _ := c then
              if !isAutoGeneratedDerivedThm privateEnv n && subSrcPaths.any (nameMatchesDeclPath n ·) then
                if !closure.contains n then
                  specErrors := specErrors.push s!"Unreachable theorem/lemma `{privateToUserName n}` in `{subMod}` is not referenced by any `Claim.*` definition; move proof lemmas out of `Statement` modules."

    -- Enforce strict Statement dependency isolation and record external non-Core deps.
    let mut extDeps : Std.HashMap String (Array String) := {}
    let mut badModHits : NameSet := {}
    for c in closure.toArray do
      if (privateToUserName c).isInternalDetail then
        continue
      match getConstModuleName? env privateEnv impEnv? stmtModName selfModIdx? c with
      | none => pure ()
      | some modName =>
        if modName == stmtModName then
          pure ()
        else if concept && isTruthMinesModule modName && !isConceptStatement modName then
          if !badModHits.contains modName then
            badModHits := badModHits.insert modName
            specErrors := specErrors.push s!"Concept statement depends on a non-specification module `{modName}`"
        else if !concept && isTruthMinesModule modName && !isAllowedSpecDepModule modName then
          if !badModHits.contains modName then
            badModHits := badModHits.insert modName
            specErrors := specErrors.push s!"Claim transitively depends on disallowed module `{modName}` (`{privateToUserName c}`); Statement modules may only depend on Mathlib, `TruthMines.Core.*`, and `TruthMines.Results.*.Statement*`."
        else if modName != stmtModName && !isCoreOrStdlibModule modName && (concept || !isSpecModuleOf modName pkg) then
          let key := modName.toString
          let label := (privateToUserName c).toString
          let prev := extDeps.getD key #[]
          if !prev.contains label then
            extDeps := extDeps.insert key (prev.push label)

    let sortedMods := extDeps.toArray.qsort (fun a b => a.1 < b.1)
    for (modStr, consts) in sortedMods do
      let sortedConsts := consts.qsort (· < ·)
      externalDepEntries := externalDepEntries ++ [(modStr, toJson sortedConsts)]

    claimDefinitions ← buildClaimDefinitions env privateEnv closure claimNameSet stmtModName selfModIdx? impEnv?
    return (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors)

  if specRole == "solution" then
    if !headerImports.contains stmtModName then
      specErrors := specErrors.push s!"Solution module must directly import `{stmtModName}`"
    match env.getModuleIdx? stmtModName with
    | none =>
      specErrors := specErrors.push s!"Solution module does not import `{stmtModName}`"
      return (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors)
    | some stmtIdx =>
      let stmtDecls := collectModuleDeclsByName env privateEnv impEnv? stmtModName stmtIdx
      let mut claims : Array (String × Name × DefinitionVal) := #[]
      for (n, c) in stmtDecls do
        let userN := privateToUserName n
        if !userN.isInternalDetail then
          if claimPrefix.isPrefixOf userN && userN != claimPrefix then
            if !isPrivateName n && userN.getPrefix == claimPrefix then
              match c with
              | .defnInfo v =>
                if v.type == .sort .zero then
                  claims := claims.push (userN.getString!, n, v)
                else
                  specErrors := specErrors.push s!"Claim `{userN}` in `{stmtModName}` does not have exact type `Prop`"
              | _ =>
                specErrors := specErrors.push s!"Claim `{userN}` in `{stmtModName}` is not a transparent `def`"

      if claims.isEmpty then
        specErrors := specErrors.push s!"`{stmtModName}` declares no valid `{claimPrefix}.<name> : Prop` definitions"
        return (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors)

      let mut solPublicThms : Std.HashMap Name TheoremVal := {}
      let mut solPublicNames : Array Name := #[]
      for (n, c) in localDecls do
        if concept && !isPrivateName n && isLocalUserDecl n && !isPublicTheorem n c then
          specErrors := specErrors.push s!"Unexpected public declaration `{n}` in {proofFile}"
        if isPublicTheorem n c then
          if let .thmInfo tv := c then
            solPublicThms := solPublicThms.insert n tv
            solPublicNames := solPublicNames.push n

      let mut expectedSolNames : NameSet := {}
      let mut matchedClaimNames : Array Name := #[]
      let mut matchedClaimSet : NameSet := {}
      let sortedClaims := claims.qsort (fun a b => a.1 < b.1)
      for (shortName, claimFullName, claimDef) in sortedClaims do
        let expectedSol := Name.mkStr pkgPrefix shortName
        expectedSolNames := expectedSolNames.insert expectedSol
        match solPublicThms.get? expectedSol with
        | none =>
          specErrors := specErrors.push s!"Missing public theorem `{expectedSol}` in {proofFile} for `{claimFullName}`"
        | some tv =>
          let bindingOk :=
            match tv.type with
            | .const targetName us =>
              targetName == claimFullName &&
              privateEnv.getModuleIdxFor? targetName == some stmtIdx &&
              checkExactUniverseBinding claimDef.levelParams tv.levelParams us
            | _ => false
          if !bindingOk then
            let tyStr ← try formatExpr privateEnv tv.type catch _ => pure (toString tv.type)
            specErrors := specErrors.push s!"Public theorem `{expectedSol}` in {proofFile} must have exact type `{claimFullName}` (defined in `{stmtModName}`) with matching distinct universe parameters, got `{tyStr}`"
          else
            matchedClaimNames := matchedClaimNames.push claimFullName
            matchedClaimSet := matchedClaimSet.insert claimFullName
            let bodyStr ←
              try
                formatExpr privateEnv claimDef.value
              catch _ =>
                pure (toString claimDef.value)
            claimBodyEntries := claimBodyEntries ++ [(expectedSol.toString, toJson bodyStr)]

      for n in solPublicNames do
        if !expectedSolNames.contains n then
          specErrors := specErrors.push s!"Public theorem `{n}` in {proofFile} has no matching `{claimPrefix}.<name>` in Statement.lean; declare it as a Claim or make it private / move it to a proof module."

      if !matchedClaimNames.isEmpty then
        let closure := collectTransitiveConstClosure privateEnv matchedClaimNames impEnv?
        let mut extDeps : Std.HashMap String (Array String) := {}
        for c in closure.toArray do
          if (privateToUserName c).isInternalDetail then
            continue
          if let some modName := getConstModuleName? env privateEnv impEnv? stmtModName (some stmtIdx) c then
            if modName != stmtModName && !isCoreOrStdlibModule modName && (concept || !isSpecModuleOf modName pkg) then
              let key := modName.toString
              let label := (privateToUserName c).toString
              let prev := extDeps.getD key #[]
              if !prev.contains label then
                extDeps := extDeps.insert key (prev.push label)
        for (modStr, consts) in extDeps.toArray.qsort (fun a b => a.1 < b.1) do
          externalDepEntries := externalDepEntries ++ [(modStr, toJson (consts.qsort (· < ·)))]
        claimDefinitions ← buildClaimDefinitions env privateEnv closure matchedClaimSet stmtModName (some stmtIdx) impEnv?

      return (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors)

  specErrors := specErrors.push s!"unknown spec role `{specRole}`"
  return (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors)

private def auditLocalDecls
    (privateEnv : Environment)
    (cache : AxiomCache)
    (localDecls : Array (Name × ConstantInfo))
    (requestedTheorems : Array String)
    (impEnv? : Option Environment := none) :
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
      let (axs, cache') := collectAxiomsCached privateEnv cache n impEnv?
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
          | none => collectAxiomsCached privateEnv cache n impEnv?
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
    (requestedTheorems : Array String)
    (moduleName? : Option Name) (specRole? specPkg? : Option String) : IO UInt32 := do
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

  let headerErrors := conceptHeaderErrors (moduleName?.getD Name.anonymous) header
  let mut msgStrings : Array String := #[]
  let mut hasErrors := !headerErrors.isEmpty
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
  -- In Lean 4.35 `module` files, imported module theorem proofs are omitted from the public `.olean`
  -- interface and appear as `.axiomInfo` stubs. Load the full non-module private view of direct imports
  -- so axiom auditing and claim closure inspection match `runCompiledBatch` identically.
  let impPrivateEnv? : Option Environment ←
    if env.header.isModule then
      let mut seenMods : NameSet := {}
      let mut impSpecs : Array Import := #[]
      for (imp : Import) in env.header.imports do
        if !seenMods.contains imp.module then
          seenMods := seenMods.insert imp.module
          impSpecs := impSpecs.push { module := imp.module }
      if impSpecs.isEmpty then
        pure none
      else
        try
          let impEnv ← importModules impSpecs {} 0 (loadExts := false)
          pure (some (impEnv.setExporting false))
        catch _ =>
          pure none
    else
      pure none

  let localDecls := env.constants.map₂.toArray.qsort (fun a b => Name.lt a.1 b.1)
  let (reportedTheorems, missingRequested, typeEntries, axiomEntries, localDisallowed, _) ←
    auditLocalDecls privateEnv {} localDecls requestedTheorems impPrivateEnv?

  let (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors) ←
    if compileOk then
      match specRole?, specPkg? with
      | some role, some pkg =>
        auditSpecRole env privateEnv localDecls imports filePath input none (moduleName?.getD Name.anonymous) role pkg impPrivateEnv?
      | _, _ => pure ([], #[], [], #[])
    else
      pure ([], #[], [], #[])

  let payload := makePayload
    imports broadImports compileOk sorryWarning
    reportedTheorems missingRequested typeEntries axiomEntries localDisallowed msgStrings
    [] claimBodyEntries claimDefinitions externalDepEntries (headerErrors ++ specErrors)
  IO.FS.writeFile outPath (payload.compress ++ "\n")
  return if compileOk then 0 else 1

private structure BatchEntry where
  filePath : String
  input : String
  modName : Name
  imports : Array Name
  broadImports : Array Name
  hasTraceErrors : Bool
  hasSorryWarning : Bool
  messages : Array String
  specRole? : Option String := none
  specPkg? : Option String := none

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
    let specRole? := (item.getObjValAs? String "spec_role").toOption
    let specPkg? := (item.getObjValAs? String "spec_pkg").toOption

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
    let headerErrors := conceptHeaderErrors modName header
    let mut hasErrors := traceAudit.hasErrors || directives.hasSkipKernelTC || !headerErrors.isEmpty
    let mut messages := traceAudit.messages ++ directives.messages

    if hasErrors then
      let payload := makePayload
        imports broadImports false sorryWarning #[] requestedTheorems [] [] [] messages
        [("fallback_to_source", toJson false)] [] #[] [] headerErrors
      resultsEntries := resultsEntries ++ [(filePath, payload)]
      continue

    toAudit := toAudit.push {
      filePath
      input
      modName
      imports
      broadImports
      hasTraceErrors := false
      hasSorryWarning := sorryWarning
      messages
      specRole?
      specPkg?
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
          let localDecls := collectModuleDecls env privateEnv idx
          let (reportedTheorems, missingRequested, typeEntries, axiomEntries, localDisallowed, cache') ←
            auditLocalDecls privateEnv cache localDecls requestedTheorems
          cache := cache'
          let compileOk := !entry.hasTraceErrors
          let (claimBodyEntries, claimDefinitions, externalDepEntries, specErrors) ←
            if compileOk then
              match entry.specRole?, entry.specPkg? with
              | some role, some pkg =>
                auditSpecRole env privateEnv localDecls entry.imports entry.filePath entry.input (some idx) entry.modName role pkg
              | _, _ => pure ([], #[], [], #[])
            else
              pure ([], #[], [], #[])
          let payload := makePayload
            entry.imports entry.broadImports compileOk entry.hasSorryWarning
            reportedTheorems missingRequested typeEntries axiomEntries localDisallowed entry.messages
            [("fallback_to_source", toJson false)]
            claimBodyEntries claimDefinitions externalDepEntries specErrors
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
    runSingle filePath outPath cfg.allowBroad cfg.theorems cfg.moduleName? cfg.specRole? cfg.specPkg?
  | .compiledBatch manifestPath outPath =>
    runCompiledBatch manifestPath outPath cfg.allowBroad cfg.theorems
