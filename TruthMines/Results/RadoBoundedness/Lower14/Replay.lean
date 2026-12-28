module

public meta import TruthMines.Results.RadoBoundedness.Lower14.ClauseReplay
public import TruthMines.Results.RadoBoundedness.Lower14.Model

/-!
# Kernel proof reconstruction for the finite four-colour obstruction

Each input clause follows from a field or theorem of `Model`. Each subsequent
clause is proved by assuming its literals false and performing unit propagation
along the hints in the text LRAT certificate. The resulting theorems contain
ordinary applications, lambdas, and let-bindings. The final empty clause has
type `Model → False`.
-/

set_option autoImplicit false

public meta section

open Lean Elab Term Command
namespace TruthMines.RadoBoundedness.Lower14.Replay

open ClauseReplay

private def vertexList : Array Nat := Id.run do
  let mut vs := #[]
  for i in [:5] do
    for j in [:5] do
      for k in [:5] do
        for l in [:5] do
          let v := 2^i * 3^j * 5^k * 7^l
          if v ≤ 2000 then vs := vs.push v
  return vs.qsort (· < ·)

private def holds (vs : Array Nat) (lit : Int) (model : Expr) : Expr := Id.run do
  let id := lit.natAbs - 1
  let atom := mkApp3 (mkConst ``Model.atom) model (mkNatLit vs[id/4]!) (mkNatLit (id%4))
  return if lit > 0 then atom else mkApp (mkConst ``Not) atom

private def literalId (index colour : Nat) : Int := 4 * index + colour + 1

private inductive ReplayTask where
  | option (idx : Nat)
  | edge (e : List Nat) (x y z k : Nat)
  | anchor (v k : Nat) (field : Name)
  | derived (id : Nat) (lits : Array Int) (hints : List Nat)
deriving Inhabited

private structure ChunkState where
  vs : Array Nat
  index : Std.HashMap Nat Nat
  base : Name
  tab : Array Clause
  tasks : Array ReplayTask
  cursor : Nat
  emptyName : Option Name
deriving Inhabited

private initialize replay14Ext : EnvExtension (Option ChunkState) ←
  registerEnvExtension (pure none)

private def buildTasks (vs : Array Nat) (txt : String) :
    CoreM (Std.HashMap Nat Nat × Array ReplayTask) := do
  let mut index : Std.HashMap Nat Nat := {}
  let mut tasks : Array ReplayTask := #[]
  for i in [:vs.size] do
    index := index.insert vs[i]! i
    tasks := tasks.push (.option i)
  let mut edges : Std.HashMap (List Nat) (Nat × Nat × Nat) := {}
  for x in #[0] ++ vs do
    for y in #[0] ++ vs do
      let z := (x + 14*y) / 2
      if x + 14*y = 2*z && index.contains z then
        let key := ([x, y, z].filter (· != 0)).eraseDups.mergeSort
        edges := edges.insert key (x, y, z)
  let pairs := edges.toList.filter (fun (e, _) => e.length = 2)
  let triples := edges.toList.filter (fun (e, _) => match e with
    | [i, j, k] => !edges.contains [i, j] && !edges.contains [i, k] && !edges.contains [j, k]
    | _ => false)
  let ordered := pairs.mergeSort (fun x y => decide (x.1 ≤ y.1)) ++
    triples.mergeSort (fun x y => decide (x.1 ≤ y.1))
  for (e, (x, y, z)) in ordered do
    for k in [:4] do
      tasks := tasks.push (.edge e x y z k)
  for (v, k, field) in [(1, 0, ``Model.color1), (2, 1, ``Model.color2), (14, 2, ``Model.color14)] do
    tasks := tasks.push (.anchor v k field)
  for line in txt.splitOn "\n" do
    let words := line.splitOn " "
    if words[1]? == some "d" || line.isEmpty then continue
    let some data := words.mapM String.toInt? | throwError "malformed LRAT input"
    let id := data.head!.natAbs
    let lits := (data.drop 1).takeWhile (· != 0)
    let hints := (data.drop (lits.length + 2)).takeWhile (· != 0)
    unless hints.all (· > 0) do throwError "expected RUP hints at clause {id}"
    tasks := tasks.push (.derived id lits.toArray (hints.map Int.natAbs))
  return (index, tasks)

-- Use one init/step/finish sequence per importing file. The generated
-- clause names are private to that module. The final step keeps only the
-- empty clause name so the asynchronous finish term just reads the result.
elab "replay_14_init " path:str : command => liftCoreM do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let txt ← IO.FS.readFile (dir / path.getString)
  let vs := vertexList
  let base := mkPrivateName (← getEnv) `Lower14.rup
  let (index, tasks) ← buildTasks vs txt
  let st : ChunkState := {
    vs, index, base, tab := #[default], tasks, cursor := 0, emptyName := none
  }
  modifyEnv fun env => replay14Ext.setState env (some st)

elab "replay_14_step " n:num : command => liftCoreM do
  let some st := replay14Ext.getState (← getEnv) | throwError "replay_14_init not called"
  if st.emptyName.isSome then return
  let limit := min st.tasks.size (st.cursor + n.getNat)
  let mut tab := st.tab
  let mut cursor := st.cursor
  let mut emptyName := st.emptyName
  while cursor < limit && emptyName.isNone do
    match st.tasks[cursor]! with
    | .option i =>
      let ls := (Array.range 4).map (literalId i)
      let args := #[mkBVar 4, mkNatLit st.vs[i]!] ++ (Array.range 4).reverse.map mkBVar
      tab := tab.push (← store ``Model (holds st.vs) st.base ls tab.size (mkAppN (mkConst ``Model.option) args))
    | .edge e x y z k =>
      let ls := e.toArray.map (fun m => -literalId st.index[m]! k)
      let colourAt (m : Nat) := mkBVar (e.length - 1 - e.idxOf (if m = 0 then z else m))
      let eqProof := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let body := mkAppN (mkConst ``Model.edge) #[mkBVar e.length, mkNatLit x, mkNatLit y,
        mkNatLit z, mkNatLit k, eqProof, colourAt x, colourAt y, colourAt z]
      tab := tab.push (← store ``Model (holds st.vs) st.base ls tab.size body)
    | .anchor v k field =>
      let ls := #[literalId st.index[v]! k]
      let anchor := mkApp (mkConst field) (mkBVar 1)
      tab := tab.push (← store ``Model (holds st.vs) st.base ls tab.size (mkApp (mkBVar 0) anchor))
    | .derived id lits hints =>
      unless id = tab.size do throwError "nonsequential identifier {id}, expected {tab.size}"
      let cl ← derive ``Model (holds st.vs) st.base tab id lits hints
      if lits.isEmpty then
        emptyName := some cl.name
      else
        tab := tab.push cl
    cursor := cursor + 1
  let next : ChunkState := if emptyName.isSome then
    { (default : ChunkState) with emptyName }
  else
    { st with tab, cursor }
  modifyEnv fun env => replay14Ext.setState env (some next)

elab "replay_14_finish" : term => do
  let some st := replay14Ext.getState (← getEnv) | throwError "replay_14_init not called"
  let some name := st.emptyName | throwError "missing final empty clause (cursor={st.cursor}/{st.tasks.size})"
  return mkConst name

end TruthMines.RadoBoundedness.Lower14.Replay
