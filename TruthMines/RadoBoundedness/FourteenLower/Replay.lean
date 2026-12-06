import TruthMines.RadoBoundedness.FourteenLower.ClauseReplay
import TruthMines.RadoBoundedness.FourteenLower.Model

/-!
# Kernel proof reconstruction for the finite four-colour obstruction

Each input clause follows from a field or theorem of `Model`. Each subsequent
clause is proved by assuming its literals false and performing unit propagation
along the hints in the text LRAT certificate. The resulting theorems contain
ordinary applications, lambdas, and let-bindings. The final empty clause has
type `Model → False`.
-/

set_option autoImplicit false

open Lean Elab Term
namespace TruthMines.RadoBoundedness.FourteenLower.Replay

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

private def initial (vs : Array Nat) (base : Name) : CoreM (Array Clause) := do
  -- LRAT numbers clauses starting at one.
  let mut tab := #[default]
  let mut index : Std.HashMap Nat Nat := {}
  for i in [:vs.size] do
    index := index.insert vs[i]! i
    let ls := (Array.range 4).map (literalId i)
    let args := #[mkBVar 4, mkNatLit vs[i]!] ++ (Array.range 4).reverse.map mkBVar
    tab := tab.push (← store ``Model (holds vs) base ls tab.size (mkAppN (mkConst ``Model.option) args))
  -- Keep one genuine solution for each set of distinct positive coordinates.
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
      let ls := e.toArray.map (fun n => -literalId index[n]! k)
      let colourAt (n : Nat) := mkBVar (e.length - 1 - e.idxOf (if n = 0 then z else n))
      let eqProof := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let body := mkAppN (mkConst ``Model.edge) #[mkBVar e.length, mkNatLit x, mkNatLit y,
        mkNatLit z, mkNatLit k, eqProof, colourAt x, colourAt y, colourAt z]
      tab := tab.push (← store ``Model (holds vs) base ls tab.size body)
  for (v, k, field) in [(1, 0, ``Model.one), (2, 1, ``Model.two), (14, 2, ``Model.fourteen)] do
    let ls := #[literalId index[v]! k]
    let anchor := mkApp (mkConst field) (mkBVar 1)
    tab := tab.push (← store ``Model (holds vs) base ls tab.size (mkApp (mkBVar 0) anchor))
  return tab

private def replay (txt : String) : CoreM Expr := do
  let vs := vertexList
  let base := mkPrivateName (← getEnv) `FourteenLower.rup
  let mut tab ← initial vs base
  for line in txt.splitOn "\n" do
    let words := line.splitOn " "
    if words[1]? == some "d" || line.isEmpty then continue
    let some data := words.mapM String.toInt? | throwError "malformed LRAT input"
    let id := data.head!.natAbs
    unless id = tab.size do throwError "nonsequential identifier {id}, expected {tab.size}"
    let lits := (data.drop 1).takeWhile (· != 0)
    let hints := (data.drop (lits.length+2)).takeWhile (· != 0)
    unless hints.all (· > 0) do throwError "expected RUP hints at clause {id}"
    let cl ← derive ``Model (holds vs) base tab id lits.toArray (hints.map Int.natAbs)
    if lits.isEmpty then return mkConst cl.name
    tab := tab.push cl
  throwError "missing final empty clause"

elab "replay_fourteen " path:str : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let txt ← IO.FS.readFile (dir / path.getString)
  liftM (replay txt)

end TruthMines.RadoBoundedness.FourteenLower.Replay
