module

public meta import TruthMines.Results.FivePorts.Replay
public import TruthMines.Results.FivePorts.Clauses
public import TruthMines.Results.FivePorts.Tree

/-!
# Propositional constraints with five-valued reply variables
-/

public meta section

namespace TruthMines.Results.FivePorts.Check

open Lean Meta

structure Formula where
  types : Array Expr := #[]
  used : Std.HashSet (Int × Bool) := {}
  index : Std.HashMap Expr Int := {}
  clauses : Array Clause := #[]
  words : Std.HashMap Expr Word := {}
  equalities : Array (Int × Expr × Expr) := #[]

abbrev M := StateRefT Formula MetaM

def add (l : Array Int) (e : Expr) : M Unit :=
  modify fun s => { s with clauses := s.clauses.push ⟨l,e⟩ }

def intern (p : Expr) : M Int := do
  let s ← get
  if let some i := s.index[p]? then return i
  let i := Int.ofNat (s.types.size+1)
  set { s with types := s.types.push p, index := s.index.insert p i }
  return i

def eqName (x y : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``FivePorts.Name) x y

def labels : List (Fin 5) := [0,1,2,3,4]

def number (e : Expr) : MetaM (Fin 5) := do
  let n ← whnf (mkProj ``Fin 0 e)
  let some i ← getNatValue? n | throwError "expected a port name, got {e}"
  if h : i < 5 then return ⟨i,h⟩
  throwError "port out of range"

partial def word (e : Expr) : MetaM Word := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  unless e.isAppOf ``List.cons do throwError "expected a word, got {e}"
  return (← number e.appFn!.appArg!) :: (← word e.appArg!)

/-- Rebuild the port lists before interning propositions. The same
response appears through many different interleavings. -/
def term (r e : Expr) : M Expr := do
  let a ← whnf e
  if a.isApp && a.appFn! == r then
    let l ← word a.appArg!
    let t := mkApp r (toExpr l)
    modify fun s => { s with words := s.words.insert t l }
    return t
  else return toExpr (← number a)

def equality (x y : Expr) : M (Expr × Int) := do
  let t := eqName x y
  let s ← get
  if let some i := s.index[t]? then return (t,i)
  let i ← intern t
  if s.words.contains x && s.words.contains y then
    modify fun a => { a with equalities := a.equalities.push (i,x,y) }
  return (t,i)

/-- Every generated clause carries a proof about the actual subformula.
Follow polarity to emit only the necessary direction of each connective. -/
partial def read (r prop : Expr) (pos : Bool) : M (Expr × Int) := do
  let e ← whnf prop
  if e.isAppOf ``Eq then
    let x ← term r e.appFn!.appArg!
    let y ← term r e.appArg!
    let (p,i) ← equality x y
    modify fun s => { s with used := s.used.insert (i,pos) }
    return (p,i)
  if (e.isForall && e.bindingBody!.isConstOf ``False) || e.isAppOf ``Not then
    let (a,i) ← read r (if e.isForall then e.bindingDomain! else e.appArg!) (!pos)
    let p := mkNot a
    let j ← intern p
    if (← get).used.contains (j,pos) then return (p,j)
    modify fun s => { s with used := s.used.insert (j,pos) }
    if pos then add #[-j,-i] (mkApp (mkConst ``opp) a)
    else add #[j,i] (mkApp (mkConst ``dne) a)
    return (p,j)
  if e.isAppOf ``And || e.isAppOf ``Or then
    let (a,i) ← read r e.appFn!.appArg! pos
    let (b,j) ← read r e.appArg! pos
    let p := mkApp2 e.appFn!.appFn! a b
    let k ← intern p
    if (← get).used.contains (k,pos) then return (p,k)
    modify fun s => { s with used := s.used.insert (k,pos) }
    if e.isAppOf ``And then
      if pos then
        add #[-k,i] (mkApp2 (mkConst ``left) a b)
        add #[-k,j] (mkApp2 (mkConst ``right) a b)
      else add #[k,-i,-j] (mkApp2 (mkConst ``both) a b)
    else
      if pos then add #[-k,i,j] (mkApp2 (mkConst ``either) a b)
      else
        add #[k,-i] (mkApp2 (mkConst ``inl) a b)
        add #[k,-j] (mkApp2 (mkConst ``inr) a b)
    return (p,k)
  if let some i := (← get).index[e]? then return (e,i)
  let i ← intern e
  if e.isConstOf ``True then add #[i] (mkApp2 (mkConst ``fact) e (mkConst ``True.intro))
  else if e.isConstOf ``False then add #[-i] (mkConst ``impossible)
  else throwError "unexpected proposition {e}"
  return (e,i)

def includeFact (r proof : Expr) : M Unit := do
  let (p,i) ← read r (← inferType proof) true
  let proof ← if p.approxDepth > 16 then mkAuxTheorem p proof (cache := false) else pure proof
  add #[i] (mkApp2 (mkConst ``fact) p proof)

def code (l : Word) : Nat := l.foldl (fun k a => k * 5 + a.val) 1

/-- Add validity and single-valuedness for each reply used, together
with the consequences of equality for each of the five labels. -/
def complete (r bounded : Expr) : M Unit := do
  let mut pairs := #[]
  for a in labels do
    for b in labels do
      if a < b then
        let p := mkNot (eqName (toExpr a) (toExpr b))
        pairs := pairs.push (toExpr a,toExpr b,← mkDecideProof p)
  for (x,w) in (← get).words.toList.mergeSort (fun a b => decide (code a.2 ≤ code b.2)) do
    let a :: p := w | throwError "expected a nonempty history"
    includeFact r (mkApp4 (mkConst ``Bounded.inside) r bounded (toExpr a) (toExpr p))
    for (a,b,h) in pairs do
      let i ← intern (eqName x a)
      let j ← intern (eqName x b)
      add #[-i,-j] (mkApp4 (mkConst ``unique) x a b h)
  for (k,x,y) in (← get).equalities do
    if x == y then
      add #[k] (mkApp2 (mkConst ``fact) (eqName x y) (← mkEqRefl x))
      continue
    for a in labels do
      let i ← intern (eqName x (toExpr a))
      let j ← intern (eqName y (toExpr a))
      if (← get).used.contains (k,false) then
        add #[k,-i,-j] (mkApp3 (mkConst ``sameLabel) x y (toExpr a))
      if (← get).used.contains (k,true) then
        add #[-k,-i,j] (mkApp3 (mkConst ``moveRight) x y (toExpr a))
        add #[-k,i,-j] (mkApp3 (mkConst ``moveLeft) x y (toExpr a))

end TruthMines.Results.FivePorts.Check
