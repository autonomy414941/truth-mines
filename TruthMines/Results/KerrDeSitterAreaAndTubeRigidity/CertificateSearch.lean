module
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CertificateSyntax
public meta import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.DyadicCover
public meta import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CertifiedReplay
public meta import Lean

/-! # Untrusted, reproducible proof search for the finite real inequality

Search chooses a bisection axis and emits small recipes. Each recipe must pass
the ordinary kernel reduction of `replay`. The concluding proof joins actual
midpoint children. Search failures cannot yield a proof.
-/
public meta section
open Lean Elab Command
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

private inductive Plan where
  | leaf
  | node (axis : Nat) (count : Nat) (left right : Plan)
private def Plan.size : Plan → Nat
  | .leaf => 1
  | .node _ n _ _ => n
private def Plan.bits : Plan → Nat
  | .leaf => 0
  | .node i _ l r => i + (l.bits <<< 3) + (r.bits <<< (3*(1+l.size)))

private def axisWidth (b : Box) : Nat → Nat
  | 1 => (width b.p 25).toNat
  | 2 => (width b.a 25).toNat
  | 3 => (width b.z 30).toNat
  | _ => (width b.r 18).toNat

/-- Among dimensions within a factor three of the largest scaled width,
prefer the split eliminating more children, then the wider dimension. -/
private def choose (s : Bool) (b : Box) : Nat :=
  let axes := [1,2,3,4]
  let m := (axes.map (axisWidth b)).foldl max 0
  let pair := axes.foldl (fun (best : Nat × Nat) i =>
    let w := axisWidth b i
    if w=0 || 3*w<m then best else
    let (lo,hi) := splitAxis i b
    let score := ((test s lo).toNat+(test s hi).toNat)*(m+1)+w
    if best.1=0 || score>best.2 then (i,score) else best) (0,0)
  pair.1

private def buildPlan (s : Bool) : Nat → Box → Option Plan
  | 0,b => if test s b then some .leaf else none
  | fuel+1,b => do
    if test s b then return .leaf
    let i := choose s b
    guard (i != 0)
    let (l,r) := splitAxis i b
    let a ← buildPlan s fuel l
    let c ← buildPlan s fuel r
    return .node i (1+a.size+c.size) a c

private def boxAt (p : String) : Except String Box := do
  let mut b := whole
  for c in p.toList do
    unless '0'≤c && c≤'7' do throw "invalid subdivision digit"
    let u := c.toNat-'0'.toNat
    let q := splitAxis (1+u/2) b
    b := if u%2=0 then q.1 else q.2
  return b

private def numeral (n : Nat) : TSyntax `num := ⟨Syntax.mkNumLit (toString n)⟩

private partial def emitPlan (sg : TSyntax `term) (base : Name) (p suffix : String)
    (t : Plan) (proofTerm : TSyntax `term) : CommandElabM (TSyntax `ident) := do
  let nm := mkIdent (if suffix.isEmpty then base else base.appendAfter ("_"++suffix))
  let path := Syntax.mkStrLit p
  if t.size≤120 then
    let n := numeral t.size
    let bits := numeral t.bits
    elabCommand (← `(theorem $nm : Verified $sg (dyadic_box% $path) :=
      replay_one (fuel:=$n) (bits:=$bits) $proofTerm))
    return nm
  else
    match t with
    | .leaf => throwError "internal size mismatch"
    | .node i _ l r =>
      let left ← emitPlan sg base (p++toString (2*(i-1))) (suffix++"l") l proofTerm
      let right ← emitPlan sg base (p++toString (2*(i-1)+1)) (suffix++"r") r proofTerm
      let ax := numeral i
      elabCommand (← `(join_pieces $nm $sg $path $ax $left $right))
      return nm

syntax "certify_region " ident ident str " using " term : command
elab_rules : command
  | `(certify_region $nm:ident $sg:ident $path:str using $proofTerm:term) => do
    let s ← if sg.getId == `plus then pure true else if sg.getId == `minus then pure false
      else throwErrorAt sg "expected plus or minus"
    let p := path.getString
    let b ← match boxAt p with | .ok b => pure b | .error e => throwErrorAt path e
    let some t := buildPlan s 52 b | throwErrorAt path "depth exhausted without a verified cover"
    let sg ← if s then `(true) else `(false)
    let _ ← emitPlan sg nm.getId p "" t proofTerm
    logInfo m!"{nm.getId}: {t.size} checked leaf-or-split instructions"

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
