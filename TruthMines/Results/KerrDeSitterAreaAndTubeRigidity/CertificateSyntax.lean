module
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CertifiedReplay
public meta import Lean

/-! # Compact notation for independent kernel-checked certificate pieces

A digit records an ordinary dyadic bisection (even=lower, odd=upper;
successive axis indices are radial ratio, spin, cosine, radial derivative).
The notation expands to literal integer endpoints. In particular the joining
theorem checks the child boxes against the actual midpoint splitter. No
geometric or computational claim is justified by this syntax extension.
-/
public meta section
open Lean
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

private def signedLit (z : Int) : MacroM (TSyntax `term) := do
  let k : TSyntax `term := ⟨Syntax.mkNumLit (toString z.natAbs)⟩
  if z<0 then `(-$k) else pure k

syntax "dyadic_box% " str : term
macro_rules
  | `(dyadic_box% $path:str) => do
    let s := 67108864
    let mut coords : Array (Int × Int) := #[(0,s),(0,s),(0,s),(-4*s,4*s)]
    for c in path.getString.toList do
      unless '0' ≤ c && c ≤ '7' do Macro.throwErrorAt path "invalid axis/direction"
      let i := c.toNat-'0'.toNat
      let (l,h) := coords[i/2]!
      let m := (l+h)/2
      coords := coords.set! (i/2) (if i%2=0 then (l,m) else (m,h))
    let mut xs : Array (TSyntax `term) := #[]
    for (l,h) in coords do
      let lo ← signedLit l; let hi ← signedLit h
      xs := xs.push (← `((⟨$lo,$hi⟩ : I)))
    let p := xs[0]!; let a := xs[1]!; let z := xs[2]!; let r := xs[3]!
    `((⟨$p,$a,$z,$r⟩ : Box))

syntax "join_pieces " ident term:max str num ident ident : command
macro_rules
  | `(join_pieces $nm:ident $sg:term $path:str $ax:num $l:ident $r:ident) =>
    `(theorem $nm : Verified $sg (dyadic_box% $path) := Verified.bisect $ax $l $r)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
