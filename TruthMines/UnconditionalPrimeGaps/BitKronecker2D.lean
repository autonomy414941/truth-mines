/-!
# Mathlib-Free Bit-Shifted 2-Level Kronecker 2D Matrix Contraction Engine

Pure `Init`-only balanced-binary-tree power-of-two Kronecker bit-packing (`Nat.shiftLeft`,
`Nat.shiftRight`, `Nat.sub`, `Nat.mul`, `Nat.add`) with pre-packed multi-term linear accumulation
and windowed slice unpacking. Keeping this computational core free of Mathlib imports lets
`decide +kernel` certificate shards run with `< 3.9 GiB` RSS and zero typeclass overhead, while
`Kronecker2D.lean` proves its exact equivalence to `Finset.sum` 2D convolutions over `ℕ` and `ℤ`.
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

def bOptBind {α β : Type} (o : Option α) (d : β) (f : α → β) : β :=
  match o with
  | some x => f x
  | none => d

def bForceNat (n : Nat) : Option Nat :=
  if Nat.ble n n then some n else none

def bForceNatList : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
      bOptBind (bForceNat x) none fun x' =>
      bOptBind (bForceNatList xs) none fun xs' =>
      some (x' :: xs')

def bForceMatNat : List (List Nat) → Option (List (List Nat))
  | [] => some []
  | r :: rs =>
      bOptBind (bForceNatList r) none fun r' =>
      bOptBind (bForceMatNat rs) none fun rs' =>
      some (r' :: rs')

def bForceInt (z : Int) : Option Int :=
  match z with
  | .ofNat n => bOptBind (bForceNat n) none fun n' => some (.ofNat n')
  | .negSucc n => bOptBind (bForceNat n) none fun n' => some (.negSucc n')

def bForceIntList : List Int → Option (List Int)
  | [] => some []
  | z :: zs =>
      bOptBind (bForceInt z) none fun z' =>
      bOptBind (bForceIntList zs) none fun zs' =>
      some (z' :: zs')

def bForceMatInt : List (List Int) → Option (List (List Int))
  | [] => some []
  | r :: rs =>
      bOptBind (bForceIntList r) none fun r' =>
      bOptBind (bForceMatInt rs) none fun rs' =>
      some (r' :: rs')

def bRowSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (bRowSumNat xs)

def bMatSumNat : List (List Nat) → Nat
  | [] => 0
  | r :: rs => Nat.add (bRowSumNat r) (bMatSumNat rs)

def bMaxRowLen : List (List Nat) → Nat
  | [] => 0
  | r :: rs =>
      let m := bMaxRowLen rs
      if Nat.ble m r.length then r.length else m

def mkShifts : Nat → Nat → List Nat
  | 0, _ => []
  | d + 1, b => Nat.shiftLeft b d :: mkShifts d b

def bitPack : List Nat → List Nat → Nat × List Nat
  | _, [] => (0, [])
  | [], x :: xs => (x, xs)
  | s :: ps, x :: xs =>
      match bitPack ps (x :: xs) with
      | (lo, []) => (lo, [])
      | (lo, y :: ys) =>
          match bitPack ps (y :: ys) with
          | (hi, xs2) =>
              bOptBind (bForceNat (Nat.add lo (Nat.shiftLeft hi s))) (0, []) fun v =>
              (v, xs2)

def bitUnpack : List Nat → Nat → List Nat → List Nat
  | [], n, acc => n :: acc
  | s :: ps, n, acc =>
      bOptBind (bForceNat (Nat.shiftRight n s)) [] fun hi =>
      bOptBind (bForceNat (Nat.sub n (Nat.shiftLeft hi s))) [] fun lo =>
      bitUnpack ps lo (bitUnpack ps hi acc)

def listDropNat {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => listDropNat k xs

def listTakeNat {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: xs => x :: listTakeNat k xs

def packRowsBit (cShifts : List Nat) : List (List Nat) → List Nat
  | [] => []
  | r :: rs =>
      bOptBind (bForceNat (bitPack cShifts r).1) [] fun pr =>
      pr :: packRowsBit cShifts rs

def packMatBit (cShifts rShifts : List Nat) (M : List (List Nat)) : Nat :=
  (bitPack rShifts (packRowsBit cShifts M)).1

def unpackRowsBit (cShifts : List Nat) (cLo cKeep : Nat) : List Nat → List (List Nat)
  | [] => []
  | z :: zs =>
      bOptBind (bForceNatList (listTakeNat cKeep (listDropNat cLo (bitUnpack cShifts z [])))) []
        fun row => row :: unpackRowsBit cShifts cLo cKeep zs

def unpackMatBitWin (cShifts rShifts : List Nat) (rLo rKeep cLo cKeep : Nat)
    (prod : Nat) : List (List Nat) :=
  let uRows := listTakeNat rKeep (listDropNat rLo (bitUnpack rShifts prod []))
  unpackRowsBit cShifts cLo cKeep uRows

def packMat2DChecked (capRow capCol : Nat) (cShifts rShifts : List Nat)
    (M : List (List Nat)) : Option (Nat × Nat) :=
  let s := bMatSumNat M
  if Nat.ble M.length capRow && Nat.ble (bMaxRowLen M) capCol then
    if s == 0 then
      some (0, 0)
    else
      bOptBind (bForceNat (packMatBit cShifts rShifts M)) none fun p =>
      some (p, s)
  else
    none

def dotPackedPairs : List ((Nat × Nat) × (Nat × Nat)) → Nat → Nat → Nat × Nat
  | [], accP, accS => (accP, accS)
  | ((pA, sA), (pB, sB)) :: rest, accP, accS =>
      if sA == 0 || sB == 0 then
        dotPackedPairs rest accP accS
      else
        bOptBind (bForceNat (Nat.add accP (Nat.mul pA pB))) (0, 0) fun accP' =>
        bOptBind (bForceNat (Nat.add accS (Nat.mul sA sB))) (0, 0) fun accS' =>
        dotPackedPairs rest accP' accS'

def evalDot2DNatWin (bBits : Nat) (cShifts rShifts : List Nat)
    (rLo rKeep cLo cKeep : Nat)
    (pairs : List ((Nat × Nat) × (Nat × Nat))) : Option (List (List Nat)) :=
  let (prod, bound) := dotPackedPairs pairs 0 0
  if Nat.ble (Nat.add bound 1) (Nat.shiftLeft 1 bBits) then
    if bound == 0 then
      some []
    else
      bForceMatNat (unpackMatBitWin cShifts rShifts rLo rKeep cLo cKeep prod)
  else
    none

def bSplitPosNeg1D : List Int → List Nat × List Nat
  | [] => ([], [])
  | z :: zs =>
      let (ps, ns) := bSplitPosNeg1D zs
      match z with
      | .ofNat n => (n :: ps, 0 :: ns)
      | .negSucc n => (0 :: ps, Nat.add n 1 :: ns)

def bSplitPosNeg2D : List (List Int) → List (List Nat) × List (List Nat)
  | [] => ([], [])
  | r :: rs =>
      let (rp, rn) := bSplitPosNeg1D r
      let (mp, mn) := bSplitPosNeg2D rs
      (rp :: mp, rn :: mn)

def packSignedMat2DChecked (capRow capCol : Nat) (cShifts rShifts : List Nat)
    (M : List (List Int)) : Option ((Nat × Nat) × (Nat × Nat)) :=
  let (Mp, Mn) := bSplitPosNeg2D M
  match packMat2DChecked capRow capCol cShifts rShifts Mp,
        packMat2DChecked capRow capCol cShifts rShifts Mn with
  | some pp, some pn => some (pp, pn)
  | _, _ => none

def splitSignedPairs :
    List (((Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat))) →
      List ((Nat × Nat) × (Nat × Nat)) × List ((Nat × Nat) × (Nat × Nat))
  | [] => ([], [])
  | ((ap, an), (bp, bn)) :: rest =>
      let (posRest, negRest) := splitSignedPairs rest
      ((ap, bp) :: (an, bn) :: posRest, (ap, bn) :: (an, bp) :: negRest)

def bVecSubNatToZ : List Nat → List Nat → List Int
  | [], [] => []
  | [], y :: ys => Int.negOfNat y :: bVecSubNatToZ [] ys
  | x :: xs, [] => Int.ofNat x :: bVecSubNatToZ xs []
  | x :: xs, y :: ys => Int.subNatNat x y :: bVecSubNatToZ xs ys

def bMatSubNatToZ : List (List Nat) → List (List Nat) → List (List Int)
  | [], [] => []
  | [], s :: ss => bVecSubNatToZ [] s :: bMatSubNatToZ [] ss
  | r :: rs, [] => bVecSubNatToZ r [] :: bMatSubNatToZ rs []
  | r :: rs, s :: ss => bVecSubNatToZ r s :: bMatSubNatToZ rs ss

def evalDot2DZWin (bBits : Nat) (cShifts rShifts : List Nat)
    (rLo rKeep cLo cKeep : Nat)
    (pairs : List (((Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat)))) :
    Option (List (List Int)) :=
  let (posPairs, negPairs) := splitSignedPairs pairs
  match evalDot2DNatWin bBits cShifts rShifts rLo rKeep cLo cKeep posPairs,
        evalDot2DNatWin bBits cShifts rShifts rLo rKeep cLo cKeep negPairs with
  | some posMat, some negMat => bForceMatInt (bMatSubNatToZ posMat negMat)
  | _, _ => none

end TruthMines.UnconditionalPrimeGaps
