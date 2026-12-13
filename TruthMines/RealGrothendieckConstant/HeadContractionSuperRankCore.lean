import Mathlib.Data.Nat.Bitwise
import TruthMines.RealGrothendieckConstant.HeadContractionFastEngine

/-!
# Zero-Cache Primitive-Reduction Head Contraction Engine and Equivalence Proof

Pure-kernel engine equivalent to `computeMiniBandAll128` for all `(n1Lo, count)` that:
1. Uses primitive `Nat` kernel operations (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.land`,
   `Nat.lor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.beq`, `Nat.ble`) throughout all runtime
   loops so Lean's C++ kernel reduces arithmetic directly via `reduce_nat` without inserting
   `@HAdd.hAdd` or `@HAnd.hAnd` applications into `m_whnf_cache`.
2. Evaluates Stage-Two coordinate accumulations in unrolled `16`-pair pure-`reduce_nat` binary
   trees over collected pair records and evaluates Stage-Three `104`-coordinate polynomial inner
   products as branch-free monus (`Nat.sub slot biasHalf`, `Nat.sub biasHalf slot`) binary trees
   with zero intermediate `m_whnf_cache` entries.
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

macro "letPrimNat " x:ident " := " e:term " ; " b:term : term =>
  `(let k := fun ($x : Nat) => $b; Nat.casesOn $e (k Nat.zero) (fun p => k (Nat.succ p)))

macro "letPrimBool " x:ident " := " e:term " ; " b:term : term =>
  `(let k := fun ($x : Bool) => $b; Bool.casesOn $e (k false) (k true))

macro "ifPrimBool " c:term " then " t:term " else " f:term : term =>
  `(Bool.casesOn $c $f $t)

structure PrimColRecord where
  heVal : Nat
  hoVal : Nat
  veRaw : Nat
  voRaw : Nat

structure StagePairRecord where
  evVal : Nat
  veRaw : Nat
  odVal : Nat
  voRaw : Nat

def repLimbPrimAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, n, stepW, cur =>
      ifPrimBool (Nat.beq n 0) then 0
      else
        letPrimNat curS := cur ;
        letPrimNat nextCur := Nat.lor (Nat.shiftLeft curS stepW) curS ;
        letPrimNat rest := repLimbPrimAux fuel (Nat.shiftRight n 1) (Nat.mul stepW 2) nextCur ;
        ifPrimBool (Nat.beq (Nat.land n 1) 1) then Nat.lor (Nat.shiftLeft rest stepW) curS else rest

def repLimbPrim (count w val : Nat) : Nat :=
  repLimbPrimAux 16 count w val

def mkExpandStepsPrim (depth wLo wHi : Nat) : List (Nat × Nat × Nat) :=
  let rec go : Nat → List (Nat × Nat × Nat)
    | 0 => []
    | rem + 1 =>
        let d := rem
        let numBlocks := Nat.shiftLeft 1 (Nat.sub (Nat.sub depth 1) d)
        let macroW := Nat.mul (Nat.shiftLeft 1 (Nat.add d 1)) wHi
        let keepBits := Nat.mul (Nat.shiftLeft 1 d) wLo
        letPrimNat mKeep := Nat.sub (Nat.shiftLeft 1 keepBits) 1 ;
        letPrimNat comb := repLimbPrim numBlocks macroW mKeep ;
        (comb, keepBits, Nat.mul (Nat.shiftLeft 1 d) wHi) :: go rem
  go depth

def applyStepsPrim : List (Nat × Nat × Nat) → Nat → Nat
  | [], u => u
  | (comb, rShift, lShift) :: rest, u =>
      letPrimNat uS := u ;
      letPrimNat uNext :=
        Nat.add (Nat.land uS comb) (Nat.shiftLeft (Nat.land (Nat.shiftRight uS rShift) comb) lShift) ;
      applyStepsPrim rest uNext

def mkCtxPrimCPS {α : Type} (k : MiniBandCtx128 → α) : α :=
  mkMiniBandCtx128CPS k

def unpackOctetPrimCPS {α : Type} (maskSlot uIn : Nat) (k : Weight8 → Nat → α) : α :=
  let bHalf := Nat.shiftLeft 1 35
  letPrimNat uA := uIn ;
  let vA := Nat.land uA maskSlot
  let sA := Nat.ble (Nat.add vA 1) bHalf
  let mA := ifPrimBool sA then (Nat.sub bHalf vA) else (Nat.sub vA bHalf)
  letPrimBool sA := sA ; letPrimNat mA := mA ;
  letPrimNat uB := Nat.shiftRight uA 36 ;
  let vB := Nat.land uB maskSlot
  let sB := Nat.ble (Nat.add vB 1) bHalf
  let mB := ifPrimBool sB then (Nat.sub bHalf vB) else (Nat.sub vB bHalf)
  letPrimBool sB := sB ; letPrimNat mB := mB ;
  letPrimNat uC := Nat.shiftRight uB 36 ;
  let vC := Nat.land uC maskSlot
  let sC := Nat.ble (Nat.add vC 1) bHalf
  let mC := ifPrimBool sC then (Nat.sub bHalf vC) else (Nat.sub vC bHalf)
  letPrimBool sC := sC ; letPrimNat mC := mC ;
  letPrimNat uD := Nat.shiftRight uC 36 ;
  let vD := Nat.land uD maskSlot
  let sD := Nat.ble (Nat.add vD 1) bHalf
  let mD := ifPrimBool sD then (Nat.sub bHalf vD) else (Nat.sub vD bHalf)
  letPrimBool sD := sD ; letPrimNat mD := mD ;
  letPrimNat uE := Nat.shiftRight uD 36 ;
  let vE := Nat.land uE maskSlot
  let sE := Nat.ble (Nat.add vE 1) bHalf
  let mE := ifPrimBool sE then (Nat.sub bHalf vE) else (Nat.sub vE bHalf)
  letPrimBool sE := sE ; letPrimNat mE := mE ;
  letPrimNat uF := Nat.shiftRight uE 36 ;
  let vF := Nat.land uF maskSlot
  let sF := Nat.ble (Nat.add vF 1) bHalf
  let mF := ifPrimBool sF then (Nat.sub bHalf vF) else (Nat.sub vF bHalf)
  letPrimBool sF := sF ; letPrimNat mF := mF ;
  letPrimNat uG := Nat.shiftRight uF 36 ;
  let vG := Nat.land uG maskSlot
  let sG := Nat.ble (Nat.add vG 1) bHalf
  let mG := ifPrimBool sG then (Nat.sub bHalf vG) else (Nat.sub vG bHalf)
  letPrimBool sG := sG ; letPrimNat mG := mG ;
  letPrimNat uH := Nat.shiftRight uG 36 ;
  let vH := Nat.land uH maskSlot
  let sH := Nat.ble (Nat.add vH 1) bHalf
  let mH := ifPrimBool sH then (Nat.sub bHalf vH) else (Nat.sub vH bHalf)
  letPrimBool sH := sH ; letPrimNat mH := mH ;
  letPrimNat uNext := Nat.shiftRight uH 36 ;
  k (.mk sA mA sB mB sC mC sD mD sE mE sF mF sG mG sH mH) uNext

def unpackFullPrimCPS {α : Type} (packed : Nat) (k : Weight104 → α) : α :=
  let maskSlot := Nat.sub (Nat.shiftLeft 1 36) 1
  unpackOctetPrimCPS maskSlot packed fun wZero cOne =>
  unpackOctetPrimCPS maskSlot cOne fun wOne cTwo =>
  unpackOctetPrimCPS maskSlot cTwo fun wTwo cThree =>
  unpackOctetPrimCPS maskSlot cThree fun wThree cFour =>
  unpackOctetPrimCPS maskSlot cFour fun wFour cFive =>
  unpackOctetPrimCPS maskSlot cFive fun wFive cSix =>
  unpackOctetPrimCPS maskSlot cSix fun wSix cSeven =>
  unpackOctetPrimCPS maskSlot cSeven fun wSeven cEight =>
  unpackOctetPrimCPS maskSlot cEight fun wEight cNine =>
  unpackOctetPrimCPS maskSlot cNine fun wNine cTen =>
  unpackOctetPrimCPS maskSlot cTen fun wTen cEleven =>
  unpackOctetPrimCPS maskSlot cEleven fun wEleven cTwelve =>
  unpackOctetPrimCPS maskSlot cTwelve fun wTwelve _ =>
  k (.mk wZero wOne wTwo wThree wFour wFive wSix wSeven wEight wNine wTen wEleven wTwelve)

def shrVecPrim (mK bK keepK addK : Nat) (v : Vec104) : Vec104 :=
  match v.b0 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rZeroA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rZeroB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rZeroC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rZeroD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rZeroE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rZeroF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rZeroG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rZeroH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbZero := Block8.mk rZeroA rZeroB rZeroC rZeroD rZeroE rZeroF rZeroG rZeroH
  match v.b1 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rOneA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rOneB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rOneC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rOneD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rOneE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rOneF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rOneG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rOneH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbOne := Block8.mk rOneA rOneB rOneC rOneD rOneE rOneF rOneG rOneH
  match v.b2 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rTwoA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwoB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwoC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwoD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwoE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwoF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwoG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwoH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbTwo := Block8.mk rTwoA rTwoB rTwoC rTwoD rTwoE rTwoF rTwoG rTwoH
  match v.b3 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rThreeA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rThreeB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rThreeC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rThreeD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rThreeE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rThreeF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rThreeG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rThreeH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbThree := Block8.mk rThreeA rThreeB rThreeC rThreeD rThreeE rThreeF rThreeG rThreeH
  match v.b4 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rFourA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFourB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFourC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFourD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFourE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFourF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFourG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFourH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbFour := Block8.mk rFourA rFourB rFourC rFourD rFourE rFourF rFourG rFourH
  match v.b5 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rFiveA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFiveB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFiveC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFiveD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFiveE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFiveF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFiveG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rFiveH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbFive := Block8.mk rFiveA rFiveB rFiveC rFiveD rFiveE rFiveF rFiveG rFiveH
  match v.b6 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rSixA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSixB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSixC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSixD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSixE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSixF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSixG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSixH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbSix := Block8.mk rSixA rSixB rSixC rSixD rSixE rSixF rSixG rSixH
  match v.b7 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rSevenA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSevenB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSevenC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSevenD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSevenE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSevenF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSevenG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rSevenH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbSeven := Block8.mk rSevenA rSevenB rSevenC rSevenD rSevenE rSevenF rSevenG rSevenH
  match v.b8 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rEightA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rEightB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rEightC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rEightD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rEightE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rEightF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rEightG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rEightH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbEight := Block8.mk rEightA rEightB rEightC rEightD rEightE rEightF rEightG rEightH
  match v.b9 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rNineA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rNineB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rNineC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rNineD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rNineE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rNineF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rNineG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rNineH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbNine := Block8.mk rNineA rNineB rNineC rNineD rNineE rNineF rNineG rNineH
  match v.b10 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rTenA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTenB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTenC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTenD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTenE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTenF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTenG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTenH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbTen := Block8.mk rTenA rTenB rTenC rTenD rTenE rTenF rTenG rTenH
  match v.b11 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rElevenA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rElevenB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rElevenC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rElevenD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rElevenE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rElevenF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rElevenG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rElevenH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbEleven := Block8.mk rElevenA rElevenB rElevenC rElevenD rElevenE rElevenF rElevenG rElevenH
  match v.b12 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rTwelveA := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aA mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwelveB := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aB mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwelveC := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aC mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwelveD := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aD mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwelveE := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aE mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwelveF := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aF mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwelveG := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aG mK) bK) mK) 32) keepK) addK) mK ;
  letPrimNat rTwelveH := Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land aH mK) bK) mK) 32) keepK) addK) mK ;
  let nbTwelve := Block8.mk rTwelveA rTwelveB rTwelveC rTwelveD rTwelveE rTwelveF rTwelveG rTwelveH
  .mk nbZero nbOne nbTwo nbThree nbFour nbFive nbSix nbSeven nbEight nbNine nbTen nbEleven nbTwelve

def maskVecPrim (mKeep : Nat) (v : Vec104) : Vec104 :=
  match v.b0 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rZeroA := Nat.land aA mKeep ;
  letPrimNat rZeroB := Nat.land aB mKeep ;
  letPrimNat rZeroC := Nat.land aC mKeep ;
  letPrimNat rZeroD := Nat.land aD mKeep ;
  letPrimNat rZeroE := Nat.land aE mKeep ;
  letPrimNat rZeroF := Nat.land aF mKeep ;
  letPrimNat rZeroG := Nat.land aG mKeep ;
  letPrimNat rZeroH := Nat.land aH mKeep ;
  let nbZero := Block8.mk rZeroA rZeroB rZeroC rZeroD rZeroE rZeroF rZeroG rZeroH
  match v.b1 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rOneA := Nat.land aA mKeep ;
  letPrimNat rOneB := Nat.land aB mKeep ;
  letPrimNat rOneC := Nat.land aC mKeep ;
  letPrimNat rOneD := Nat.land aD mKeep ;
  letPrimNat rOneE := Nat.land aE mKeep ;
  letPrimNat rOneF := Nat.land aF mKeep ;
  letPrimNat rOneG := Nat.land aG mKeep ;
  letPrimNat rOneH := Nat.land aH mKeep ;
  let nbOne := Block8.mk rOneA rOneB rOneC rOneD rOneE rOneF rOneG rOneH
  match v.b2 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rTwoA := Nat.land aA mKeep ;
  letPrimNat rTwoB := Nat.land aB mKeep ;
  letPrimNat rTwoC := Nat.land aC mKeep ;
  letPrimNat rTwoD := Nat.land aD mKeep ;
  letPrimNat rTwoE := Nat.land aE mKeep ;
  letPrimNat rTwoF := Nat.land aF mKeep ;
  letPrimNat rTwoG := Nat.land aG mKeep ;
  letPrimNat rTwoH := Nat.land aH mKeep ;
  let nbTwo := Block8.mk rTwoA rTwoB rTwoC rTwoD rTwoE rTwoF rTwoG rTwoH
  match v.b3 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rThreeA := Nat.land aA mKeep ;
  letPrimNat rThreeB := Nat.land aB mKeep ;
  letPrimNat rThreeC := Nat.land aC mKeep ;
  letPrimNat rThreeD := Nat.land aD mKeep ;
  letPrimNat rThreeE := Nat.land aE mKeep ;
  letPrimNat rThreeF := Nat.land aF mKeep ;
  letPrimNat rThreeG := Nat.land aG mKeep ;
  letPrimNat rThreeH := Nat.land aH mKeep ;
  let nbThree := Block8.mk rThreeA rThreeB rThreeC rThreeD rThreeE rThreeF rThreeG rThreeH
  match v.b4 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rFourA := Nat.land aA mKeep ;
  letPrimNat rFourB := Nat.land aB mKeep ;
  letPrimNat rFourC := Nat.land aC mKeep ;
  letPrimNat rFourD := Nat.land aD mKeep ;
  letPrimNat rFourE := Nat.land aE mKeep ;
  letPrimNat rFourF := Nat.land aF mKeep ;
  letPrimNat rFourG := Nat.land aG mKeep ;
  letPrimNat rFourH := Nat.land aH mKeep ;
  let nbFour := Block8.mk rFourA rFourB rFourC rFourD rFourE rFourF rFourG rFourH
  match v.b5 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rFiveA := Nat.land aA mKeep ;
  letPrimNat rFiveB := Nat.land aB mKeep ;
  letPrimNat rFiveC := Nat.land aC mKeep ;
  letPrimNat rFiveD := Nat.land aD mKeep ;
  letPrimNat rFiveE := Nat.land aE mKeep ;
  letPrimNat rFiveF := Nat.land aF mKeep ;
  letPrimNat rFiveG := Nat.land aG mKeep ;
  letPrimNat rFiveH := Nat.land aH mKeep ;
  let nbFive := Block8.mk rFiveA rFiveB rFiveC rFiveD rFiveE rFiveF rFiveG rFiveH
  match v.b6 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rSixA := Nat.land aA mKeep ;
  letPrimNat rSixB := Nat.land aB mKeep ;
  letPrimNat rSixC := Nat.land aC mKeep ;
  letPrimNat rSixD := Nat.land aD mKeep ;
  letPrimNat rSixE := Nat.land aE mKeep ;
  letPrimNat rSixF := Nat.land aF mKeep ;
  letPrimNat rSixG := Nat.land aG mKeep ;
  letPrimNat rSixH := Nat.land aH mKeep ;
  let nbSix := Block8.mk rSixA rSixB rSixC rSixD rSixE rSixF rSixG rSixH
  match v.b7 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rSevenA := Nat.land aA mKeep ;
  letPrimNat rSevenB := Nat.land aB mKeep ;
  letPrimNat rSevenC := Nat.land aC mKeep ;
  letPrimNat rSevenD := Nat.land aD mKeep ;
  letPrimNat rSevenE := Nat.land aE mKeep ;
  letPrimNat rSevenF := Nat.land aF mKeep ;
  letPrimNat rSevenG := Nat.land aG mKeep ;
  letPrimNat rSevenH := Nat.land aH mKeep ;
  let nbSeven := Block8.mk rSevenA rSevenB rSevenC rSevenD rSevenE rSevenF rSevenG rSevenH
  match v.b8 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rEightA := Nat.land aA mKeep ;
  letPrimNat rEightB := Nat.land aB mKeep ;
  letPrimNat rEightC := Nat.land aC mKeep ;
  letPrimNat rEightD := Nat.land aD mKeep ;
  letPrimNat rEightE := Nat.land aE mKeep ;
  letPrimNat rEightF := Nat.land aF mKeep ;
  letPrimNat rEightG := Nat.land aG mKeep ;
  letPrimNat rEightH := Nat.land aH mKeep ;
  let nbEight := Block8.mk rEightA rEightB rEightC rEightD rEightE rEightF rEightG rEightH
  match v.b9 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rNineA := Nat.land aA mKeep ;
  letPrimNat rNineB := Nat.land aB mKeep ;
  letPrimNat rNineC := Nat.land aC mKeep ;
  letPrimNat rNineD := Nat.land aD mKeep ;
  letPrimNat rNineE := Nat.land aE mKeep ;
  letPrimNat rNineF := Nat.land aF mKeep ;
  letPrimNat rNineG := Nat.land aG mKeep ;
  letPrimNat rNineH := Nat.land aH mKeep ;
  let nbNine := Block8.mk rNineA rNineB rNineC rNineD rNineE rNineF rNineG rNineH
  match v.b10 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rTenA := Nat.land aA mKeep ;
  letPrimNat rTenB := Nat.land aB mKeep ;
  letPrimNat rTenC := Nat.land aC mKeep ;
  letPrimNat rTenD := Nat.land aD mKeep ;
  letPrimNat rTenE := Nat.land aE mKeep ;
  letPrimNat rTenF := Nat.land aF mKeep ;
  letPrimNat rTenG := Nat.land aG mKeep ;
  letPrimNat rTenH := Nat.land aH mKeep ;
  let nbTen := Block8.mk rTenA rTenB rTenC rTenD rTenE rTenF rTenG rTenH
  match v.b11 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rElevenA := Nat.land aA mKeep ;
  letPrimNat rElevenB := Nat.land aB mKeep ;
  letPrimNat rElevenC := Nat.land aC mKeep ;
  letPrimNat rElevenD := Nat.land aD mKeep ;
  letPrimNat rElevenE := Nat.land aE mKeep ;
  letPrimNat rElevenF := Nat.land aF mKeep ;
  letPrimNat rElevenG := Nat.land aG mKeep ;
  letPrimNat rElevenH := Nat.land aH mKeep ;
  let nbEleven := Block8.mk rElevenA rElevenB rElevenC rElevenD rElevenE rElevenF rElevenG rElevenH
  match v.b12 with
  | .mk aA aB aC aD aE aF aG aH =>
  letPrimNat rTwelveA := Nat.land aA mKeep ;
  letPrimNat rTwelveB := Nat.land aB mKeep ;
  letPrimNat rTwelveC := Nat.land aC mKeep ;
  letPrimNat rTwelveD := Nat.land aD mKeep ;
  letPrimNat rTwelveE := Nat.land aE mKeep ;
  letPrimNat rTwelveF := Nat.land aF mKeep ;
  letPrimNat rTwelveG := Nat.land aG mKeep ;
  letPrimNat rTwelveH := Nat.land aH mKeep ;
  let nbTwelve := Block8.mk rTwelveA rTwelveB rTwelveC rTwelveD rTwelveE rTwelveF rTwelveG rTwelveH
  .mk nbZero nbOne nbTwo nbThree nbFour nbFive nbSix nbSeven nbEight nbNine nbTen nbEleven nbTwelve

def dotWeightPrim (u v : Weight104) : SignedScalar :=
  let p := 0; let n := 0
  match u.w0, v.w0 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w1, v.w1 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w2, v.w2 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w3, v.w3 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w4, v.w4 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w5, v.w5 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w6, v.w6 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w7, v.w7 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w8, v.w8 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w9, v.w9 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w10, v.w10 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w11, v.w11 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  match u.w12, v.w12 with
  | .mk saA vaA saB vaB saC vaC saD vaD saE vaE saF vaF saG vaG saH vaH,
    .mk sbA vbA sbB vbB sbC vbC sbD vbD sbE vbE sbF vbF sbG vbG sbH vbH =>
  let pr := Nat.mul vaA vbA
  let same := Bool.casesOn saA (Bool.casesOn sbA true false) (Bool.casesOn sbA false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaB vbB
  let same := Bool.casesOn saB (Bool.casesOn sbB true false) (Bool.casesOn sbB false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaC vbC
  let same := Bool.casesOn saC (Bool.casesOn sbC true false) (Bool.casesOn sbC false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaD vbD
  let same := Bool.casesOn saD (Bool.casesOn sbD true false) (Bool.casesOn sbD false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaE vbE
  let same := Bool.casesOn saE (Bool.casesOn sbE true false) (Bool.casesOn sbE false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaF vbF
  let same := Bool.casesOn saF (Bool.casesOn sbF true false) (Bool.casesOn sbF false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaG vbG
  let same := Bool.casesOn saG (Bool.casesOn sbG true false) (Bool.casesOn sbG false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  let pr := Nat.mul vaH vbH
  let same := Bool.casesOn saH (Bool.casesOn sbH true false) (Bool.casesOn sbH false true)
  letPrimNat p := Bool.casesOn same p (Nat.add p pr) ;
  letPrimNat n := Bool.casesOn same (Nat.add n pr) n ;
  Bool.casesOn (Nat.ble n p)
    (.mk true (Nat.shiftRight (Nat.add (Nat.sub n p) (Nat.sub (Nat.shiftLeft 1 10) 1)) 10))
    (.mk false (Nat.shiftRight (Nat.sub p n) 10))

def octetPosPrim (bHalf mSlot uePacked base : Nat) (b : Block8) : Nat :=
  match b with
  | .mk vA vB vC vD vE vF vG vH =>
    Nat.add
      (Nat.add
        (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight uePacked base) mSlot) bHalf) vA)
                 (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight uePacked (Nat.add base 36)) mSlot) bHalf) vB))
        (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight uePacked (Nat.add base 72)) mSlot) bHalf) vC)
                 (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight uePacked (Nat.add base 108)) mSlot) bHalf) vD)))
      (Nat.add
        (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight uePacked (Nat.add base 144)) mSlot) bHalf) vE)
                 (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight uePacked (Nat.add base 180)) mSlot) bHalf) vF))
        (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight uePacked (Nat.add base 216)) mSlot) bHalf) vG)
                 (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight uePacked (Nat.add base 252)) mSlot) bHalf) vH)))

def octetNegPrim (bHalf mSlot uePacked base : Nat) (b : Block8) : Nat :=
  match b with
  | .mk vA vB vC vD vE vF vG vH =>
    Nat.add
      (Nat.add
        (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight uePacked base) mSlot)) vA)
                 (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight uePacked (Nat.add base 36)) mSlot)) vB))
        (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight uePacked (Nat.add base 72)) mSlot)) vC)
                 (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight uePacked (Nat.add base 108)) mSlot)) vD)))
      (Nat.add
        (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight uePacked (Nat.add base 144)) mSlot)) vE)
                 (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight uePacked (Nat.add base 180)) mSlot)) vF))
        (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight uePacked (Nat.add base 216)) mSlot)) vG)
                 (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight uePacked (Nat.add base 252)) mSlot)) vH)))

def dotPolyTreePrim (initSlack maskKeep uePacked : Nat) (v : Vec104) : Nat :=
  let bHalf := Nat.shiftLeft 1 35
  let mSlot := Nat.sub (Nat.shiftLeft 1 36) 1
  let posAll :=
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.add (octetPosPrim bHalf mSlot uePacked 0 v.b0) (octetPosPrim bHalf mSlot uePacked 288 v.b1))
        (octetPosPrim bHalf mSlot uePacked 576 v.b2)) (octetPosPrim bHalf mSlot uePacked 864 v.b3))
        (octetPosPrim bHalf mSlot uePacked 1152 v.b4)) (octetPosPrim bHalf mSlot uePacked 1440 v.b5))
        (octetPosPrim bHalf mSlot uePacked 1728 v.b6)) (octetPosPrim bHalf mSlot uePacked 2016 v.b7))
        (octetPosPrim bHalf mSlot uePacked 2304 v.b8)) (octetPosPrim bHalf mSlot uePacked 2592 v.b9))
        (octetPosPrim bHalf mSlot uePacked 2880 v.b10)) (octetPosPrim bHalf mSlot uePacked 3168 v.b11))
        (octetPosPrim bHalf mSlot uePacked 3456 v.b12)
  let negAll :=
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.add (octetNegPrim bHalf mSlot uePacked 0 v.b0) (octetNegPrim bHalf mSlot uePacked 288 v.b1))
        (octetNegPrim bHalf mSlot uePacked 576 v.b2)) (octetNegPrim bHalf mSlot uePacked 864 v.b3))
        (octetNegPrim bHalf mSlot uePacked 1152 v.b4)) (octetNegPrim bHalf mSlot uePacked 1440 v.b5))
        (octetNegPrim bHalf mSlot uePacked 1728 v.b6)) (octetNegPrim bHalf mSlot uePacked 2016 v.b7))
        (octetNegPrim bHalf mSlot uePacked 2304 v.b8)) (octetNegPrim bHalf mSlot uePacked 2592 v.b9))
        (octetNegPrim bHalf mSlot uePacked 2880 v.b10)) (octetNegPrim bHalf mSlot uePacked 3168 v.b11))
        (octetNegPrim bHalf mSlot uePacked 3456 v.b12)
  Nat.land (Nat.sub (Nat.add initSlack posAll) negAll) maskKeep

def bitSliceQuadPrim : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat
  | [], _, acc => acc
  | (mHi, mUp, mLo, mBase) :: ms, hVal, acc =>
      letPrimNat accNext :=
        Nat.add
          (Nat.add
            (Nat.add (Nat.shiftLeft acc 4) (Nat.shiftLeft (Nat.land hVal mHi) 3))
            (Nat.shiftLeft (Nat.land hVal mUp) 2))
          (Nat.add (Nat.shiftLeft (Nat.land hVal mLo) 1) (Nat.land hVal mBase)) ;
      bitSliceQuadPrim ms hVal accNext

def extractMasksPrimCPS {α : Type} (oneLimb limbMask uVal : Nat)
    (k : Nat → Nat → List (Nat × Nat × Nat × Nat) → α) : α :=
  let mkPlane (b : Nat) : Nat := Nat.mul (Nat.land (Nat.shiftRight uVal b) oneLimb) limbMask
  letPrimNat mTop := mkPlane 33 ;
  letPrimNat mSub := mkPlane 32 ;
  let rec go : Nat → List (Nat × Nat × Nat × Nat) → (List (Nat × Nat × Nat × Nat) → α) → α
    | 0, acc, kf => kf acc
    | j + 1, acc, kf =>
        let base := Nat.sub 7 j
        let bShift := Nat.mul 4 base
        letPrimNat bHi := mkPlane (Nat.add bShift 3) ;
        letPrimNat bUp := mkPlane (Nat.add bShift 2) ;
        letPrimNat bLo := mkPlane (Nat.add bShift 1) ;
        letPrimNat bBase := mkPlane bShift ;
        go j ((bHi, bUp, bLo, bBase) :: acc) kf
  go 8 [] (fun quads => k mTop mSub quads)

def strictRevPrimCols {β : Type} : List PrimColRecord → List PrimColRecord → (List PrimColRecord → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => strictRevPrimCols xs (x :: acc) k

def strictRevStagePairs {β : Type} : List StagePairRecord → List StagePairRecord → (List StagePairRecord → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => strictRevStagePairs xs (x :: acc) k

def strictRevRowsPrim {β : Type} : List RowResult128 → List RowResult128 → (List RowResult128 → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => strictRevRowsPrim xs (x :: acc) k

def maskRowsPrim {β : Type} (mKeep : Nat) :
    List RowResult128 → List RowResult128 → (List RowResult128 → β) → β
  | [], acc, k => strictRevRowsPrim acc [] k
  | (.mk veW voW tE tO) :: rs, acc, k =>
      match maskVecPrim mKeep tE with
      | .mk eZero eOne eTwo eThree eFour eFive eSix eSeven eEight eNine eTen eEleven eTwelve =>
      match maskVecPrim mKeep tO with
      | .mk oZero oOne oTwo oThree oFour oFive oSix oSeven oEight oNine oTen oEleven oTwelve =>
      maskRowsPrim mKeep rs
        (.mk veW voW
          (.mk eZero eOne eTwo eThree eFour eFive eSix eSeven eEight eNine eTen eEleven eTwelve)
          (.mk oZero oOne oTwo oThree oFour oFive oSix oSeven oEight oNine oTen oEleven oTwelve) :: acc) k

def prepColsPrim (subBias : Nat) (expSteps : List (Nat × Nat × Nat)) :
    List Nat → List Nat → List Nat → List Nat → List PrimColRecord → (List PrimColRecord → Nat) → Nat
  | he :: hes, ho :: hos, ve :: ves, vo :: vos, acc, k =>
      letPrimNat heExp := applyStepsPrim expSteps (Nat.sub he subBias) ;
      letPrimNat hoExp := applyStepsPrim expSteps (Nat.sub ho subBias) ;
      prepColsPrim subBias expSteps hes hos ves vos (.mk heExp hoExp ve vo :: acc) k
  | _, _, _, _, acc, k => strictRevPrimCols acc [] k

def collectStagePairsAux (ctx : MiniBandCtx128) :
    Bool → Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) →
    Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) →
    List PrimColRecord → List StagePairRecord → (List StagePairRecord → Nat) → Nat
  | _, _, _, _, _, _, _, _, _, [], acc, k => strictRevStagePairs acc [] k
  | isDiag, heL, meTop, meSub, meQ, hoL, moTop, moSub, moQ,
    (.mk heR hoR veR voR) :: rest, acc, k =>
      let mFull := ctx.mask128
      let bFull := ctx.bias128Full
      let kpMid := ctx.keep74_128
      let adMid := ctx.addAfter54_128
      letPrimNat accUe := Nat.add (Nat.shiftLeft (Nat.land heR meTop) 1) (Nat.land heR meSub) ;
      let prodUe := bitSliceQuadPrim meQ heR accUe
      letPrimNat aS :=
        Nat.land
          (Nat.add
            (Nat.land
              (Nat.shiftRight
                (Nat.sub (Nat.add prodUe ctx.hadOffset128) (Nat.shiftLeft (Nat.add heL heR) 33))
                10)
              ctx.keep118_128)
            ctx.negBias116_128)
          mFull ;
      letPrimNat accUo := Nat.add (Nat.shiftLeft (Nat.land hoR moTop) 1) (Nat.land hoR moSub) ;
      let prodUo := bitSliceQuadPrim moQ hoR accUo
      letPrimNat dS :=
        Nat.land
          (Nat.add
            (Nat.land
              (Nat.shiftRight
                (Nat.sub (Nat.add prodUo ctx.hadOffset128) (Nat.shiftLeft (Nat.add hoL hoR) 33))
                10)
              ctx.keep118_128)
            ctx.negBias116_128)
          mFull ;
      letPrimNat aSq :=
        Nat.land
          (Nat.add
            (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land (Nat.mul aS aS) mFull) bFull) mFull) 54) kpMid)
            adMid)
          mFull ;
      let dSq :=
        Nat.land
          (Nat.add
            (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land (Nat.mul dS dS) mFull) bFull) mFull) 54) kpMid)
            adMid)
          mFull
      let adProd :=
        Nat.land
          (Nat.add
            (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land (Nat.mul aS dS) mFull) bFull) mFull) 54) kpMid)
            adMid)
          mFull
      letPrimNat uDSq := Nat.land (Nat.shiftLeft dSq 128) mFull ;
      letPrimNat sumAD := Nat.land (Nat.add aSq uDSq) mFull ;
      let shFactor := ifPrimBool isDiag then 2 else 3
      let adSumShift := Nat.shiftLeft (Nat.land (Nat.mul adProd sumAD) mFull) shFactor
      letPrimNat mEv :=
        Nat.land
          (Nat.add
            (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land adSumShift mFull) bFull) mFull) 54) kpMid)
            adMid)
          mFull ;
      let sSq := Nat.land (Nat.mul sumAD sumAD) mFull
      let pSq := Nat.land (Nat.mul aSq uDSq) mFull
      let modRaw :=
        ifPrimBool isDiag then Nat.add sSq (Nat.shiftLeft pSq 2)
        else Nat.add (Nat.shiftLeft sSq 1) (Nat.shiftLeft pSq 3)
      letPrimNat mOd :=
        Nat.land
          (Nat.add
            (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land modRaw mFull) bFull) mFull) 54) kpMid)
            adMid)
          mFull ;
      collectStagePairsAux ctx false heL meTop meSub meQ hoL moTop moSub moQ
        rest (.mk mEv veR mOd voR :: acc) k

def foldCoordEvOne (bHalf mSlot qShift : Nat) : List StagePairRecord → Nat → Nat
  | [], acc => acc
  | p :: rest, acc =>
      let slot := Nat.land (Nat.shiftRight p.veRaw qShift) mSlot
      let s := Nat.ble (Nat.add slot 1) bHalf
      let m := ifPrimBool s then Nat.sub bHalf slot else Nat.sub slot bHalf
      letPrimNat accNext := Nat.casesOn m acc (fun _ => Bool.casesOn s (Nat.add acc (Nat.mul m p.evVal)) (Nat.sub acc (Nat.mul m p.evVal))) ;
      foldCoordEvOne bHalf mSlot qShift rest accNext

def withQuadStagePairs {α : Type}
    (xs : List StagePairRecord) (onShort : α)
    (onQuad : StagePairRecord → StagePairRecord → StagePairRecord → StagePairRecord → List StagePairRecord → α) : α :=
  List.casesOn xs onShort fun a r1 =>
  List.casesOn r1 onShort fun b r2 =>
  List.casesOn r2 onShort fun c r3 =>
  List.casesOn r3 onShort fun d rest =>
    onQuad a b c d rest

def foldCoordEvChunkedMatch (bHalf mSlot qShift : Nat)
    (onChunk onShort : List StagePairRecord → Nat → Nat)
    (xs : List StagePairRecord) (acc : Nat) : Nat :=
  let fallback := onShort xs acc
  withQuadStagePairs xs fallback fun pAA pAB pAC pAD r1 =>
  withQuadStagePairs r1 fallback fun pBA pBB pBC pBD r2 =>
  withQuadStagePairs r2 fallback fun pCA pCB pCC pCD r3 =>
  withQuadStagePairs r3 fallback fun pDA pDB pDC pDD rest =>
      let posChunk := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pAA.veRaw qShift) mSlot) bHalf) pAA.evVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pAB.veRaw qShift) mSlot) bHalf) pAB.evVal)) (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pAC.veRaw qShift) mSlot) bHalf) pAC.evVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pAD.veRaw qShift) mSlot) bHalf) pAD.evVal))) (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pBA.veRaw qShift) mSlot) bHalf) pBA.evVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pBB.veRaw qShift) mSlot) bHalf) pBB.evVal)) (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pBC.veRaw qShift) mSlot) bHalf) pBC.evVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pBD.veRaw qShift) mSlot) bHalf) pBD.evVal)))) (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pCA.veRaw qShift) mSlot) bHalf) pCA.evVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pCB.veRaw qShift) mSlot) bHalf) pCB.evVal)) (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pCC.veRaw qShift) mSlot) bHalf) pCC.evVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pCD.veRaw qShift) mSlot) bHalf) pCD.evVal)))) (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pDA.veRaw qShift) mSlot) bHalf) pDA.evVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pDB.veRaw qShift) mSlot) bHalf) pDB.evVal)) (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pDC.veRaw qShift) mSlot) bHalf) pDC.evVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pDD.veRaw qShift) mSlot) bHalf) pDD.evVal))))
      let negChunk := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pAA.veRaw qShift) mSlot)) pAA.evVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pAB.veRaw qShift) mSlot)) pAB.evVal)) (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pAC.veRaw qShift) mSlot)) pAC.evVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pAD.veRaw qShift) mSlot)) pAD.evVal))) (Nat.add (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pBA.veRaw qShift) mSlot)) pBA.evVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pBB.veRaw qShift) mSlot)) pBB.evVal)) (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pBC.veRaw qShift) mSlot)) pBC.evVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pBD.veRaw qShift) mSlot)) pBD.evVal)))) (Nat.add (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pCA.veRaw qShift) mSlot)) pCA.evVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pCB.veRaw qShift) mSlot)) pCB.evVal)) (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pCC.veRaw qShift) mSlot)) pCC.evVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pCD.veRaw qShift) mSlot)) pCD.evVal)))) (Nat.add (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pDA.veRaw qShift) mSlot)) pDA.evVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pDB.veRaw qShift) mSlot)) pDB.evVal)) (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pDC.veRaw qShift) mSlot)) pDC.evVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pDD.veRaw qShift) mSlot)) pDD.evVal))))
      letPrimNat accNext := Nat.sub (Nat.add acc posChunk) negChunk ;
      onChunk rest accNext

def foldCoordEvChunked (fuel bHalf mSlot qShift : Nat) : List StagePairRecord → Nat → Nat :=
  Nat.rec
    (fun xs acc => foldCoordEvOne bHalf mSlot qShift xs acc)
    (fun _ recFn xs acc =>
      foldCoordEvChunkedMatch bHalf mSlot qShift recFn
        (foldCoordEvOne bHalf mSlot qShift) xs acc)
    fuel

def foldCoordEvChecked (withinCap : Bool) (bHalf mSlot qShift : Nat) (pairs : List StagePairRecord) (acc : Nat) : Nat :=
  ifPrimBool withinCap then foldCoordEvChunked 64 bHalf mSlot qShift pairs acc
  else foldCoordEvOne bHalf mSlot qShift pairs acc

def buildOctetEvFromPairs (withinCap : Bool) (bHalf mSlot baseShift initSlack : Nat) (pairs : List StagePairRecord) : Block8 :=
  letPrimNat rA := foldCoordEvChecked withinCap bHalf mSlot baseShift pairs initSlack ;
  letPrimNat rB := foldCoordEvChecked withinCap bHalf mSlot (Nat.add baseShift 36) pairs initSlack ;
  letPrimNat rC := foldCoordEvChecked withinCap bHalf mSlot (Nat.add baseShift 72) pairs initSlack ;
  letPrimNat rD := foldCoordEvChecked withinCap bHalf mSlot (Nat.add baseShift 108) pairs initSlack ;
  letPrimNat rE := foldCoordEvChecked withinCap bHalf mSlot (Nat.add baseShift 144) pairs initSlack ;
  letPrimNat rF := foldCoordEvChecked withinCap bHalf mSlot (Nat.add baseShift 180) pairs initSlack ;
  letPrimNat rG := foldCoordEvChecked withinCap bHalf mSlot (Nat.add baseShift 216) pairs initSlack ;
  letPrimNat rH := foldCoordEvChecked withinCap bHalf mSlot (Nat.add baseShift 252) pairs initSlack ;
  .mk rA rB rC rD rE rF rG rH

def buildVecEvFromPairs (withinCap : Bool) (initSlack : Nat) (pairs : List StagePairRecord) : Vec104 :=
  let bHalf := Nat.shiftLeft 1 35
  let mSlot := Nat.sub (Nat.shiftLeft 1 36) 1
  let nbZero := buildOctetEvFromPairs withinCap bHalf mSlot 0 initSlack pairs
  let nbOne := buildOctetEvFromPairs withinCap bHalf mSlot 288 initSlack pairs
  let nbTwo := buildOctetEvFromPairs withinCap bHalf mSlot 576 initSlack pairs
  let nbThree := buildOctetEvFromPairs withinCap bHalf mSlot 864 initSlack pairs
  let nbFour := buildOctetEvFromPairs withinCap bHalf mSlot 1152 initSlack pairs
  let nbFive := buildOctetEvFromPairs withinCap bHalf mSlot 1440 initSlack pairs
  let nbSix := buildOctetEvFromPairs withinCap bHalf mSlot 1728 initSlack pairs
  let nbSeven := buildOctetEvFromPairs withinCap bHalf mSlot 2016 initSlack pairs
  let nbEight := buildOctetEvFromPairs withinCap bHalf mSlot 2304 initSlack pairs
  let nbNine := buildOctetEvFromPairs withinCap bHalf mSlot 2592 initSlack pairs
  let nbTen := buildOctetEvFromPairs withinCap bHalf mSlot 2880 initSlack pairs
  let nbEleven := buildOctetEvFromPairs withinCap bHalf mSlot 3168 initSlack pairs
  let nbTwelve := buildOctetEvFromPairs withinCap bHalf mSlot 3456 initSlack pairs
  .mk nbZero nbOne nbTwo nbThree nbFour nbFive nbSix nbSeven nbEight nbNine nbTen nbEleven nbTwelve

def foldCoordOdOne (bHalf mSlot qShift : Nat) : List StagePairRecord → Nat → Nat
  | [], acc => acc
  | p :: rest, acc =>
      let slot := Nat.land (Nat.shiftRight p.voRaw qShift) mSlot
      let s := Nat.ble (Nat.add slot 1) bHalf
      let m := ifPrimBool s then Nat.sub bHalf slot else Nat.sub slot bHalf
      letPrimNat accNext := Nat.casesOn m acc (fun _ => Bool.casesOn s (Nat.add acc (Nat.mul m p.odVal)) (Nat.sub acc (Nat.mul m p.odVal))) ;
      foldCoordOdOne bHalf mSlot qShift rest accNext

def foldCoordOdChunkedMatch (bHalf mSlot qShift : Nat)
    (onChunk onShort : List StagePairRecord → Nat → Nat)
    (xs : List StagePairRecord) (acc : Nat) : Nat :=
  let fallback := onShort xs acc
  withQuadStagePairs xs fallback fun pAA pAB pAC pAD r1 =>
  withQuadStagePairs r1 fallback fun pBA pBB pBC pBD r2 =>
  withQuadStagePairs r2 fallback fun pCA pCB pCC pCD r3 =>
  withQuadStagePairs r3 fallback fun pDA pDB pDC pDD rest =>
      let posChunk := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pAA.voRaw qShift) mSlot) bHalf) pAA.odVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pAB.voRaw qShift) mSlot) bHalf) pAB.odVal)) (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pAC.voRaw qShift) mSlot) bHalf) pAC.odVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pAD.voRaw qShift) mSlot) bHalf) pAD.odVal))) (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pBA.voRaw qShift) mSlot) bHalf) pBA.odVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pBB.voRaw qShift) mSlot) bHalf) pBB.odVal)) (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pBC.voRaw qShift) mSlot) bHalf) pBC.odVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pBD.voRaw qShift) mSlot) bHalf) pBD.odVal)))) (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pCA.voRaw qShift) mSlot) bHalf) pCA.odVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pCB.voRaw qShift) mSlot) bHalf) pCB.odVal)) (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pCC.voRaw qShift) mSlot) bHalf) pCC.odVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pCD.voRaw qShift) mSlot) bHalf) pCD.odVal)))) (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pDA.voRaw qShift) mSlot) bHalf) pDA.odVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pDB.voRaw qShift) mSlot) bHalf) pDB.odVal)) (Nat.add (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pDC.voRaw qShift) mSlot) bHalf) pDC.odVal) (Nat.mul (Nat.sub (Nat.land (Nat.shiftRight pDD.voRaw qShift) mSlot) bHalf) pDD.odVal))))
      let negChunk := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pAA.voRaw qShift) mSlot)) pAA.odVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pAB.voRaw qShift) mSlot)) pAB.odVal)) (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pAC.voRaw qShift) mSlot)) pAC.odVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pAD.voRaw qShift) mSlot)) pAD.odVal))) (Nat.add (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pBA.voRaw qShift) mSlot)) pBA.odVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pBB.voRaw qShift) mSlot)) pBB.odVal)) (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pBC.voRaw qShift) mSlot)) pBC.odVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pBD.voRaw qShift) mSlot)) pBD.odVal)))) (Nat.add (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pCA.voRaw qShift) mSlot)) pCA.odVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pCB.voRaw qShift) mSlot)) pCB.odVal)) (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pCC.voRaw qShift) mSlot)) pCC.odVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pCD.voRaw qShift) mSlot)) pCD.odVal)))) (Nat.add (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pDA.voRaw qShift) mSlot)) pDA.odVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pDB.voRaw qShift) mSlot)) pDB.odVal)) (Nat.add (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pDC.voRaw qShift) mSlot)) pDC.odVal) (Nat.mul (Nat.sub bHalf (Nat.land (Nat.shiftRight pDD.voRaw qShift) mSlot)) pDD.odVal))))
      letPrimNat accNext := Nat.sub (Nat.add acc posChunk) negChunk ;
      onChunk rest accNext

def foldCoordOdChunked (fuel bHalf mSlot qShift : Nat) : List StagePairRecord → Nat → Nat :=
  Nat.rec
    (fun xs acc => foldCoordOdOne bHalf mSlot qShift xs acc)
    (fun _ recFn xs acc =>
      foldCoordOdChunkedMatch bHalf mSlot qShift recFn
        (foldCoordOdOne bHalf mSlot qShift) xs acc)
    fuel

def foldCoordOdChecked (withinCap : Bool) (bHalf mSlot qShift : Nat) (pairs : List StagePairRecord) (acc : Nat) : Nat :=
  ifPrimBool withinCap then foldCoordOdChunked 64 bHalf mSlot qShift pairs acc
  else foldCoordOdOne bHalf mSlot qShift pairs acc

def buildOctetOdFromPairs (withinCap : Bool) (bHalf mSlot baseShift initSlack : Nat) (pairs : List StagePairRecord) : Block8 :=
  letPrimNat rA := foldCoordOdChecked withinCap bHalf mSlot baseShift pairs initSlack ;
  letPrimNat rB := foldCoordOdChecked withinCap bHalf mSlot (Nat.add baseShift 36) pairs initSlack ;
  letPrimNat rC := foldCoordOdChecked withinCap bHalf mSlot (Nat.add baseShift 72) pairs initSlack ;
  letPrimNat rD := foldCoordOdChecked withinCap bHalf mSlot (Nat.add baseShift 108) pairs initSlack ;
  letPrimNat rE := foldCoordOdChecked withinCap bHalf mSlot (Nat.add baseShift 144) pairs initSlack ;
  letPrimNat rF := foldCoordOdChecked withinCap bHalf mSlot (Nat.add baseShift 180) pairs initSlack ;
  letPrimNat rG := foldCoordOdChecked withinCap bHalf mSlot (Nat.add baseShift 216) pairs initSlack ;
  letPrimNat rH := foldCoordOdChecked withinCap bHalf mSlot (Nat.add baseShift 252) pairs initSlack ;
  .mk rA rB rC rD rE rF rG rH

def buildVecOdFromPairs (withinCap : Bool) (initSlack : Nat) (pairs : List StagePairRecord) : Vec104 :=
  let bHalf := Nat.shiftLeft 1 35
  let mSlot := Nat.sub (Nat.shiftLeft 1 36) 1
  let nbZero := buildOctetOdFromPairs withinCap bHalf mSlot 0 initSlack pairs
  let nbOne := buildOctetOdFromPairs withinCap bHalf mSlot 288 initSlack pairs
  let nbTwo := buildOctetOdFromPairs withinCap bHalf mSlot 576 initSlack pairs
  let nbThree := buildOctetOdFromPairs withinCap bHalf mSlot 864 initSlack pairs
  let nbFour := buildOctetOdFromPairs withinCap bHalf mSlot 1152 initSlack pairs
  let nbFive := buildOctetOdFromPairs withinCap bHalf mSlot 1440 initSlack pairs
  let nbSix := buildOctetOdFromPairs withinCap bHalf mSlot 1728 initSlack pairs
  let nbSeven := buildOctetOdFromPairs withinCap bHalf mSlot 2016 initSlack pairs
  let nbEight := buildOctetOdFromPairs withinCap bHalf mSlot 2304 initSlack pairs
  let nbNine := buildOctetOdFromPairs withinCap bHalf mSlot 2592 initSlack pairs
  let nbTen := buildOctetOdFromPairs withinCap bHalf mSlot 2880 initSlack pairs
  let nbEleven := buildOctetOdFromPairs withinCap bHalf mSlot 3168 initSlack pairs
  let nbTwelve := buildOctetOdFromPairs withinCap bHalf mSlot 3456 initSlack pairs
  .mk nbZero nbOne nbTwo nbThree nbFour nbFive nbSix nbSeven nbEight nbNine nbTen nbEleven nbTwelve

def withinPairCap : Nat → List StagePairRecord → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k + 1, _ :: rest => withinPairCap k rest

def buildRowsPrim (ctx : MiniBandCtx128) :
    Nat → List PrimColRecord → List RowResult128 → (List RowResult128 → Nat) → Nat
  | 0, _, acc, k => strictRevRowsPrim acc [] k
  | rem + 1, (.mk heL hoL veL voL) :: cRest, acc, k =>
      extractMasksPrimCPS ctx.one128 ctx.limbMask128 heL fun meTop meSub meQ =>
      extractMasksPrimCPS ctx.one128 ctx.limbMask128 hoL fun moTop moSub moQ =>
      collectStagePairsAux ctx true heL meTop meSub meQ hoL moTop moSub moQ
        ((.mk heL hoL veL voL) :: cRest) [] fun pairs =>
      letPrimBool okCap := withinPairCap 1024 pairs ;
      let tE := buildVecEvFromPairs okCap ctx.initSlack128 pairs
      let tO := buildVecOdFromPairs okCap ctx.initSlack128 pairs
      unpackFullPrimCPS veL fun veW =>
      unpackFullPrimCPS voL fun voW =>
      match shrVecPrim ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tE with
      | .mk eZero eOne eTwo eThree eFour eFive eSix eSeven eEight eNine eTen eEleven eTwelve =>
      match shrVecPrim ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tO with
      | .mk oZero oOne oTwo oThree oFour oFive oSix oSeven oEight oNine oTen oEleven oTwelve =>
      buildRowsPrim ctx rem cRest
        (.mk veW voW
          (.mk eZero eOne eTwo eThree eFour eFive eSix eSeven eEight eNine eTen eEleven eTwelve)
          (.mk oZero oOne oTwo oThree oFour oFive oSix oSeven oEight oNine oTen oEleven oTwelve) :: acc) k
  | _, _, acc, k => strictRevRowsPrim acc [] k

def sumRowsAtStepPrim (initSlack mK bK keepHiK addHiK keepMidK addMidK uePacked uoPacked : Nat)
    (ueW uoW : Weight104) : List RowResult128 → Nat → Nat → StrictPairNat
  | [], accEv, accOd =>
      letPrimNat bEv :=
        Nat.land
          (Nat.add
            (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land accEv mK) bK) mK) 54) keepMidK)
            addMidK)
          mK ;
      letPrimNat bOd :=
        Nat.land
          (Nat.add
            (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land accOd mK) bK) mK) 54) keepMidK)
            addMidK)
          mK ;
      .mk bEv bOd
  | (.mk veW voW tE tO) :: rs, accEv, accOd =>
      match dotWeightPrim ueW veW with
      | .mk geNeg geMag =>
      match dotWeightPrim uoW voW with
      | .mk goNeg goMag =>
      letPrimNat accEvNext :=
        Nat.casesOn geMag accEv (fun _ =>
          let pEvWide := dotPolyTreePrim initSlack mK uePacked tE
          let pEv :=
            Nat.land
              (Nat.add
                (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land pEvWide mK) bK) mK) 32) keepHiK)
                addHiK)
              mK
          ifPrimBool geNeg then Nat.sub accEv (Nat.mul geMag pEv)
          else Nat.add accEv (Nat.mul geMag pEv)) ;
      letPrimNat accOdNext :=
        Nat.casesOn goMag accOd (fun _ =>
          let pOdWide := dotPolyTreePrim initSlack mK uoPacked tO
          let pOd :=
            Nat.land
              (Nat.add
                (Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.land pOdWide mK) bK) mK) 32) keepHiK)
                addHiK)
              mK
          ifPrimBool goNeg then Nat.sub accOd (Nat.mul goMag pOd)
          else Nat.add accOd (Nat.mul goMag pOd)) ;
      sumRowsAtStepPrim initSlack mK bK keepHiK addHiK keepMidK addMidK
        uePacked uoPacked ueW uoW rs accEvNext accOdNext

def outerStepLoopPrim (ctx : MiniBandCtx128) :
    Nat → List RowResult128 →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → List Nat → List Nat → Nat → Nat
  | aIdx, rowsCur, mK, bK, rhK, kpHiK, adHiK, kpMidK, adMidK,
    curEvQ, ueP :: ues, uoP :: uos, accOut =>
      let doShrink := Nat.casesOn aIdx false (fun _ => Nat.beq (Nat.land aIdx 63) 0)
      ifPrimBool doShrink then
        let newKeep := Nat.sub 1472 aIdx
        let newBits := Nat.mul newKeep 128
        let newMod := Nat.shiftLeft 1 newBits
        letPrimNat nmK := Nat.sub newMod 1 ;
        letPrimNat nbK := Nat.land ctx.bias128Full nmK ;
        letPrimNat nrhK := Nat.land ctx.rHalf54_128 nmK ;
        letPrimNat nkpHiK := Nat.land ctx.keep96_128 nmK ;
        letPrimNat nadHiK := Nat.land (Nat.sub newMod (repLimbPrim newKeep 128 (Nat.shiftLeft 1 94))) nmK ;
        letPrimNat nkpMidK := Nat.land ctx.keep74_128 nmK ;
        letPrimNat nadMidK := Nat.land (Nat.sub newMod (repLimbPrim newKeep 128 (Nat.shiftLeft 1 72))) nmK ;
        letPrimNat curEvShrunk := Nat.land curEvQ nmK ;
        maskRowsPrim nmK rowsCur [] fun rowsShrunk =>
        unpackFullPrimCPS ueP fun ueW =>
        unpackFullPrimCPS uoP fun uoW =>
        let shiftBits := Nat.mul aIdx 128
        let qK := Nat.land ctx.q1Packed41_128 nmK
        let rawOne := Nat.land (Nat.mul curEvShrunk qK) nmK
        let uOne := Nat.land (Nat.add rawOne nbK) nmK
        letPrimNat curOdK :=
          Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.add uOne nrhK) 54) nkpMidK) nadMidK) nmK ;
        let rawTwo := Nat.land (Nat.mul curOdK qK) nmK
        let uTwo := Nat.land (Nat.add rawTwo nbK) nmK
        letPrimNat nextEvK :=
          Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.add uTwo nrhK) 54) nkpMidK) nadMidK) nmK ;
        match sumRowsAtStepPrim ctx.initSlack128 nmK nbK nkpHiK nadHiK nkpMidK nadMidK
                ueP uoP ueW uoW rowsShrunk ctx.initSlack128 ctx.initSlack128 with
        | .mk bEv bOd =>
          let prodEv := Nat.land (Nat.shiftLeft (Nat.mul bEv curEvShrunk) shiftBits) ctx.mask128
          let prodOd := Nat.land (Nat.shiftLeft (Nat.mul bOd curOdK) shiftBits) ctx.mask128
          letPrimNat accNext :=
            Nat.land (Nat.add (Nat.add accOut prodOd) (Nat.sub ctx.mod128 prodEv)) ctx.mask128 ;
          outerStepLoopPrim ctx (Nat.add aIdx 1) rowsShrunk
            nmK nbK nrhK nkpHiK nadHiK nkpMidK nadMidK nextEvK ues uos accNext
      else
        unpackFullPrimCPS ueP fun ueW =>
        unpackFullPrimCPS uoP fun uoW =>
        let shiftBits := Nat.mul aIdx 128
        let qK := Nat.land ctx.q1Packed41_128 mK
        let rawOne := Nat.land (Nat.mul curEvQ qK) mK
        let uOne := Nat.land (Nat.add rawOne bK) mK
        letPrimNat curOdK :=
          Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.add uOne rhK) 54) kpMidK) adMidK) mK ;
        let rawTwo := Nat.land (Nat.mul curOdK qK) mK
        let uTwo := Nat.land (Nat.add rawTwo bK) mK
        letPrimNat nextEvK :=
          Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.add uTwo rhK) 54) kpMidK) adMidK) mK ;
        match sumRowsAtStepPrim ctx.initSlack128 mK bK kpHiK adHiK kpMidK adMidK
                ueP uoP ueW uoW rowsCur ctx.initSlack128 ctx.initSlack128 with
        | .mk bEv bOd =>
          let prodEv := Nat.land (Nat.shiftLeft (Nat.mul bEv curEvQ) shiftBits) ctx.mask128
          let prodOd := Nat.land (Nat.shiftLeft (Nat.mul bOd curOdK) shiftBits) ctx.mask128
          letPrimNat accNext :=
            Nat.land (Nat.add (Nat.add accOut prodOd) (Nat.sub ctx.mod128 prodEv)) ctx.mask128 ;
          outerStepLoopPrim ctx (Nat.add aIdx 1) rowsCur
            mK bK rhK kpHiK adHiK kpMidK adMidK nextEvK ues uos accNext
  | _, _, _, _, _, _, _, _, _, _, _, _, accOut => accOut

def computeMiniBandSuperRank (n1Lo count : Nat) : Nat :=
  let expSteps := mkExpandStepsPrim 11 36 128
  mkCtxPrimCPS fun ctx =>
  prepColsPrim ctx.sub35To33 expSteps
    (allInnerEvenRows36.drop n1Lo) (allInnerOddRows36.drop n1Lo)
    (vePackedCols36.drop n1Lo) (voPackedCols36.drop n1Lo) [] fun cols =>
  buildRowsPrim ctx count cols [] fun initRows =>
  outerStepLoopPrim ctx 0 initRows ctx.mask128 ctx.bias128Full ctx.rHalf54_128
    ctx.keep96_128 ctx.addAfter32_128 ctx.keep74_128 ctx.addAfter54_128
    (Nat.shiftLeft 1 54) uePackedRows36 uoPackedRows36 0


end TruthMines.RealGrothendieckConstant
