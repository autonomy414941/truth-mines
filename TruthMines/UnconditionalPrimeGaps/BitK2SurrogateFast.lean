import TruthMines.UnconditionalPrimeGaps.BitK2Surrogate

/-!
# Strict Zero-Thunk CPS 2-Probe Chebyshev Surrogate Engine (`BitK2SurrogateFast`)

Strict CPS (`kForceListCPS` / `kForceMatCPS` / `kFoldl*`) and 1-step tail-recursive Horner
bit-packing (`kPack1DFromRev` / `kUnpackSub1D`) variant of `BitK2Surrogate`, eliminating lazy
call-by-name thunk chains in `List.foldl`, binary-tree `Prod.mk` intermediates in `bitPack`,
and retained raw basis columns when `okCols = true`. Keeps `decide +kernel` peak RSS `< 1.2 GiB`.
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Strict CPS Eager Forcers -/

def kForceListRev {α : Type} : List Int → List Int → (List Int → α) → α
  | [], acc, k => k acc
  | z :: zs, acc, k => kForceInt z fun z' => kForceListRev zs (z' :: acc) k

def kForceListCPS {α : Type} (zs : List Int) (k : List Int → α) : α :=
  kForceListRev zs [] fun rev => kForceListRev rev [] k

def kForceNatListRev {α : Type} : List Nat → List Nat → (List Nat → α) → α
  | [], acc, k => k acc
  | n :: ns, acc, k => kForceNat n fun n' => kForceNatListRev ns (n' :: acc) k

def kForceNatListCPS {α : Type} (ns : List Nat) (k : List Nat → α) : α :=
  kForceNatListRev ns [] fun rev => kForceNatListRev rev [] k

def kForceMatRev {α : Type} : List (List Int) → List (List Int) → (List (List Int) → α) → α
  | [], acc, k => k acc
  | r :: rs, acc, k => kForceListCPS r fun r' => kForceMatRev rs (r' :: acc) k

def kForceMatCPS {α : Type} (M : List (List Int)) (k : List (List Int) → α) : α :=
  kForceMatRev M [] fun rev => kForceMatRev rev [] k

def kForceTube1DCPS {α : Type} (t : List Int × Nat) (k : (List Int × Nat) → α) : α :=
  match t with
  | (cs, e) => kForceListCPS cs fun cs' => kForceNat e fun e' => k (cs', e')

def kForceTube2DCPS {α : Type} (T : List (List Int) × Nat) (k : (List (List Int) × Nat) → α) : α :=
  match T with
  | (M, e) => kForceMatCPS M fun M' => kForceNat e fun e' => k (M', e')

def kFoldlNat {β : Type} (f : Nat → β → Nat) : Nat → List β → Nat
  | acc, [] => acc
  | acc, x :: xs => kForceNat (f acc x) fun acc' => kFoldlNat f acc' xs

def kFoldl1D {β : Type} (f : (List Int × Nat) → β → (List Int × Nat)) :
    (List Int × Nat) → List β → (List Int × Nat)
  | acc, [] => acc
  | acc, x :: xs => kForceTube1DCPS (f acc x) fun acc' => kFoldl1D f acc' xs

def kFoldl2_1D {β : Type}
    (f : (List Int × Nat) × (List Int × Nat) → β → (List Int × Nat) × (List Int × Nat)) :
    (List Int × Nat) × (List Int × Nat) → List β → (List Int × Nat) × (List Int × Nat)
  | acc, [] => acc
  | acc, x :: xs =>
      match f acc x with
      | (t1, t2) =>
          kForceTube1DCPS t1 fun t1' =>
          kForceTube1DCPS t2 fun t2' =>
            kFoldl2_1D f (t1', t2') xs

def kFoldl2D {β : Type} (f : (List (List Int) × Nat) → β → (List (List Int) × Nat)) :
    (List (List Int) × Nat) → List β → (List (List Int) × Nat)
  | acc, [] => acc
  | acc, x :: xs => kForceTube2DCPS (f acc x) fun acc' => kFoldl2D f acc' xs

def kFoldl2_2D {β : Type}
    (f : (List (List Int) × Nat) × (List (List Int) × Nat) → β →
         (List (List Int) × Nat) × (List (List Int) × Nat)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) → List β →
    (List (List Int) × Nat) × (List (List Int) × Nat)
  | acc, [] => acc
  | acc, x :: xs =>
      match f acc x with
      | (t1, t2) =>
          kForceTube2DCPS t1 fun t1' =>
          kForceTube2DCPS t2 fun t2' =>
            kFoldl2_2D f (t1', t2') xs

def kFoldl4_2D {β : Type}
    (f : (List (List Int) × Nat) × (List (List Int) × Nat) ×
         (List (List Int) × Nat) × (List (List Int) × Nat) → β →
         (List (List Int) × Nat) × (List (List Int) × Nat) ×
         (List (List Int) × Nat) × (List (List Int) × Nat)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) ×
    (List (List Int) × Nat) × (List (List Int) × Nat) → List β →
    (List (List Int) × Nat) × (List (List Int) × Nat) ×
    (List (List Int) × Nat) × (List (List Int) × Nat)
  | acc, [] => acc
  | acc, x :: xs =>
      match f acc x with
      | (t1, t2, t3, t4) =>
          kForceTube2DCPS t1 fun t1' =>
          kForceTube2DCPS t2 fun t2' =>
          kForceTube2DCPS t3 fun t3' =>
          kForceTube2DCPS t4 fun t4' =>
            kFoldl4_2D f (t1', t2', t3', t4') xs

def kMap1D {β : Type} (f : β → (List Int × Nat)) : List β → List (List Int × Nat) → List (List Int × Nat)
  | [], acc => acc.reverse
  | x :: xs, acc => kForceTube1DCPS (f x) fun y => kMap1D f xs (y :: acc)

def kMap2D {β : Type} (f : β → (List (List Int) × Nat)) :
    List β → List (List (List Int) × Nat) → List (List (List Int) × Nat)
  | [], acc => acc.reverse
  | x :: xs, acc => kForceTube2DCPS (f x) fun y => kMap2D f xs (y :: acc)

/-! ## Section 2: 1-Step Tail-Recursive Horner Packing & Fast Chebyshev Multiply -/

def kSplitPosNegAux : List Int → List Nat → List Nat → Nat → Nat → List Nat × List Nat × Nat × Nat
  | [], accP, accN, sP, sN => (accP, accN, sP, sN)
  | z :: zs, accP, accN, sP, sN =>
      match z with
      | .ofNat n =>
          kForceNat (Nat.add sP n) fun sP' =>
            kSplitPosNegAux zs (n :: accP) (0 :: accN) sP' sN
      | .negSucc k =>
          let m := Nat.add k 1
          kForceNat (Nat.add sN m) fun sN' =>
            kSplitPosNegAux zs (0 :: accP) (m :: accN) sP sN'

def kSplitPosNegRev (zs : List Int) : List Nat × List Nat × Nat × Nat :=
  kSplitPosNegAux zs [] [] 0 0

def kPack1DBase (base : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc =>
      kForceNat (Nat.add (Nat.mul acc base) x) fun acc' =>
        kPack1DBase base xs acc'

def kPack1DFromRev (bBits : Nat) (xs : List Nat) (acc : Nat) : Nat :=
  kForceNat (bFastPow2 bBits) fun base => kPack1DBase base xs acc

def kUnpackSub1DBase (base : Nat) : Nat → Nat → Nat → List Int → List Int
  | 0, _, _, acc => acc.reverse
  | k + 1, nP, nN, acc =>
      kForceNat (Nat.div nP base) fun hiP =>
      kForceNat (Nat.mod nP base) fun loP =>
      kForceNat (Nat.div nN base) fun hiN =>
      kForceNat (Nat.mod nN base) fun loN =>
      kForceInt (Int.ofNat loP - Int.ofNat loN) fun v =>
        kUnpackSub1DBase base k hiP hiN (v :: acc)

def kUnpackSub1D (bBits k nP nN : Nat) (acc : List Int) : List Int :=
  kForceNat (bFastPow2 bBits) fun base => kUnpackSub1DBase base k nP nN acc

def fChebMul (as bs : List Int) : List Int :=
  let M := as.length
  let N := bs.length
  if Nat.ble M 4 || Nat.ble N 4 then
    bChebMulAux bs 0 as []
  else
    match kSplitPosNegRev as, kSplitPosNegRev bs with
    | (revAP, revAN, sAP, sAN), (revBP, revBN, sBP, sBN) =>
        let sA := Nat.add sAP sAN
        let sB := Nat.add sBP sBN
        if Nat.beq sA 0 || Nat.beq sB 0 then
          []
        else
          let lim := bFastPow2 208
          let L := Nat.sub (Nat.add M N) 1
          if Nat.blt (Nat.mul sA sB) lim then
            kForceNat (kPack1DFromRev 208 revAP 0) fun paP =>
            kForceNat (kPack1DFromRev 208 revAN 0) fun paN =>
            kForceNat (kPack1DFromRev 208 revBP 0) fun pbP =>
            kForceNat (kPack1DFromRev 208 revBN 0) fun pbN =>
            kForceNat (kPack1DFromRev 208 revBP.reverse 0) fun prP =>
            kForceNat (kPack1DFromRev 208 revBN.reverse 0) fun prN =>
            kForceNat (Nat.add (Nat.mul paP pbP) (Nat.mul paN pbN)) fun abP =>
            kForceNat (Nat.add (Nat.mul paP pbN) (Nat.mul paN pbP)) fun abN =>
            kForceNat (Nat.add (Nat.mul paP prP) (Nat.mul paN prN)) fun arP =>
            kForceNat (Nat.add (Nat.mul paP prN) (Nat.mul paN prP)) fun arN =>
              let cCauchy := kUnpackSub1D 208 L abP abN []
              let cCross  := kUnpackSub1D 208 L arP arN []
              let nSub1 := Nat.sub N 1
              let cCrossPos := listDropNat nSub1 cCross
              let cCrossNeg := (0 : Int) :: (listTakeNat nSub1 cCross).reverse
              bTrimZeros (bChebAdd cCauchy (bChebAdd cCrossPos cCrossNeg))
          else
            bChebMulAux bs 0 as []

def fTubeAdd (t1 t2 : List Int × Nat) : List Int × Nat :=
  match t1, t2 with
  | (c1, e1), (c2, e2) =>
      kForceListCPS (bChebAdd c1 c2) fun c =>
      kForceNat (Nat.add e1 e2) fun e => (c, e)

def fTubeScale (k : Int) (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (c, e) =>
      kForceListCPS (bChebScale k c) fun c' =>
      kForceNat (Nat.mul k.natAbs e) fun e' => (c', e')

def fTubeSub (t1 t2 : List Int × Nat) : List Int × Nat :=
  fTubeAdd t1 (fTubeScale (-1) t2)

def fTubeDivNat (den : Nat) (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, e) =>
      kForceListCPS (bDivListInt 1 den cs) fun cOut =>
      kForceNat (Nat.add (bCeilDiv e den) cs.length) fun eOut => (cOut, eOut)

def fTubeTrunc (nKeep : Nat) (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, e) =>
      kForceListCPS (listTakeNat nKeep cs) fun cLo =>
      kForceNat (bShiftDownErr e 0 cs cLo) fun eLo => (cLo, eLo)

def fTubeMul88 (nKeep : Nat) (t1 t2 : List Int × Nat) : List Int × Nat :=
  match t1, t2 with
  | (c1, e1), (c2, e2) =>
      let c12 := fChebMul c1 c2
      let l1_1 := bChebL1 c1
      let l1_2 := bChebL1 c2
      let e177 := Nat.mul 2 (Nat.add (Nat.mul e1 (Nat.add l1_2 e2)) (Nat.mul l1_1 e2))
      let sh89 := bFastPow2 89
      kForceListCPS (bDivListInt 1 sh89 (listTakeNat nKeep c12)) fun cLo =>
      kForceNat (bShiftDownErr e177 89 c12 cLo) fun eLo => (cLo, eLo)

def fPolyIntTube (num : Int) (den : Nat) (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, eps) =>
      kForceListCPS (bPolyIntZ num den cs) fun cOut =>
      let err := Nat.add (bCeilDiv (Nat.mul (Nat.mul 2 num.natAbs) eps) den) (Nat.mul 3 cs.length)
      kForceNat err fun err' => (cOut, err')

/-! ## Section 3: Zero-Retention 1-Step Packed Linear Combinations -/

def fPackColsAux (bBits lim : Nat) :
    List (List Int) → Bool → List (Nat × Nat × Nat × Nat) →
      Bool × List (Nat × Nat × Nat × Nat)
  | [], ok, acc => (ok, acc.reverse)
  | col :: cols, ok, acc =>
      match kSplitPosNegRev col with
      | (revP, revN, sP, sN) =>
          if Nat.blt sP lim && Nat.blt sN lim then
            kForceNat (kPack1DFromRev bBits revP 0) fun pP =>
            kForceNat (kPack1DFromRev bBits revN 0) fun pN =>
              fPackColsAux bBits lim cols ok ((pP, pN, sP, sN) :: acc)
          else
            fPackColsAux bBits lim cols false ((0, 0, 0, 0) :: acc)

def fAccumPacked :
    List Int → List (Nat × Nat × Nat × Nat) →
      Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | [], _, accP, accN, sP, sN => (accP, accN, sP, sN)
  | _, [], accP, accN, sP, sN => (accP, accN, sP, sN)
  | c :: cs, (pP, pN, cSP, cSN) :: pCols, accP, accN, sP, sN =>
      match c with
      | .ofNat m =>
          if Nat.beq m 0 then
            fAccumPacked cs pCols accP accN sP sN
          else
            kForceNat (Nat.add accP (Nat.mul m pP)) fun accP' =>
            kForceNat (Nat.add accN (Nat.mul m pN)) fun accN' =>
            kForceNat (Nat.add sP (Nat.mul m cSP)) fun sP' =>
            kForceNat (Nat.add sN (Nat.mul m cSN)) fun sN' =>
              fAccumPacked cs pCols accP' accN' sP' sN'
      | .negSucc k =>
          let m := Nat.add k 1
          kForceNat (Nat.add accP (Nat.mul m pN)) fun accP' =>
          kForceNat (Nat.add accN (Nat.mul m pP)) fun accN' =>
          kForceNat (Nat.add sP (Nat.mul m cSN)) fun sP' =>
          kForceNat (Nat.add sN (Nat.mul m cSP)) fun sN' =>
            fAccumPacked cs pCols accP' accN' sP' sN'

def fLinCombPacked (okCols : Bool) (bBits lim nOut : Nat)
    (coeffs : List Int) (pCols : List (Nat × Nat × Nat × Nat))
    (rawCols : List (List Int)) : List Int :=
  match fAccumPacked coeffs pCols 0 0 0 0 with
  | (accP, accN, sAccP, sAccN) =>
      if okCols && Nat.blt sAccP lim && Nat.blt sAccN lim then
        kUnpackSub1D bBits nOut accP accN []
      else
        kForceListCPS (bPadTake nOut (bLinCombCols coeffs rawCols)) fun r => r

/-! ### Fast Affine Context (`FAffCtx`), `FRectPM`, & `FHalfSumCtx` (Zero Raw-Column Retention!) -/

def fAffineBasisAux (u : List Int) (q2 : Int) :
    Nat → List Int → List Int → List (List Int) → List (List Int)
  | 0, _, _, acc => acc.reverse
  | k + 1, qk, qkp1, acc =>
      kForceListCPS (bChebSub (fChebMul u qkp1) (bChebScale q2 qk)) fun qkp2 =>
        fAffineBasisAux u q2 k qkp1 qkp2 (qkp2 :: acc)

def fBuildAffineBasis (nMax : Nat) (pB pA : Int) (q : Nat) : List (List Int) :=
  if Nat.beq nMax 0 then []
  else if Nat.beq nMax 1 then [[1]]
  else
    let u : List Int := [pB, pA]
    let q2 : Int := Int.ofNat (Nat.mul q q)
    fAffineBasisAux u q2 (Nat.sub nMax 2) [1] u [u, [1]]

structure FAffCtx where
  pB      : Int
  pA      : Int
  q       : Nat
  nMax    : Nat
  bBits   : Nat
  lim     : Nat
  okCols  : Bool
  pCols   : List (Nat × Nat × Nat × Nat)
  rawCols : List (List Int)

def fMkAffCtx (bBits nMax : Nat) (pB pA : Int) (q : Nat) : FAffCtx :=
  kForceNat (bFastPow2 bBits) fun lim =>
    let basis := fBuildAffineBasis nMax pB pA q
    match fPackColsAux bBits lim basis true [] with
    | (ok, pCols) =>
        { pB := pB, pA := pA, q := q, nMax := nMax, bBits := bBits, lim := lim,
          okCols := ok, pCols := pCols, rawCols := if ok then [] else basis }

def fAffineTailDirect (u : List Int) (q : Nat) :
    List Int → List Int → List Int → List Int → List Int
  | [], _, _, acc => acc
  | c :: cs, qk, qkp1, acc =>
      let qRem := Int.ofNat (q ^ cs.length)
      let accRaw := if c == 0 then acc else bChebAdd acc (bChebScale (c * qRem) qk)
      kForceListCPS accRaw fun acc' =>
      match cs with
      | [] => acc'
      | _ :: _ =>
          let q2 := Int.ofNat (Nat.mul q q)
          kForceListCPS (bChebSub (fChebMul u qkp1) (bChebScale q2 qk)) fun qkp2 =>
            fAffineTailDirect u q cs qkp1 qkp2 acc'

def fAffineTubeDirect (pB pA : Int) (q : Nat) (cs : List Int) (eps : Nat) : List Int × Nat :=
  match cs with
  | [] => ([], eps)
  | c0 :: rest =>
      let u : List Int := [pB, pA]
      let L := Nat.add rest.length 1
      kForceListCPS (bPadTake L (fAffineTailDirect u q (c0 :: rest) [1] u [])) fun acc =>
      kForceNat (q ^ rest.length) fun qPow =>
      kForceListCPS (bDivListInt 1 qPow acc) fun outZ =>
      kForceNat (Nat.add eps L) fun eOut => (outZ, eOut)

def fApplyAff (ctx : FAffCtx) (cs : List Int) (eps : Nat) : List Int × Nat :=
  match cs with
  | [] => ([], eps)
  | c0 :: rest =>
      let L := Nat.add rest.length 1
      if Nat.ble L ctx.nMax then
        match bScaleQPowers ctx.q (c0 :: rest) with
        | (qPow, scaledCs) =>
            let acc := fLinCombPacked ctx.okCols ctx.bBits ctx.lim L scaledCs ctx.pCols ctx.rawCols
            kForceListCPS (bDivListInt 1 qPow acc) fun outZ =>
            kForceNat (Nat.add eps L) fun eOut => (outZ, eOut)
      else
        fAffineTubeDirect ctx.pB ctx.pA ctx.q (c0 :: rest) eps

structure FRectPM where
  nCols   : Nat
  nRows   : Nat
  eJ      : Nat
  l1J     : Nat
  okCols  : Bool
  pCols   : List (Nat × Nat × Nat × Nat)
  rawCols : List (List Int)
  es      : List Nat

def fBuildColsRec (shInt : Int) (padSh nRows : Nat) :
    Nat → Nat → List Int → Nat → List Int → Nat → List Int → Nat →
      List (List Int) → List Nat → List (List Int) × List Nat
  | 0, _, _, _, _, _, _, _, accCols, accEs => (accCols.reverse, accEs.reverse)
  | fuel + 1, k, col0, e0, p2, ep2, p1, ep1, accCols, accEs =>
      let k1 := Nat.add k 1
      let k3 := Nat.add k 3
      let ti := bPolyIntZ (Int.ofNat (Nat.mul 2 k3)) 1 p1
      let ri := Nat.add (Nat.mul (Nat.mul 4 k3) ep1) (Nat.mul 3 p1.length)
      let sgn : Int := if Nat.beq (Nat.mod (Nat.add k 2) 2) 0 then 2 else -2
      let ta := bDivListInt (Int.ofNat k3) k1 p2
      let tb := bDivListInt sgn k1 col0
      kForceListCPS (bChebAdd (bChebAdd ta tb) ti) fun cur =>
      let ecur := Nat.add
        (Nat.add (Nat.add (bCeilDiv (Nat.mul k3 ep2) k1) p2.length)
                 (Nat.add (bCeilDiv (Nat.mul 2 e0) k1) col0.length))
        ri
      kForceNat ecur fun ec =>
      kForceListCPS (bDivListIntAux 1 shInt (bPadTake nRows cur) []) fun cLo =>
      kForceNat (bShiftDownErr ec padSh cur cLo) fun eLo =>
        fBuildColsRec shInt padSh nRows fuel k1 col0 e0 p1 ep1 cur ec (cLo :: accCols) (eLo :: accEs)

def fBuildRectMat (j88 : List Int) (nCols nRows padSh : Nat) : List (List Int) × List Nat :=
  kForceNat (bFastPow2 padSh) fun shNat =>
    let shInt := Int.ofNat shNat
    kForceListCPS (bChebScale shInt j88) fun jPad =>
    kForceListCPS (bPolyIntZ 66 125 jPad) fun col0 =>
    kForceNat (Nat.mul 3 jPad.length) fun e0 =>
    let t1 := bPolyIntZ 1 1 col0
    let r1 := Nat.add (Nat.mul 2 e0) (Nat.mul 3 col0.length)
    kForceListCPS (bChebAdd (bChebScale (-1) col0) t1) fun col1 =>
    kForceNat (Nat.add e0 r1) fun e1 =>
    let t2 := bPolyIntZ 4 1 col1
    let r2 := Nat.add (Nat.mul 8 e1) (Nat.mul 3 col1.length)
    kForceListCPS (bChebAdd col0 t2) fun col2 =>
    kForceNat (Nat.add e0 r2) fun e2 =>
    kForceListCPS (bDivListIntAux 1 shInt (bPadTake nRows col0) []) fun c0Lo =>
    kForceListCPS (bDivListIntAux 1 shInt (bPadTake nRows col1) []) fun c1Lo =>
    kForceListCPS (bDivListIntAux 1 shInt (bPadTake nRows col2) []) fun c2Lo =>
    kForceNat (bShiftDownErr e0 padSh col0 c0Lo) fun e0Lo =>
    kForceNat (bShiftDownErr e1 padSh col1 c1Lo) fun e1Lo =>
    kForceNat (bShiftDownErr e2 padSh col2 c2Lo) fun e2Lo =>
    match fBuildColsRec shInt padSh nRows (Nat.sub nCols 3) 0 col0 e0 col1 e1 col2 e2
        [c2Lo, c1Lo, c0Lo] [e2Lo, e1Lo, e0Lo] with
    | (cols, es) => (listTakeNat nCols cols, listTakeNat nCols es)

def fMkRectPM (bBits limConv nCols nRows padSh : Nat) (tJ : List Int × Nat) : FRectPM :=
  match fTubeTrunc nCols tJ with
  | (j88, eJ) =>
      kForceNat (bCeilDiv (Nat.mul 132 (Nat.add (bChebL1 j88) eJ)) 125) fun l1J =>
      match fBuildRectMat j88 nCols nRows padSh with
      | (cols, es) =>
          kForceNatListCPS es fun es' =>
          match fPackColsAux bBits limConv cols true [] with
          | (ok, pCols) =>
              { nCols := cols.length, nRows := nRows, eJ := eJ, l1J := l1J,
                okCols := ok, pCols := pCols,
                rawCols := if ok then [] else cols, es := es' }

def fAccumPMPairs :
    List (FRectPM × (List Int × Nat)) → Bool → Nat → Nat → Nat → Nat → Nat → Nat →
      List (List Int × List (List Int)) →
      Bool × Nat × Nat × Nat × Nat × Nat × Nat × List (List Int × List (List Int))
  | [], ok, accP, accN, sP, sN, ePert, eComb, rawAcc =>
      (ok, accP, accN, sP, sN, ePert, eComb, rawAcc.reverse)
  | (pm, (cPFull, ePFull)) :: rest, ok, accP, accN, sP, sN, ePert, eComb, rawAcc =>
      let cP := listTakeNat pm.nCols cPFull
      let eP := bShiftDownErr ePFull 0 cPFull cP
      let l1cP := bChebL1 cP
      if Nat.beq l1cP 0 && Nat.beq eP 0 then
        fAccumPMPairs rest ok accP accN sP sN ePert eComb rawAcc
      else
        let supP := Nat.add l1cP eP
        let p88 := bFastPow2 88
        let errJ := bCeilDiv (Nat.mul (Nat.mul 132 pm.eJ) supP) (Nat.mul 125 p88)
        let l1Jp := Nat.add pm.l1J (bCeilDiv (Nat.mul 132 pm.eJ) 125)
        let errPt := bCeilDiv (Nat.mul eP l1Jp) p88
        let ec1 := bLinCombErr cP pm.es
        match fAccumPacked cP pm.pCols accP accN sP sN with
        | (accP', accN', sP', sN') =>
            kForceNat (Nat.add ePert (Nat.add errJ errPt)) fun ePert' =>
            kForceNat (Nat.add eComb ec1) fun eComb' =>
              let rawAcc' := if ok && pm.okCols then rawAcc else (cP, pm.rawCols) :: rawAcc
              fAccumPMPairs rest (ok && pm.okCols) accP' accN' sP' sN' ePert' eComb' rawAcc'

def fApplyPMSum (mult2a bBits limConv nRowsPM nOut : Nat)
    (pairs : List (FRectPM × (List Int × Nat))) : List Int × Nat :=
  match fAccumPMPairs pairs true 0 0 0 0 0 0 [] with
  | (okAll, accP, accN, sAccP, sAccN, ePert, eComb, rawPairs) =>
      let combHi :=
        if okAll && Nat.blt sAccP limConv && Nat.blt sAccN limConv then
          kUnpackSub1D bBits nRowsPM accP accN []
        else
          kForceListCPS (bPadTake nRowsPM (bRawSumPairs rawPairs [])) fun r => r
      let p88 := bFastPow2 88
      kForceListCPS (bDivListInt 1 p88 (listTakeNat nOut combHi)) fun cLo =>
      kForceNat (Nat.add ePert (bShiftDownErr eComb 88 combHi cLo)) fun eOut1 =>
      if Nat.beq mult2a 2 then
        fTubeScale 2 (cLo, eOut1)
      else
        (cLo, eOut1)

/-! ### Fast 2D Matrix & Half-Sum Context -/

def fTube2DAdd (A B : List (List Int) × Nat) : List (List Int) × Nat :=
  match A, B with
  | (MA, eA), (MB, eB) =>
      kForceMatCPS (bMat2DAdd MA MB) fun M =>
      kForceNat (Nat.add eA eB) fun e => (M, e)

def fTube2DScaleDiv (num : Int) (den : Nat) (T : List (List Int) × Nat) : List (List Int) × Nat :=
  kForceTube2DCPS (bTube2DScaleDiv num den T) fun r => r

def fTube2DOuterRect (nRows nCols : Nat) (txIn tyIn : List Int × Nat) : List (List Int) × Nat :=
  kForceTube2DCPS (bTube2DOuterRect nRows nCols txIn tyIn) fun r => r

def fTube2DOuter (n : Nat) (txIn tyIn : List Int × Nat) : List (List Int) × Nat :=
  fTube2DOuterRect n n txIn tyIn

def fMat2DMul2YAux : List (List Int) → List (List Int) → List (List Int)
  | [], acc => acc.reverse
  | r :: rs, acc =>
      kForceListCPS (fChebMul [0, 1] r) fun mr => fMat2DMul2YAux rs (mr :: acc)

def fMat2DMul2XPlusY (M : List (List Int)) : List (List Int) :=
  kForceMatCPS (bMat2DAdd (bMat2DMul2XAux 0 M []) (fMat2DMul2YAux M [])) fun r => r

def fBuildHSBasisAux :
    Nat → List (List Int) → List (List Int) → List (List (List Int)) → List (List (List Int))
  | 0, _, _, acc => acc.reverse
  | k + 1, tk, tk1, acc =>
      kForceMatCPS (bMat2DAdd (fMat2DMul2XPlusY tk1) (bMat2DScaleAux (-4) tk [])) fun tk2 =>
        fBuildHSBasisAux k tk1 tk2 (tk2 :: acc)

def fBuildHSBasis (nMax : Nat) : List (List (List Int)) :=
  if Nat.beq nMax 0 then []
  else if Nat.beq nMax 1 then [[[1]]]
  else
    let t0 : List (List Int) := [[1]]
    let t1 : List (List Int) := [[0, 1], [1]]
    fBuildHSBasisAux (Nat.sub nMax 2) t0 t1 [t1, t0]

structure FHalfSumCtx where
  nMax  : Nat
  bBits : Nat
  lim   : Nat
  rows  : List (Bool × List (Nat × Nat × Nat × Nat) × List (List Int))

def fMkHalfSumRows (bBits lim nMax : Nat) (basis : List (List (List Int))) :
    Nat → List (Bool × List (Nat × Nat × Nat × Nat) × List (List Int)) →
      List (Bool × List (Nat × Nat × Nat × Nat) × List (List Int))
  | 0, acc => acc.reverse
  | rem + 1, acc =>
      let rowIdx := Nat.sub nMax (Nat.add rem 1)
      let colsForRow := bCollectHSRowCols rowIdx (listDropNat rowIdx basis) []
      match fPackColsAux bBits lim colsForRow true [] with
      | (ok, pCols) =>
          let raw := if ok then [] else colsForRow
          fMkHalfSumRows bBits lim nMax basis rem ((ok, pCols, raw) :: acc)

def fMkHalfSumCtx (bBits nMax : Nat) : FHalfSumCtx :=
  kForceNat (bFastPow2 bBits) fun lim =>
    let basis := fBuildHSBasis nMax
    let rows := fMkHalfSumRows bBits lim nMax basis nMax []
    { nMax := nMax, bBits := bBits, lim := lim, rows := rows }

def fEvalHSRows (ctx : FHalfSumCtx) (L rKeep cKeep scNat : Nat) (scInt : Int) (scaledCs : List Int) :
    Nat → List (Bool × List (Nat × Nat × Nat × Nat) × List (List Int)) →
      List (List Int) → Nat → List (List Int) × Nat
  | _, [], accM, remL1 =>
      let padRows := bMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
      (accM.reverse ++ padRows, remL1)
  | i, (okRow, pColsRow, rawRow) :: restRows, accM, remL1 =>
      if Nat.ble L i then
        let padRows := bMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
        (accM.reverse ++ padRows, remL1)
      else
        let csTail := listDropNat i scaledCs
        let rowLen := Nat.sub L i
        let rowHi := fLinCombPacked okRow ctx.bBits ctx.lim rowLen csTail pColsRow rawRow
        if Nat.blt i rKeep then
          kForceListCPS (bPadTake cKeep (bDivListInt 1 scNat (listTakeNat cKeep rowHi))) fun rowLo =>
          let diff := bChebSub rowHi (bChebScale scInt rowLo)
          kForceNat (Nat.add remL1 (bChebL1 diff)) fun remL1' =>
            fEvalHSRows ctx L rKeep cKeep scNat scInt scaledCs (Nat.add i 1) restRows
              (rowLo :: accM) remL1'
        else
          kForceNat (Nat.add remL1 (bChebL1 rowHi)) fun remL1' =>
            fEvalHSRows ctx L rKeep cKeep scNat scInt scaledCs (Nat.add i 1) restRows
              accM remL1'

def fApplyHalfSum2D (ctx : FHalfSumCtx) (nInMax rKeep cKeep : Nat) (t2aIn : List Int × Nat) :
    List (List Int) × Nat :=
  match fTubeTrunc nInMax t2aIn with
  | ([], eps) => (bMat2DZero rKeep cKeep, eps)
  | (c0 :: rest, eps) =>
      let L := Nat.add rest.length 1
      let sh := rest.length
      kForceNat (bFastPow2 sh) fun scNat =>
        let scInt := Int.ofNat scNat
        if Nat.ble L ctx.nMax then
          let scaledCs := bScale2PowersAux sh (c0 :: rest) []
          match fEvalHSRows ctx L rKeep cKeep scNat scInt scaledCs 0 ctx.rows [] 0 with
          | (MOut, remL1) =>
              kForceMatCPS MOut fun MOut' =>
              kForceNat (Nat.add eps (bCeilDiv remL1 scNat)) fun eOut => (MOut', eOut)
        else
          let MHi := bHalfSumTailDirect (c0 :: rest) [[1]] [[0, 1], [1]] []
          match bTruncHalfSumDirect rKeep cKeep scNat scInt 0 MHi [] 0 with
          | (MOut, remL1) =>
              kForceMatCPS MOut fun MOut' =>
              kForceNat (Nat.add eps (bCeilDiv remL1 scNat)) fun eOut => (MOut', eOut)

def fRestrictYRows (ctx : FAffCtx) (rKeep cKeep : Nat) :
    Nat → List (List Int) → List (List Int) → Nat → List (List Int) × Nat
  | _, [], accM, eAdd =>
      let padRows := bMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
      (accM.reverse ++ padRows, eAdd)
  | i, row :: rs, accM, eAdd =>
      if Nat.blt i rKeep then
        match fApplyAff ctx row 0 with
        | (rAff, eAff) =>
            match fTubeTrunc cKeep (rAff, eAff) with
            | (rTr, eTr) =>
                kForceListCPS (bPadTake cKeep rTr) fun rRow =>
                kForceNat (Nat.add eAdd eTr) fun eAdd' =>
                  fRestrictYRows ctx rKeep cKeep (Nat.add i 1) rs (rRow :: accM) eAdd'
      else
        kForceNat (Nat.add eAdd (bChebL1 row)) fun eAdd' =>
          fRestrictYRows ctx rKeep cKeep (Nat.add i 1) rs accM eAdd'

def fRestrictYRect (ctx : FAffCtx) (rKeep cKeep : Nat) (T : List (List Int) × Nat) :
    List (List Int) × Nat :=
  match T with
  | (M, eps) =>
      match fRestrictYRows ctx rKeep cKeep 0 M [] 0 with
      | (MOut, eAdd) =>
          kForceMatCPS MOut fun MOut' =>
          kForceNat (Nat.add eps eAdd) fun eOut => (MOut', eOut)

def fRestrictXRect (ctx : FAffCtx) (rIn cIn rKeep cKeep : Nat) (T : List (List Int) × Nat) :
    List (List Int) × Nat :=
  match T with
  | (M, eps) =>
      kForceMatCPS (bMat2DTranspose rIn cIn M) fun Mt =>
      match fRestrictYRect ctx cKeep rKeep (Mt, eps) with
      | (Mr, er) =>
          kForceMatCPS (bMat2DTranspose cKeep rKeep Mr) fun MOut => (MOut, er)

def fPeelMatListCols :
    List (FRectPM × List (List Int)) →
      List (FRectPM × (List Int × Nat)) → List (FRectPM × List (List Int)) →
      List (FRectPM × (List Int × Nat)) × List (FRectPM × List (List Int))
  | [], accPairs, accRem => (accPairs.reverse, accRem.reverse)
  | (pm, Mt) :: rest, accPairs, accRem =>
      match Mt with
      | [] => fPeelMatListCols rest accPairs ((pm, []) :: accRem)
      | col :: cols => fPeelMatListCols rest ((pm, (col, 0)) :: accPairs) ((pm, cols) :: accRem)

def fConvColsLoop (bBits limConv nRowsPM nRowsOut : Nat) :
    Nat → List (FRectPM × List (List Int)) → List (List Int) → Nat → List (List Int) × Nat
  | 0, _, accCols, eAcc => (accCols.reverse, eAcc)
  | rem + 1, pmMts, accCols, eAcc =>
      match fPeelMatListCols pmMts [] [] with
      | (pairs, nextPmMts) =>
          match fApplyPMSum 1 bBits limConv nRowsPM nRowsOut pairs with
          | (cCol, eCol) =>
              kForceListCPS (bPadTake nRowsOut cCol) fun cCol' =>
              kForceNat (Nat.add eAcc eCol) fun eAcc' =>
                fConvColsLoop bBits limConv nRowsPM nRowsOut rem nextPmMts
                  (cCol' :: accCols) eAcc'

def fPrepConvCols :
    Nat → Nat → List (FRectPM × (List (List Int) × Nat)) →
      Nat → List (FRectPM × List (List Int)) → Nat × List (FRectPM × List (List Int))
  | _, _, [], eBase, acc => (eBase, acc.reverse)
  | nRowsIn, nCols2D, (pm, (M, eM)) :: rest, eBase, acc =>
      let eTerm := bCeilDiv (Nat.mul (Nat.add pm.l1J (bCeilDiv (Nat.mul 132 pm.eJ) 125)) eM)
                            (bFastPow2 88)
      kForceMatCPS (bMat2DTranspose nRowsIn nCols2D M) fun Mt =>
      kForceNat (Nat.add eBase eTerm) fun eBase' =>
        fPrepConvCols nRowsIn nCols2D rest eBase' ((pm, Mt) :: acc)

def fApplyConvColsSum (bBits limConv nRowsPM nRowsIn nCols2D nRowsOut : Nat)
    (items : List (FRectPM × (List (List Int) × Nat))) : List (List Int) × Nat :=
  match fPrepConvCols nRowsIn nCols2D items 0 [] with
  | (eBase, pmMts) =>
      match fConvColsLoop bBits limConv nRowsPM nRowsOut nCols2D pmMts [] eBase with
      | (outCols, eTot) =>
          kForceMatCPS (bMat2DTranspose nCols2D nRowsOut outCols) fun MOut => (MOut, eTot)

def fPrepConvRows (nRows2D nColsIn : Nat) :
    List (FRectPM × (List (List Int) × Nat)) → List (FRectPM × (List (List Int) × Nat)) →
      List (FRectPM × (List (List Int) × Nat))
  | [], acc => acc.reverse
  | (pm, (M, eM)) :: rest, acc =>
      kForceMatCPS (bMat2DTranspose nRows2D nColsIn M) fun Mt =>
        fPrepConvRows nRows2D nColsIn rest ((pm, (Mt, eM)) :: acc)

def fApplyConvRowsSum (bBits limConv nRowsPM nRows2D nColsIn nColsOut : Nat)
    (items : List (FRectPM × (List (List Int) × Nat))) : List (List Int) × Nat :=
  let itemsT := fPrepConvRows nRows2D nColsIn items []
  match fApplyConvColsSum bBits limConv nRowsPM nColsIn nRows2D nColsOut itemsT with
  | (MtOut, eOut) =>
      kForceMatCPS (bMat2DTranspose nColsOut nRows2D MtOut) fun MOut => (MOut, eOut)

/-! ## Section 4: 7-Stage Zero-Cache `fBuildK2OneDir` Decomposition & Equality Bridges -/

def fHalfSumTailDirect : List Int → List (List Int) → List (List Int) → List (List Int) → List (List Int)
  | [], _, _, acc => acc
  | c :: cs, tk, tk1, acc =>
      let sc := c * Int.ofNat (bFastPow2 cs.length)
      let accRaw := if c == 0 then acc else bMat2DAdd acc (bMat2DScaleAux sc tk [])
      kForceMatCPS accRaw fun acc' =>
      match cs with
      | [] => acc'
      | _ :: _ =>
          kForceMatCPS (bMat2DAdd (fMat2DMul2XPlusY tk1) (bMat2DScaleAux (-4) tk [])) fun tk2 =>
            fHalfSumTailDirect cs tk1 tk2 acc'

def fApplyHalfSumDirect (nInMax rKeep cKeep : Nat) (t2aIn : List Int × Nat) :
    List (List Int) × Nat :=
  match fTubeTrunc nInMax t2aIn with
  | ([], eps) => (bMat2DZero rKeep cKeep, eps)
  | (c0 :: rest, eps) =>
      let sh := rest.length
      kForceNat (bFastPow2 sh) fun scNat =>
        let scInt := Int.ofNat scNat
        let MHi := fHalfSumTailDirect (c0 :: rest) [[1]] [[0, 1], [1]] []
        match bTruncHalfSumDirect rKeep cKeep scNat scInt 0 MHi [] 0 with
        | (MOut, remL1) =>
            kForceMatCPS MOut fun MOut' =>
            kForceNat (Nat.add eps (bCeilDiv remL1 scNat)) fun eOut => (MOut', eOut)

def fUvs44ToT88Aux (sh44 : Int) :
    List (List Int × List Int) → List ((List Int × Nat) × (List Int × Nat)) →
      List ((List Int × Nat) × (List Int × Nat))
  | [], acc => acc.reverse
  | (u, v) :: rest, acc =>
      kForceListCPS (bChebScale sh44 u) fun u' =>
      kForceListCPS (bChebScale sh44 v) fun v' =>
        fUvs44ToT88Aux sh44 rest (((u', 0), (v', 0)) :: acc)

def fUvs44ToT88 (uvs : List (List Int × List Int)) :
    List ((List Int × Nat) × (List Int × Nat)) :=
  fUvs44ToT88Aux (Int.ofNat (bFastPow2 44)) uvs []

def fSplitC2AAux (aff2aToA : FAffCtx) :
    List ((List Int × Nat) × (List Int × Nat)) →
      List (List Int × Nat) → List (List Int × Nat) → List (List Int × Nat) →
      List (List Int × Nat) × List (List Int × Nat) × List (List Int × Nat)
  | [], accU, accV2a, accVa => (accU.reverse, accV2a.reverse, accVa.reverse)
  | (tu, tv) :: rest, accU, accV2a, accVa =>
      kForceTube1DCPS (fTubeTrunc 72 tu) fun u72 =>
      kForceTube1DCPS (fTubeTrunc 128 tv) fun v128 =>
      kForceTube1DCPS (fTubeTrunc 96 (fApplyAff aff2aToA tv.1 tv.2)) fun va96 =>
        fSplitC2AAux aff2aToA rest (u72 :: accU) (v128 :: accV2a) (va96 :: accVa)

def fBuildPMList (bBits limConv nCols nRows padSh : Nat) :
    List (List Int × Nat) → List FRectPM → List FRectPM
  | [], acc => acc.reverse
  | tJ :: rest, acc =>
      fBuildPMList bBits limConv nCols nRows padSh rest
        (fMkRectPM bBits limConv nCols nRows padSh tJ :: acc)

def fRestrictList (ctx : FAffCtx) (nKeep : Nat) :
    List (List Int × Nat) → List (List Int × Nat) → List (List Int × Nat)
  | [], acc => acc.reverse
  | (cs, e) :: rest, acc =>
      kForceTube1DCPS (fTubeTrunc nKeep (fApplyAff ctx cs e)) fun t =>
        fRestrictList ctx nKeep rest (t :: acc)

def fZipPMs : List FRectPM → List (List (List Int) × Nat) →
    List (FRectPM × (List (List Int) × Nat)) → List (FRectPM × (List (List Int) × Nat))
  | [], _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | pm :: pms, T :: Ts, acc => fZipPMs pms Ts ((pm, T) :: acc)

def fZipPM1D : List FRectPM → List (List Int × Nat) →
    List (FRectPM × (List Int × Nat)) → List (FRectPM × (List Int × Nat))
  | [], _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | pm :: pms, t :: ts, acc => fZipPM1D pms ts ((pm, t) :: acc)

def fMulMatColsByLin (ttA : List Int × Nat) :
    List (List Int) → List (List Int) → Nat → List (List Int) × Nat
  | [], accCols, eAcc => (accCols.reverse, eAcc)
  | col :: cols, accCols, eAcc =>
      if Nat.beq (bChebL1 col) 0 then
        fMulMatColsByLin ttA cols (bMkZeroRow 96 [] :: accCols) eAcc
      else
        match fTubeMul88 96 ttA (col, 0) with
        | (tc, etc) =>
            kForceListCPS (bPadTake 96 tc) fun tc' =>
            kForceNat (Nat.add eAcc etc) fun eAcc' =>
              fMulMatColsByLin ttA cols (tc' :: accCols) eAcc'

def fL2D1OuterLoop (intCmNum : Int) (trCm : List Int × Nat)
    (uEp vEpA : List (List Int × Nat)) :
    List (List Int × Nat) → List (List (List Int) × Nat) → List (List Int × Nat) →
      List (List (List Int) × Nat) × List (List Int × Nat)
  | [], accT2d, accGII => (accT2d.reverse, accGII.reverse)
  | ubpK :: rest, accT2d, accGII =>
      match kFoldl2_2D (fun (gT2d, gIIMat) (uepL, vepLA) =>
        let prod := fTubeMul88 72 ubpK uepL
        let pr0  := fPolyIntTube intCmNum 125 prod
        let pr1  := fPolyIntTube intCmNum 125 (fTubeMul88 72 trCm prod)
        let pr0End := bTubeEvalAtEnd pr0
        let pr1End := bTubeEvalAtEnd pr1
        let myI  := fTubeAdd pr1 (fTubeMul88 56 trCm (fTubeSub pr0End pr0))
        let gII1 := fTubeAdd (gIIMat.1.getD 0 [], gIIMat.2) (fTubeMul88 96 pr1End vepLA)
        (fTube2DAdd gT2d (fTube2DOuterRect 96 56 vepLA myI), ([gII1.1], gII1.2)))
        ((bMat2DZero 96 56, 0), ([[]], 0)) (uEp.zip vEpA) with
      | (gT2d, (gIIRows, eGII)) =>
          fL2D1OuterLoop intCmNum trCm uEp vEpA rest
            (gT2d :: accT2d) ((gIIRows.getD 0 [], eGII) :: accGII)

/-- Stage A: Line 1 (`cXyBase0`, `cQyBase0` on `[0, α49]^2`, `80 × 80`). Uses direct half-sum (no 128-table!). -/
def fStageA (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB : Nat)
    (sbAaUvs sBAaUvs : List (List Int × List Int))
    (eLz epLz : List Int) (seAaUvs sepAaUvs : List (List Int × List Int)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let pBLa  : Int := if isCL then -19 else -15
  let qLa   : Nat := if isCL then 30 else 26
  let pBL2a : Int := if isCL then -4 else -2
  let qL2a  : Nat := if isCL then 15 else 13
  kForceNat (bFastPow2 224) fun limConv =>
  let tbA  := fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa bLz 0)
  let teA  := if sameBE then tbA else fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa eLz 0)
  let tbpA := fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa bpLz 0)
  let tepA := if sameBE then tbpA else fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa epLz 0)
  let tBA  := fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa bIntLz eBB)
  let t1A  : List Int × Nat := ([Int.ofNat (bFastPow2 88)], 0)
  let ttA  := bMkLinT 132 125
  let tt2a := bMkLinT 264 125
  let sbAa  := fUvs44ToT88 sbAaUvs
  let sBAa  := fUvs44ToT88 sBAaUvs
  let seAa  := if sameBE then sbAa else fUvs44ToT88 seAaUvs
  -- Note: when sameBE = true, sepAaUvs == sbpAaUvs is passed directly! Let's use fUvs44ToT88 sepAaUvs unconditionally:
  let sepAa' := fUvs44ToT88 sepAaUvs
  let pmTeA    := fMkRectPM 224 limConv 96 96 720 teA
  let pmNegTep := fMkRectPM 224 limConv 96 96 720 (fTubeScale (-1) tepA)
  let pmTBA    := fMkRectPM 224 limConv 96 96 720 tBA
  let pm2Te    := fMkRectPM 224 limConv 96 96 720 (fTubeScale 2 teA)
  let cL1Q  := fApplyPMSum 1 224 limConv 96 80 [(pm2Te, tbA), (pmNegTep, tBA)]
  let qyL1a := fTube2DScaleDiv 1 4 (fTube2DOuter 80 cL1Q t1A)
  let qyL1b := fTube2DScaleDiv 1 2 (kFoldl2D (fun acc (tu, tv) =>
    let tuT := fTubeTrunc 96 tu
    let tvT := fTubeTrunc 96 tv
    fTube2DAdd acc (fTube2DOuter 80 tuT (fPolyIntTube 66 125 (fTubeMul88 96 tvT tbA))))
    (bTube2DZero 80 80) seAa)
  match kFoldl2_2D (fun (accXy, accQy) (tu, tv) =>
    let tuT := fTubeTrunc 96 tu
    let tvT := fTubeTrunc 96 tv
    let cx := fApplyPMSum 1 224 limConv 96 80 [(pmTeA, tuT), (pmNegTep, fTubeMul88 96 ttA tuT)]
    let cy := fApplyPMSum 1 224 limConv 96 80 [(pmTeA, tvT), (pmNegTep, fTubeMul88 96 ttA tvT)]
    let xy1 := fTube2DAdd (fTube2DAdd accXy (fTube2DOuter 80 cx tvT)) (fTube2DOuter 80 tuT cy)
    let qy1 := fTube2DAdd accQy (fTube2DOuter 80 tuT (fPolyIntTube 66 125 (fTubeMul88 96 teA tvT)))
    (xy1, qy1)) (bTube2DZero 80 80, bTube2DZero 80 80) sbAa with
  | (accXy2, accQy2b) =>
  let xyL1c := fTube2DScaleDiv 1 2 accXy2
  let qyL1c := fTube2DScaleDiv 1 2 accQy2b
  let tep2a := fTubeTrunc 128 (fAffineTubeDirect pBL2a 11 qL2a epLz 0)
  let tb2a  := fTubeTrunc 128 (fAffineTubeDirect pBL2a 11 qL2a bLz 0)
  let pmTep2a := fMkRectPM 224 limConv 128 128 900 tep2a
  let csL1  := fApplyPMSum 2 224 limConv 128 128 [(pmTep2a, fTubeMul88 128 tt2a tb2a)]
  let xyL1d := fTube2DScaleDiv 1 2 (fApplyHalfSumDirect 128 80 80 csL1)
  let qy4Init := kFoldl2D (fun acc (tu, tv) =>
    let tuT := fTubeTrunc 96 tu
    let tvT := fTubeTrunc 96 tv
    fTube2DAdd acc (fTube2DOuter 80 tuT (fPolyIntTube 66 125 (fTubeMul88 96 tepA tvT))))
    (bTube2DZero 80 80) sBAa
  match kFoldl2_2D (fun (accXy, accQy) (tu, tv) =>
    let tuT := fTubeTrunc 96 tu
    let tvT := fTubeTrunc 96 tv
    let cx := fApplyPMSum 1 224 limConv 96 80 [(pmTBA, tuT)]
    let cy := fApplyPMSum 1 224 limConv 96 80 [(pmTBA, tvT)]
    let xy1 := fTube2DAdd (fTube2DAdd accXy (fTube2DOuter 80 cx tvT)) (fTube2DOuter 80 tuT cy)
    let qy1 := fTube2DAdd accQy (fTube2DOuter 80 tuT (fPolyIntTube 66 125 (fTubeMul88 96 tvT tBA)))
    (xy1, qy1)) (bTube2DZero 80 80, qy4Init) sepAa' with
  | (accXy4, accQy4) =>
  let xyL1e := fTube2DScaleDiv 1 4 accXy4
  let qyL1e := fTube2DScaleDiv 1 4 accQy4
  (fTube2DAdd (fTube2DAdd xyL1c xyL1d) xyL1e,
   fTube2DAdd (fTube2DAdd qyL1a qyL1b) (fTube2DAdd qyL1c qyL1e))

/-- Stage B: Line 4 Part 1 (`xyL4Ten + 1/2 accL4Cx + 1/2 accL4Cy` added onto `cXyBase0`). -/
def fStageB (isCL sameBE : Bool)
    (sbC2aUvs sbpC2aUvs seC2aUvs sepC2aUvs : List (List Int × List Int))
    (cXyBase0 : List (List Int) × Nat) : List (List Int) × Nat :=
  let intCmNum : Int := if isCL then 48 else 24
  kForceNat (bFastPow2 224) fun limConv =>
  let aff2aToA := fMkAffCtx 576 141 (-1) 1 2
  let sbC2a  := fUvs44ToT88 sbC2aUvs
  let sbpC2a := fUvs44ToT88 sbpC2aUvs
  match fSplitC2AAux aff2aToA sbC2a [] [] [], fSplitC2AAux aff2aToA sbpC2a [] [] [] with
  | (uB, vB2a, vBA), (uBp, vBp2a, _vBpA) =>
  match (if sameBE then (uB, vB2a, vBA) else fSplitC2AAux aff2aToA (fUvs44ToT88 seC2aUvs) [] [] []),
        (if sameBE then (uBp, vBp2a, []) else fSplitC2AAux aff2aToA (fUvs44ToT88 sepC2aUvs) [] [] []) with
  | (uE, _vE2a, vEA), (uEp, vEp2a, _vEpA) =>
  let pmVEA := fBuildPMList 224 limConv 96 96 720 vEA []
  let pmVBA := if sameBE then pmVEA else fBuildPMList 224 limConv 96 96 720 vBA []
  let xyL4Ten := kFoldl2D (fun acc (ubL, vbLA) =>
    let w1A := kFoldl1D (fun wAcc (ueK, veKA) =>
      let iv := bTubeEvalAtEnd (fPolyIntTube intCmNum 125 (fTubeMul88 72 ueK ubL))
      fTubeAdd wAcc (fTubeMul88 96 iv veKA)) ([], 0) (uE.zip vEA)
    fTube2DAdd acc (fTube2DOuter 80 w1A vbLA)) (bTube2DZero 80 80) (uB.zip vBA)
  let t2dCx := kMap2D (fun ueK =>
    let w2_2a := kFoldl1D (fun wAcc (ubpL, vbpL2a) =>
      let iv := bTubeEvalAtEnd (fPolyIntTube intCmNum 125 (fTubeMul88 72 ueK ubpL))
      fTubeAdd wAcc (fTubeMul88 128 iv vbpL2a)) ([], 0) (uBp.zip vBp2a)
    fApplyHalfSumDirect 128 96 80 w2_2a) uE []
  let accL4Cx := fApplyConvColsSum 224 limConv 96 96 80 80 (fZipPMs pmVEA t2dCx [])
  let accL4Cy :=
    if sameBE then
      kForceTube2DCPS (bMat2DTranspose 80 80 accL4Cx.1, accL4Cx.2) fun r => r
    else
      let t2dCy := kMap2D (fun ubK =>
        let w2_2a := kFoldl1D (fun wAcc (uepL, vepL2a) =>
          let iv := bTubeEvalAtEnd (fPolyIntTube intCmNum 125 (fTubeMul88 72 ubK uepL))
          fTubeAdd wAcc (fTubeMul88 128 iv vepL2a)) ([], 0) (uEp.zip vEp2a)
        fApplyHalfSumDirect 128 80 96 w2_2a) uB []
      fApplyConvRowsSum 224 limConv 96 80 96 80 (fZipPMs pmVBA t2dCy [])
  fTube2DAdd cXyBase0
    (fTube2DAdd (fTube2DAdd xyL4Ten (fTube2DScaleDiv 1 2 accL4Cx))
                (fTube2DScaleDiv 1 2 accL4Cy))

/-- Shared lightweight setup for Stage C (`vBp2a`, `vBpA`, `w2ListBp`; zero `FRectPM` allocation). -/
def fBuildW2ListBp (isCL sameBE : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    List (List Int × Nat) × List (List Int × Nat) × List (List Int × Nat) :=
  let intCmNum : Int := if isCL then 48 else 24
  let aff2aToA := fMkAffCtx 576 141 (-1) 1 2
  let sbpC2a := fUvs44ToT88 sbpC2aUvs
  match fSplitC2AAux aff2aToA sbpC2a [] [] [] with
  | (uBp, vBp2a, vBpA) =>
  match (if sameBE then (uBp, vBp2a, vBpA) else fSplitC2AAux aff2aToA (fUvs44ToT88 sepC2aUvs) [] [] []) with
  | (uEp, vEp2a, _vEpA) =>
  let w2ListBp := kMap1D (fun ubpK =>
    kFoldl1D (fun wAcc (uepL, vepL2a) =>
      let iv := bTubeEvalAtEnd (fPolyIntTube intCmNum 125 (fTubeMul88 72 ubpK uepL))
      fTubeAdd wAcc (fTubeMul88 128 iv vepL2a)) ([], 0) (uEp.zip vEp2a)) uBp []
  (vBp2a, vBpA, w2ListBp)

/-- Stage C1a: first 16 terms of `csL4Sum` (`16` `128 × 128` `FRectPM`s, `< 2.2 GiB` RSS). -/
def fStageC1a (isCL sameBE : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) : List Int × Nat :=
  kForceNat (bFastPow2 224) fun limConv =>
  let tt2a := bMkLinT 264 125
  match fBuildW2ListBp isCL sameBE sbpC2aUvs sepC2aUvs with
  | (vBp2a, _vBpA, w2ListBp) =>
  let vSub := listTakeNat 16 vBp2a
  let wSub := listTakeNat 16 w2ListBp
  let pmSub := fBuildPMList 224 limConv 128 128 900 vSub []
  let rhsSub := kMap1D (fun w2 => fTubeMul88 128 tt2a w2) wSub []
  fApplyPMSum 2 224 limConv 128 128 (fZipPM1D pmSub rhsSub [])

/-- Stage C1b: remaining terms (`drop 16`) of `csL4Sum` (`≤ 16` `128 × 128` `FRectPM`s, `< 2.2 GiB` RSS). -/
def fStageC1b (isCL sameBE : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) : List Int × Nat :=
  kForceNat (bFastPow2 224) fun limConv =>
  let tt2a := bMkLinT 264 125
  match fBuildW2ListBp isCL sameBE sbpC2aUvs sepC2aUvs with
  | (vBp2a, _vBpA, w2ListBp) =>
  let vSub := listDropNat 16 vBp2a
  let wSub := listDropNat 16 w2ListBp
  let pmSub := fBuildPMList 224 limConv 128 128 900 vSub []
  let rhsSub := kMap1D (fun w2 => fTubeMul88 128 tt2a w2) wSub []
  fApplyPMSum 2 224 limConv 128 128 (fZipPM1D pmSub rhsSub [])

/-- Stage C2: column-convolution `ctC` (`32` `96 × 96` `FRectPM`s, `< 1.0 GiB` RSS). -/
def fStageC2 (isCL sameBE : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) : List (List Int) × Nat :=
  kForceNat (bFastPow2 224) fun limConv =>
  let ttA := bMkLinT 132 125
  match fBuildW2ListBp isCL sameBE sbpC2aUvs sepC2aUvs with
  | (_vBp2a, vBpA, w2ListBp) =>
  let negVBpA   := kMap1D (fTubeScale (-1)) vBpA []
  let pmNegVBpA := fBuildPMList 224 limConv 96 96 720 negVBpA []
  let t2dCtCols := kMap2D (fun w2 =>
    match fApplyHalfSumDirect 128 96 80 w2 with
    | (mHs, eHs) =>
        let mHsT := bMat2DTranspose 96 80 mHs
        match fMulMatColsByLin ttA mHsT [] (bCeilDiv (Nat.mul 132 eHs) 125) with
        | (mcT, eCm) => (bMat2DTranspose 80 96 mcT, eCm)) w2ListBp []
  fApplyConvColsSum 224 limConv 96 96 80 80 (fZipPMs pmNegVBpA t2dCtCols [])

/-- Stage C3: row-convolution `ctR` + `HalfSum(csL4a + csL4b)` added onto `cXyBase1` (`< 1.0 GiB` RSS). -/
def fStageC3 (isCL sameBE : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (cXyBase1 : List (List Int) × Nat)
    (csL4a csL4b : List Int × Nat)
    (ctC : List (List Int) × Nat) : List (List Int) × Nat :=
  let ctR :=
    if sameBE then
      kForceTube2DCPS (bMat2DTranspose 80 80 ctC.1, ctC.2) fun r => r
    else
      kForceNat (bFastPow2 224) fun limConv =>
      let ttA := bMkLinT 132 125
      match fBuildW2ListBp isCL sameBE sbpC2aUvs sepC2aUvs with
      | (_vBp2a, vBpA, w2ListBp) =>
      let negVBpA   := kMap1D (fTubeScale (-1)) vBpA []
      let pmNegVBpA := fBuildPMList 224 limConv 96 96 720 negVBpA []
      let t2dCtRows := kMap2D (fun w2 =>
        match fApplyHalfSumDirect 128 80 96 w2 with
        | (mHs, eHs) =>
            match fMulMatColsByLin ttA mHs [] (bCeilDiv (Nat.mul 132 eHs) 125) with
            | (mrRows, eRm) => (mrRows, eRm)) w2ListBp []
      fApplyConvRowsSum 224 limConv 96 80 96 80 (fZipPMs pmNegVBpA t2dCtRows [])
  let csL4Sum := fTubeAdd csL4a csL4b
  let accL4Ct := fTube2DAdd (fTube2DAdd ctC ctR) (fApplyHalfSumDirect 128 80 80 csL4Sum)
  fTube2DAdd cXyBase1 (fTube2DScaleDiv 1 4 accL4Ct)

/-- Stage D: Line 2 Part 1 + Line 4 Part 2 + `80 × 80 → 56 × 56` Region I/II restriction. -/
def fStageD (isCL sameBE : Bool)
    (bLz bpLz : List Int) (sbpAaUvs : List (List Int × List Int))
    (eLz epLz : List Int) (sepAaUvs : List (List Int × List Int))
    (cXyBase cQyBase0 : List (List Int) × Nat) :
    (List (List Int) × Nat) × (List (List Int) × Nat) ×
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let pBLa  : Int := if isCL then -19 else -15
  let qLa   : Nat := if isCL then 30 else 26
  let pBAcm : Int := if isCL then -3 else -7
  let pAAcm : Int := if isCL then 8 else 4
  let pBAup : Int := if isCL then 8 else 4
  let pAAup : Int := if isCL then 3 else 7
  let cMaxNum : Nat := if isCL then 96 else 48
  kForceNat (bFastPow2 224) fun limConv =>
  let affAcm := fMkAffCtx 832 98 pBAcm pAAcm 11
  let affAup := fMkAffCtx 832 98 pBAup pAAup 11
  let tbA  := fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa bLz 0)
  let teA  := if sameBE then tbA else fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa eLz 0)
  let tbpA := fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa bpLz 0)
  let tepA := if sameBE then tbpA else fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa epLz 0)
  let ttA       := bMkLinT 132 125
  let tt2A      := fTubeMul88 8 ttA ttA
  let tcmConst  : List Int × Nat := ([Int.ofNat (Nat.div (Nat.mul cMaxNum (bFastPow2 88)) 125)], 1)
  let tcm2Const := fTubeMul88 4 tcmConst tcmConst
  let tHalfCm2  := fTubeDivNat 2 tcm2Const
  let tLiny     := fTubeSub (fTubeMul88 8 tcmConst ttA) tHalfCm2
  let teTA   := fTubeMul88 96 ttA teA
  let tbTA   := if sameBE then teTA else fTubeMul88 96 ttA tbA
  let tepTA  := fTubeMul88 96 ttA tepA
  let tepT2A := fTubeMul88 96 tt2A tepA
  let tbpTA  := if sameBE then tepTA else fTubeMul88 96 ttA tbpA
  let tbpT2A := if sameBE then tepT2A else fTubeMul88 96 tt2A tbpA
  let pmTeA    := fMkRectPM 224 limConv 96 96 720 teA
  let pmTbA    := if sameBE then pmTeA else fMkRectPM 224 limConv 96 96 720 tbA
  let pmTepA   := fMkRectPM 224 limConv 96 96 720 tepA
  let pmTbpA   := if sameBE then pmTepA else fMkRectPM 224 limConv 96 96 720 tbpA
  let pmTeTA   := fMkRectPM 224 limConv 96 96 720 teTA
  let pmTbTA   := if sameBE then pmTeTA else fMkRectPM 224 limConv 96 96 720 tbTA
  let pmTepTA  := fMkRectPM 224 limConv 96 96 720 tepTA
  let pmTepT2A := fMkRectPM 224 limConv 96 96 720 tepT2A
  let pmTbpTA  := if sameBE then pmTepTA else fMkRectPM 224 limConv 96 96 720 tbpTA
  let pmTbpT2A := if sameBE then pmTepT2A else fMkRectPM 224 limConv 96 96 720 tbpT2A
  let sbpAa := fUvs44ToT88 sbpAaUvs
  let sepAa := if sameBE then sbpAa else fUvs44ToT88 sepAaUvs
  let l2P1Step := fun (accI, accII) ((tu, tv), tBCh) =>
    let tuT := fTubeTrunc 96 tu
    let tvT := fTubeTrunc 96 tv
    let vbP := fTubeMul88 96 tvT tBCh
    let p0  := fPolyIntTube 66 125 vbP
    let p2  := fPolyIntTube 66 125 (fTubeMul88 96 tt2A vbP)
    let p2Cm := bTubeEvalAtEnd (fApplyAff affAcm p2.1 p2.2)
    let p0Cm := bTubeEvalAtEnd (fApplyAff affAcm p0.1 p0.2)
    let fyII := fTubeAdd (fTubeSub p2Cm (fTubeMul88 4 tcm2Const p0Cm)) (fTubeMul88 96 tcm2Const p0)
    (fTube2DAdd accI (fTube2DOuter 80 tuT p2), fTube2DAdd accII (fTube2DOuter 80 tuT fyII))
  let pairsL2P1 := (sbpAa.map (fun p => (p, tepA))) ++ (sepAa.map (fun p => (p, tbpA)))
  match kFoldl2_2D l2P1Step (bTube2DZero 80 80, bTube2DZero 80 80) pairsL2P1 with
  | (accL2P1I, accL2P1II) =>
  let cQyGI  := fTube2DAdd cQyBase0 (fTube2DScaleDiv 1 8 accL2P1I)
  let cQyGII := fTube2DAdd cQyBase0 (fTube2DScaleDiv 1 8 accL2P1II)
  let cXyGI0  := fTube2DAdd cXyBase (fTube2DScaleDiv (-1) 1 (fTube2DOuter 80 teA (fTubeMul88 96 ttA tbA)))
  let cXyGII0 := fTube2DAdd cXyBase (fTube2DScaleDiv (-1) 1 (fTube2DOuter 80 teA (fTubeMul88 96 tcmConst tbA)))
  match kFoldl4_2D (fun (a2I, a2II, a8I, a4II) (tu, tv) =>
    let tuT := fTubeTrunc 96 tu
    let tvT := fTubeTrunc 96 tv
    let nTu := fTubeScale (-1) tuT
    let cx0 := fApplyPMSum 1 224 limConv 96 80 [(pmTeA, tuT)]
    let cy0 := fApplyPMSum 1 224 limConv 96 80 [(pmTeA, tvT)]
    let cy1 := fApplyPMSum 1 224 limConv 96 80 [(pmTeTA, tvT)]
    let r2I := fTube2DAdd (fTube2DAdd (fTube2DAdd a2I (fTube2DOuter 80 nTu cy1))
      (fTube2DOuter 80 (fTubeScale (-1) cx0) (fTubeMul88 96 ttA tvT)))
      (fTube2DOuter 80 tuT (fTubeMul88 96 ttA cy0))
    let r2II := fTube2DAdd a2II (fTube2DOuter 80 (fTubeScale (-1) cx0) (fTubeMul88 96 tcmConst tvT))
    let fy0 := fApplyPMSum 1 224 limConv 96 80 [(pmTepA, tvT)]
    let fy1 := fApplyPMSum 1 224 limConv 96 80 [(pmTepTA, tvT)]
    let fy2 := fApplyPMSum 1 224 limConv 96 80 [(pmTepT2A, tvT)]
    let r8I := fTube2DAdd a8I (fTube2DOuter 80 nTu fy2)
    let r4II := fTube2DAdd a4II (fTube2DOuter 80 nTu
      (fTubeSub (fTubeMul88 96 tcmConst fy1) (fTubeMul88 96 tHalfCm2 fy0)))
    (r2I, r2II, r8I, r4II))
    (bTube2DZero 80 80, bTube2DZero 80 80, bTube2DZero 80 80, bTube2DZero 80 80) sbpAa with
  | (a2Ia, a2IIa, a8Ia, a4IIa) =>
  match kFoldl4_2D (fun (a2I, a2II, a8I, a4II) (tu, tv) =>
    let tuT := fTubeTrunc 96 tu
    let tvT := fTubeTrunc 96 tv
    let nTu := fTubeScale (-1) tuT
    let by0 := fApplyPMSum 1 224 limConv 96 80 [(pmTbA, tvT)]
    let by1 := fApplyPMSum 1 224 limConv 96 80 [(pmTbTA, tvT)]
    let r2I := fTube2DAdd a2I (fTube2DOuter 80 nTu by1)
    let r2II := fTube2DAdd a2II (fTube2DOuter 80 nTu (fTubeMul88 96 tcmConst by0))
    let fx0 := fApplyPMSum 1 224 limConv 96 80 [(pmTbpA, tuT)]
    let nFx0 := fTubeScale (-1) fx0
    let fy0 := fApplyPMSum 1 224 limConv 96 80 [(pmTbpA, tvT)]
    let fy1 := fApplyPMSum 1 224 limConv 96 80 [(pmTbpTA, tvT)]
    let fy2 := fApplyPMSum 1 224 limConv 96 80 [(pmTbpT2A, tvT)]
    let r8I := fTube2DAdd (fTube2DAdd (fTube2DAdd a8I (fTube2DOuter 80 nTu fy2))
      (fTube2DOuter 80 nFx0 (fTubeMul88 96 tt2A tvT)))
      (fTube2DOuter 80 tuT (fTubeMul88 96 tt2A fy0))
    let r4II := fTube2DAdd (fTube2DAdd (fTube2DAdd a4II
      (fTube2DOuter 80 nTu (fTubeSub (fTubeMul88 96 tcmConst fy1) (fTubeMul88 96 tHalfCm2 fy0))))
      (fTube2DOuter 80 nFx0 (fTubeMul88 96 tLiny tvT)))
      (fTube2DOuter 80 tuT (fTubeMul88 96 tLiny fy0))
    (r2I, r2II, r8I, r4II)) (a2Ia, a2IIa, a8Ia, a4IIa) sepAa with
  | (acc42_2I, acc42_2II, acc42_8I, acc42_4II) =>
  let cXyGI  := fTube2DAdd cXyGI0  (fTube2DAdd (fTube2DScaleDiv 1 2 acc42_2I)  (fTube2DScaleDiv 1 8 acc42_8I))
  let cXyGII := fTube2DAdd cXyGII0 (fTube2DAdd (fTube2DScaleDiv 1 2 acc42_2II) (fTube2DScaleDiv 1 4 acc42_4II))
  (fRestrictYRect affAcm 56 56 cXyGI,
   fRestrictYRect affAcm 56 56 cQyGI,
   fRestrictXRect affAup 80 56 56 56 (fRestrictYRect affAup 80 56 cXyGII),
   fRestrictYRect affAup 56 56 cQyGII)

/-- Stage E1: Line 2 `d1` + Line 3 `d1` -> final `(cQyI, cQyII)` (`56 × 56`). -/
def fStageE1 (isCL sameBE : Bool)
    (sbC2aUvs sbpC2aUvs seC2aUvs sepC2aUvs : List (List Int × List Int))
    (cQyI0 cQyII0 : List (List Int) × Nat) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let cMaxNum  : Nat := if isCL then 96 else 48
  let intCmNum : Int := if isCL then 48 else 24
  kForceNat (bFastPow2 224) fun limConv =>
  let aff2aToA := fMkAffCtx 576 141 (-1) 1 2
  let t1A  : List Int × Nat := ([Int.ofNat (bFastPow2 88)], 0)
  let trCm := bMkLinT cMaxNum 125
  match fSplitC2AAux aff2aToA (fUvs44ToT88 sbC2aUvs) [] [] [],
        fSplitC2AAux aff2aToA (fUvs44ToT88 sbpC2aUvs) [] [] [] with
  | (uB, _vB2a, vBA), (uBp, _vBp2a, vBpA) =>
  match (if sameBE then (uB, [], vBA) else fSplitC2AAux aff2aToA (fUvs44ToT88 seC2aUvs) [] [] []),
        (if sameBE then (uBp, [], vBpA) else fSplitC2AAux aff2aToA (fUvs44ToT88 sepC2aUvs) [] [] []) with
  | (uE, _, vEA), (uEp, _, vEpA) =>
  let pmVBpA := fBuildPMList 224 limConv 96 96 720 vBpA []
  let pmVEpA := if sameBE then pmVBpA else fBuildPMList 224 limConv 96 96 720 vEpA []
  match fL2D1OuterLoop intCmNum trCm uEp vEpA uBp [] [] with
  | (t2dL2, gIIRhs) =>
  let accL2D1I  := fApplyConvColsSum 224 limConv 96 96 56 56 (fZipPMs pmVBpA t2dL2 [])
  let convGII   := fApplyPMSum 1 224 limConv 96 56 (fZipPM1D pmVBpA gIIRhs [])
  let accL2D1II := fTube2DOuter 56 convGII t1A
  let cQyI1  := fTube2DAdd cQyI0  (fTube2DScaleDiv (-1) 4 accL2D1I)
  let cQyII  := fTube2DAdd cQyII0 (fTube2DScaleDiv (-1) 4 accL2D1II)
  let buildL3Term := fun (u1s : List (List Int × Nat)) (u2s v2sA : List (List Int × Nat)) =>
    kMap2D (fun u1K =>
      kFoldl2D (fun gT2d (u2L, v2LA) =>
        let pr0 := fPolyIntTube intCmNum 125 (fTubeMul88 72 u1K u2L)
        let myI := fTubeSub (bTubeEvalAtEnd pr0) pr0
        fTube2DAdd gT2d (fTube2DOuterRect 96 56 v2LA myI))
        (bMat2DZero 96 56, 0) (u2s.zip v2sA)) u1s []
  let t2dL3a := buildL3Term uBp uE vEA
  let t2dL3b := if sameBE then t2dL3a else buildL3Term uEp uB vBA
  let accL3D1I := fApplyConvColsSum 224 limConv 96 96 56 56
    (fZipPMs (pmVBpA ++ pmVEpA) (t2dL3a ++ t2dL3b) [])
  (fTube2DAdd cQyI1 (fTube2DScaleDiv 1 4 accL3D1I), cQyII)

def fBuildCd (intCmNum : Int) (tWeight tCw : List Int × Nat)
    (u1s v1A v1Up u2s v2Cm v2Up : List (List Int × Nat)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  kFoldl2_2D (fun (accI, accII) (u1K, (v1KA, v1KUp)) =>
    match kFoldl2_1D (fun (ayI, ayII) (u2L, (v2LCm, v2LUp)) =>
      let prod := fTubeMul88 72 u1K u2L
      let p0   := fPolyIntTube intCmNum 125 prod
      let pc   := fPolyIntTube intCmNum 125 (fTubeMul88 72 tCw prod)
      let pcEnd := bTubeEvalAtEnd pc
      let wyI  := fTubeAdd (fTubeMul88 56 tWeight (bTubeRevExact p0))
                           (fTubeSub pcEnd (bTubeRevExact pc))
      (fTubeAdd ayI (fTubeMul88 56 wyI v2LCm), fTubeAdd ayII (fTubeMul88 56 pcEnd v2LUp)))
      (([], 0), ([], 0)) (u2s.zip (v2Cm.zip v2Up)) with
    | (ayI, ayII) =>
        (fTube2DAdd accI (fTube2DOuter 56 v1KA ayI),
         fTube2DAdd accII (fTube2DOuter 56 v1KUp ayII)))
    (bTube2DZero 56 56, bTube2DZero 56 56) (u1s.zip (v1A.zip v1Up))

/-- Stage E2: Line 2 `p2` (`l2a + l2b`, zero `FRectPM`, zero 128-table!). -/
def fStageE2 (isCL sameBE : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (cXyI0 cXyII0 : List (List Int) × Nat) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let pBAcm : Int := if isCL then -3 else -7
  let pAAcm : Int := if isCL then 8 else 4
  let pBAup : Int := if isCL then 8 else 4
  let pAAup : Int := if isCL then 3 else 7
  let cMaxNum  : Nat := if isCL then 96 else 48
  let intCmNum : Int := if isCL then 48 else 24
  let aff2aToA := fMkAffCtx 576 141 (-1) 1 2
  let affAcm   := fMkAffCtx 832 98 pBAcm pAAcm 11
  let affAup   := fMkAffCtx 832 98 pBAup pAAup 11
  let trCm      := bMkLinT cMaxNum 125
  let tr2Cm     := fTubeMul88 8 trCm trCm
  let tcmConst  : List Int × Nat := ([Int.ofNat (Nat.div (Nat.mul cMaxNum (bFastPow2 88)) 125)], 1)
  let tcmw1     := fTubeSub tcmConst trCm
  let tcmw2     := fTubeMul88 8 tcmw1 tcmw1
  match fSplitC2AAux aff2aToA (fUvs44ToT88 sbpC2aUvs) [] [] [] with
  | (uBp, _vBp2a, vBpA) =>
  match (if sameBE then (uBp, [], vBpA) else fSplitC2AAux aff2aToA (fUvs44ToT88 sepC2aUvs) [] [] []) with
  | (uEp, _, vEpA) =>
  let vBpCm := fRestrictList affAcm 56 vBpA []
  let vBpUp := fRestrictList affAup 56 vBpA []
  let vEpCm := if sameBE then vBpCm else fRestrictList affAcm 56 vEpA []
  let vEpUp := if sameBE then vBpUp else fRestrictList affAup 56 vEpA []
  match fBuildCd intCmNum tr2Cm tcmw2 uBp vBpA vBpUp uEp vEpCm vEpUp with
  | (l2aI, l2aII) =>
  match (if sameBE then (l2aI, l2aII) else fBuildCd intCmNum tr2Cm tcmw2 uEp vEpA vEpUp uBp vBpCm vBpUp) with
  | (l2bI, l2bII) =>
  (fTube2DAdd cXyI0  (fTube2DScaleDiv 1 8 (fTube2DAdd l2aI l2bI)),
   fTube2DAdd cXyII0 (fTube2DScaleDiv 1 8 (fTube2DAdd l2aII l2bII)))

/-- Stage E3: Line 3 `cd` + Line 4 `mCorrII` (direct half-sum!) + `bExactESep` -> `BK2SurrOut`. -/
def fStageE3 (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB l1B l1Bp : Nat)
    (sbC2aUvs sbpC2aUvs : List (List Int × List Int))
    (ebC ebpC ebA ebpA eBA : Nat)
    (eLz epLz : List Int) (l1E l1Ep : Nat)
    (seC2aUvs sepC2aUvs : List (List Int × List Int))
    (eeC eepC eeA eepA : Nat)
    (cXyI1 cXyII1 cQyI cQyII : List (List Int) × Nat) : BK2SurrOut :=
  let pBLa  : Int := if isCL then -19 else -15
  let qLa   : Nat := if isCL then 30 else 26
  let pBLcm : Int := -11
  let pALcm : Int := if isCL then 4 else 2
  let qLcm  : Nat := if isCL then 15 else 13
  let pBAcm : Int := if isCL then -3 else -7
  let pAAcm : Int := if isCL then 8 else 4
  let pBAup : Int := if isCL then 8 else 4
  let pAAup : Int := if isCL then 3 else 7
  let pBAsh : Int := if isCL then -8 else -4
  let pAAsh : Int := if isCL then 3 else 7
  let cMaxNum  : Nat := if isCL then 96 else 48
  let intCmNum : Int := if isCL then 48 else 24
  let aff2aToA := fMkAffCtx 576 141 (-1) 1 2
  let affAcm   := fMkAffCtx 832 98 pBAcm pAAcm 11
  let affAup   := fMkAffCtx 832 98 pBAup pAAup 11
  let affAsh   := fMkAffCtx 832 82 pBAsh pAAsh 11
  let tBA      := fTubeTrunc 96 (fAffineTubeDirect pBLa 11 qLa bIntLz eBB)
  let trCm     := bMkLinT cMaxNum 125
  let tr2Cm    := fTubeMul88 8 trCm trCm
  let tcmConst : List Int × Nat := ([Int.ofNat (Nat.div (Nat.mul cMaxNum (bFastPow2 88)) 125)], 1)
  let tcmw1    := fTubeSub tcmConst trCm
  match fSplitC2AAux aff2aToA (fUvs44ToT88 sbC2aUvs) [] [] [],
        fSplitC2AAux aff2aToA (fUvs44ToT88 sbpC2aUvs) [] [] [] with
  | (uB, vB2a, vBA), (uBp, vBp2a, vBpA) =>
  match (if sameBE then (uB, vB2a, vBA) else fSplitC2AAux aff2aToA (fUvs44ToT88 seC2aUvs) [] [] []),
        (if sameBE then (uBp, vBp2a, vBpA) else fSplitC2AAux aff2aToA (fUvs44ToT88 sepC2aUvs) [] [] []) with
  | (uE, _vE2a, vEA), (uEp, vEp2a, vEpA) =>
  let vBpCm := fRestrictList affAcm 56 vBpA []
  let vBpUp := fRestrictList affAup 56 vBpA []
  let vBCm  := fRestrictList affAcm 56 vBA []
  let vBUp  := fRestrictList affAup 56 vBA []
  let vEpCm := if sameBE then vBpCm else fRestrictList affAcm 56 vEpA []
  let vEpUp := if sameBE then vBpUp else fRestrictList affAup 56 vEpA []
  let vECm  := if sameBE then vBCm  else fRestrictList affAcm 56 vEA []
  let vEUp  := if sameBE then vBUp  else fRestrictList affAup 56 vEA []
  match fBuildCd intCmNum trCm tcmw1 uE vEA vEUp uBp vBpCm vBpUp,
        fBuildCd intCmNum trCm tcmw1 uEp vEpA vEpUp uB vBCm vBUp with
  | (l3aI, l3aII), (l3bI, l3bII) =>
  match (if sameBE then (fTube2DAdd l3aI l3bI, fTube2DAdd l3aII l3bII)
         else
           match fBuildCd intCmNum trCm tcmw1 uB vBA vBUp uEp vEpCm vEpUp,
                 fBuildCd intCmNum trCm tcmw1 uBp vBpA vBpUp uE vECm vEUp with
           | (l3cI, l3cII), (l3dI, l3dII) =>
               (fTube2DAdd l3cI l3dI, fTube2DAdd l3cII l3dII)) with
  | (l3cd2I, l3cd2II) =>
  let accL3CdI  := fTube2DAdd (fTube2DAdd l3aI l3bI) l3cd2I
  let accL3CdII := fTube2DAdd (fTube2DAdd l3aII l3bII) l3cd2II
  let cXyI   := fTube2DAdd cXyI1  (fTube2DScaleDiv (-1) 4 accL3CdI)
  let cXyII2 := fTube2DAdd cXyII1 (fTube2DScaleDiv (-1) 4 accL3CdII)
  let eRev  := bTubeRevExact (fTubeTrunc 72 (fAffineTubeDirect pBLcm pALcm qLcm eLz 0))
  let bRev  := if sameBE then eRev else bTubeRevExact (fTubeTrunc 72 (fAffineTubeDirect pBLcm pALcm qLcm bLz 0))
  let bpRev := bTubeRevExact (fTubeTrunc 72 (fAffineTubeDirect pBLcm pALcm qLcm bpLz 0))
  let epRev := if sameBE then bpRev else bTubeRevExact (fTubeTrunc 72 (fAffineTubeDirect pBLcm pALcm qLcm epLz 0))
  let buildPCorr := fun (wt : List Int × Nat) (usV vsV2a : List (List Int × Nat)) =>
    kFoldl1D (fun acc (uk, vk2a) =>
      let iv := bTubeEvalAtEnd (fPolyIntTube intCmNum 125 (fTubeMul88 72 wt uk))
      fTubeAdd acc (fTubeMul88 128 iv vk2a)) ([], 0) (usV.zip vsV2a)
  let p2a := buildPCorr (fTubeMul88 72 trCm eRev) uBp vBp2a
  let p2b := if sameBE then p2a else buildPCorr (fTubeMul88 72 trCm bRev) uEp vEp2a
  let p8a := buildPCorr (fTubeMul88 72 tr2Cm bpRev) uEp vEp2a
  let p8b := if sameBE then p8a else buildPCorr (fTubeMul88 72 tr2Cm epRev) uBp vBp2a
  let pCorr := fTubeSub (fTubeDivNat 2 (fTubeAdd p2a p2b)) (fTubeDivNat 8 (fTubeAdd p8a p8b))
  let mCorrII := fRestrictXRect affAsh 80 56 56 56
    (fRestrictYRect affAup 80 56 (fApplyHalfSumDirect 128 80 80 pCorr))
  let cXyII := fTube2DAdd cXyII2 mCorrII
  match bExactESep isCL bLz bpLz tBA eBB l1B l1Bp ebC ebpC ebA ebpA eBA
                        eLz epLz l1E l1Ep eeC eepC eeA eepA with
  | (eSepI, eSepII) =>
      kForceNat (Nat.add (Nat.add cXyI.2 cQyI.2) eSepI) fun epsI =>
      kForceNat (Nat.add (Nat.add cXyII.2 cQyII.2) eSepII) fun epsII =>
      kForceMatCPS cXyI.1 fun mXyI =>
      kForceMatCPS cQyI.1 fun mQyI =>
      kForceMatCPS cXyII.1 fun mXyII =>
      kForceMatCPS cQyII.1 fun mQyII =>
        { cXyI := mXyI, cQyI := mQyI, cXyII := mXyII, cQyII := mQyII,
          epsI := epsI, epsII := epsII }

/-- Full 10-stage `K2` surrogate builder (`< 2.2 GiB` RSS per stage), verifiable stage-by-stage! -/
def fBuildK2Staged (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB l1B l1Bp : Nat)
    (sbC2aUvs sbpC2aUvs sbAaUvs sbpAaUvs sBAaUvs : List (List Int × List Int))
    (ebC ebpC ebA ebpA eBA : Nat)
    (eLz epLz : List Int) (l1E l1Ep : Nat)
    (seC2aUvs sepC2aUvs seAaUvs sepAaUvs : List (List Int × List Int))
    (eeC eepC eeA eepA : Nat) : BK2SurrOut :=
  let sA   := fStageA isCL sameBE bLz bpLz bIntLz eBB sbAaUvs sBAaUvs eLz epLz seAaUvs sepAaUvs
  let sB   := fStageB isCL sameBE sbC2aUvs sbpC2aUvs seC2aUvs sepC2aUvs sA.1
  let sC1a := fStageC1a isCL sameBE sbpC2aUvs sepC2aUvs
  let sC1b := fStageC1b isCL sameBE sbpC2aUvs sepC2aUvs
  let sC2  := fStageC2 isCL sameBE sbpC2aUvs sepC2aUvs
  let sC3  := fStageC3 isCL sameBE sbpC2aUvs sepC2aUvs sB sC1a sC1b sC2
  let sD   := fStageD isCL sameBE bLz bpLz sbpAaUvs eLz epLz sepAaUvs sC3 sA.2
  let sE1  := fStageE1 isCL sameBE sbC2aUvs sbpC2aUvs seC2aUvs sepC2aUvs sD.2.1 sD.2.2.2
  let sE2  := fStageE2 isCL sameBE sbpC2aUvs sepC2aUvs sD.1 sD.2.2.1
  fStageE3 isCL sameBE bLz bpLz bIntLz eBB l1B l1Bp sbC2aUvs sbpC2aUvs
           ebC ebpC ebA ebpA eBA eLz epLz l1E l1Ep seC2aUvs sepC2aUvs eeC eepC eeA eepA
           sE2.1 sE2.2 sE1.1 sE1.2

/-! ### Stage Equality Checkers & Propositional Soundness Lemmas -/

def bTube1DEq (got exp : List Int × Nat) : Bool :=
  (got.1 == exp.1) && (got.2 == exp.2)

theorem eq_of_bTube1DEq {got exp : List Int × Nat} (h : bTube1DEq got exp = true) :
    got = exp := by
  rcases got with ⟨v1, e1⟩; rcases exp with ⟨v2, e2⟩
  simp only [bTube1DEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

theorem eq_of_bMat2DEq : ∀ {A B : List (List Int)}, bMat2DEq A B = true → A = B
  | [], [], _ => rfl
  | r :: rs, s :: ss, h => by
      simp only [bMat2DEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, eq_of_bMat2DEq h.2]
  | [], _ :: _, h => by simp [bMat2DEq] at h
  | _ :: _, [], h => by simp [bMat2DEq] at h

def bTube2DEq (got exp : List (List Int) × Nat) : Bool :=
  bMat2DEq got.1 exp.1 && (got.2 == exp.2)

theorem eq_of_bTube2DEq {got exp : List (List Int) × Nat} (h : bTube2DEq got exp = true) :
    got = exp := by
  rcases got with ⟨m1, e1⟩; rcases exp with ⟨m2, e2⟩
  simp only [bTube2DEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [eq_of_bMat2DEq h.1, h.2]

def bTube2DPairEq (got exp : (List (List Int) × Nat) × (List (List Int) × Nat)) : Bool :=
  bTube2DEq got.1 exp.1 && bTube2DEq got.2 exp.2

theorem eq_of_bTube2DPairEq {got exp : (List (List Int) × Nat) × (List (List Int) × Nat)}
    (h : bTube2DPairEq got exp = true) : got = exp := by
  rcases got with ⟨a1, b1⟩; rcases exp with ⟨a2, b2⟩
  simp only [bTube2DPairEq, Bool.and_eq_true] at h
  rw [eq_of_bTube2DEq h.1, eq_of_bTube2DEq h.2]

def bTube2DQuadEq
    (got exp : (List (List Int) × Nat) × (List (List Int) × Nat) ×
               (List (List Int) × Nat) × (List (List Int) × Nat)) : Bool :=
  bTube2DEq got.1 exp.1 && bTube2DEq got.2.1 exp.2.1 &&
  bTube2DEq got.2.2.1 exp.2.2.1 && bTube2DEq got.2.2.2 exp.2.2.2

theorem eq_of_bTube2DQuadEq
    {got exp : (List (List Int) × Nat) × (List (List Int) × Nat) ×
               (List (List Int) × Nat) × (List (List Int) × Nat)}
    (h : bTube2DQuadEq got exp = true) : got = exp := by
  rcases got with ⟨a1, b1, c1, d1⟩; rcases exp with ⟨a2, b2, c2, d2⟩
  simp only [bTube2DQuadEq, Bool.and_eq_true] at h
  rw [eq_of_bTube2DEq h.1.1.1, eq_of_bTube2DEq h.1.1.2, eq_of_bTube2DEq h.1.2, eq_of_bTube2DEq h.2]

def fRestrict2DRowsLoop (affY : FAffCtx) :
    List (List Int) → List (List Int) → Nat → List (List Int) × Nat
  | [], accM, eAcc => (accM.reverse, eAcc)
  | row :: rs, accM, eAcc =>
      match fApplyAff affY row 0 with
      | (ra, ea) =>
          kForceListCPS (bPadTake 56 ra) fun r' =>
          kForceNat (Nat.add eAcc ea) fun eAcc' =>
            fRestrict2DRowsLoop affY rs (r' :: accM) eAcc'

def fRestrict2DBoxSup (affX affY : FAffCtx) (M : List (List Int)) : Nat :=
  match fRestrict2DRowsLoop affY M [] 0 with
  | (m1, e1) =>
      kForceMatCPS (bMat2DTranspose 56 56 m1) fun m1T =>
        kFoldlNat (fun totAcc col =>
          match fApplyAff affX col 0 with
          | (ca, ea) => Nat.add totAcc (Nat.add (bChebL1 ca) ea)) e1 m1T

def fCheckPanelSup11 (cXyI cQyI cXyII cQyII : List (List Int)) (epsTot88 : Nat)
    (caps1e7 : List (List Nat)) : Bool :=
  let affX11 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun px =>
    fMkAffCtx 832 58 (2 * Int.ofNat px - 10) 1 11)
  let affY4  := [0, 1, 2, 3].map (fun py =>
    fMkAffCtx 832 58 (2 * Int.ofNat py - 3) 1 4)
  let aff7   := [0, 1, 2, 3, 4, 5, 6].map (fun p =>
    fMkAffCtx 832 58 (2 * Int.ofNat p - 6) 1 7)
  let affQDiag := fMkAffCtx 832 58 (-10) 1 11
  let affQOff  := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun d =>
    fMkAffCtx 832 58 (2 * Int.ofNat d - 11) 2 11)
  let sh88 := bFastPow2 88
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].all (fun px =>
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].all (fun py =>
      let pHi := if Nat.ble py px then px else py
      let pLo := if Nat.ble py px then py else px
      let ctxQ :=
        if Nat.beq pHi pLo then affQDiag
        else affQOff.getD (Nat.sub (Nat.sub pHi pLo) 1) affQDiag
      let sup88 :=
        if Nat.blt pLo 4 then
          let ctxX := affX11.getD pHi affQDiag
          let ctxY := affY4.getD pLo affQDiag
          Nat.add (Nat.add (fRestrict2DBoxSup ctxX ctxY cXyI)
                           (fRestrict2DBoxSup ctxQ ctxY cQyI)) epsTot88
        else
          let ctxX := aff7.getD (Nat.sub pHi 4) affQDiag
          let ctxY := aff7.getD (Nat.sub pLo 4) affQDiag
          Nat.add (Nat.add (fRestrict2DBoxSup ctxX ctxY cXyII)
                           (fRestrict2DBoxSup ctxQ ctxY cQyII)) epsTot88
      let cap := (caps1e7.getD px []).getD py 0
      Nat.ble (Nat.mul sup88 10000000) (Nat.mul cap sh88)))

end TruthMines.UnconditionalPrimeGaps
