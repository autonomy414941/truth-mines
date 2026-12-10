import TruthMines.UnitEquilateralTriangleDensity.BesselCenterTreeData

/-!
# Pure-`Nat` Fixed-Point Interval and ODE Taylor Evaluators for `SpectralFloorChecker`

Contains the Mathlib-free, branch-free C++ kernel `Nat` interval operations, contractive `2×2`
Bessel ODE half-step march evaluator (`checkMarchChunk`), and dyadic grid Taylor upper-bound
evaluator (`checkFreqBand`) so that the `decide +kernel` certificate modules compile without
loading Mathlib into memory.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

noncomputable section

def ivZero (b : Nat) : Nat × Nat := (b, b)

def ivNeg (iv : Nat × Nat) : Nat × Nat := (iv.2, iv.1)

def ivAdd (b : Nat) (u v : Nat × Nat) : Nat × Nat :=
  (Nat.sub (Nat.add u.1 v.1) b, Nat.sub (Nat.add u.2 v.2) b)

def ivWiden (iv : Nat × Nat) (r : Nat) : Nat × Nat :=
  (Nat.add iv.1 r, Nat.add iv.2 r)

def bMulNatHi (b u c : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul u c) b) (Nat.mul b c)

def ivMulNat (b : Nat) (iv : Nat × Nat) (c : Nat) : Nat × Nat :=
  (bMulNatHi b iv.1 c, bMulNatHi b iv.2 c)

def bCeilDivHi (b u d : Nat) : Nat :=
  let dm1 := Nat.sub d 1
  Nat.div (Nat.add (Nat.add u (Nat.mul b dm1)) dm1) d

def ivDivNat (b : Nat) (iv : Nat × Nat) (d : Nat) : Nat × Nat :=
  (bCeilDivHi b iv.1 d, bCeilDivHi b iv.2 d)

def ivMulSignedStep (b : Nat) (iv : Nat × Nat) (stepNeg : Bool) (stepMag argDen : Nat) :
    Nat × Nat :=
  let prod := ivMulNat b iv stepMag
  let signed := if stepNeg then ivNeg prod else prod
  ivDivNat b signed argDen

def ivAbsMax (b : Nat) (iv : Nat × Nat) : Nat :=
  let a := Nat.sub iv.1 b
  let c := Nat.sub iv.2 b
  if Nat.ble a c then c else a

def ivRadAt (b2 mid : Nat) (iv : Nat × Nat) : Nat :=
  let r1 := Nat.sub (Nat.add iv.1 mid) b2
  let r2 := Nat.sub iv.2 mid
  if Nat.ble r1 r2 then r2 else r1

def natAbsDiff (a b : Nat) : Nat :=
  Nat.add (Nat.sub a b) (Nat.sub b a)

def nextBesselCoeff (b m n : Nat) (pp p cur : Nat × Nat) : Nat × Nat :=
  let n1 := Nat.add n 1
  let n2 := Nat.add n 2
  let den := Nat.mul m (Nat.mul n2 n1)
  let c1 := Nat.mul 2 (Nat.mul n1 n1)
  let t1 := ivMulNat b cur c1
  let t2 := ivMulNat b p m
  let t3 := if Nat.beq n 0 then ivZero b else ivMulNat b pp 2
  ivDivNat b (ivNeg (ivAdd b (ivAdd b t1 t2) t3)) den

def buildCoeffsSymAux (b m n maxN : Nat) (pp p cur : Nat × Nat)
    (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  match maxN with
  | 0 => acc
  | rem + 1 =>
      let nxt := nextBesselCoeff b m n pp p cur
      buildCoeffsSymAux b m (Nat.add n 1) rem p cur nxt (nxt :: acc)

def coeffsRevSym (b m deg : Nat) (g0 g1 : Nat × Nat) : List (Nat × Nat) :=
  buildCoeffsSymAux b m 0 (Nat.sub deg 1) (ivZero b) g0 g1 [g1, g0]

def hornerHalf0 (b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (b, b)
  | hd :: tl => tl.foldl (fun acc c => ivAdd b c (ivDivNat b acc 2)) hd

def derivCoeffsRev (b : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, c :: tl => ivMulNat b c (Nat.add k 1) :: derivCoeffsRev b k tl

def evalHalfLinearSym (b : Nat) (csRev : List (Nat × Nat)) (deg : Nat) :
    (Nat × Nat) × (Nat × Nat) :=
  (hornerHalf0 b csRev, hornerHalf0 b (derivCoeffsRev b deg csRev))

def hornerSignedStep (b : Nat) (stepNeg : Bool) (stepMag argDen : Nat) :
    List (Nat × Nat) → Nat × Nat
  | [] => (b, b)
  | hd :: tl =>
      tl.foldl (fun acc c => ivAdd b c (ivMulSignedStep b acc stepNeg stepMag argDen)) hd

def bMat : Nat := 274877906944
def bMat2 : Nat := 549755813888
def sMatNat : Nat := 67108864
def sMatSq : Nat := 4503599627370496

def bMarch : Nat := 72057594037927936
def bMarch2 : Nat := 144115188075855872
def sMarchNat : Nat := 17592186044416

def bEv : Nat := 288230376151711744
def sEvNat : Nat := 68719476736
def sValNat : Nat := 16777216

def toCenterEnclosures (ym zm er : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let yd := ivDivNat bMarch (Nat.add (Nat.sub bMarch2 ym) er, Nat.add ym er) 256
  let zd := ivDivNat bMarch (Nat.add (Nat.sub bMarch2 zm) er, Nat.add zm er) 256
  let sh := Nat.sub bEv bMarch
  ((Nat.add yd.1 sh, Nat.add yd.2 sh), (Nat.add zd.1 sh, Nat.add zd.2 sh))

def checkCenterAt (cIdx ym zm er : Nat) : Bool :=
  Bool.and (Nat.ble ym bMarch2) (Bool.and (Nat.ble zm bMarch2)
    (let (e0, e1) := toCenterEnclosures ym zm er
     let (t0, t1) := lookupCenter 1024 besselCenterTree cIdx
     Bool.and (Bool.and (Nat.ble e0.1 t0.1) (Nat.ble e0.2 t0.2))
              (Bool.and (Nat.ble e1.1 t1.1) (Nat.ble e1.2 t1.2))))

def checkMarchStepGram (m : Nat) : Bool :=
  let oneIv : Nat × Nat := (Nat.sub bMat sMatNat, Nat.add bMat sMatNat)
  let (c00, c10) := evalHalfLinearSym bMat (coeffsRevSym bMat m 12 oneIv (bMat, bMat)) 12
  let (c01, c11) := evalHalfLinearSym bMat (coeffsRevSym bMat m 12 (bMat, bMat) oneIv) 12
  let m00 := ivAbsMax bMat c00
  let m10 := ivAbsMax bMat c10
  let m01 := ivAbsMax bMat c01
  let m11 := ivAbsMax bMat c11
  let n0Hi := Nat.add (Nat.mul m00 m00) (Nat.mul m10 m10)
  let n1Hi := Nat.add (Nat.mul m01 m01) (Nat.mul m11 m11)
  let midMat (iv : Nat × Nat) : Nat := Nat.div (Nat.sub (Nat.add bMat2 iv.2) iv.1) 2
  let u00 := midMat c00
  let u10 := midMat c10
  let u01 := midMat c01
  let u11 := midMat c11
  let r00 := ivRadAt bMat2 u00 c00
  let r10 := ivRadAt bMat2 u10 c10
  let r01 := ivRadAt bMat2 u01 c01
  let r11 := ivRadAt bMat2 u11 c11
  let A := Nat.add (Nat.add (Nat.mul u00 u01) (Nat.mul u10 u11))
             (Nat.mul 2 (Nat.mul bMat bMat))
  let B := Nat.mul bMat (Nat.add (Nat.add u00 u01) (Nat.add u10 u11))
  let dotHi :=
    Nat.add (natAbsDiff A B)
      (Nat.add
        (Nat.add (Nat.mul (natAbsDiff u00 bMat) r01)
                 (Nat.mul r00 (Nat.add (natAbsDiff u01 bMat) r01)))
        (Nat.add (Nat.mul (natAbsDiff u10 bMat) r11)
                 (Nat.mul r10 (Nat.add (natAbsDiff u11 bMat) r11))))
  Bool.and (Nat.ble n0Hi sMatSq)
    (Bool.and (Nat.ble n1Hi sMatSq)
      (Nat.ble (Nat.mul dotHi dotHi) (Nat.mul (Nat.sub sMatSq n0Hi) (Nat.sub sMatSq n1Hi))))

def checkMarchChunk (m fuel yMid zMid errR expY expZ expE : Nat) : Bool :=
  match fuel with
  | 0 => Bool.and (Nat.beq yMid expY) (Bool.and (Nat.beq zMid expZ) (Nat.beq errR expE))
  | rem + 1 =>
      if !(Bool.and (Nat.ble yMid bMarch2)
           (Bool.and (Nat.ble zMid bMarch2) (checkMarchStepGram m))) then
        false
      else
        let ymIv : Nat × Nat := (Nat.sub bMarch2 yMid, yMid)
        let zmIv : Nat × Nat := (Nat.sub bMarch2 zMid, zMid)
        let (nyIv, nzIv) := evalHalfLinearSym bMarch (coeffsRevSym bMarch m 12 ymIv zmIv) 12
        let nyMid := Nat.div (Nat.sub (Nat.add bMarch2 nyIv.2) nyIv.1) 2
        let nzMid := Nat.div (Nat.sub (Nat.add bMarch2 nzIv.2) nzIv.1) 2
        let dy := Nat.add (ivRadAt bMarch2 nyMid nyIv) 1
        let dz := Nat.add (ivRadAt bMarch2 nzMid nzIv) 9
        let errNext := Nat.add errR (Nat.add dy dz)
        let mNext := Nat.add m 1
        let treeOk :=
          if Nat.beq (Nat.mod mNext 2) 0 then
            checkCenterAt (Nat.div mNext 2) nyMid nzMid errNext
          else true
        if !treeOk then false
        else checkMarchChunk mNext rem nyMid nzMid errNext expY expZ expE

def initY0 : Nat := 72071055537990620
def initZ0 : Nat := 72049852586154557
def initE0 : Nat := 1

inductive TaylorTree where
  | leaf (csRev : List (Nat × Nat))
  | node (l r : TaylorTree)

def lookupTaylor : Nat → TaylorTree → Nat → List (Nat × Nat)
  | _, .leaf cs, _ => cs
  | half, .node l r, idx =>
      if Nat.ble half idx then lookupTaylor (Nat.div half 2) r (Nat.sub idx half)
      else lookupTaylor (Nat.div half 2) l idx

def cs0RevEv : List (Nat × Nat) := [
  (288230376151711744, 288230376151711744),
  (288230376181537906, 288230376121885583),
  (288230376151711744, 288230376151711744),
  (288230375077969920, 288230377225453568),
  (288230376151711744, 288230376151711744),
  (288230393331580928, 288230358971842560),
  (288230376151711744, 288230376151711744),
  (288230307432235008, 288230444871188480)
]

def CenterTree.hasDepth : Nat → CenterTree → Bool
  | 0, .leaf _ _ _ _ => true
  | 0, .node _ _ => false
  | _ + 1, .leaf _ _ _ _ => false
  | d + 1, .node l r => Bool.and (CenterTree.hasDepth d l) (CenterTree.hasDepth d r)

def buildTaylorRange (cMin cMax : Nat) : Nat → Nat → CenterTree → TaylorTree
  | _, base, .leaf yNeg yPos zNeg zPos =>
      if Bool.and (Nat.ble cMin base) (Bool.and (Nat.ble base cMax) (Nat.ble base 1523)) then
        if Nat.beq base 0 then .leaf cs0RevEv
        else .leaf (coeffsRevSym bEv (Nat.mul 2 base) 7 (yNeg, yPos) (zNeg, zPos))
      else .leaf []
  | half, base, .node l r =>
      let h2 := Nat.div half 2
      .node (buildTaylorRange cMin cMax h2 base l)
            (buildTaylorRange cMin cMax h2 (Nat.add base half) r)

def evalJ0Tree (tree : TaylorTree) (arg : Nat) : Nat × Nat :=
  if Nat.beq arg 0 then (Nat.sub bEv sValNat, Nat.add bEv sValNat)
  else
    let center := Nat.div (Nat.add arg 2097152) 4194304
    if !(Nat.ble center 1523) then (Nat.add bEv sValNat, Nat.add bEv sValNat)
    else
      let csRev := lookupTaylor 1024 tree center
      match csRev with
      | [] => (Nat.add bEv sValNat, Nat.add bEv sValNat)
      | _ :: _ =>
          let cArg := Nat.mul center 4194304
          let stepNeg := Nat.ble arg cArg
          let stepMag := if stepNeg then Nat.sub cArg arg else Nat.sub arg cArg
          if !(Nat.ble stepMag 2097152) then (Nat.add bEv sValNat, Nat.add bEv sValNat)
          else
            let raw := hornerSignedStep bEv stepNeg stepMag 4194304 csRev
            ivDivNat bEv (ivWiden raw 6658) 4096

def radiiDataNat : List (Bool × Nat × Nat × Nat) := [
  (false, 212584706, 4294967296, 4294967297),
  (false, 746832, 3163653470, 3163653471),
  (false, 21232343, 6732869294, 6732869295),
  (false, 21650789, 1253260745, 1253260746),
  (true, 55472598, 8498018227, 8498018228),
  (false, 11526405, 5334364756, 5334364757),
  (true, 45400690, 7986130039, 7986130040),
  (true, 10105919, 7439101573, 7439101574),
  (true, 8102546, 3402846717, 3402846718),
  (true, 15844435, 10841948290, 10841948291),
  (false, 52538573, 6201947326, 6201947327),
  (false, 65910163, 8589934592, 8589934593),
  (false, 21756559, 10445563744, 10445563745),
  (false, 65943233, 5479608549, 5479608550),
  (true, 31633982, 11661671698, 11661671699),
  (true, 82126071, 4646296273, 4646296274),
  (false, 64828633, 9603838834, 9603838835),
  (false, 36200120, 12762420290, 12762420291),
  (false, 34458814, 8680877766, 8680877767),
  (true, 23320070, 12083182117, 12083182118)
]

def tailWitnessNat : List Nat := [
  9395006, 38457, 749451, 1771324, 1742869, 457086, 1471429, 339360, 402296, 440726, 1932232, 2059693, 616552, 2580124, 848435, 3489576, 1915973, 928087, 1071183, 614447
]

def upperNegHTree (tree : TaylorTree) (tNum : Nat) : Nat :=
  (radiiDataNat.foldl (fun acc (wNeg, wMag, lo, hi) =>
    let arg := Nat.div (Nat.mul tNum lo) 1048576
    let diff := Nat.sub (Nat.mul tNum hi) (Nat.mul arg 1048576)
    let errNat := Nat.div (Nat.add diff 262143) 262144
    let jiv := ivWiden (evalJ0Tree tree arg) errNat
    let signed := if wNeg then ivNeg jiv else jiv
    ivAdd bEv acc (ivMulNat bEv signed wMag)) (bEv, bEv)).1

def targetUpperNegH : Nat := 289008540339666944

def checkNatTreeWith (evalFn : Nat → Nat) : NatTree → Nat → Nat → Option (Nat × Nat)
  | .leaf nxtNat, prevNat, prevHi =>
      if !(Nat.ble (Nat.add prevNat 1) nxtNat) then none
      else
        let nxtHi := evalFn nxtNat
        let hi := if Nat.ble prevHi nxtHi then nxtHi else prevHi
        let dt := Nat.sub nxtNat prevNat
        let curvLoss :=
          Nat.div (Nat.add 16777215 (Nat.mul 45348169566072785 (Nat.mul dt dt))) 16777216
        if !(Nat.ble (Nat.add hi curvLoss) targetUpperNegH) then none
        else some (nxtNat, nxtHi)
  | .node l r, prevNat, prevHi =>
      match checkNatTreeWith evalFn l prevNat prevHi with
      | none => none
      | some (midNat, midHi) => checkNatTreeWith evalFn r midNat midHi

def checkNatTree (tree : TaylorTree) : NatTree → Nat → Nat → Option (Nat × Nat) :=
  checkNatTreeWith (upperNegHTree tree)

def checkFreqBandWith (ct : CenterTree) (cMin cMax startT endT : Nat) (grid : NatTree) : Bool :=
  let tree := buildTaylorRange cMin cMax 1024 0 ct
  match checkNatTreeWith (upperNegHTree tree) grid startT (upperNegHTree tree startT) with
  | none => false
  | some (finT, _) => Nat.beq finT endT

def checkFreqBand (cMin cMax startT endT : Nat) (grid : NatTree) : Bool :=
  checkFreqBandWith besselCenterTree cMin cMax startT endT grid

end

end TruthMines.UnitEquilateralTriangleDensity
