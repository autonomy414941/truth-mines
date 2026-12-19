import TruthMines.UnconditionalPrimeGaps.BitKronecker2D

/-!
# Mathlib-Free Zero-Cache 2-Probe Chebyshev Surrogate Builder (`BitK2Surrogate`)

Pure `Init`-only computational engine building certified `S = 88` `56 × 56` 2D Chebyshev
surrogates `(C_xy_I, C_qy_I, C_xy_II, C_qy_II)` and rigorous error radii `(eps_I, eps_II)`
for `probe2KernelR_trunc` on Region I (`0 ≤ y ≤ cMax`, `y ≤ x ≤ α49`) and Region II
(`cMax ≤ y ≤ x ≤ α49`), plus `11 × 11` panel supremum verifiers.

Every intermediate integer/natural value is forced to an atomic GMP literal via `kForceNat`
(`kForceNat n k = k n` definitionally by `rfl`) and all tuple returns are destructured via
`match` (`Prod.casesOn`), keeping `m_whnf_cache` growth at zero during `decide +kernel`.
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Definitional (`rfl`) Zero-Cache GMP Forcing Primitives -/

def kForceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match Nat.add n 1 with
  | 0 => k 0
  | v + 1 => k v

theorem kForceNat_eq {α : Type} (n : Nat) (k : Nat → α) : kForceNat n k = k n := rfl

def bFastPow2 (s : Nat) : Nat :=
  if Nat.ble s 256 then Nat.pow 2 s
  else if Nat.blt s 65536 then
    kForceNat (Nat.pow 2 256) fun p256 =>
      Nat.mul (Nat.pow p256 (Nat.div s 256)) (Nat.pow 2 (Nat.mod s 256))
  else
    kForceNat (Nat.pow 2 256) fun p256 =>
    kForceNat (Nat.pow p256 256) fun p65536 =>
      Nat.mul (Nat.mul (Nat.pow p65536 (Nat.div s 65536))
                       (Nat.pow p256 (Nat.mod (Nat.div s 256) 256)))
              (Nat.pow 2 (Nat.mod s 256))

def kForceInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | .ofNat n => kForceNat n fun n' => k (.ofNat n')
  | .negSucc n => kForceNat n fun n' => k (.negSucc n')

theorem kForceInt_eq {α : Type} (z : Int) (k : Int → α) : kForceInt z k = k z := by
  cases z <;> simp [kForceInt, kForceNat_eq]

def kForceListIntAux : List Int → List Int → List Int
  | [], acc => acc.reverse
  | z :: zs, acc => kForceInt z fun z' => kForceListIntAux zs (z' :: acc)

def kForceListInt (zs : List Int) : List Int :=
  kForceListIntAux zs []

def kForceMatIntAux : List (List Int) → List (List Int) → List (List Int)
  | [], acc => acc.reverse
  | r :: rs, acc =>
      let r' := kForceListInt r
      kForceMatIntAux rs (r' :: acc)

def kForceMatInt (M : List (List Int)) : List (List Int) :=
  kForceMatIntAux M []

def kForceTube1D (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, e) =>
      let cs' := kForceListInt cs
      kForceNat e fun e' => (cs', e')

def kForceTube2D (T : List (List Int) × Nat) : List (List Int) × Nat :=
  match T with
  | (M, e) =>
      let M' := kForceMatInt M
      kForceNat e fun e' => (M', e')

/-! ## Section 2: `Init`-Only 1D Chebyshev Polynomial & Tube Primitives -/

def bCeilDiv (a b : Nat) : Nat :=
  let v := Nat.div (Nat.sub (Nat.add a b) 1) b
  kForceNat v fun v' => v'

def bPadTake : Nat → List Int → List Int
  | 0, _ => []
  | m + 1, [] => 0 :: bPadTake m []
  | m + 1, x :: xs => x :: bPadTake m xs

def bChebAddAux : List Int → List Int → List Int → List Int
  | [], bs, acc => acc.reverse ++ bs
  | as, [], acc => acc.reverse ++ as
  | a :: as, b :: bs, acc =>
      kForceInt (a + b) fun v => bChebAddAux as bs (v :: acc)

def bChebAdd (as bs : List Int) : List Int :=
  bChebAddAux as bs []

def bChebScaleAux (c : Int) : List Int → List Int → List Int
  | [], acc => acc.reverse
  | a :: as, acc =>
      kForceInt (c * a) fun v => bChebScaleAux c as (v :: acc)

def bChebScale (c : Int) (as : List Int) : List Int :=
  bChebScaleAux c as []

def bChebSub (as bs : List Int) : List Int :=
  bChebAdd as (bChebScale (-1) bs)

def bChebL1Aux : List Int → Nat → Nat
  | [], acc => acc
  | c :: cs, acc =>
      kForceNat (Nat.add acc c.natAbs) fun acc' => bChebL1Aux cs acc'

def bChebL1 (cs : List Int) : Nat :=
  bChebL1Aux cs 0

def bChebSumAux : List Int → Int → Int
  | [], acc => acc
  | c :: cs, acc =>
      kForceInt (acc + c) fun acc' => bChebSumAux cs acc'

def bChebSum (cs : List Int) : Int :=
  bChebSumAux cs 0

def bChebRevAux : Bool → List Int → List Int → List Int
  | _, [], acc => acc.reverse
  | neg, c :: cs, acc =>
      let v := if neg then -c else c
      kForceInt v fun v' => bChebRevAux (!neg) cs (v' :: acc)

def bChebRev (cs : List Int) : List Int :=
  bChebRevAux false cs []

def bShiftDownErr (eHi sh : Nat) (cHi cLo : List Int) : Nat :=
  let scNat := bFastPow2 sh
  let scInt : Int := Int.ofNat scNat
  let diff := bChebSub cHi (bChebScale scInt cLo)
  bCeilDiv (Nat.add eHi (bChebL1 diff)) scNat

def bDivListIntAux (num : Int) (denInt : Int) : List Int → List Int → List Int
  | [], acc => acc.reverse
  | c :: cs, acc =>
      kForceInt ((num * c) / denInt) fun q => bDivListIntAux num denInt cs (q :: acc)

def bDivListInt (num : Int) (den : Nat) (cs : List Int) : List Int :=
  bDivListIntAux num (Int.ofNat den) cs []

def bNatDist (m n : Nat) : Nat :=
  Nat.add (Nat.sub m n) (Nat.sub n m)

def bChebAddAt : Nat → Int → List Int → List Int
  | 0, v, [] => [v]
  | 0, v, a :: as =>
      kForceInt (a + v) fun s => s :: as
  | n + 1, v, [] => 0 :: bChebAddAt n v []
  | n + 1, v, a :: as => a :: bChebAddAt n v as

def bChebMulRow (m : Nat) (a : Int) : Nat → List Int → List Int → List Int
  | _, [], acc => acc
  | n, b :: bs, acc =>
      if b == 0 then
        bChebMulRow m a (Nat.add n 1) bs acc
      else
        kForceInt (a * b) fun p =>
          let acc1 := bChebAddAt (Nat.add m n) p (bChebAddAt (bNatDist m n) p acc)
          bChebMulRow m a (Nat.add n 1) bs acc1

def bChebMulAux (bs : List Int) : Nat → List Int → List Int → List Int
  | _, [], acc => acc
  | m, a :: as, acc =>
      if a == 0 then
        bChebMulAux bs (Nat.add m 1) as acc
      else
        let acc' := kForceListInt (bChebMulRow m a 0 bs acc)
        bChebMulAux bs (Nat.add m 1) as acc'

def bTrimZerosAux : List Int → List Int
  | [] => []
  | 0 :: xs => bTrimZerosAux xs
  | x :: xs => (x :: xs).reverse

def bTrimZeros (xs : List Int) : List Int :=
  bTrimZerosAux xs.reverse

def kBitPack : List Nat → List Nat → Nat × List Nat
  | _, [] => (0, [])
  | [], x :: xs => (x, xs)
  | s :: ps, x :: xs =>
      match kBitPack ps (x :: xs) with
      | (lo, []) => (lo, [])
      | (lo, y :: ys) =>
          match kBitPack ps (y :: ys) with
          | (hi, xs2) =>
              kForceNat (Nat.add lo (Nat.shiftLeft hi s)) fun res => (res, xs2)

def bChebMul (as bs : List Int) : List Int :=
  let M := as.length
  let N := bs.length
  if Nat.ble M 4 || Nat.ble N 4 then
    bChebMulAux bs 0 as []
  else
    match bSplitPosNeg1D as, bSplitPosNeg1D bs with
    | (aP, aN), (bP, bN) =>
        let sA := Nat.add (bRowSumNat aP) (bRowSumNat aN)
        let sB := Nat.add (bRowSumNat bP) (bRowSumNat bN)
        if Nat.beq sA 0 || Nat.beq sB 0 then
          []
        else
          let lim := bFastPow2 208
          let L := Nat.sub (Nat.add M N) 1
          if Nat.ble L 256 && Nat.blt (Nat.mul sA sB) lim then
            let sh128 : List Nat := [13312, 6656, 3328, 1664, 832, 416, 208]
            let sh := if Nat.ble L 128 then sh128 else 26624 :: sh128
            let span := if Nat.ble L 128 then 128 else 256
            match bSplitPosNeg1D bs.reverse with
            | (rbP, rbN) =>
                kForceNat (kBitPack sh aP).1 fun paP =>
                kForceNat (kBitPack sh aN).1 fun paN =>
                kForceNat (kBitPack sh bP).1 fun pbP =>
                kForceNat (kBitPack sh bN).1 fun pbN =>
                kForceNat (kBitPack sh rbP).1 fun prP =>
                kForceNat (kBitPack sh rbN).1 fun prN =>
                kForceNat (Nat.add (Nat.mul paP pbP) (Nat.mul paN pbN)) fun abP =>
                kForceNat (Nat.add (Nat.mul paP pbN) (Nat.mul paN pbP)) fun abN =>
                kForceNat (Nat.add (Nat.mul paP prP) (Nat.mul paN prN)) fun arP =>
                kForceNat (Nat.add (Nat.mul paP prN) (Nat.mul paN prP)) fun arN =>
                  let cCauchy := bVecSubNatToZ (bitUnpackWin sh 0 span 0 L abP [])
                                               (bitUnpackWin sh 0 span 0 L abN [])
                  let cCross  := bVecSubNatToZ (bitUnpackWin sh 0 span 0 L arP [])
                                               (bitUnpackWin sh 0 span 0 L arN [])
                  let nSub1 := Nat.sub N 1
                  let cCrossPos := listDropNat nSub1 cCross
                  let cCrossNeg := (0 : Int) :: (listTakeNat nSub1 cCross).reverse
                  bTrimZeros (bChebAdd cCauchy (bChebAdd cCrossPos cCrossNeg))
          else
            bChebMulAux bs 0 as []

def bTubeAdd (t1 t2 : List Int × Nat) : List Int × Nat :=
  match t1, t2 with
  | (c1, e1), (c2, e2) =>
      kForceNat (Nat.add e1 e2) fun e => (bChebAdd c1 c2, e)

def bTubeScale (k : Int) (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (c, e) =>
      kForceNat (Nat.mul k.natAbs e) fun e' => (bChebScale k c, e')

def bTubeSub (t1 t2 : List Int × Nat) : List Int × Nat :=
  bTubeAdd t1 (bTubeScale (-1) t2)

def bTubeDivNat (den : Nat) (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, e) =>
      let cOut := bDivListInt 1 den cs
      kForceNat (Nat.add (bCeilDiv e den) cs.length) fun eOut => (cOut, eOut)

def bTubeTrunc (nKeep : Nat) (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, e) =>
      let cLo := kForceListInt (listTakeNat nKeep cs)
      let eLo := bShiftDownErr e 0 cs cLo
      (cLo, eLo)

def bTubeEvalAtEnd (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, e) => ([bChebSum cs], e)

def bTubeRevExact (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, e) => (bChebRev cs, e)

def bTubeMul88 (nKeep : Nat) (t1 t2 : List Int × Nat) : List Int × Nat :=
  match t1, t2 with
  | (c1, e1), (c2, e2) =>
      let c12 := bChebMul c1 c2
      let l1_1 := bChebL1 c1
      let l1_2 := bChebL1 c2
      let e177 := Nat.mul 2 (Nat.add (Nat.mul e1 (Nat.add l1_2 e2)) (Nat.mul l1_1 e2))
      let sh89 := bFastPow2 89
      let cLo := bDivListInt 1 sh89 (listTakeNat nKeep c12)
      let eLo := bShiftDownErr e177 89 c12 cLo
      (cLo, eLo)

def bPolyIntStep (num : Int) (den : Nat) : Nat → List Int → Int → List Int → Int × List Int
  | _, [], c0, revHi => (c0, revHi)
  | 0, c :: cs, c0, revHi =>
      kForceInt ((num * c) / Int.ofNat den) fun q =>
      kForceInt (c0 + q) fun c0' =>
        bPolyIntStep num den 1 cs c0' (q :: revHi)
  | 1, c :: cs, c0, revHi =>
      kForceInt ((num * c) / Int.ofNat (Nat.mul 4 den)) fun q =>
      kForceInt (c0 - q) fun c0' =>
        bPolyIntStep num den 2 cs c0' (q :: revHi)
  | m + 2, c :: cs, c0, revHi =>
      let m1 := Nat.add m 1
      let m3 := Nat.add m 3
      let sgn : Int := if Nat.beq (Nat.mod (Nat.add m 2) 2) 0 then 1 else -1
      kForceInt ((num * c) / Int.ofNat (Nat.mul (Nat.mul 2 m3) den)) fun qHi =>
      kForceInt ((num * c) / Int.ofNat (Nat.mul (Nat.mul 2 m1) den)) fun qLo =>
      kForceInt ((num * sgn * c) / Int.ofNat (Nat.mul (Nat.mul m1 m3) den)) fun q0 =>
      match revHi with
      | top1 :: top2 :: rest =>
          kForceInt (c0 - q0) fun c0' =>
          kForceInt (top2 - qLo) fun top2' =>
            bPolyIntStep num den m3 cs c0' (qHi :: top1 :: top2' :: rest)
      | _ => (c0, revHi)

def bFinishPolyInt (c0 : Int) (revHi : List Int) : List Int :=
  match revHi.reverse with
  | [] => [c0]
  | a0 :: rest =>
      kForceInt (a0 + c0) fun a0' => a0' :: rest

def bPolyIntZ (num : Int) (den : Nat) (cs : List Int) : List Int :=
  match bPolyIntStep num den 0 cs 0 [0] with
  | (c0, revHi) => bFinishPolyInt c0 revHi

def bPolyIntTube (num : Int) (den : Nat) (t : List Int × Nat) : List Int × Nat :=
  match t with
  | (cs, eps) =>
      let cOut := bPolyIntZ num den cs
      let err := Nat.add (bCeilDiv (Nat.mul (Nat.mul 2 num.natAbs) eps) den) (Nat.mul 3 cs.length)
      kForceNat err fun err' => (cOut, err')

/-! ## Section 3: Guarded Bit-Packed Linear Combinations, Affine Restriction, Half-Sum & `RectMat` -/

def bLinCombCols : List Int → List (List Int) → List Int
  | [], _ => []
  | _, [] => []
  | c :: cs, col :: cols =>
      let rest := bLinCombCols cs cols
      if c == 0 then rest else bChebAdd (bChebScale c col) rest

def bLinCombErrAux : List Int → List Nat → Nat → Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | c :: cs, e :: es, acc =>
      kForceNat (Nat.add acc (Nat.mul c.natAbs e)) fun acc' =>
        bLinCombErrAux cs es acc'

def bLinCombErr (cs : List Int) (es : List Nat) : Nat :=
  bLinCombErrAux cs es 0

def bPackOneSignedCol (shB : List Nat) (capLen lim : Nat) (col : List Int) :
    Bool × ((Nat × Nat × Nat × Nat) × List Int) :=
  match bSplitPosNeg1D col with
  | (colP, colN) =>
      let sP := bRowSumNat colP
      let sN := bRowSumNat colN
      if Nat.ble col.length capLen && Nat.blt sP lim && Nat.blt sN lim then
        kForceNat (bitPack shB colP).1 fun pP =>
        kForceNat (bitPack shB colN).1 fun pN =>
        kForceNat sP fun sP' =>
        kForceNat sN fun sN' =>
          (true, ((pP, pN, sP', sN'), col))
      else
        (false, ((0, 0, 0, 0), col))

def bPackSignedColsAux (shB : List Nat) (capLen lim : Nat) :
    List (List Int) → Bool → List ((Nat × Nat × Nat × Nat) × List Int) →
      Bool × List ((Nat × Nat × Nat × Nat) × List Int)
  | [], ok, acc => (ok, acc.reverse)
  | col :: cols, ok, acc =>
      match bPackOneSignedCol shB capLen lim col with
      | (ok1, item) => bPackSignedColsAux shB capLen lim cols (ok && ok1) (item :: acc)

def bAccumPackedCols :
    List Int → List ((Nat × Nat × Nat × Nat) × List Int) →
      Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | [], _, accP, accN, sP, sN => (accP, accN, sP, sN)
  | _, [], accP, accN, sP, sN => (accP, accN, sP, sN)
  | c :: cs, ((pP, pN, cSP, cSN), _) :: pCols, accP, accN, sP, sN =>
      match c with
      | .ofNat m =>
          if Nat.beq m 0 then
            bAccumPackedCols cs pCols accP accN sP sN
          else
            kForceNat (Nat.add accP (Nat.mul m pP)) fun accP' =>
            kForceNat (Nat.add accN (Nat.mul m pN)) fun accN' =>
            kForceNat (Nat.add sP (Nat.mul m cSP)) fun sP' =>
            kForceNat (Nat.add sN (Nat.mul m cSN)) fun sN' =>
              bAccumPackedCols cs pCols accP' accN' sP' sN'
      | .negSucc k =>
          let m := Nat.add k 1
          kForceNat (Nat.add accP (Nat.mul m pN)) fun accP' =>
          kForceNat (Nat.add accN (Nat.mul m pP)) fun accN' =>
          kForceNat (Nat.add sP (Nat.mul m cSN)) fun sP' =>
          kForceNat (Nat.add sN (Nat.mul m cSP)) fun sN' =>
            bAccumPackedCols cs pCols accP' accN' sP' sN'

def bLinCombPacked (okCols : Bool) (shB : List Nat) (lim nOut : Nat)
    (coeffs : List Int) (pCols : List ((Nat × Nat × Nat × Nat) × List Int)) : List Int :=
  let span := bSpan shB
  match bAccumPackedCols coeffs pCols 0 0 0 0 with
  | (accP, accN, sAccP, sAccN) =>
      if okCols && Nat.ble nOut span && Nat.blt sAccP lim && Nat.blt sAccN lim then
        let uP := bitUnpackWin shB 0 span 0 nOut accP []
        let uN := bitUnpackWin shB 0 span 0 nOut accN []
        kForceListInt (bPadTake nOut (bVecSubNatToZ uP uN))
      else
        kForceListInt (bPadTake nOut (bLinCombCols coeffs (pCols.map Prod.snd)))

/-! ### Fast Affine Chebyshev Composition (`bAffCtx`, `bApplyAff`, `bAffineTubeDirect`) -/

def bAffineBasisAux (u : List Int) (q2 : Int) :
    Nat → List Int → List Int → List (List Int) → List (List Int)
  | 0, _, _, acc => acc.reverse
  | k + 1, qk, qkp1, acc =>
      let qkp2 := bChebSub (bChebMul u qkp1) (bChebScale q2 qk)
      bAffineBasisAux u q2 k qkp1 qkp2 (qkp2 :: acc)

def bBuildAffineBasis (nMax : Nat) (pB pA : Int) (q : Nat) : List (List Int) :=
  if Nat.beq nMax 0 then []
  else if Nat.beq nMax 1 then [[1]]
  else
    let u : List Int := [pB, pA]
    let q2 : Int := Int.ofNat (Nat.mul q q)
    bAffineBasisAux u q2 (Nat.sub nMax 2) [1] u [u, [1]]

structure BAffCtx where
  pB     : Int
  pA     : Int
  q      : Nat
  nMax   : Nat
  okCols : Bool
  shB    : List Nat
  lim    : Nat
  pCols  : List ((Nat × Nat × Nat × Nat) × List Int)

def bMkAffCtx (d bBits nMax : Nat) (pB pA : Int) (q : Nat) : BAffCtx :=
  let shB := kForceListInt ((mkShifts d bBits).map Int.ofNat) |>.map Int.toNat
  kForceNat (bFastPow2 bBits) fun lim =>
    let basis := bBuildAffineBasis nMax pB pA q
    match bPackSignedColsAux shB (bSpan shB) lim basis true [] with
    | (ok, pCols) =>
        { pB := pB, pA := pA, q := q, nMax := nMax, okCols := ok,
          shB := shB, lim := lim, pCols := pCols }

def bScaleQPowersAux (qInt : Int) : List Int → Int → List Int → Int × List Int
  | [], qPow, acc => (qPow, acc)
  | [c], qPow, acc =>
      kForceInt (c * qPow) fun sc => (qPow, sc :: acc)
  | c :: cs, qPow, acc =>
      kForceInt (c * qPow) fun sc =>
      kForceInt (qPow * qInt) fun qNext =>
        bScaleQPowersAux qInt cs qNext (sc :: acc)

/-- Scale `[c_0, c_1, ..., c_{L-1}]` to `[c_0 * q^{L-1}, c_1 * q^{L-2}, ..., c_{L-1}]` and return `q^{L-1}`. -/
def bScaleQPowers (q : Nat) (cs : List Int) : Nat × List Int :=
  match bScaleQPowersAux (Int.ofNat q) cs.reverse 1 [] with
  | (qPow, scaled) => (qPow.toNat, scaled)

def bAffineTailDirect (u : List Int) (q : Nat) :
    List Int → List Int → List Int → List Int → List Int
  | [], _, _, acc => acc
  | c :: cs, qk, qkp1, acc =>
      let qRem := Int.ofNat (q ^ cs.length)
      let acc' := if c == 0 then acc else bChebAdd acc (bChebScale (c * qRem) qk)
      match cs with
      | [] => acc'
      | _ :: _ =>
          let q2 := Int.ofNat (Nat.mul q q)
          let qkp2 := bChebSub (bChebMul u qkp1) (bChebScale q2 qk)
          bAffineTailDirect u q cs qkp1 qkp2 acc'

def bAffineTubeDirect (pB pA : Int) (q : Nat) (cs : List Int) (eps : Nat) : List Int × Nat :=
  match cs with
  | [] => ([], eps)
  | c0 :: rest =>
      let u : List Int := [pB, pA]
      let acc := bPadTake (Nat.add rest.length 1) (bAffineTailDirect u q (c0 :: rest) [1] u [])
      kForceNat (q ^ rest.length) fun qPow =>
        let outZ := bDivListInt 1 qPow acc
        kForceNat (Nat.add eps (Nat.add rest.length 1)) fun eOut => (outZ, eOut)

def bApplyAff (ctx : BAffCtx) (cs : List Int) (eps : Nat) : List Int × Nat :=
  match cs with
  | [] => ([], eps)
  | c0 :: rest =>
      let L := Nat.add rest.length 1
      if Nat.ble L ctx.nMax then
        match bScaleQPowers ctx.q (c0 :: rest) with
        | (qPow, scaledCs) =>
            let acc := bLinCombPacked ctx.okCols ctx.shB ctx.lim L scaledCs ctx.pCols
            let outZ := bDivListInt 1 qPow acc
            kForceNat (Nat.add eps L) fun eOut => (outZ, eOut)
      else
        bAffineTubeDirect ctx.pB ctx.pA ctx.q (c0 :: rest) eps

/-! ### Fast 3-Term Rectangular Matrix Convolution (`BRectPM`, `bBuildRectPM`, `bApplyConvSum`) -/

def bBuildColsRec (shInt : Int) (padSh nRows : Nat) :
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
      let cur := bChebAdd (bChebAdd ta tb) ti
      let ecur := Nat.add
        (Nat.add (Nat.add (bCeilDiv (Nat.mul k3 ep2) k1) p2.length)
                 (Nat.add (bCeilDiv (Nat.mul 2 e0) k1) col0.length))
        ri
      kForceNat ecur fun ec =>
        let cLo := bDivListIntAux 1 shInt (bPadTake nRows cur) []
        let eLo := bShiftDownErr ec padSh cur cLo
        bBuildColsRec shInt padSh nRows fuel k1 col0 e0 p1 ep1 cur ec (cLo :: accCols) (eLo :: accEs)

def bBuildRectMat (j88 : List Int) (nCols nRows padSh : Nat) : List (List Int) × List Nat :=
  kForceNat (bFastPow2 padSh) fun shNat =>
    let shInt := Int.ofNat shNat
    let jPad := bChebScale shInt j88
    let col0 := bPolyIntZ 66 125 jPad
    let e0 := Nat.mul 3 jPad.length
    let t1 := bPolyIntZ 1 1 col0
    let r1 := Nat.add (Nat.mul 2 e0) (Nat.mul 3 col0.length)
    let col1 := bChebAdd (bChebScale (-1) col0) t1
    let e1 := Nat.add e0 r1
    let t2 := bPolyIntZ 4 1 col1
    let r2 := Nat.add (Nat.mul 8 e1) (Nat.mul 3 col1.length)
    let col2 := bChebAdd col0 t2
    let e2 := Nat.add e0 r2
    let c0Lo := bDivListIntAux 1 shInt (bPadTake nRows col0) []
    let c1Lo := bDivListIntAux 1 shInt (bPadTake nRows col1) []
    let c2Lo := bDivListIntAux 1 shInt (bPadTake nRows col2) []
    let e0Lo := bShiftDownErr e0 padSh col0 c0Lo
    let e1Lo := bShiftDownErr e1 padSh col1 c1Lo
    let e2Lo := bShiftDownErr e2 padSh col2 c2Lo
    match bBuildColsRec shInt padSh nRows (Nat.sub nCols 3) 0 col0 e0 col1 e1 col2 e2
        [c2Lo, c1Lo, c0Lo] [e2Lo, e1Lo, e0Lo] with
    | (cols, es) => (listTakeNat nCols cols, listTakeNat nCols es)

structure BRectPM where
  nCols  : Nat
  nRows  : Nat
  eJ     : Nat
  l1J    : Nat
  okCols : Bool
  pCols  : List ((Nat × Nat × Nat × Nat) × List Int)
  es     : List Nat

def bMkRectPM (shConv : List Nat) (limConv nCols nRows padSh : Nat) (tJ : List Int × Nat) : BRectPM :=
  match bTubeTrunc nCols tJ with
  | (j88, eJ) =>
      let l1J := bCeilDiv (Nat.mul 132 (Nat.add (bChebL1 j88) eJ)) 125
      match bBuildRectMat j88 nCols nRows padSh with
      | (cols, es) =>
          match bPackSignedColsAux shConv (bSpan shConv) limConv cols true [] with
          | (ok, pCols) =>
              { nCols := cols.length, nRows := nRows, eJ := eJ, l1J := l1J,
                okCols := ok, pCols := pCols, es := es }

/-- Apply a single `BRectPM` to `tP`, matching `applyRectConv` + truncation to `nOut`. -/
def bApplyPM (shConv : List Nat) (limConv nOut : Nat) (pm : BRectPM) (tP : List Int × Nat) :
    List Int × Nat :=
  match tP with
  | (cPFull, ePFull) =>
      let cP := kForceListInt (listTakeNat pm.nCols cPFull)
      let eP := bShiftDownErr ePFull 0 cPFull cP
      let supP := Nat.add (bChebL1 cP) eP
      let p88 := bFastPow2 88
      let errJ := bCeilDiv (Nat.mul (Nat.mul 132 pm.eJ) supP) (Nat.mul 125 p88)
      let l1Jp := Nat.add pm.l1J (bCeilDiv (Nat.mul 132 pm.eJ) 125)
      let errPt := bCeilDiv (Nat.mul eP l1Jp) p88
      let combHi := bLinCombPacked pm.okCols shConv limConv pm.nRows cP pm.pCols
      let ecombHi := bLinCombErr cP pm.es
      let cOutFull := bDivListInt 1 p88 combHi
      let eOutFull := Nat.add (Nat.add errJ errPt) (bShiftDownErr ecombHi 88 combHi cOutFull)
      bTubeTrunc nOut (cOutFull, eOutFull)

/-- Multi-pair sum `∑_k conv0(J_k, P_k)` on `[0, α49]` (or `mult2a = 2` on `[0, 2*α49]`),
    batching all `(pm_k, cP_k)` into ONE `bAccumPackedCols` + ONE `bitUnpackWin`! -/
def bAccumPMPairs :
    List (BRectPM × (List Int × Nat)) → Bool → Nat → Nat → Nat → Nat → Nat → Nat →
      List (List Int × List (List Int)) →
      Bool × Nat × Nat × Nat × Nat × Nat × Nat × List (List Int × List (List Int))
  | [], ok, accP, accN, sP, sN, ePert, eComb, rawAcc =>
      (ok, accP, accN, sP, sN, ePert, eComb, rawAcc.reverse)
  | (pm, (cPFull, ePFull)) :: rest, ok, accP, accN, sP, sN, ePert, eComb, rawAcc =>
      let cP := kForceListInt (listTakeNat pm.nCols cPFull)
      let eP := bShiftDownErr ePFull 0 cPFull cP
      let l1cP := bChebL1 cP
      if Nat.beq l1cP 0 && Nat.beq eP 0 then
        bAccumPMPairs rest ok accP accN sP sN ePert eComb rawAcc
      else
        let supP := Nat.add l1cP eP
        let p88 := bFastPow2 88
        let errJ := bCeilDiv (Nat.mul (Nat.mul 132 pm.eJ) supP) (Nat.mul 125 p88)
        let l1Jp := Nat.add pm.l1J (bCeilDiv (Nat.mul 132 pm.eJ) 125)
        let errPt := bCeilDiv (Nat.mul eP l1Jp) p88
        let ec1 := bLinCombErr cP pm.es
        match bAccumPackedCols cP pm.pCols accP accN sP sN with
        | (accP', accN', sP', sN') =>
            kForceNat (Nat.add ePert (Nat.add errJ errPt)) fun ePert' =>
            kForceNat (Nat.add eComb ec1) fun eComb' =>
              bAccumPMPairs rest (ok && pm.okCols) accP' accN' sP' sN' ePert' eComb'
                ((cP, pm.pCols.map Prod.snd) :: rawAcc)

def bRawSumPairs : List (List Int × List (List Int)) → List Int → List Int
  | [], acc => acc
  | (cP, cols) :: rest, acc => bRawSumPairs rest (bChebAdd acc (bLinCombCols cP cols))

def bApplyPMSum (mult2a : Nat) (shConv : List Nat) (limConv nRowsPM nOut : Nat)
    (pairs : List (BRectPM × (List Int × Nat))) : List Int × Nat :=
  let span := bSpan shConv
  match bAccumPMPairs pairs true 0 0 0 0 0 0 [] with
  | (okAll, accP, accN, sAccP, sAccN, ePert, eComb, rawPairs) =>
      let combHi :=
        if okAll && Nat.ble nRowsPM span && Nat.blt sAccP limConv && Nat.blt sAccN limConv then
          let uP := bitUnpackWin shConv 0 span 0 nRowsPM accP []
          let uN := bitUnpackWin shConv 0 span 0 nRowsPM accN []
          kForceListInt (bPadTake nRowsPM (bVecSubNatToZ uP uN))
        else
          kForceListInt (bPadTake nRowsPM (bRawSumPairs rawPairs []))
      let p88 := bFastPow2 88
      let cLo := bDivListInt 1 p88 (listTakeNat nOut combHi)
      let eOut1 := Nat.add ePert (bShiftDownErr eComb 88 combHi cLo)
      if Nat.beq mult2a 2 then
        bTubeScale 2 (cLo, eOut1)
      else
        kForceNat eOut1 fun e' => (cLo, e')

/-! ### Fast 2D Matrix & Half-Sum (`[0, 2*α] → [0, α] × [0, α]`) Primitives -/

def bMkZeroRow : Nat → List Int → List Int
  | 0, acc => acc
  | k + 1, acc => bMkZeroRow k (0 :: acc)

def bMat2DZeroAux (nCols : Nat) : Nat → List (List Int) → List (List Int)
  | 0, acc => acc
  | r + 1, acc => bMat2DZeroAux nCols r (bMkZeroRow nCols [] :: acc)

def bMat2DZero (nRows nCols : Nat) : List (List Int) :=
  bMat2DZeroAux nCols nRows []

def bTube2DZero (nRows nCols : Nat) : List (List Int) × Nat :=
  (bMat2DZero nRows nCols, 0)

def bMat2DL1Aux : List (List Int) → Nat → Nat
  | [], acc => acc
  | r :: rs, acc =>
      kForceNat (Nat.add acc (bChebL1 r)) fun acc' => bMat2DL1Aux rs acc'

def bMat2DL1 (M : List (List Int)) : Nat :=
  bMat2DL1Aux M 0

def bMat2DAddAux : List (List Int) → List (List Int) → List (List Int) → List (List Int)
  | [], B, acc => acc.reverse ++ B
  | A, [], acc => acc.reverse ++ A
  | r :: rs, s :: ss, acc => bMat2DAddAux rs ss (bChebAdd r s :: acc)

def bMat2DAdd (A B : List (List Int)) : List (List Int) :=
  bMat2DAddAux A B []

def bTube2DAdd (A B : List (List Int) × Nat) : List (List Int) × Nat :=
  match A, B with
  | (MA, eA), (MB, eB) =>
      kForceNat (Nat.add eA eB) fun e => (bMat2DAdd MA MB, e)

def bMat2DEntCount : List (List Int) → Nat → Nat
  | [], acc => acc
  | r :: rs, acc => bMat2DEntCount rs (Nat.add acc r.length)

def bMat2DScaleDivAux (num : Int) (den : Nat) : List (List Int) → List (List Int) → List (List Int)
  | [], acc => acc.reverse
  | r :: rs, acc => bMat2DScaleDivAux num den rs (bDivListInt num den r :: acc)

def bTube2DScaleDiv (num : Int) (den : Nat) (T : List (List Int) × Nat) : List (List Int) × Nat :=
  match T with
  | (M, e) =>
      let MOut := bMat2DScaleDivAux num den M []
      let nEnt := bMat2DEntCount M 0
      let eOut := Nat.add (bCeilDiv (Nat.mul num.natAbs e) den) nEnt
      kForceNat eOut fun e' => (MOut, e')

def bPeelHeads : List (List Int) → List Int → List (List Int) → List Int × List (List Int)
  | [], accH, accT => (accH.reverse, accT.reverse)
  | [] :: rs, accH, accT => bPeelHeads rs (0 :: accH) ([] :: accT)
  | (x :: xs) :: rs, accH, accT => bPeelHeads rs (x :: accH) (xs :: accT)

def bMat2DTransposeLoop : Nat → List (List Int) → List (List Int) → List (List Int)
  | 0, _, acc => acc.reverse
  | k + 1, M, acc =>
      match bPeelHeads M [] [] with
      | (col, tails) => bMat2DTransposeLoop k tails (col :: acc)

/-- Transpose `M` (`nRows × nCols`) into an `nCols × nRows` matrix (`M^T[j][i] = M[i][j]`). -/
def bMat2DTranspose (nRows nCols : Nat) (M : List (List Int)) : List (List Int) :=
  let Mpad := listTakeNat nRows M ++ bMat2DZero (Nat.sub nRows ( Nat.min nRows M.length )) 0
  bMat2DTransposeLoop nCols Mpad []

def bTube2DOuterRows (cy : List Int) (sh88 : Nat) :
    List Int → List (List Int) → Nat → List (List Int) × Nat
  | [], accM, remAcc => (accM.reverse, remAcc)
  | xi :: xs, accM, remAcc =>
      let rHi := bChebScale xi cy
      let rLo := bDivListInt 1 sh88 rHi
      let diff := bChebSub rHi (bChebScale (Int.ofNat sh88) rLo)
      kForceNat (Nat.add remAcc (bChebL1 diff)) fun remAcc' =>
        bTube2DOuterRows cy sh88 xs (rLo :: accM) remAcc'

def bTube2DOuterRect (nRows nCols : Nat) (txIn tyIn : List Int × Nat) : List (List Int) × Nat :=
  match bTubeTrunc nRows txIn, bTubeTrunc nCols tyIn with
  | (tx0, ex), (ty0, ey) =>
      let cx := kForceListInt (bPadTake nRows tx0)
      let cy := kForceListInt (bPadTake nCols ty0)
      let sh88 := bFastPow2 88
      match bTube2DOuterRows cy sh88 cx [] 0 with
      | (M, remL1) =>
          let eProd := Nat.add (Nat.mul ex (Nat.add (bChebL1 cy) ey)) (Nat.mul (bChebL1 cx) ey)
          let eOut := bCeilDiv (Nat.add eProd remL1) sh88
          (M, eOut)

def bTube2DOuter (n : Nat) (txIn tyIn : List Int × Nat) : List (List Int) × Nat :=
  bTube2DOuterRect n n txIn tyIn

def bMat2DAddRowAt : Nat → List Int → List (List Int) → List (List Int)
  | 0, row, [] => [row]
  | 0, row, r :: rs => bChebAdd r row :: rs
  | i + 1, row, [] => [] :: bMat2DAddRowAt i row []
  | i + 1, row, r :: rs => r :: bMat2DAddRowAt i row rs

def bMat2DMul2XAux : Nat → List (List Int) → List (List Int) → List (List Int)
  | _, [], acc => acc
  | i, r :: rs, acc =>
      let acc1 := bMat2DAddRowAt (Nat.add i 1) r (bMat2DAddRowAt (bNatDist i 1) r acc)
      bMat2DMul2XAux (Nat.add i 1) rs acc1

def bMat2DMul2YAux : List (List Int) → List (List Int) → List (List Int)
  | [], acc => acc.reverse
  | r :: rs, acc => bMat2DMul2YAux rs (bChebMul [0, 1] r :: acc)

def bMat2DMul2XPlusY (M : List (List Int)) : List (List Int) :=
  kForceMatInt (bMat2DAdd (bMat2DMul2XAux 0 M []) (bMat2DMul2YAux M []))

def bMat2DScaleAux (c : Int) : List (List Int) → List (List Int) → List (List Int)
  | [], acc => acc.reverse
  | r :: rs, acc => bMat2DScaleAux c rs (bChebScale c r :: acc)

def bBuildHSBasisAux :
    Nat → List (List Int) → List (List Int) → List (List (List Int)) → List (List (List Int))
  | 0, _, _, acc => acc.reverse
  | k + 1, tk, tk1, acc =>
      let tk2 := kForceMatInt (bMat2DAdd (bMat2DMul2XPlusY tk1) (bMat2DScaleAux (-4) tk []))
      bBuildHSBasisAux k tk1 tk2 (tk2 :: acc)

def bBuildHSBasis (nMax : Nat) : List (List (List Int)) :=
  if Nat.beq nMax 0 then []
  else if Nat.beq nMax 1 then [[[1]]]
  else
    let t0 : List (List Int) := [[1]]
    let t1 : List (List Int) := [[0, 1], [1]]
    bBuildHSBasisAux (Nat.sub nMax 2) t0 t1 [t1, t0]

def bCollectHSRowCols (rowIdx : Nat) : List (List (List Int)) → List (List Int) → List (List Int)
  | [], acc => acc.reverse
  | M :: Ms, acc => bCollectHSRowCols rowIdx Ms (M.getD rowIdx [] :: acc)

structure BHalfSumCtx where
  nMax : Nat
  shHS : List Nat
  lim  : Nat
  rows : List (Bool × List ((Nat × Nat × Nat × Nat) × List Int))

def bMkHalfSumRows (shHS : List Nat) (span lim nMax : Nat) (basis : List (List (List Int))) :
    Nat → List (Bool × List ((Nat × Nat × Nat × Nat) × List Int)) →
      List (Bool × List ((Nat × Nat × Nat × Nat) × List Int))
  | 0, acc => acc.reverse
  | rem + 1, acc =>
      let rowIdx := Nat.sub nMax (Nat.add rem 1)
      let colsForRow := bCollectHSRowCols rowIdx (listDropNat rowIdx basis) []
      let packed := bPackSignedColsAux shHS span lim colsForRow true []
      bMkHalfSumRows shHS span lim nMax basis rem (packed :: acc)

def bMkHalfSumCtx (d bBits nMax : Nat) : BHalfSumCtx :=
  let shHS := kForceListInt ((mkShifts d bBits).map Int.ofNat) |>.map Int.toNat
  kForceNat (bFastPow2 bBits) fun lim =>
    let basis := bBuildHSBasis nMax
    let rows := bMkHalfSumRows shHS (bSpan shHS) lim nMax basis nMax []
    { nMax := nMax, shHS := shHS, lim := lim, rows := rows }

def bScale2PowersAux : Nat → List Int → List Int → List Int
  | _, [], acc => acc.reverse
  | sh, c :: cs, acc =>
      let sc := if c == 0 then (0 : Int) else c * Int.ofNat (bFastPow2 sh)
      kForceInt sc fun sc' => bScale2PowersAux (Nat.sub sh 1) cs (sc' :: acc)

def bEvalHSRows (ctx : BHalfSumCtx) (L rKeep cKeep scNat : Nat) (scInt : Int) (scaledCs : List Int) :
    Nat → List (Bool × List ((Nat × Nat × Nat × Nat) × List Int)) →
      List (List Int) → Nat → List (List Int) × Nat
  | _, [], accM, remL1 =>
      let padRows := bMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
      (accM.reverse ++ padRows, remL1)
  | i, (okRow, pColsRow) :: restRows, accM, remL1 =>
      if Nat.ble L i then
        let padRows := bMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
        (accM.reverse ++ padRows, remL1)
      else
        let csTail := listDropNat i scaledCs
        let rowLen := Nat.sub L i
        let rowHi := bLinCombPacked okRow ctx.shHS ctx.lim rowLen csTail pColsRow
        if Nat.blt i rKeep then
          let rowLo := bPadTake cKeep (bDivListInt 1 scNat (listTakeNat cKeep rowHi))
          let diff := bChebSub rowHi (bChebScale scInt rowLo)
          kForceNat (Nat.add remL1 (bChebL1 diff)) fun remL1' =>
            bEvalHSRows ctx L rKeep cKeep scNat scInt scaledCs (Nat.add i 1) restRows
              (rowLo :: accM) remL1'
        else
          kForceNat (Nat.add remL1 (bChebL1 rowHi)) fun remL1' =>
            bEvalHSRows ctx L rKeep cKeep scNat scInt scaledCs (Nat.add i 1) restRows
              accM remL1'

def bHalfSumTailDirect : List Int → List (List Int) → List (List Int) → List (List Int) → List (List Int)
  | [], _, _, acc => acc
  | c :: cs, tk, tk1, acc =>
      let sc := c * Int.ofNat (bFastPow2 cs.length)
      let acc' := if c == 0 then acc else bMat2DAdd acc (bMat2DScaleAux sc tk [])
      match cs with
      | [] => acc'
      | _ :: _ =>
          let tk2 := bMat2DAdd (bMat2DMul2XPlusY tk1) (bMat2DScaleAux (-4) tk [])
          bHalfSumTailDirect cs tk1 tk2 acc'

def bTruncHalfSumDirect (rKeep cKeep scNat : Nat) (scInt : Int) :
    Nat → List (List Int) → List (List Int) → Nat → List (List Int) × Nat
  | _, [], accM, remL1 =>
      let padRows := bMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
      (accM.reverse ++ padRows, remL1)
  | i, rowHi :: rs, accM, remL1 =>
      if Nat.blt i rKeep then
        let rowLo := bPadTake cKeep (bDivListInt 1 scNat (listTakeNat cKeep rowHi))
        let diff := bChebSub rowHi (bChebScale scInt rowLo)
        kForceNat (Nat.add remL1 (bChebL1 diff)) fun remL1' =>
          bTruncHalfSumDirect rKeep cKeep scNat scInt (Nat.add i 1) rs (rowLo :: accM) remL1'
      else
        kForceNat (Nat.add remL1 (bChebL1 rowHi)) fun remL1' =>
          bTruncHalfSumDirect rKeep cKeep scNat scInt (Nat.add i 1) rs accM remL1'

def bApplyHalfSum2D (ctx : BHalfSumCtx) (nInMax rKeep cKeep : Nat) (t2aIn : List Int × Nat) :
    List (List Int) × Nat :=
  match bTubeTrunc nInMax t2aIn with
  | ([], eps) => (bMat2DZero rKeep cKeep, eps)
  | (c0 :: rest, eps) =>
      let L := Nat.add rest.length 1
      let sh := rest.length
      kForceNat (bFastPow2 sh) fun scNat =>
        let scInt := Int.ofNat scNat
        if Nat.ble L ctx.nMax then
          let scaledCs := bScale2PowersAux sh (c0 :: rest) []
          match bEvalHSRows ctx L rKeep cKeep scNat scInt scaledCs 0 ctx.rows [] 0 with
          | (MOut, remL1) =>
              kForceNat (Nat.add eps (bCeilDiv remL1 scNat)) fun eOut => (MOut, eOut)
        else
          let MHi := bHalfSumTailDirect (c0 :: rest) [[1]] [[0, 1], [1]] []
          match bTruncHalfSumDirect rKeep cKeep scNat scInt 0 MHi [] 0 with
          | (MOut, remL1) =>
              kForceNat (Nat.add eps (bCeilDiv remL1 scNat)) fun eOut => (MOut, eOut)

/-! ### 2D Restriction & Multi-Matrix Column/Row Convolution Sums -/

def bRestrictYRows (ctx : BAffCtx) (rKeep cKeep : Nat) :
    Nat → List (List Int) → List (List Int) → Nat → List (List Int) × Nat
  | _, [], accM, eAdd =>
      let padRows := bMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
      (accM.reverse ++ padRows, eAdd)
  | i, row :: rs, accM, eAdd =>
      if Nat.blt i rKeep then
        match bApplyAff ctx row 0 with
        | (rAff, eAff) =>
            match bTubeTrunc cKeep (rAff, eAff) with
            | (rTr, eTr) =>
                kForceNat (Nat.add eAdd eTr) fun eAdd' =>
                  bRestrictYRows ctx rKeep cKeep (Nat.add i 1) rs (bPadTake cKeep rTr :: accM) eAdd'
      else
        kForceNat (Nat.add eAdd (bChebL1 row)) fun eAdd' =>
          bRestrictYRows ctx rKeep cKeep (Nat.add i 1) rs accM eAdd'

def bRestrictYRect (ctx : BAffCtx) (rKeep cKeep : Nat) (T : List (List Int) × Nat) :
    List (List Int) × Nat :=
  match T with
  | (M, eps) =>
      match bRestrictYRows ctx rKeep cKeep 0 M [] 0 with
      | (MOut, eAdd) =>
          kForceNat (Nat.add eps eAdd) fun eOut => (MOut, eOut)

def bRestrictXRect (ctx : BAffCtx) (rIn cIn rKeep cKeep : Nat) (T : List (List Int) × Nat) :
    List (List Int) × Nat :=
  match T with
  | (M, eps) =>
      let Mt := bMat2DTranspose rIn cIn M
      match bRestrictYRect ctx cKeep rKeep (Mt, eps) with
      | (Mr, er) => (bMat2DTranspose cKeep rKeep Mr, er)

def bPeelMatListCols :
    List (BRectPM × List (List Int)) →
      List (BRectPM × (List Int × Nat)) → List (BRectPM × List (List Int)) →
      List (BRectPM × (List Int × Nat)) × List (BRectPM × List (List Int))
  | [], accPairs, accRem => (accPairs.reverse, accRem.reverse)
  | (pm, Mt) :: rest, accPairs, accRem =>
      match Mt with
      | [] => bPeelMatListCols rest accPairs ((pm, []) :: accRem)
      | col :: cols => bPeelMatListCols rest ((pm, (col, 0)) :: accPairs) ((pm, cols) :: accRem)

def bConvColsLoop (shConv : List Nat) (limConv nRowsPM nRowsOut : Nat) :
    Nat → List (BRectPM × List (List Int)) → List (List Int) → Nat → List (List Int) × Nat
  | 0, _, accCols, eAcc => (accCols.reverse, eAcc)
  | rem + 1, pmMts, accCols, eAcc =>
      match bPeelMatListCols pmMts [] [] with
      | (pairs, nextPmMts) =>
          match bApplyPMSum 1 shConv limConv nRowsPM nRowsOut pairs with
          | (cCol, eCol) =>
              kForceNat (Nat.add eAcc eCol) fun eAcc' =>
                bConvColsLoop shConv limConv nRowsPM nRowsOut rem nextPmMts
                  (bPadTake nRowsOut cCol :: accCols) eAcc'

def bPrepConvCols :
    Nat → Nat → List (BRectPM × (List (List Int) × Nat)) →
      Nat → List (BRectPM × List (List Int)) → Nat × List (BRectPM × List (List Int))
  | _, _, [], eBase, acc => (eBase, acc.reverse)
  | nRowsIn, nCols2D, (pm, (M, eM)) :: rest, eBase, acc =>
      let eTerm := bCeilDiv (Nat.mul (Nat.add pm.l1J (bCeilDiv (Nat.mul 132 pm.eJ) 125)) eM)
                            (bFastPow2 88)
      let Mt := bMat2DTranspose nRowsIn nCols2D M
      kForceNat (Nat.add eBase eTerm) fun eBase' =>
        bPrepConvCols nRowsIn nCols2D rest eBase' ((pm, Mt) :: acc)

/-- Convolve every column `j < nCols2D` across `(pm_k, T2d_k)` (`T2d_k` has `nRowsIn × nCols2D`). -/
def bApplyConvColsSum (shConv : List Nat) (limConv nRowsPM nRowsIn nCols2D nRowsOut : Nat)
    (items : List (BRectPM × (List (List Int) × Nat))) : List (List Int) × Nat :=
  match bPrepConvCols nRowsIn nCols2D items 0 [] with
  | (eBase, pmMts) =>
      match bConvColsLoop shConv limConv nRowsPM nRowsOut nCols2D pmMts [] eBase with
      | (outCols, eTot) => (bMat2DTranspose nCols2D nRowsOut outCols, eTot)

/-- Convolve every row `i < nRows2D` across `(pm_k, T2d_k)` (`T2d_k` has `nRows2D × nColsIn`). -/
def bPrepConvRows (nRows2D nColsIn : Nat) :
    List (BRectPM × (List (List Int) × Nat)) → List (BRectPM × (List (List Int) × Nat)) →
      List (BRectPM × (List (List Int) × Nat))
  | [], acc => acc.reverse
  | (pm, (M, eM)) :: rest, acc =>
      bPrepConvRows nRows2D nColsIn rest ((pm, (bMat2DTranspose nRows2D nColsIn M, eM)) :: acc)

def bApplyConvRowsSum (shConv : List Nat) (limConv nRowsPM nRows2D nColsIn nColsOut : Nat)
    (items : List (BRectPM × (List (List Int) × Nat))) : List (List Int) × Nat :=
  let itemsT := bPrepConvRows nRows2D nColsIn items []
  match bApplyConvColsSum shConv limConv nRowsPM nColsIn nRows2D nColsOut itemsT with
  | (MtOut, eOut) => (bMat2DTranspose nColsOut nRows2D MtOut, eOut)

/-! ## Section 4: Complete `K2` Surrogate Builder (`bBuildK2OneDir`), Error Budget & Panel Checker -/

def bUvs44ToT88Aux (sh44 : Int) :
    List (List Int × List Int) → List ((List Int × Nat) × (List Int × Nat)) →
      List ((List Int × Nat) × (List Int × Nat))
  | [], acc => acc.reverse
  | (u, v) :: rest, acc =>
      bUvs44ToT88Aux sh44 rest (((bChebScale sh44 u, 0), (bChebScale sh44 v, 0)) :: acc)

def bUvs44ToT88 (uvs : List (List Int × List Int)) :
    List ((List Int × Nat) × (List Int × Nat)) :=
  bUvs44ToT88Aux (Int.ofNat (bFastPow2 44)) uvs []

def bSplitC2AAux (aff2aToA : BAffCtx) :
    List ((List Int × Nat) × (List Int × Nat)) →
      List (List Int × Nat) → List (List Int × Nat) → List (List Int × Nat) →
      List (List Int × Nat) × List (List Int × Nat) × List (List Int × Nat)
  | [], accU, accV2a, accVa => (accU.reverse, accV2a.reverse, accVa.reverse)
  | (tu, tv) :: rest, accU, accV2a, accVa =>
      let u72 := bTubeTrunc 72 tu
      let v128 := bTubeTrunc 128 tv
      let va96 := bTubeTrunc 96 (bApplyAff aff2aToA tv.1 tv.2)
      bSplitC2AAux aff2aToA rest (u72 :: accU) (v128 :: accV2a) (va96 :: accVa)

def bBuildPMList (shConv : List Nat) (limConv nCols nRows padSh : Nat) :
    List (List Int × Nat) → List BRectPM → List BRectPM
  | [], acc => acc.reverse
  | tJ :: rest, acc =>
      bBuildPMList shConv limConv nCols nRows padSh rest
        (bMkRectPM shConv limConv nCols nRows padSh tJ :: acc)

def bMkLinT (gNum gDen : Nat) : List Int × Nat :=
  let sh88 := bFastPow2 88
  let num := Nat.mul gNum sh88
  let den2 := Nat.mul 2 gDen
  kForceNat (Nat.div num den2) fun cNat =>
    let rem := Nat.sub num (Nat.mul den2 cNat)
    let cInt := Int.ofNat cNat
    kForceNat (Nat.mul 2 (bCeilDiv rem den2)) fun err => ([cInt, cInt], err)

def bExactESep (isCL : Bool)
    (bLz bpLz : List Int) (tBa : List Int × Nat) (eBB l1B l1Bp : Nat)
    (ebC ebpC ebA ebpA eBARaw : Nat)
    (eLz epLz : List Int) (l1E l1Ep : Nat)
    (eeC eepC eeA eepA : Nat) : Nat × Nat :=
  let cN : Nat := if isCL then 96 else 48
  let aN : Nat := 132
  let d1 : Nat := 125
  let d2 : Nat := Nat.mul 125 125
  let d3 : Nat := Nat.mul d2 125
  let cN2 : Nat := Nat.mul cN cN
  let cN3 : Nat := Nat.mul cN2 cN
  let mB  : Nat := bChebL1 bLz
  let mBp : Nat := bChebL1 bpLz
  let mBi : Nat := Nat.add (bChebL1 tBa.1) tBa.2
  let mE  : Nat := bChebL1 eLz
  let mEp : Nat := bChebL1 epLz
  let eBA : Nat := Nat.add eBB eBARaw
  let l1SbpA  : Nat := Nat.add l1Bp (bCeilDiv (Nat.mul aN ebpC) d1)
  let l1Sbp2A : Nat := Nat.add l1Bp (bCeilDiv (Nat.mul (Nat.mul 2 aN) ebpC) d1)
  let l1SepA  : Nat := Nat.add l1Ep (bCeilDiv (Nat.mul aN eepC) d1)
  let l1SeA   : Nat := Nat.add l1E  (bCeilDiv (Nat.mul aN eeC) d1)
  let l1SbA   : Nat := Nat.add l1B  (bCeilDiv (Nat.mul aN ebC) d1)
  let mSbp : Nat := Nat.add mBp ebpC
  let mSe  : Nat := Nat.add mE  eeC
  let mSb  : Nat := Nat.add mB  ebC
  let numL1 :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 12 d3) (Nat.add (Nat.mul eeA l1B) (Nat.mul 3 (Nat.mul ebA l1E))))
               (Nat.mul (Nat.mul 24 (Nat.mul aN d2)) (Nat.mul ebA l1Ep)))
      (Nat.add (Nat.mul (Nat.mul 6 d3) (Nat.mul eBA l1Ep))
               (Nat.mul (Nat.mul 18 (Nat.mul aN d2)) (Nat.mul eepA mBi)))
  let numL2 :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 3 (Nat.mul cN2 d1)) (Nat.add (Nat.mul ebpC l1Ep) (Nat.mul l1SbpA eepC)))
               (Nat.mul (Nat.mul 3 (Nat.mul cN2 d1)) (Nat.add (Nat.mul ebpA l1Ep) (Nat.mul eepA l1Bp))))
      (Nat.mul (Nat.mul 6 cN3) (Nat.add (Nat.mul ebpC mEp) (Nat.mul mSbp eepC)))
  let numL3 :=
    Nat.add
      (Nat.mul (Nat.mul 6 (Nat.mul cN d2))
               (Nat.add (Nat.add (Nat.mul ebpC l1E) (Nat.mul l1SbpA eeC))
                        (Nat.add (Nat.mul eepC l1B) (Nat.mul l1SepA ebC))))
      (Nat.mul (Nat.mul 12 (Nat.mul cN2 d1))
               (Nat.add (Nat.add (Nat.mul eeC mBp) (Nat.mul mSe ebpC))
                        (Nat.add (Nat.mul ebC mEp) (Nat.mul mSb eepC))))
  let numL4p1 :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 24 (Nat.mul cN d2)) (Nat.add (Nat.mul eeC mB) (Nat.mul mSe ebC)))
               (Nat.mul (Nat.mul 12 (Nat.mul cN d2))
                        (Nat.add (Nat.add (Nat.mul eeC l1Bp) (Nat.mul l1SeA ebpC))
                                 (Nat.add (Nat.mul ebC l1Ep) (Nat.mul l1SbA eepC)))))
      (Nat.mul (Nat.mul 24 (Nat.mul (Nat.mul cN aN) d1))
               (Nat.add (Nat.mul ebpC l1Ep) (Nat.mul l1Sbp2A eepC)))
  let numL4p2I :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 12 (Nat.mul (Nat.add aN (Nat.mul 2 cN)) d2)) (Nat.mul ebpA l1E))
               (Nat.mul (Nat.mul 12 (Nat.mul cN d2)) (Nat.mul eepA l1B)))
      (Nat.mul (Nat.mul 3 (Nat.mul cN2 d1)) (Nat.add (Nat.mul ebpA l1Ep) (Nat.mul 3 (Nat.mul eepA l1Bp))))
  let numL4p2II :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 12 (Nat.mul cN d2)) (Nat.add (Nat.mul ebpA l1E) (Nat.mul eepA l1B)))
               (Nat.mul (Nat.mul 6 (Nat.mul cN2 d1)) (Nat.add (Nat.mul mE ebpC) (Nat.mul mB eepC))))
      (Nat.add (Nat.mul (Nat.mul 6 (Nat.mul (Nat.mul cN aN) d1))
                        (Nat.add (Nat.mul ebpA l1Ep) (Nat.mul 3 (Nat.mul eepA l1Bp))))
               (Nat.mul cN3 (Nat.add (Nat.mul mBp eepC) (Nat.mul mEp ebpC))))
  let base := Nat.add (Nat.add numL1 numL2) (Nat.add numL3 numL4p1)
  let den := Nat.mul (Nat.mul 24 d3) (bFastPow2 88)
  (bCeilDiv (Nat.add base numL4p2I) den, bCeilDiv (Nat.add base numL4p2II) den)

def bRestrictList (ctx : BAffCtx) (nKeep : Nat) :
    List (List Int × Nat) → List (List Int × Nat) → List (List Int × Nat)
  | [], acc => acc.reverse
  | (cs, e) :: rest, acc =>
      bRestrictList ctx nKeep rest (bTubeTrunc nKeep (bApplyAff ctx cs e) :: acc)

def bZipPMs : List BRectPM → List (List (List Int) × Nat) →
    List (BRectPM × (List (List Int) × Nat)) → List (BRectPM × (List (List Int) × Nat))
  | [], _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | pm :: pms, T :: Ts, acc => bZipPMs pms Ts ((pm, T) :: acc)

def bZipPM1D : List BRectPM → List (List Int × Nat) →
    List (BRectPM × (List Int × Nat)) → List (BRectPM × (List Int × Nat))
  | [], _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | pm :: pms, t :: ts, acc => bZipPM1D pms ts ((pm, t) :: acc)

def bMulMatColsByLin (ttA : List Int × Nat) :
    List (List Int) → List (List Int) → Nat → List (List Int) × Nat
  | [], accCols, eAcc => (accCols.reverse, eAcc)
  | col :: cols, accCols, eAcc =>
      if Nat.beq (bChebL1 col) 0 then
        bMulMatColsByLin ttA cols (bMkZeroRow 96 [] :: accCols) eAcc
      else
        match bTubeMul88 96 ttA (col, 0) with
        | (tc, etc) =>
            kForceNat (Nat.add eAcc etc) fun eAcc' =>
              bMulMatColsByLin ttA cols (bPadTake 96 tc :: accCols) eAcc'

structure BK2SurrOut where
  cXyI  : List (List Int)
  cQyI  : List (List Int)
  cXyII : List (List Int)
  cQyII : List (List Int)
  epsI  : Nat
  epsII : Nat

/-- Complete `Init`-only one-direction `K2` surrogate builder (`N1D = 96`, `N1D_2A = 128`,
    `N_MID = 80`, `N2D = 56`). When `sameBE = true`, reuses `b/bp` structures for `e/ep`. -/
def bBuildK2OneDir (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB l1B l1Bp : Nat)
    (sbC2aUvs sbpC2aUvs sbAaUvs sbpAaUvs sBAaUvs : List (List Int × List Int))
    (ebC ebpC ebA ebpA eBA : Nat)
    (eLz epLz : List Int) (l1E l1Ep : Nat)
    (seC2aUvs sepC2aUvs seAaUvs sepAaUvs : List (List Int × List Int))
    (eeC eepC eeA eepA : Nat) : BK2SurrOut :=
  let pBLa  : Int := if isCL then -19 else -15
  let qLa   : Nat := if isCL then 30 else 26
  let pBL2a : Int := if isCL then -4 else -2
  let qL2a  : Nat := if isCL then 15 else 13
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

  -- Bit-packed contexts:
  let shConv := kForceListInt ((mkShifts 7 224).map Int.ofNat) |>.map Int.toNat
  kForceNat (bFastPow2 224) fun limConv =>
  let aff2aToA := bMkAffCtx 8 576 141 (-1) 1 2
  let affAcm   := bMkAffCtx 7 832 98 pBAcm pAAcm 11
  let affAup   := bMkAffCtx 7 832 98 pBAup pAAup 11
  let affAsh   := bMkAffCtx 7 832 82 pBAsh pAAsh 11
  let hsCtx    := bMkHalfSumCtx 7 448 128

  -- Basic 1D tubes on [0, α49] (N1D = 96) and [0, 2*α49] (N1D_2A = 128):
  let tbA  := bTubeTrunc 96 (bAffineTubeDirect pBLa 11 qLa bLz 0)
  let teA  := if sameBE then tbA else bTubeTrunc 96 (bAffineTubeDirect pBLa 11 qLa eLz 0)
  let tbpA := bTubeTrunc 96 (bAffineTubeDirect pBLa 11 qLa bpLz 0)
  let tepA := if sameBE then tbpA else bTubeTrunc 96 (bAffineTubeDirect pBLa 11 qLa epLz 0)
  let tBA  := bTubeTrunc 96 (bAffineTubeDirect pBLa 11 qLa bIntLz eBB)
  let t1A  : List Int × Nat := ([Int.ofNat (bFastPow2 88)], 0)

  let ttA      := bMkLinT 132 125
  let tt2A     := bTubeMul88 8 ttA ttA
  let tt2a     := bMkLinT 264 125
  let trCm     := bMkLinT cMaxNum 125
  let tr2Cm    := bTubeMul88 8 trCm trCm
  let tcmConst : List Int × Nat := ([Int.ofNat (Nat.div (Nat.mul cMaxNum (bFastPow2 88)) 125)], 1)
  let tcm2Const := bTubeMul88 4 tcmConst tcmConst
  let tcmw1    := bTubeSub tcmConst trCm
  let tcmw2    := bTubeMul88 8 tcmw1 tcmw1
  let tHalfCm2 := bTubeDivNat 2 tcm2Const
  let tLiny    := bTubeSub (bTubeMul88 8 tcmConst ttA) tHalfCm2

  let teTA   := bTubeMul88 96 ttA teA
  let tbTA   := if sameBE then teTA else bTubeMul88 96 ttA tbA
  let tepTA  := bTubeMul88 96 ttA tepA
  let tepT2A := bTubeMul88 96 tt2A tepA
  let tbpTA  := if sameBE then tepTA else bTubeMul88 96 ttA tbpA
  let tbpT2A := if sameBE then tepT2A else bTubeMul88 96 tt2A tbpA

  -- Convert S=44 separation lists to S=88 pairs:
  let sbC2a  := bUvs44ToT88 sbC2aUvs
  let sbpC2a := bUvs44ToT88 sbpC2aUvs
  let sbAa   := bUvs44ToT88 sbAaUvs
  let sbpAa  := bUvs44ToT88 sbpAaUvs
  let sBAa   := bUvs44ToT88 sBAaUvs
  let seC2a  := if sameBE then sbC2a else bUvs44ToT88 seC2aUvs
  let sepC2a := if sameBE then sbpC2a else bUvs44ToT88 sepC2aUvs
  let seAa   := if sameBE then sbAa else bUvs44ToT88 seAaUvs
  let sepAa  := if sameBE then sbpAa else bUvs44ToT88 sepAaUvs

  -- Core scalar PMs on [0, α49] (96 × 96, padSh = 720):
  let pmTeA    := bMkRectPM shConv limConv 96 96 720 teA
  let pmTbA    := if sameBE then pmTeA else bMkRectPM shConv limConv 96 96 720 tbA
  let pmTepA   := bMkRectPM shConv limConv 96 96 720 tepA
  let pmNegTep := bMkRectPM shConv limConv 96 96 720 (bTubeScale (-1) tepA)
  let pmTbpA   := if sameBE then pmTepA else bMkRectPM shConv limConv 96 96 720 tbpA
  let pmTBA    := bMkRectPM shConv limConv 96 96 720 tBA
  let pmTeTA   := bMkRectPM shConv limConv 96 96 720 teTA
  let pmTbTA   := if sameBE then pmTeTA else bMkRectPM shConv limConv 96 96 720 tbTA
  let pmTepTA  := bMkRectPM shConv limConv 96 96 720 tepTA
  let pmTepT2A := bMkRectPM shConv limConv 96 96 720 tepT2A
  let pmTbpTA  := if sameBE then pmTepTA else bMkRectPM shConv limConv 96 96 720 tbpTA
  let pmTbpT2A := if sameBE then pmTepT2A else bMkRectPM shConv limConv 96 96 720 tbpT2A

  -- === LINE 1 ===
  let pm2Te := bMkRectPM shConv limConv 96 96 720 (bTubeScale 2 teA)
  let cL1Q  := bApplyPMSum 1 shConv limConv 96 80 [(pm2Te, tbA), (pmNegTep, tBA)]
  let qyL1a := bTube2DScaleDiv 1 4 (bTube2DOuter 80 cL1Q t1A)

  let qyL1b := bTube2DScaleDiv 1 2 (seAa.foldl (fun acc (tu, tv) =>
    let tuT := bTubeTrunc 96 tu
    let tvT := bTubeTrunc 96 tv
    bTube2DAdd acc (bTube2DOuter 80 tuT (bPolyIntTube 66 125 (bTubeMul88 96 tvT tbA))))
    (bTube2DZero 80 80))

  match sbAa.foldl (fun (accXy, accQy) (tu, tv) =>
    let tuT := bTubeTrunc 96 tu
    let tvT := bTubeTrunc 96 tv
    let cx := bApplyPMSum 1 shConv limConv 96 80 [(pmTeA, tuT), (pmNegTep, bTubeMul88 96 ttA tuT)]
    let cy := bApplyPMSum 1 shConv limConv 96 80 [(pmTeA, tvT), (pmNegTep, bTubeMul88 96 ttA tvT)]
    let xy1 := bTube2DAdd (bTube2DAdd accXy (bTube2DOuter 80 cx tvT)) (bTube2DOuter 80 tuT cy)
    let qy1 := bTube2DAdd accQy (bTube2DOuter 80 tuT (bPolyIntTube 66 125 (bTubeMul88 96 teA tvT)))
    (xy1, qy1)) (bTube2DZero 80 80, bTube2DZero 80 80) with
  | (accXy2, accQy2b) =>
  let xyL1c := bTube2DScaleDiv 1 2 accXy2
  let qyL1c := bTube2DScaleDiv 1 2 accQy2b

  let tep2a := bTubeTrunc 128 (bAffineTubeDirect pBL2a 11 qL2a epLz 0)
  let tb2a  := bTubeTrunc 128 (bAffineTubeDirect pBL2a 11 qL2a bLz 0)
  let pmTep2a := bMkRectPM shConv limConv 128 128 900 tep2a
  let csL1  := bApplyPMSum 2 shConv limConv 128 128 [(pmTep2a, bTubeMul88 128 tt2a tb2a)]
  let xyL1d := bTube2DScaleDiv 1 2 (bApplyHalfSum2D hsCtx 128 80 80 csL1)

  let qy4Init := sBAa.foldl (fun acc (tu, tv) =>
    let tuT := bTubeTrunc 96 tu
    let tvT := bTubeTrunc 96 tv
    bTube2DAdd acc (bTube2DOuter 80 tuT (bPolyIntTube 66 125 (bTubeMul88 96 tepA tvT))))
    (bTube2DZero 80 80)
  match sepAa.foldl (fun (accXy, accQy) (tu, tv) =>
    let tuT := bTubeTrunc 96 tu
    let tvT := bTubeTrunc 96 tv
    let cx := bApplyPMSum 1 shConv limConv 96 80 [(pmTBA, tuT)]
    let cy := bApplyPMSum 1 shConv limConv 96 80 [(pmTBA, tvT)]
    let xy1 := bTube2DAdd (bTube2DAdd accXy (bTube2DOuter 80 cx tvT)) (bTube2DOuter 80 tuT cy)
    let qy1 := bTube2DAdd accQy (bTube2DOuter 80 tuT (bPolyIntTube 66 125 (bTubeMul88 96 tvT tBA)))
    (xy1, qy1)) (bTube2DZero 80 80, qy4Init) with
  | (accXy4, accQy4) =>
  let xyL1e := bTube2DScaleDiv 1 4 accXy4
  let qyL1e := bTube2DScaleDiv 1 4 accQy4

  let cXyBase0 := bTube2DAdd (bTube2DAdd xyL1c xyL1d) xyL1e
  let cQyBase0 := bTube2DAdd (bTube2DAdd qyL1a qyL1b) (bTube2DAdd qyL1c qyL1e)

  -- === LINE 4 PART 1 ===
  match bSplitC2AAux aff2aToA sbC2a [] [] [], bSplitC2AAux aff2aToA sbpC2a [] [] [] with
  | (uB, vB2a, vBA), (uBp, vBp2a, vBpA) =>
  match (if sameBE then (uB, vB2a, vBA) else bSplitC2AAux aff2aToA seC2a [] [] []),
        (if sameBE then (uBp, vBp2a, vBpA) else bSplitC2AAux aff2aToA sepC2a [] [] []) with
  | (uE, _vE2a, vEA), (uEp, vEp2a, vEpA) =>

  let pmVEA   := bBuildPMList shConv limConv 96 96 720 vEA []
  let pmVBA   := if sameBE then pmVEA else bBuildPMList shConv limConv 96 96 720 vBA []
  let pmVBpA  := bBuildPMList shConv limConv 96 96 720 vBpA []
  let pmVEpA  := if sameBE then pmVBpA else bBuildPMList shConv limConv 96 96 720 vEpA []
  let negVBpA := vBpA.map (bTubeScale (-1))
  let pmNegVBpA := bBuildPMList shConv limConv 96 96 720 negVBpA []
  let pmVBp2a := bBuildPMList shConv limConv 128 128 900 vBp2a []

  -- L4 tensor term:
  let xyL4Ten := (uB.zip vBA).foldl (fun acc (ubL, vbLA) =>
    let w1A := (uE.zip vEA).foldl (fun wAcc (ueK, veKA) =>
      let iv := bTubeEvalAtEnd (bPolyIntTube intCmNum 125 (bTubeMul88 72 ueK ubL))
      bTubeAdd wAcc (bTubeMul88 96 iv veKA)) ([], 0)
    bTube2DAdd acc (bTube2DOuter 80 w1A vbLA)) (bTube2DZero 80 80)

  -- L4 cx & cy (with halfSum truncated directly to 96 × 80!):
  let t2dCx := uE.map (fun ueK =>
    let w2_2a := (uBp.zip vBp2a).foldl (fun wAcc (ubpL, vbpL2a) =>
      let iv := bTubeEvalAtEnd (bPolyIntTube intCmNum 125 (bTubeMul88 72 ueK ubpL))
      bTubeAdd wAcc (bTubeMul88 128 iv vbpL2a)) ([], 0)
    bApplyHalfSum2D hsCtx 128 96 80 w2_2a)
  let accL4Cx := bApplyConvColsSum shConv limConv 96 96 80 80 (bZipPMs pmVEA t2dCx [])
  let accL4Cy :=
    if sameBE then
      (bMat2DTranspose 80 80 accL4Cx.1, accL4Cx.2)
    else
      let t2dCy := uB.map (fun ubK =>
        let w2_2a := (uEp.zip vEp2a).foldl (fun wAcc (uepL, vepL2a) =>
          let iv := bTubeEvalAtEnd (bPolyIntTube intCmNum 125 (bTubeMul88 72 ubK uepL))
          bTubeAdd wAcc (bTubeMul88 128 iv vepL2a)) ([], 0)
        bApplyHalfSum2D hsCtx 128 80 96 w2_2a)
      bApplyConvRowsSum shConv limConv 96 80 96 80 (bZipPMs pmVBA t2dCy [])

  -- L4 ct:
  let w2ListBp := uBp.map (fun ubpK =>
    (uEp.zip vEp2a).foldl (fun wAcc (uepL, vepL2a) =>
      let iv := bTubeEvalAtEnd (bPolyIntTube intCmNum 125 (bTubeMul88 72 ubpK uepL))
      bTubeAdd wAcc (bTubeMul88 128 iv vepL2a)) ([], 0))
  let ct2aRhs := w2ListBp.map (fun w2 => bTubeMul88 128 tt2a w2)
  let csL4Sum := bApplyPMSum 2 shConv limConv 128 128 (bZipPM1D pmVBp2a ct2aRhs [])

  let t2dCtCols := w2ListBp.map (fun w2 =>
    match bApplyHalfSum2D hsCtx 128 96 80 w2 with
    | (mHs, eHs) =>
        let mHsT := bMat2DTranspose 96 80 mHs
        match bMulMatColsByLin ttA mHsT [] (bCeilDiv (Nat.mul 132 eHs) 125) with
        | (mcT, eCm) => (bMat2DTranspose 80 96 mcT, eCm))
  let ctC := bApplyConvColsSum shConv limConv 96 96 80 80 (bZipPMs pmNegVBpA t2dCtCols [])
  let ctR :=
    if sameBE then
      (bMat2DTranspose 80 80 ctC.1, ctC.2)
    else
      let t2dCtRows := w2ListBp.map (fun w2 =>
        match bApplyHalfSum2D hsCtx 128 80 96 w2 with
        | (mHs, eHs) =>
            match bMulMatColsByLin ttA mHs [] (bCeilDiv (Nat.mul 132 eHs) 125) with
            | (mrRows, eRm) => (mrRows, eRm))
      bApplyConvRowsSum shConv limConv 96 80 96 80 (bZipPMs pmNegVBpA t2dCtRows [])
  let accL4Ct := bTube2DAdd (bTube2DAdd ctC ctR) (bApplyHalfSum2D hsCtx 128 80 80 csL4Sum)

  let cXyBase := bTube2DAdd cXyBase0
    (bTube2DAdd (bTube2DAdd xyL4Ten (bTube2DScaleDiv 1 2 accL4Cx))
                (bTube2DAdd (bTube2DScaleDiv 1 2 accL4Cy) (bTube2DScaleDiv 1 4 accL4Ct)))

  -- === LINE 2 PART 1 (q, y) ===
  let l2P1Step := fun (accI, accII) ((tu, tv), tBCh) =>
    let tuT := bTubeTrunc 96 tu
    let tvT := bTubeTrunc 96 tv
    let vbP := bTubeMul88 96 tvT tBCh
    let p0  := bPolyIntTube 66 125 vbP
    let p2  := bPolyIntTube 66 125 (bTubeMul88 96 tt2A vbP)
    let p2Cm := bTubeEvalAtEnd (bApplyAff affAcm p2.1 p2.2)
    let p0Cm := bTubeEvalAtEnd (bApplyAff affAcm p0.1 p0.2)
    let fyII := bTubeAdd (bTubeSub p2Cm (bTubeMul88 4 tcm2Const p0Cm)) (bTubeMul88 96 tcm2Const p0)
    (bTube2DAdd accI (bTube2DOuter 80 tuT p2), bTube2DAdd accII (bTube2DOuter 80 tuT fyII))
  let pairsL2P1 := (sbpAa.map (fun p => (p, tepA))) ++ (sepAa.map (fun p => (p, tbpA)))
  match pairsL2P1.foldl l2P1Step (bTube2DZero 80 80, bTube2DZero 80 80) with
  | (accL2P1I, accL2P1II) =>
  let cQyGI  := bTube2DAdd cQyBase0 (bTube2DScaleDiv 1 8 accL2P1I)
  let cQyGII := bTube2DAdd cQyBase0 (bTube2DScaleDiv 1 8 accL2P1II)

  -- === LINE 4 PART 2 ===
  let cXyGI0  := bTube2DAdd cXyBase (bTube2DScaleDiv (-1) 1 (bTube2DOuter 80 teA (bTubeMul88 96 ttA tbA)))
  let cXyGII0 := bTube2DAdd cXyBase (bTube2DScaleDiv (-1) 1 (bTube2DOuter 80 teA (bTubeMul88 96 tcmConst tbA)))

  match sbpAa.foldl (fun (a2I, a2II, a8I, a4II) (tu, tv) =>
    let tuT := bTubeTrunc 96 tu
    let tvT := bTubeTrunc 96 tv
    let nTu := bTubeScale (-1) tuT
    let cx0 := bApplyPMSum 1 shConv limConv 96 80 [(pmTeA, tuT)]
    let cy0 := bApplyPMSum 1 shConv limConv 96 80 [(pmTeA, tvT)]
    let cy1 := bApplyPMSum 1 shConv limConv 96 80 [(pmTeTA, tvT)]
    let r2I := bTube2DAdd (bTube2DAdd (bTube2DAdd a2I (bTube2DOuter 80 nTu cy1))
      (bTube2DOuter 80 (bTubeScale (-1) cx0) (bTubeMul88 96 ttA tvT)))
      (bTube2DOuter 80 tuT (bTubeMul88 96 ttA cy0))
    let r2II := bTube2DAdd a2II (bTube2DOuter 80 (bTubeScale (-1) cx0) (bTubeMul88 96 tcmConst tvT))
    let fy0 := bApplyPMSum 1 shConv limConv 96 80 [(pmTepA, tvT)]
    let fy1 := bApplyPMSum 1 shConv limConv 96 80 [(pmTepTA, tvT)]
    let fy2 := bApplyPMSum 1 shConv limConv 96 80 [(pmTepT2A, tvT)]
    let r8I := bTube2DAdd a8I (bTube2DOuter 80 nTu fy2)
    let r4II := bTube2DAdd a4II (bTube2DOuter 80 nTu
      (bTubeSub (bTubeMul88 96 tcmConst fy1) (bTubeMul88 96 tHalfCm2 fy0)))
    (r2I, r2II, r8I, r4II))
    (bTube2DZero 80 80, bTube2DZero 80 80, bTube2DZero 80 80, bTube2DZero 80 80) with
  | (a2Ia, a2IIa, a8Ia, a4IIa) =>

  match sepAa.foldl (fun (a2I, a2II, a8I, a4II) (tu, tv) =>
    let tuT := bTubeTrunc 96 tu
    let tvT := bTubeTrunc 96 tv
    let nTu := bTubeScale (-1) tuT
    let by0 := bApplyPMSum 1 shConv limConv 96 80 [(pmTbA, tvT)]
    let by1 := bApplyPMSum 1 shConv limConv 96 80 [(pmTbTA, tvT)]
    let r2I := bTube2DAdd a2I (bTube2DOuter 80 nTu by1)
    let r2II := bTube2DAdd a2II (bTube2DOuter 80 nTu (bTubeMul88 96 tcmConst by0))
    let fx0 := bApplyPMSum 1 shConv limConv 96 80 [(pmTbpA, tuT)]
    let nFx0 := bTubeScale (-1) fx0
    let fy0 := bApplyPMSum 1 shConv limConv 96 80 [(pmTbpA, tvT)]
    let fy1 := bApplyPMSum 1 shConv limConv 96 80 [(pmTbpTA, tvT)]
    let fy2 := bApplyPMSum 1 shConv limConv 96 80 [(pmTbpT2A, tvT)]
    let r8I := bTube2DAdd (bTube2DAdd (bTube2DAdd a8I (bTube2DOuter 80 nTu fy2))
      (bTube2DOuter 80 nFx0 (bTubeMul88 96 tt2A tvT)))
      (bTube2DOuter 80 tuT (bTubeMul88 96 tt2A fy0))
    let r4II := bTube2DAdd (bTube2DAdd (bTube2DAdd a4II
      (bTube2DOuter 80 nTu (bTubeSub (bTubeMul88 96 tcmConst fy1) (bTubeMul88 96 tHalfCm2 fy0))))
      (bTube2DOuter 80 nFx0 (bTubeMul88 96 tLiny tvT)))
      (bTube2DOuter 80 tuT (bTubeMul88 96 tLiny fy0))
    (r2I, r2II, r8I, r4II)) (a2Ia, a2IIa, a8Ia, a4IIa) with
  | (acc42_2I, acc42_2II, acc42_8I, acc42_4II) =>

  let cXyGI  := bTube2DAdd cXyGI0  (bTube2DAdd (bTube2DScaleDiv 1 2 acc42_2I)  (bTube2DScaleDiv 1 8 acc42_8I))
  let cXyGII := bTube2DAdd cXyGII0 (bTube2DAdd (bTube2DScaleDiv 1 2 acc42_2II) (bTube2DScaleDiv 1 4 acc42_4II))

  -- Restrict 80 × 80 global matrices to 56 × 56 Region I and Region II matrices:
  let cXyI0  := bRestrictYRect affAcm 56 56 cXyGI
  let cQyI0  := bRestrictYRect affAcm 56 56 cQyGI
  let cXyII0 := bRestrictXRect affAup 80 56 56 56 (bRestrictYRect affAup 80 56 cXyGII)
  let cQyII0 := bRestrictYRect affAup 56 56 cQyGII

  -- === LINE 2 d1 & LINE 3 d1 ===
  match uBp.foldl (fun (accT2d, accGII) ubpK =>
    match (uEp.zip vEpA).foldl (fun (gMat, eK, gII0) (uepL, vepLA) =>
      let prod := bTubeMul88 72 ubpK uepL
      let pr0  := bPolyIntTube intCmNum 125 prod
      let pr1  := bPolyIntTube intCmNum 125 (bTubeMul88 72 trCm prod)
      let pr0End := bTubeEvalAtEnd pr0
      let pr1End := bTubeEvalAtEnd pr1
      let myI  := bTubeAdd pr1 (bTubeMul88 56 trCm (bTubeSub pr0End pr0))
      let gII0' := bTubeAdd gII0 (bTubeMul88 96 pr1End vepLA)
      match bTube2DOuterRect 96 56 vepLA myI with
      | (gm, em) =>
          kForceNat (Nat.add eK em) fun eK' => (bMat2DAdd gMat gm, eK', gII0'))
      (bMat2DZero 96 56, 0, ([], 0)) with
    | (gMat, eK, gII0) => ((gMat, eK) :: accT2d, gII0 :: accGII)) ([], []) with
  | (t2dL2Rev, gIIRhsRev) =>
  let accL2D1I  := bApplyConvColsSum shConv limConv 96 96 56 56 (bZipPMs pmVBpA t2dL2Rev.reverse [])
  let convGII   := bApplyPMSum 1 shConv limConv 96 56 (bZipPM1D pmVBpA gIIRhsRev.reverse [])
  let accL2D1II := bTube2DOuter 56 convGII t1A
  let cQyI1  := bTube2DAdd cQyI0  (bTube2DScaleDiv (-1) 4 accL2D1I)
  let cQyII  := bTube2DAdd cQyII0 (bTube2DScaleDiv (-1) 4 accL2D1II)

  let buildL3Term := fun (u1s : List (List Int × Nat)) (u2s v2sA : List (List Int × Nat)) =>
    u1s.map (fun u1K =>
      (u2s.zip v2sA).foldl (fun (gMat, eK) (u2L, v2LA) =>
        let pr0 := bPolyIntTube intCmNum 125 (bTubeMul88 72 u1K u2L)
        let myI := bTubeSub (bTubeEvalAtEnd pr0) pr0
        match bTube2DOuterRect 96 56 v2LA myI with
        | (gm, em) => kForceNat (Nat.add eK em) fun eK' => (bMat2DAdd gMat gm, eK'))
        (bMat2DZero 96 56, 0))
  let t2dL3a := buildL3Term uBp uE vEA
  let t2dL3b := if sameBE then t2dL3a else buildL3Term uEp uB vBA
  let accL3D1I := bApplyConvColsSum shConv limConv 96 96 56 56
    (bZipPMs (pmVBpA ++ pmVEpA) (t2dL3a ++ t2dL3b) [])
  let cQyI := bTube2DAdd cQyI1 (bTube2DScaleDiv 1 4 accL3D1I)

  -- === LINE 2 p2 & LINE 3 cd ===
  let vBpCm := bRestrictList affAcm 56 vBpA []
  let vBpUp := bRestrictList affAup 56 vBpA []
  let vBCm  := bRestrictList affAcm 56 vBA []
  let vBUp  := bRestrictList affAup 56 vBA []
  let vEpCm := if sameBE then vBpCm else bRestrictList affAcm 56 vEpA []
  let vEpUp := if sameBE then vBpUp else bRestrictList affAup 56 vEpA []
  let vECm  := if sameBE then vBCm  else bRestrictList affAcm 56 vEA []
  let vEUp  := if sameBE then vBUp  else bRestrictList affAup 56 vEA []

  let buildCd := fun (tWeight tCw : List Int × Nat)
      (u1s v1A v1Up u2s v2Cm v2Up : List (List Int × Nat)) =>
    ((u1s.zip (v1A.zip v1Up)).foldl (fun (accI, accII) (u1K, (v1KA, v1KUp)) =>
      match (u2s.zip (v2Cm.zip v2Up)).foldl (fun (ayI, ayII) (u2L, (v2LCm, v2LUp)) =>
        let prod := bTubeMul88 72 u1K u2L
        let p0   := bPolyIntTube intCmNum 125 prod
        let pc   := bPolyIntTube intCmNum 125 (bTubeMul88 72 tCw prod)
        let pcEnd := bTubeEvalAtEnd pc
        let wyI  := bTubeAdd (bTubeMul88 56 tWeight (bTubeRevExact p0))
                             (bTubeSub pcEnd (bTubeRevExact pc))
        (bTubeAdd ayI (bTubeMul88 56 wyI v2LCm), bTubeAdd ayII (bTubeMul88 56 pcEnd v2LUp)))
        (([], 0), ([], 0)) with
      | (ayI, ayII) =>
          (bTube2DAdd accI (bTube2DOuter 56 v1KA ayI),
           bTube2DAdd accII (bTube2DOuter 56 v1KUp ayII)))
      (bTube2DZero 56 56, bTube2DZero 56 56))

  match buildCd tr2Cm tcmw2 uBp vBpA vBpUp uEp vEpCm vEpUp with
  | (l2aI, l2aII) =>
  match (if sameBE then (l2aI, l2aII) else buildCd tr2Cm tcmw2 uEp vEpA vEpUp uBp vBpCm vBpUp) with
  | (l2bI, l2bII) =>
  let cXyI1  := bTube2DAdd cXyI0  (bTube2DScaleDiv 1 8 (bTube2DAdd l2aI l2bI))
  let cXyII1 := bTube2DAdd cXyII0 (bTube2DScaleDiv 1 8 (bTube2DAdd l2aII l2bII))

  match buildCd trCm tcmw1 uE vEA vEUp uBp vBpCm vBpUp,
        buildCd trCm tcmw1 uEp vEpA vEpUp uB vBCm vBUp with
  | (l3aI, l3aII), (l3bI, l3bII) =>
  match (if sameBE then (bTube2DAdd l3aI l3bI, bTube2DAdd l3aII l3bII)
         else
           match buildCd trCm tcmw1 uB vBA vBUp uEp vEpCm vEpUp,
                 buildCd trCm tcmw1 uBp vBpA vBpUp uE vECm vEUp with
           | (l3cI, l3cII), (l3dI, l3dII) =>
               (bTube2DAdd l3cI l3dI, bTube2DAdd l3cII l3dII)) with
  | (l3cd2I, l3cd2II) =>
  let accL3CdI  := bTube2DAdd (bTube2DAdd l3aI l3bI) l3cd2I
  let accL3CdII := bTube2DAdd (bTube2DAdd l3aII l3bII) l3cd2II
  let cXyI  := bTube2DAdd cXyI1  (bTube2DScaleDiv (-1) 4 accL3CdI)
  let cXyII2 := bTube2DAdd cXyII1 (bTube2DScaleDiv (-1) 4 accL3CdII)

  -- === LINE 4 REGION II CORNER CORRECTION (`M_corr_II`) ===
  let eRev  := bTubeRevExact (bTubeTrunc 72 (bAffineTubeDirect pBLcm pALcm qLcm eLz 0))
  let bRev  := if sameBE then eRev else bTubeRevExact (bTubeTrunc 72 (bAffineTubeDirect pBLcm pALcm qLcm bLz 0))
  let bpRev := bTubeRevExact (bTubeTrunc 72 (bAffineTubeDirect pBLcm pALcm qLcm bpLz 0))
  let epRev := if sameBE then bpRev else bTubeRevExact (bTubeTrunc 72 (bAffineTubeDirect pBLcm pALcm qLcm epLz 0))

  let buildPCorr := fun (wt : List Int × Nat) (usV vsV2a : List (List Int × Nat)) =>
    (usV.zip vsV2a).foldl (fun acc (uk, vk2a) =>
      let iv := bTubeEvalAtEnd (bPolyIntTube intCmNum 125 (bTubeMul88 72 wt uk))
      bTubeAdd acc (bTubeMul88 128 iv vk2a)) ([], 0)
  let p2a := buildPCorr (bTubeMul88 72 trCm eRev) uBp vBp2a
  let p2b := if sameBE then p2a else buildPCorr (bTubeMul88 72 trCm bRev) uEp vEp2a
  let p8a := buildPCorr (bTubeMul88 72 tr2Cm bpRev) uEp vEp2a
  let p8b := if sameBE then p8a else buildPCorr (bTubeMul88 72 tr2Cm epRev) uBp vBp2a
  let pCorr := bTubeSub (bTubeDivNat 2 (bTubeAdd p2a p2b)) (bTubeDivNat 8 (bTubeAdd p8a p8b))
  let mCorrII := bRestrictXRect affAsh 80 56 56 56
    (bRestrictYRect affAup 80 56 (bApplyHalfSum2D hsCtx 128 80 80 pCorr))
  let cXyII := bTube2DAdd cXyII2 mCorrII

  -- Rigorous total error radii:
  match bExactESep isCL bLz bpLz tBA eBB l1B l1Bp ebC ebpC ebA ebpA eBA
                        eLz epLz l1E l1Ep eeC eepC eeA eepA with
  | (eSepI, eSepII) =>
      let epsI  := Nat.add (Nat.add cXyI.2 cQyI.2) eSepI
      let epsII := Nat.add (Nat.add cXyII.2 cQyII.2) eSepII
      { cXyI := kForceMatInt cXyI.1, cQyI := kForceMatInt cQyI.1,
        cXyII := kForceMatInt cXyII.1, cQyII := kForceMatInt cQyII.1,
        epsI := epsI, epsII := epsII }

def bAvgK2Surr (A B : BK2SurrOut) : BK2SurrOut :=
  match bTube2DScaleDiv 1 2 (bMat2DAdd A.cXyI B.cXyI, 0),
        bTube2DScaleDiv 1 2 (bMat2DAdd A.cQyI B.cQyI, 0),
        bTube2DScaleDiv 1 2 (bMat2DAdd A.cXyII B.cXyII, 0),
        bTube2DScaleDiv 1 2 (bMat2DAdd A.cQyII B.cQyII, 0) with
  | (xyI, exyI), (qyI, eqyI), (xyII, exyII), (qyII, eqyII) =>
      let eI  := Nat.add (bCeilDiv (Nat.add A.epsI B.epsI) 2) (Nat.add exyI eqyI)
      let eII := Nat.add (bCeilDiv (Nat.add A.epsII B.epsII) 2) (Nat.add exyII eqyII)
      { cXyI := xyI, cQyI := qyI, cXyII := xyII, cQyII := qyII, epsI := eI, epsII := eII }

def bIntEq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

theorem eq_of_bIntEq {a b : Int} (h : bIntEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [bIntEq] at h <;> simp [h]

def bListIntEq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => bIntEq x y && bListIntEq xs ys
  | _, _ => false

theorem eq_of_bListIntEq : ∀ {xs ys : List Int}, bListIntEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [bListIntEq, Bool.and_eq_true] at h
      rw [eq_of_bIntEq h.1, eq_of_bListIntEq h.2]
  | [], _ :: _, h => by simp [bListIntEq] at h
  | _ :: _, [], h => by simp [bListIntEq] at h

def bMat2DEq : List (List Int) → List (List Int) → Bool
  | [], [] => true
  | r :: rs, s :: ss => bListIntEq r s && bMat2DEq rs ss
  | _, _ => false

def bCheckK2Surr (got : BK2SurrOut)
    (expXyI expQyI expXyII expQyII : List (List Int)) (capEpsI capEpsII : Nat) : Bool :=
  bMat2DEq got.cXyI expXyI &&
  bMat2DEq got.cQyI expQyI &&
  bMat2DEq got.cXyII expXyII &&
  bMat2DEq got.cQyII expQyII &&
  Nat.ble got.epsI capEpsI &&
  Nat.ble got.epsII capEpsII

/-! ### `11 × 11` Panelwise Supremum Bound Checker (`bCheckPanelSup11`) -/

def bRestrict2DBoxSup (affX affY : BAffCtx) (M : List (List Int)) : Nat :=
  match M.foldl (fun (accM, eAcc) row =>
    match bApplyAff affY row 0 with
    | (ra, ea) =>
        kForceNat (Nat.add eAcc ea) fun eAcc' => (bPadTake 56 ra :: accM, eAcc')) ([], 0) with
  | (m1Rev, e1) =>
      let m1T := bMat2DTranspose 56 56 m1Rev.reverse
      m1T.foldl (fun totAcc col =>
        match bApplyAff affX col 0 with
        | (ca, ea) =>
            kForceNat (Nat.add totAcc (Nat.add (bChebL1 ca) ea)) fun tot' => tot') e1

/-- Verify that on every panel `(px, py)` (`0 ≤ px, py < 11`) of `[0, α49]^2` (`hPan = 12/125`),
    `sup |K2(x, y)| ≤ caps[px][py] / 10^7` given `epsTot88` (`|K2 - surr| ≤ epsTot88 * 2^-88`). -/
def bCheckPanelSup11 (cXyI cQyI cXyII cQyII : List (List Int)) (epsTot88 : Nat)
    (caps1e7 : List (List Nat)) : Bool :=
  let affX11 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun px =>
    bMkAffCtx 7 832 58 (2 * Int.ofNat px - 10) 1 11)
  let affY4  := [0, 1, 2, 3].map (fun py =>
    bMkAffCtx 7 832 58 (2 * Int.ofNat py - 3) 1 4)
  let aff7   := [0, 1, 2, 3, 4, 5, 6].map (fun p =>
    bMkAffCtx 7 832 58 (2 * Int.ofNat p - 6) 1 7)
  let affQDiag := bMkAffCtx 7 832 58 (-10) 1 11
  let affQOff  := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun d =>
    bMkAffCtx 7 832 58 (2 * Int.ofNat d - 11) 2 11)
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
          Nat.add (Nat.add (bRestrict2DBoxSup ctxX ctxY cXyI)
                           (bRestrict2DBoxSup ctxQ ctxY cQyI)) epsTot88
        else
          let ctxX := aff7.getD (Nat.sub pHi 4) affQDiag
          let ctxY := aff7.getD (Nat.sub pLo 4) affQDiag
          Nat.add (Nat.add (bRestrict2DBoxSup ctxX ctxY cXyII)
                           (bRestrict2DBoxSup ctxQ ctxY cQyII)) epsTot88
      let cap := (caps1e7.getD px []).getD py 0
      Nat.ble (Nat.mul sup88 10000000) (Nat.mul cap sh88)))

end TruthMines.UnconditionalPrimeGaps
