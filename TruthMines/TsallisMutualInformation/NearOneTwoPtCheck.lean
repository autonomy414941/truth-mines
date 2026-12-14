module

public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.BaseIv
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Leaf

/-!
# Core-Only (Mathlib-Free) 64-Bit Interval & Jet Checkers for `NearOneTwoPt`

Core-Lean 64-bit interval (`Iv`) and 1st-order interval-jet (`IvJ`) evaluators and split-tree
checkers for the 12-band near-one two-point kernel inequality (`GmTwoPtBand`), isolated from
Mathlib for fast, low-memory kernel verification (`decide +kernel`).
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Interval64
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

/-! ## 1. Unit Interval Constant -/

def ivUnit : Iv := Iv.cst 0 (Int.ofNat S)

/-! ## 2. Two-Node Divided-Difference Tuple (`Tup2`) & Near-One Kernel `nmrGm` -/

structure Tup2 (α : Type) where
  t0  : α
  t1  : α
  t01 : α

def tup2Const {α : Type} (A : Arith α) (x : α) : Tup2 α :=
  ⟨x, x, A.ofInt 0⟩

def tup2Id {α : Type} (A : Arith α) (y0 y1 : α) : Tup2 α :=
  ⟨y0, y1, A.ofInt 1⟩

def tup2Arith {α : Type} (A : Arith α) : Arith (Tup2 α) where
  ofRat n d := tup2Const A (A.ofRat n d)
  add a b := ⟨A.add a.t0 b.t0, A.add a.t1 b.t1, A.add a.t01 b.t01⟩
  neg a := ⟨A.neg a.t0, A.neg a.t1, A.neg a.t01⟩
  mul a b :=
    ⟨A.mul a.t0 b.t0, A.mul a.t1 b.t1,
     A.add (A.mul a.t0 b.t01) (A.mul a.t01 b.t1)⟩
  sq a :=
    ⟨A.sq a.t0, A.sq a.t1, A.mul (A.add a.t0 a.t1) a.t01⟩
  inv c :=
    let v0 := A.inv c.t0
    let v1 := A.inv c.t1
    ⟨v0, v1, A.mul (A.mul (A.neg c.t01) v0) v1⟩
  sqrt c :=
    let v0 := A.sqrt c.t0
    let v1 := A.sqrt c.t1
    ⟨v0, v1, A.div c.t01 (A.add v0 v1)⟩

def nmrGm {α : Type} (B : Arith α) (y : α) (w : Which) : α :=
  let one := B.ofInt 1
  let two := B.ofInt 2
  let four := B.ofInt 4
  let cL := B.ofRat 672 1000
  let cU := B.ofRat (-174) 1000
  let cV := B.ofRat 197 1000
  let c2 := B.sub one (B.sq y)
  let c := B.sqrt c2
  let opc := B.add one c
  let ay := B.sub one (B.div y opc)
  let b := B.mul (B.mul two y) ay
  let la := B.add (B.add cL (B.mul cU b)) (B.mul cV (B.sq b))
  let eta := B.inv (B.add one (B.mul b la))
  match w with
  | .N => B.mul (B.mul (B.mul four ay) (B.add y (B.mul ay la))) eta
  | .R => B.mul (B.mul two ay) (B.add one (B.mul (B.sub (B.mul two c2) one) eta))
  | .M =>
    let t1 := B.mul (B.mul (B.mul two cL) ay) la
    let t2 := B.sub t1 ay
    let t3 := B.sub t2 (B.mul (B.mul two ay) (B.add cU (B.mul cV b)))
    let t4 := B.add t3 (B.div (B.mul (B.add one ay) la) opc)
    B.mul (B.mul four eta) t4

/-! ## 3. Generic Case Evaluators (`pair1Gm`, `pair2Gm`, `pair2GmEnv`, `pair3Gm`, `pair3GmEnv`) -/

abbrev Eval3 := ∀ (α : Type), Arith α → α → α → α → α × α × α

def pair1Gm {α : Type} (A : Arith α) (al la mu u v d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let g0 := A.ofRat 2688 1000
  let g0sq := A.sq g0
  let s2 := s2of A d
  let omega := A.sub one (A.sq u)
  let phiTup := fun w =>
    let st := sqrtTup A u w
    TA.mul (TA.mul (idTup A u w) st) (nmrGm TA (TA.mul st (Tup.const A v)) .M)
  let va := phiTup (wstar A u d)
  let vb := phiTup (tstar A u d)
  let Z := A.div (A.add va.t012 vb.t012) (A.ofInt 8)
  let Fv := va.t02
  let vu := A.mul v u
  let sig := A.add (A.mul al (A.sub g0 (A.mul v (nmrGm A v .M))))
    (A.mul (A.mul (A.sub one al) (A.sq u)) (A.sub g0 (A.mul vu (nmrGm A vu .M))))
  let E := A.sub (A.add (A.mul Z sig)
    (A.mul (A.mul (A.mul (A.mul la s2) v) (A.sq omega)) (A.sq Z)))
    (A.div (A.mul (A.mul mu v) (A.sq Fv)) g0sq)
  (Z, E)

def pair2Gm {α : Type} (A : Arith α) (al la mu u v d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let g0 := A.ofRat 2688 1000
  let s2 := s2of A d
  let omega := A.sub one (A.sq u)
  let chiTup := fun w =>
    let st := sqrtTup A u w
    TA.mul st (nmrGm TA (TA.mul st (Tup.const A v)) .R)
  let va := chiTup (wstar A u d)
  let vb := chiTup (tstar A u d)
  let Z := A.div (A.neg (A.add va.t012 vb.t012)) (A.ofInt 8)
  let Fv := va.t02
  let vu := A.mul v u
  let sig := A.add (A.mul (A.mul al u) (nmrGm A vu .R)) (A.mul (A.sub one al) (nmrGm A v .R))
  let E := A.sub (A.mul Z (A.add sig (A.mul (A.mul (A.mul la s2) (A.sq omega)) Z)))
    (A.mul mu (A.sq (A.add v (A.div Fv g0))))
  (Z, E)

def pair2GmEnv {α : Type} (A : Arith α) (alLo alHi la mu u v d : α) : α × α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let g0 := A.ofRat 2688 1000
  let s2 := s2of A d
  let omega := A.sub one (A.sq u)
  let chiTup := fun w =>
    let st := sqrtTup A u w
    TA.mul st (nmrGm TA (TA.mul st (Tup.const A v)) .R)
  let va := chiTup (wstar A u d)
  let vb := chiTup (tstar A u d)
  let Z := A.div (A.neg (A.add va.t012 vb.t012)) (A.ofInt 8)
  let Fv := va.t02
  let vu := A.mul v u
  let uRvu := A.mul u (nmrGm A vu .R)
  let Rv := nmrGm A v .R
  let quad := A.mul (A.mul (A.mul la s2) (A.sq omega)) Z
  let pen := A.mul mu (A.sq (A.add v (A.div Fv g0)))
  let sigLo := A.add (A.mul alLo uRvu) (A.mul (A.sub one alLo) Rv)
  let sigHi := A.add (A.mul alHi uRvu) (A.mul (A.sub one alHi) Rv)
  let Elo := A.sub (A.mul Z (A.add sigLo quad)) pen
  let Ehi := A.sub (A.mul Z (A.add sigHi quad)) pen
  (Z, Elo, Ehi)

def pair3Gm {α : Type} (A : Arith α) (al la mu l u d : α) : α × α :=
  let T2 := tup2Arith A
  let one := A.ofInt 1
  let g0 := A.ofRat 2688 1000
  let s2 := s2of A d
  let z := A.sub (A.sub one (A.sq l)) (A.sq u)
  let lp := A.sqrt (A.add (A.sq l) (A.mul d z))
  let up := A.sqrt (A.add (A.sq u) (A.mul d z))
  let nt := nmrGm T2 (tup2Id A l lp) .N
  let rt := nmrGm T2 (tup2Id A u up) .R
  let P := A.add nt.t1 (A.div (A.mul (A.sq l) nt.t01) (A.add l lp))
  let QQ := A.add rt.t1 (A.mul u rt.t01)
  let Y := A.add P (A.div QQ (A.add u up))
  let K := A.div Y (A.mul (A.mul (A.ofInt 8) (A.sub one d)) z)
  let theta := A.sub one (A.div (A.sub (A.mul u rt.t0) (A.mul (A.sq l) nt.t0)) (A.mul g0 z))
  let Sv := A.add (A.mul (A.mul al u) rt.t0) (A.mul (A.mul (A.sub one al) (A.sq l)) nt.t0)
  let E := A.sub (A.mul K (A.add Sv (A.mul (A.mul (A.mul la s2) (A.sq z)) K)))
    (A.mul mu (A.sq theta))
  (Y, E)

def pair3GmEnv {α : Type} (A : Arith α) (alLo alHi la mu l u d : α) : α × α × α :=
  let T2 := tup2Arith A
  let one := A.ofInt 1
  let g0 := A.ofRat 2688 1000
  let s2 := s2of A d
  let z := A.sub (A.sub one (A.sq l)) (A.sq u)
  let lp := A.sqrt (A.add (A.sq l) (A.mul d z))
  let up := A.sqrt (A.add (A.sq u) (A.mul d z))
  let nt := nmrGm T2 (tup2Id A l lp) .N
  let rt := nmrGm T2 (tup2Id A u up) .R
  let P := A.add nt.t1 (A.div (A.mul (A.sq l) nt.t01) (A.add l lp))
  let QQ := A.add rt.t1 (A.mul u rt.t01)
  let Y := A.add P (A.div QQ (A.add u up))
  let K := A.div Y (A.mul (A.mul (A.ofInt 8) (A.sub one d)) z)
  let uRu := A.mul u rt.t0
  let l2Nl := A.mul (A.sq l) nt.t0
  let theta := A.sub one (A.div (A.sub uRu l2Nl) (A.mul g0 z))
  let quad := A.mul (A.mul (A.mul la s2) (A.sq z)) K
  let pen := A.mul mu (A.sq theta)
  let Slo := A.add (A.mul alLo uRu) (A.mul (A.sub one alLo) l2Nl)
  let Shi := A.add (A.mul alHi uRu) (A.mul (A.sub one alHi) l2Nl)
  let Elo := A.sub (A.mul K (A.add Slo quad)) pen
  let Ehi := A.sub (A.mul K (A.add Shi quad)) pen
  (Y, Elo, Ehi)

/-! ## 4. Smooth Parameter Envelopes Across Sub-Bands `0..8` and `9..11` -/

def lamRat08 {α : Type} (A : Arith α) (d : α) : α :=
  A.add
    (A.add (A.ofRat 8143 10000)
      (A.div (A.mul (A.ofInt 32) d) (A.add (A.ofInt 1) (A.mul (A.ofInt 480) d))))
    (A.mul (A.ofRat 16 5) d)

def muLin08 {α : Type} (A : Arith α) (d : α) : α :=
  A.sub (A.ofRat 80613 100000) (A.mul (A.ofRat 3 10) d)

def alLo911 {α : Type} (A : Arith α) (d : α) : α :=
  A.add (A.ofRat 692 1000) (A.mul (A.ofInt 210) (A.sq (A.sub (A.ofRat 1 50) d)))

def alHi911 {α : Type} (A : Arith α) (d : α) : α :=
  A.sub (A.ofRat 774 1000) (A.mul (A.ofRat 37 10) d)

def laLo911 {α : Type} (A : Arith α) (d : α) : α :=
  A.add (A.ofRat 956 1000) (A.mul (A.ofInt 170) (A.sq (A.sub d (A.ofRat 5 1000))))

def alLo910 {α : Type} (A : Arith α) (d : α) : α :=
  A.add (A.ofRat 714 1000) (A.mul (A.ofInt 240) (A.sq (A.sub (A.ofRat 14 1000) d)))

def alHi910 {α : Type} (A : Arith α) (d : α) : α :=
  A.sub (A.ofRat 758 1000) (A.mul (A.ofInt 2) d)

def evGm1Univ : Eval := fun _ A u v d =>
  pair1Gm A (A.ofRat 70 100) (A.ofRat 815 1000) (A.ofRat 80654 100000) u v d

def evGm2_08 : Eval := fun _ A u v d =>
  pair2Gm A (A.ofRat 808 1000) (lamRat08 A d) (muLin08 A d) u v d

def evGm2_911 : Eval3 := fun _ A u v d =>
  pair2GmEnv A (alLo911 A d) (alHi911 A d) (laLo911 A d) (A.ofRat 80654 100000) u v d

def evGm3_08 : Eval := fun _ A l u d =>
  pair3Gm A (A.ofRat 808 1000) (lamRat08 A d) (muLin08 A d) l u d

def evGm3_910 : Eval3 := fun _ A l u d =>
  pair3GmEnv A (alLo910 A d) (alHi910 A d) (A.ofRat 960 1000) (A.ofRat 80649 100000) l u d

def evGm3_11 : Eval := fun _ A l u d =>
  pair3Gm A (A.ofRat 70 100) (A.ofInt 1) (A.ofRat 80654 100000) l u d

/-! ## 5. Three-Output `Ball`/`Jet` Split-Tree Checker (`checkTree3`) -/

def dboxIv0 (b : DBox) : Iv := Iv.cst (Int.ofNat b.lo0) (Int.ofNat (b.lo0 + 2 * b.h0))
def dboxIv1 (b : DBox) : Iv := Iv.cst (Int.ofNat b.lo1) (Int.ofNat (b.lo1 + 2 * b.h1))
def dboxIv2 (b : DBox) : Iv := Iv.cst (Int.ofNat b.lo2) (Int.ofNat (b.lo2 + 2 * b.h2))

def checkLeaf3 (ev : Eval3) (b : DBox) : Bool :=
  let (r1, r2, r3) := ev J jetArith b.jet0 b.jet1 b.jet2
  J.ok r1 && J.ok r2 && J.ok r3 &&
    ((B.pos r1.v && B.pos r2.v && B.pos r3.v) ||
      (let (s1, s2, s3) := ev B ballArith b.ctr0 b.ctr1 b.ctr2
       exprOK r1 s1 && exprOK r2 s2 && exprOK r3 s3))

def checkTree3 (ev : Eval3) : PTree → DBox → Bool
  | .lf, b => checkLeaf3 ev b
  | .sp a t0 t1, b => b.splitOK a && checkTree3 ev t0 (b.lower a) && checkTree3 ev t1 (b.upper a)

/-! ## 6. Desingularized Low-`d` (`d ∈ (0, 1/4096]`) & Monotonicity Interval Evaluators -/

def g0SubVFvIv (u v _d : Iv) : Iv × Iv :=
  let A := ivArith
  let T2 := tup2Arith A
  let one := A.ofInt 1
  let g0 := A.ofRat 2688 1000
  let opu := A.add one u
  let mt := nmrGm T2 (tup2Id A (A.mul v u) v) .M
  let Fv := A.add (A.mul (A.add one (A.div (A.sq u) opu)) mt.t1)
    (A.mul (A.div (A.mul (A.mul (A.sq u) u) v) opu) mt.t01)
  (A.sub g0 (A.mul v Fv), one)

def corner1GmIv (u v d : Iv) : Iv × Iv :=
  let A := ivArith
  let TA := tupArith A
  let one := A.ofInt 1
  let al := A.ofRat 70 100
  let la := A.ofRat 815 1000
  let mu := A.ofRat 80654 100000
  let g0 := A.ofRat 2688 1000
  let g0sq := A.sq g0
  let s2 := s2of A d
  let omega := A.sub one (A.sq u)
  let evalW := fun (w : Iv) =>
    let ytup : Tup Iv := ⟨A.mul v u, A.mul v w, v, one, one, one, A.ofInt 0⟩
    let mt := nmrGm TA ytup .M
    let theta := Iv.meet (A.div u (A.add u w)) ivUnit
    let opw := A.add one w
    let opu := A.add one u
    let D12 := A.add (A.mul (A.add one (A.div (A.sq w) opw)) mt.t2)
      (A.mul (A.div (A.mul (A.mul (A.sq w) w) v) opw) mt.t12)
    let D02 := A.add (A.mul (A.add one (A.div (A.sq u) opu)) mt.t2)
      (A.mul (A.div (A.mul (A.mul (A.sq u) u) v) opu) mt.t02)
    let ut := A.mul u theta
    let D01 := A.add (A.mul (A.add w ut) mt.t1) (A.mul (A.mul (A.mul u ut) v) mt.t01)
    (A.div (A.sub D12 D01) omega, D02)
  let (d012a, Fv) := evalW (wstar A u d)
  let (d012b, _) := evalW (tstar A u d)
  let Z := A.div (A.add d012a d012b) (A.ofInt 8)
  let vu := A.mul v u
  let sig := A.add (A.mul al (A.sub g0 (A.mul v (nmrGm A v .M))))
    (A.mul (A.mul (A.sub one al) (A.sq u)) (A.sub g0 (A.mul vu (nmrGm A vu .M))))
  let E := A.sub (A.add (A.mul Z sig)
    (A.mul (A.mul (A.mul (A.mul la s2) v) (A.sq omega)) (A.sq Z)))
    (A.div (A.mul (A.mul mu v) (A.sq Fv)) g0sq)
  (Z, E)

def corner2GmIv (u v d : Iv) : Iv × Iv :=
  let A := ivArith
  let TA := tupArith A
  let one := A.ofInt 1
  let al := A.ofRat 808 1000
  let la := lamRat08 A d
  let mu := muLin08 A d
  let g0 := A.ofRat 2688 1000
  let omega := A.sub one (A.sq u)
  let wa := wstar A u d
  let wb := tstar A u d
  let upwa := A.add u wa
  let y0 := A.mul v u
  let mta := nmrGm TA ⟨y0, A.mul v wa, v, one, one, one, A.ofInt 0⟩ .R
  let opwa := A.add one wa
  let opu := A.add one u
  let D12a := A.div (A.add mta.t2 (A.mul (A.mul wa v) mta.t12)) opwa
  let Fv := A.div (A.add mta.t2 (A.mul (A.mul u v) mta.t02)) opu
  let uwD01a := A.add mta.t1 (A.mul (A.mul u v) mta.t01)
  let uwD012a := A.div (A.sub (A.mul upwa D12a) uwD01a) omega
  let mtb := nmrGm TA ⟨y0, A.mul v wb, v, one, one, one, A.ofInt 0⟩ .R
  let opwb := A.add one wb
  let D12b := A.div (A.add mtb.t2 (A.mul (A.mul wb v) mtb.t12)) opwb
  let D01b := A.div (A.add mtb.t1 (A.mul (A.mul u v) mtb.t01)) (A.add u wb)
  let D012b := A.div (A.sub D12b D01b) omega
  let Zt := A.div (A.neg (A.add uwD012a (A.mul upwa D012b))) (A.ofInt 8)
  let sig := A.add (A.mul (A.mul al u) (nmrGm A y0 .R)) (A.mul (A.sub one al) (nmrGm A v .R))
  let sdOm := A.div (A.sqrt d) (A.sqrt omega)
  let dOverUpwa := cond sdOm.ok (Iv.meet (A.div d upwa) (Iv.cst 0 sdOm.hi)) Iv.bad
  let termLa := A.mul (A.mul (A.mul (A.mul (A.mul la (A.ofInt 4)) dOverUpwa) (A.sub one d)) (A.sq omega)) Zt
  let Et := A.sub (A.mul Zt (A.add sig termLa))
    (A.mul (A.mul mu upwa) (A.sq (A.add v (A.div Fv g0))))
  (Zt, Et)

def case3QSdIv (l q sd : Iv) : Iv × Iv :=
  let A := ivArith
  let T2 := tup2Arith A
  let d := A.sq sd
  let al := A.ofRat 808 1000
  let la := lamRat08 A d
  let mu := muLin08 A d
  let one := A.ofInt 1
  let two := A.ofInt 2
  let g0 := A.ofRat 2688 1000
  let z := A.div (A.sub one (A.sq l)) (A.add one (A.mul (A.sq q) d))
  let sdz := A.mul sd (A.sqrt z)
  let u := A.mul q sdz
  let lp := A.sqrt (A.add (A.sq l) (A.mul d z))
  let q1 := A.sqrt (A.add (A.sq q) one)
  let up := A.mul sdz q1
  let nt := nmrGm T2 (tup2Id A l lp) .N
  let rt := nmrGm T2 (tup2Id A u up) .R
  let thL := Iv.meet (A.div l (A.add l lp)) ivUnit
  let P := A.add nt.t1 (A.mul (A.mul l thL) nt.t01)
  let QQ := A.add rt.t1 (A.mul u rt.t01)
  let w := A.inv (A.add q q1)
  let Av := A.mul sdz P
  let Yhat := A.add Av (A.mul QQ w)
  let sdzHi : Iv := ⟨sdz.hi, sdz.hi, sdz.ok⟩
  let l2Sdz := A.div (A.sq l) sdz
  let l2SdzLb := cond l2Sdz.ok l2Sdz (A.div (A.sq l) sdzHi)
  let Ru := rt.t0
  let tMain := A.add (A.div (A.mul (A.mul al QQ) Ru) two)
    (A.mul (A.div (A.mul QQ (A.sub (A.mul la QQ) (A.mul al Ru))) two) (A.sq w))
  let tA := A.mul Av (A.add (A.add (A.mul (A.mul al q) Ru) (A.mul (A.mul la QQ) w))
    (A.div (A.mul la Av) two))
  let tL := A.mul Yhat (A.mul (A.mul (A.sub one al) l2SdzLb) nt.t0)
  let num := A.add (A.add tMain tA) tL
  let den := A.mul (A.mul (A.ofInt 8) (A.sub one d)) z
  let theta := A.sub one (A.div (A.sub (A.mul u Ru) (A.mul (A.sq l) nt.t0)) (A.mul g0 z))
  let E := cond (Iv.nonnegB nt.t0) (A.sub (A.div num den) (A.mul mu (A.sq theta))) Iv.bad
  (Yhat, E)

def dMaxLoNat : Nat := 18014398509481984 -- S / 1024 = 2^54

def case3TauIv (l u tau : Iv) : Iv × Iv :=
  let A := ivArith
  let T2 := tup2Arith A
  let al := A.ofRat 808 1000
  let one := A.ofInt 1
  let two := A.ofInt 2
  let g0 := A.ofRat 2688 1000
  let z := A.sub (A.sub one (A.sq l)) (A.sq u)
  let sdz := A.mul tau u
  let dRaw := A.div (A.sq sdz) z
  cond (dRaw.ok && ilt (Int.ofNat dMaxLoNat) dRaw.lo)
    (one, one)
    (let d := cond dRaw.ok (Iv.meet dRaw (Iv.cst 0 (Int.ofNat dMaxLoNat))) Iv.bad
     let la := lamRat08 A d
     let mu := muLin08 A d
     let lp := A.sqrt (A.add (A.sq l) (A.mul d z))
     let t1 := A.sqrt (A.add one (A.sq tau))
     let up := A.mul u t1
     let nt := nmrGm T2 (tup2Id A l lp) .N
     let rt := nmrGm T2 (tup2Id A u up) .R
     let thL := Iv.meet (A.div l (A.add l lp)) ivUnit
     let P := A.add nt.t1 (A.mul (A.mul l thL) nt.t01)
     let QQ := A.add rt.t1 (A.mul u rt.t01)
     let wt := A.inv (A.add one t1)
     let Bv := A.mul u P
     let Ychk := A.add Bv (A.mul QQ wt)
     let uHi : Iv := ⟨u.hi, u.hi, u.ok⟩
     let l2U := A.div (A.sq l) u
     let l2ULb := cond l2U.ok l2U (A.div (A.sq l) uHi)
     let Ru := rt.t0
     let twt2 := A.sq (A.mul tau wt)
     let tMain := A.add (A.div (A.mul (A.mul al QQ) Ru) two)
       (A.mul (A.div (A.mul QQ (A.sub (A.mul la QQ) (A.mul al Ru))) two) twt2)
     let lt2 := A.mul la (A.sq tau)
     let tB := A.mul Bv (A.add (A.add (A.mul al Ru) (A.mul lt2 (A.mul QQ wt)))
       (A.div (A.mul lt2 Bv) two))
     let tL := A.mul Ychk (A.mul (A.mul (A.sub one al) l2ULb) nt.t0)
     let num := A.add (A.add tMain tB) tL
     let den := A.mul (A.mul (A.ofInt 8) (A.sub one d)) z
     let theta := A.sub one (A.div (A.sub (A.mul u Ru) (A.mul (A.sq l) nt.t0)) (A.mul g0 z))
     let E := cond (Iv.nonnegB nt.t0) (A.sub (A.div num den) (A.mul mu (A.sq theta))) Iv.bad
     (Ychk, E))

def checkPlainIvLeaf (fn : Iv → Iv → Iv → Iv × Iv) (b : DBox) : Bool :=
  let (r1, r2) := fn (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)
  Iv.posB r1 && Iv.posB r2

def checkPlainIvTree (fn : Iv → Iv → Iv → Iv × Iv) : PTree → DBox → Bool
  | .lf, b => checkPlainIvLeaf fn b
  | .sp a t0 t1, b => b.splitOK a && checkPlainIvTree fn t0 (b.lower a) && checkPlainIvTree fn t1 (b.upper a)

/-- Core-only (Mathlib-free) witness that a dyadic box is covered by kernel-verified subtrees,
avoiding materializing full multi-thousand-leaf `PTree` terms in `.olean` exports. -/
inductive VerifiedBox (chk : PTree → DBox → Bool) : DBox → Prop where
  | tree (t : PTree) {b : DBox} : chk t b = true → VerifiedBox chk b
  | halves (a : Nat) {b : DBox} :
      b.splitOK a = true → VerifiedBox chk (b.lower a) → VerifiedBox chk (b.upper a) → VerifiedBox chk b

end TruthMines.TsallisMutualInformation
end
