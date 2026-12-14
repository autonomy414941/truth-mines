module

public import TruthMines.TsallisMutualInformation.NearOneCSData
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.BaseIv

/-!
# Core-Only (Mathlib-Free) 64-Bit Interval Jet Checker for `NearOneCS`

Core-Lean interval evaluators and bisection-tree checker (`checkCSTree`, `checkSmallXCurv`,
`checkSmallXBand`) isolated from Mathlib for fast, low-memory kernel reduction (`decide +kernel`).
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Interval64
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit

def csPhatList : List Int :=
  [1000000000, 205940967, 263733060, -1448740511, 7618971041,
   -20492673192, 31055943839, -24640713231, 8138614282]

def csHorner {α : Type} (A : Arith α) (cs : List Int) (u : α) : α :=
  cs.foldr (fun c acc => A.add (A.ofRat c 1000000000) (A.mul u acc)) (A.ofInt 0)

def csIvSpan (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Iv :=
  Iv.hullUp (ivOfRat n1 d1) (ivOfRat n2 d2)

structure CSBandPre (α : Type) where
  sLo : α
  sHi : α
  al  : α
  mu  : α
  lam : α

def sGmA {α : Type} (A : Arith α) (d : α) : α :=
  A.mul (A.ofInt 2) (A.sub (A.add (A.sqrt d) (A.sqrt (A.sub (A.ofInt 1) d))) (A.ofInt 1))

def csBandRat : Fin 12 → (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)
  | ⟨0, _⟩  => ((0, 1),         (1, 100000),  (808, 1000), (8061, 10000), (815, 1000))
  | ⟨1, _⟩  => ((1, 100000),    (5, 100000),  (808, 1000), (8086, 10000), (820, 1000))
  | ⟨2, _⟩  => ((5, 100000),    (15, 100000), (808, 1000), (8118, 10000), (825, 1000))
  | ⟨3, _⟩  => ((15, 100000),   (3, 10000),   (808, 1000), (8159, 10000), (830, 1000))
  | ⟨4, _⟩  => ((3, 10000),     (6, 10000),   (808, 1000), (8199, 10000), (835, 1000))
  | ⟨5, _⟩  => ((6, 10000),     (12, 10000),  (808, 1000), (8255, 10000), (845, 1000))
  | ⟨6, _⟩  => ((12, 10000),    (22, 10000),  (808, 1000), (8334, 10000), (860, 1000))
  | ⟨7, _⟩  => ((22, 10000),    (35, 10000),  (808, 1000), (8427, 10000), (875, 1000))
  | ⟨8, _⟩  => ((35, 10000),    (50, 10000),  (808, 1000), (8518, 10000), (890, 1000))
  | ⟨9, _⟩  => ((50, 10000),    (90, 10000),  (74, 100),   (8624, 10000), (960, 1000))
  | ⟨10, _⟩ => ((90, 10000),    (140, 10000), (72, 100),   (8810, 10000), (970, 1000))
  | ⟨11, _⟩ => ((140, 10000),   (1, 50),      (70, 100),   (8988, 10000), (1, 1))

def csBandPreA {α : Type} (A : Arith α) (k : Fin 12) : CSBandPre α :=
  let (dLo, dHi, al, mu, lam) := csBandRat k
  ⟨sGmA A (A.ofRat dLo.1 dLo.2),
   sGmA A (A.ofRat dHi.1 dHi.2),
   A.ofRat al.1 al.2,
   A.ofRat mu.1 mu.2,
   A.ofRat lam.1 lam.2⟩

def poly1Jet2A {α : Type} (A : Arith α) (cs : List Int) (U u0 : α) : α × α × α :=
  cs.foldr
    (fun c acc =>
      (A.add (A.ofRat c 1000000000) (A.mul u0 acc.1),
       A.add acc.1 (A.mul u0 acc.2.1),
       A.add acc.2.1 (A.mul U acc.2.2)))
    (A.ofInt 0, A.ofInt 0, A.ofInt 0)

def poly1EvalJetA {α : Type} (A : Arith α) (cs : List Int) (U u0 : α) : α :=
  let (q0, q1, q2) := poly1Jet2A A cs U u0
  let du := A.sub U u0
  A.add q0 (A.mul du (A.add q1 (A.mul du q2)))

def evenDDA {α : Type} (A : Arith α) (U V : α) : α :=
  nearOneEvenByV.foldr
    (fun row acc => A.add (csHorner A row U) (A.mul V acc))
    (A.ofInt 0)

def smallXCurvA {α : Type} (A : Arith α) (U u0 W : α) : α :=
  let du := A.sub U u0
  let (s0, s1, s2) := poly1Jet2A A nearOneSList U u0
  let su := A.add s0 (A.mul du (A.add s1 (A.mul du s2)))
  let V := A.mul W (A.sq su)
  let (e0, e1, e2) := poly1Jet2A A (nearOneEvenByV.headD []) U u0
  let tail := (nearOneEvenByV.drop 1).foldr
    (fun row acc => A.add (poly1EvalJetA A row U u0) (A.mul V acc))
    (A.ofInt 0)
  let dsRem := A.add s1 (A.mul du s2)
  let prod0 := A.add (A.mul e0 s0)
    (A.add (A.mul du (A.add (A.mul e0 s1) (A.mul e1 s0)))
      (A.mul (A.sq du) (A.add (A.add (A.mul e0 s2) (A.mul e2 su)) (A.mul e1 dsRem))))
  A.add (A.ofRat 4 5) (A.add prod0 (A.mul su (A.mul V tail)))

def csC0A {α : Type} (A : Arith α) (mu lam t : α) : α :=
  A.mul (A.sqrt (A.div mu lam)) (A.sqrt (A.sub (A.ofInt 1) (A.sq t)))

def csC1A {α : Type} (A : Arith α) (al mu lam t s : α) : α :=
  let c0 := csC0A A mu lam t
  A.sub
    (A.sub (A.ofRat 1 2) (A.div (A.mul al (A.sub (A.ofInt 1) t)) (A.mul (A.ofInt 2) lam)))
    (A.mul (A.div s (A.ofRat 2688 1000)) c0)

def csC2A {α : Type} (A : Arith α) (al mu lam t s : α) : α :=
  let c0 := csC0A A mu lam t
  A.add
    (A.sub (A.ofRat 1 2)
      (A.div (A.mul (A.sub (A.ofInt 1) al) (A.sub (A.ofInt 1) t)) (A.mul (A.ofInt 2) lam)))
    (A.mul (A.div s (A.ofRat 2688 1000)) c0)

def smallXPhiSA {α : Type} (A : Arith α) (al lam r r2 gamma s : α) : α :=
  let beta := A.ofRat 133 100
  let bol := A.div beta lam
  let hbol := A.div beta (A.mul (A.ofInt 2) lam)
  let dAvg := A.mul (A.sub (A.mul (A.ofInt 2) al) (A.ofInt 1)) hbol
  let ks := A.div s (A.ofRat 1344 1000)
  let diffOverR := A.add (A.mul dAvg r) (A.mul ks gamma)
  let Qs := A.add (A.sub bol (A.mul (A.sq hbol) r2)) (A.sq diffOverR)
  let fac := A.sub (A.ofInt 1) (A.mul (A.ofRat 4 5) r2)
  A.sub
    (A.sub
      (A.add (A.sub (A.mul (A.ofInt 2) gamma) (A.ofRat 8 5)) (A.mul (A.ofRat 16 25) r2))
      (A.mul Qs (A.sq fac)))
    (A.mul r2 (A.sq gamma))

def smallXBandA {α : Type} (A : Arith α) (bp : CSBandPre α) (r : α) : α × α × α × α × α :=
  let beta := A.ofRat 133 100
  let r2 := A.sq r
  let t := A.sub (A.ofInt 1) (A.mul beta r2)
  let rml := A.sqrt (A.div bp.mu bp.lam)
  let gamma := A.mul rml (A.sqrt (A.mul beta (A.sub (A.ofInt 2) (A.mul beta r2))))
  (csC1A A bp.al bp.mu bp.lam t bp.sHi,
   csC2A A bp.al bp.mu bp.lam t bp.sLo,
   A.sub (A.ofInt 1) (A.mul r2 gamma),
   smallXPhiSA A bp.al bp.lam r r2 gamma bp.sLo,
   smallXPhiSA A bp.al bp.lam r r2 gamma bp.sHi)

def shJet2UA {α : Type} (A : Arith α) (W w0 : α) : α × α × α :=
  let M := A.add (A.ofInt (-1)) W
  let m0 := A.add (A.ofInt (-1)) w0
  let U := A.sq M
  let u0 := A.sq m0
  let (p0, p1, p2) := poly1Jet2A A csPhatList U u0
  let tw0 := A.sub (A.ofInt 2) w0
  let twoM0 := A.mul (A.ofInt 2) m0
  let v0 := A.mul tw0 p0
  let v1 := A.sub (A.mul twoM0 (A.mul tw0 p1)) p0
  let dd2 := A.sub
    (A.mul (A.sub (A.ofInt 2) W) (A.add p1 (A.mul (A.sq (A.add M m0)) p2)))
    (A.mul twoM0 p1)
  (v0, v1, dd2)

def shEvalA {α : Type} (A : Arith α) (H h0 : α) : α :=
  let (v0, v1, dd2) := shJet2UA A H h0
  let dh := A.sub H h0
  A.add v0 (A.mul dh (A.add v1 (A.mul dh dd2)))

def smallXPruneA {α : Type} (A : Arith α) (H h0 tbVal : α) : α :=
  A.sub (shEvalA A H h0) (A.mul (A.ofInt 10) tbVal)

def csBoxValSA {α : Type} (A : Arith α) (bp : CSBandPre α)
    (H h0 th th0 t1 t2 C0 s : α) : α :=
  let dh := A.sub H h0
  let dth := A.sub th th0
  let sp := A.add (A.ofInt 1) th
  let sp0 := A.add (A.ofInt 1) th0
  let sm := A.sub (A.ofInt 1) th
  let sm0 := A.sub (A.ofInt 1) th0
  let Wp := A.mul H sp
  let wp0 := A.mul h0 sp0
  let dwp := A.add (A.mul sp0 dh) (A.mul H dth)
  let Wm := A.mul H sm
  let wm0 := A.mul h0 sm0
  let dwm := A.sub (A.mul sm0 dh) (A.mul H dth)
  let (vp0, vp1, ddp2) := shJet2UA A Wp wp0
  let (vm0, vm1, ddm2) := shJet2UA A Wm wm0
  let (v00, v01, dd02) := shJet2UA A H h0
  let c1_1 := csC1A A bp.al bp.mu bp.lam t1 s
  let c1_2 := csC1A A bp.al bp.mu bp.lam t2 s
  let c2_1 := csC2A A bp.al bp.mu bp.lam t1 s
  let c2_2 := csC2A A bp.al bp.mu bp.lam t2 s
  let Aval := A.sqrt (A.mul c1_1 c2_2)
  let Bval := A.sqrt (A.mul c2_1 c1_2)
  let cVal := A.sub
    (A.add (A.add (A.mul Aval (A.mul sp0 vp0)) (A.mul Bval (A.mul sm0 vm0))) (A.mul C0 th0))
    v00
  let cDh := A.sub
    (A.add (A.mul Aval (A.mul (A.sq sp0) vp1)) (A.mul Bval (A.mul (A.sq sm0) vm1)))
    v01
  let gpTh := A.add vp0 (A.mul vp1 (A.add (A.mul sp0 H) dwp))
  let gmTh := A.add vm0 (A.mul vm1 (A.add (A.mul sm0 H) dwm))
  let cDth := A.sub (A.add C0 (A.mul Aval gpTh)) (A.mul Bval gmTh)
  let rem2 := A.sub
    (A.add (A.mul Aval (A.mul sp (A.mul (A.sq dwp) ddp2)))
           (A.mul Bval (A.mul sm (A.mul (A.sq dwm) ddm2))))
    (A.mul (A.sq dh) dd02)
  A.add (A.add cVal (A.add (A.mul dh cDh) (A.mul dth cDth))) rem2

def csBoxJetA {α : Type} (A : Arith α) (bp : CSBandPre α)
    (H h0 th th0 t1 t2 : α) : α × α × α × α × α × α :=
  let C0 := A.sqrt (A.mul (csC0A A bp.mu bp.lam t1) (csC0A A bp.mu bp.lam t2))
  (csC1A A bp.al bp.mu bp.lam t1 bp.sHi,
   csC1A A bp.al bp.mu bp.lam t2 bp.sHi,
   csC2A A bp.al bp.mu bp.lam t1 bp.sLo,
   csC2A A bp.al bp.mu bp.lam t2 bp.sLo,
   csBoxValSA A bp H h0 th th0 t1 t2 C0 bp.sLo,
   csBoxValSA A bp H h0 th th0 t1 t2 C0 bp.sHi)

def checkSmallXCurv : Bool :=
  (List.range 192).all fun j =>
    let U := csIvSpan (Int.ofNat j) 192 (Int.ofNat (j + 1)) 192
    let u0 := ivOfRat (Int.ofNat (2 * j + 1)) 384
    let W := csIvSpan 0 1 1 100
    Iv.posB (smallXCurvA ivArith U u0 W)

theorem certSmallXCurv : checkSmallXCurv = true := by decide +kernel

def checkSmallXBandOne (bp : CSBandPre Iv) (jr : Nat) : Bool :=
  let r := csIvSpan (Int.ofNat jr) 160 (Int.ofNat (jr + 1)) 160
  let (q1, q2, q3, q4, q5) := smallXBandA ivArith bp r
  Iv.posB q1 && Iv.posB q2 && Iv.posB q3 && Iv.posB q4 && Iv.posB q5

def checkSmallXBand (k : Fin 12) : Bool :=
  (List.range 16).all (checkSmallXBandOne (csBandPreA ivArith k))

theorem certSmallXBand0  : checkSmallXBand 0  = true := by decide +kernel
theorem certSmallXBand1  : checkSmallXBand 1  = true := by decide +kernel
theorem certSmallXBand2  : checkSmallXBand 2  = true := by decide +kernel
theorem certSmallXBand3  : checkSmallXBand 3  = true := by decide +kernel
theorem certSmallXBand4  : checkSmallXBand 4  = true := by decide +kernel
theorem certSmallXBand5  : checkSmallXBand 5  = true := by decide +kernel
theorem certSmallXBand6  : checkSmallXBand 6  = true := by decide +kernel
theorem certSmallXBand7  : checkSmallXBand 7  = true := by decide +kernel
theorem certSmallXBand8  : checkSmallXBand 8  = true := by decide +kernel
theorem certSmallXBand9  : checkSmallXBand 9  = true := by decide +kernel
theorem certSmallXBand10 : checkSmallXBand 10 = true := by decide +kernel
theorem certSmallXBand11 : checkSmallXBand 11 = true := by decide +kernel

def isBcapPruned (ha hd ta td : Nat) : Bool :=
  (Nat.blt td (2 * ta) && Nat.blt (hd * td) (8 * ha * (2 * ta - td))) ||
  Nat.blt (3 * hd * td) (8 * ha * ta)

def isSmallXPruned (ha hb hd tb td : Nat) : Bool :=
  let H := csIvSpan (Int.ofNat ha) hd (Int.ofNat hb) hd
  let h0 := ivOfRat (Int.ofNat (ha + hb)) (hd * 2)
  let tbVal := ivOfRat (Int.ofNat tb) td
  Iv.posB (smallXPruneA ivArith H h0 tbVal)

def csBoxJetAFast {α : Type} (A : Arith α) (bp : CSBandPre α)
    (H h0 th th0 t1 t2 : α) : α × α × α × α × α × α :=
  let one := A.ofInt 1
  let half := A.ofRat 1 2
  let dh := A.sub H h0
  let dth := A.sub th th0
  let sp := A.add one th
  let sp0 := A.add one th0
  let sm := A.sub one th
  let sm0 := A.sub one th0
  let sp0Sq := A.sq sp0
  let sm0Sq := A.sq sm0
  let dhSq := A.sq dh
  let Wp := A.mul H sp
  let wp0 := A.mul h0 sp0
  let dwp := A.add (A.mul sp0 dh) (A.mul H dth)
  let dwpSq := A.sq dwp
  let Wm := A.mul H sm
  let wm0 := A.mul h0 sm0
  let dwm := A.sub (A.mul sm0 dh) (A.mul H dth)
  let dwmSq := A.sq dwm
  let pJet := shJet2UA A Wp wp0
  let mJet := shJet2UA A Wm wm0
  let zJet := shJet2UA A H h0
  let vp0 := pJet.1; let vp1 := pJet.2.1; let ddp2 := pJet.2.2
  let vm0 := mJet.1; let vm1 := mJet.2.1; let ddm2 := mJet.2.2
  let v00 := zJet.1; let v01 := zJet.2.1; let dd02 := zJet.2.2
  let sp0Vp0 := A.mul sp0 vp0
  let sm0Vm0 := A.mul sm0 vm0
  let sp0SqVp1 := A.mul sp0Sq vp1
  let sm0SqVm1 := A.mul sm0Sq vm1
  let gpTh := A.add vp0 (A.mul vp1 (A.add (A.mul sp0 H) dwp))
  let gmTh := A.add vm0 (A.mul vm1 (A.add (A.mul sm0 H) dwm))
  let spDdp := A.mul sp (A.mul dwpSq ddp2)
  let smDdm := A.mul sm (A.mul dwmSq ddm2)
  let dh2Dd0 := A.mul dhSq dd02
  let rml := A.sqrt (A.div bp.mu bp.lam)
  let omT1 := A.sub one t1
  let omT2 := A.sub one t2
  let c0_1 := A.mul rml (A.sqrt (A.sub one (A.sq t1)))
  let c0_2 := A.mul rml (A.sqrt (A.sub one (A.sq t2)))
  let C0 := A.sqrt (A.mul c0_1 c0_2)
  let c0Th0 := A.mul C0 th0
  let inv2lam := A.inv (A.mul (A.ofInt 2) bp.lam)
  let omAl := A.sub one bp.al
  let b1_1 := A.sub half (A.mul (A.mul bp.al omT1) inv2lam)
  let b1_2 := A.sub half (A.mul (A.mul bp.al omT2) inv2lam)
  let b2_1 := A.sub half (A.mul (A.mul omAl omT1) inv2lam)
  let b2_2 := A.sub half (A.mul (A.mul omAl omT2) inv2lam)
  let inv4cL := A.inv (A.ofRat 2688 1000)
  let kLo := A.mul bp.sLo inv4cL
  let kHi := A.mul bp.sHi inv4cL
  let sLoC01 := A.mul kLo c0_1
  let sLoC02 := A.mul kLo c0_2
  let sHiC01 := A.mul kHi c0_1
  let sHiC02 := A.mul kHi c0_2
  let c1_1_lo := A.sub b1_1 sLoC01
  let c1_2_lo := A.sub b1_2 sLoC02
  let c2_1_lo := A.add b2_1 sLoC01
  let c2_2_lo := A.add b2_2 sLoC02
  let c1_1_hi := A.sub b1_1 sHiC01
  let c1_2_hi := A.sub b1_2 sHiC02
  let c2_1_hi := A.add b2_1 sHiC01
  let c2_2_hi := A.add b2_2 sHiC02
  let ALo := A.sqrt (A.mul c1_1_lo c2_2_lo)
  let BLo := A.sqrt (A.mul c2_1_lo c1_2_lo)
  let vLo := A.add
    (A.add (A.sub (A.add (A.add (A.mul ALo sp0Vp0) (A.mul BLo sm0Vm0)) c0Th0) v00)
      (A.add (A.mul dh (A.sub (A.add (A.mul ALo sp0SqVp1) (A.mul BLo sm0SqVm1)) v01))
             (A.mul dth (A.sub (A.add C0 (A.mul ALo gpTh)) (A.mul BLo gmTh)))))
    (A.sub (A.add (A.mul ALo spDdp) (A.mul BLo smDdm)) dh2Dd0)
  let AHi := A.sqrt (A.mul c1_1_hi c2_2_hi)
  let BHi := A.sqrt (A.mul c2_1_hi c1_2_hi)
  let vHi := A.add
    (A.add (A.sub (A.add (A.add (A.mul AHi sp0Vp0) (A.mul BHi sm0Vm0)) c0Th0) v00)
      (A.add (A.mul dh (A.sub (A.add (A.mul AHi sp0SqVp1) (A.mul BHi sm0SqVm1)) v01))
             (A.mul dth (A.sub (A.add C0 (A.mul AHi gpTh)) (A.mul BHi gmTh)))))
    (A.sub (A.add (A.mul AHi spDdp) (A.mul BHi smDdm)) dh2Dd0)
  (c1_1_hi, c1_2_hi, c2_1_lo, c2_2_lo, vLo, vHi)

theorem csBoxJetAFast_eq {α : Type} (A : Arith α) (bp : CSBandPre α)
    (H h0 th th0 t1 t2 : α) :
    csBoxJetAFast A bp H h0 th th0 t1 t2 = csBoxJetA A bp H h0 th th0 t1 t2 := rfl

def checkCSBoxJet (bp : CSBandPre Iv) (ha hb hd ta tb td n1 n2 : Nat) : Bool :=
  let H := csIvSpan (Int.ofNat ha) hd (Int.ofNat hb) hd
  let h0 := ivOfRat (Int.ofNat (ha + hb)) (hd * 2)
  let th := csIvSpan (Int.ofNat ta) td (Int.ofNat tb) td
  let th0 := ivOfRat (Int.ofNat (ta + tb)) (td * 2)
  let t1 := ivOfRat (Int.ofNat n1) 1000000
  let t2 := ivOfRat (Int.ofNat n2) 1000000
  let (c1_1, c1_2, c2_1, c2_2, vLo, vHi) := csBoxJetAFast ivArith bp H h0 th th0 t1 t2
  Iv.posB c1_1 && Iv.posB c1_2 && Iv.posB c2_1 && Iv.posB c2_2 && Iv.posB vLo && Iv.posB vHi

def checkCSTree (bp : CSBandPre Iv) : CSTree → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .pr, ha, hb, hd, ta, tb, td =>
      isBcapPruned ha hd ta td || isSmallXPruned ha hb hd tb td
  | .sh l r, ha, hb, hd, ta, tb, td =>
      checkCSTree bp l (ha * 2) (ha + hb) (hd * 2) ta tb td &&
      checkCSTree bp r (ha + hb) (hb * 2) (hd * 2) ta tb td
  | .st l r, ha, hb, hd, ta, tb, td =>
      checkCSTree bp l ha hb hd (ta * 2) (ta + tb) (td * 2) &&
      checkCSTree bp r ha hb hd (ta + tb) (tb * 2) (td * 2)
  | .lf n1 n2, ha, hb, hd, ta, tb, td =>
      Nat.blt n1 1000000 && Nat.blt n2 1000000 &&
      checkCSBoxJet bp ha hb hd ta tb td n1 n2

end TruthMines.TsallisMutualInformation
end
