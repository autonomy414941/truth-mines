module

public import TruthMines.Core.Verification.PureKernelStreamEngine

/-!
# Pure-Kernel `Nat` Bitstream Certificate Engine for 3D Navier–Stokes Solenoidal Tensor Duality

Zero-Mathlib pure-`Nat` fixed-point interval verifier (`S = 2^24 = 16777216`) using only C++ GMP
kernel primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.ble`, `Nat.beq`) and
`TruthMines.Core.Verification.PureKernelStream.forceNatK` to certify the global 3D solenoidal polarization-direction
inequality with constant `C_star = 11 / 32 = 0.34375` across both parabolic blow-up charts.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.NavierStokesLeiLinRadius.CertEngine

open TruthMines.Core.Verification.PureKernelStream

@[inline] def scaleS : Nat := 16777216
@[inline] def scaleS2 : Nat := 281474976710656
@[inline] def scaleS3 : Nat := 4722366482869645213696

@[inline] def cdivNat (a b : Nat) : Nat := (a + b - 1) / b

@[inline] def absDiffNat (a b : Nat) : Nat := if Nat.ble a b then b - a else a - b

structure INat where
  lo : Nat
  hi : Nat

@[inline] def npt (v : Nat) : INat := ⟨v, v⟩
@[inline] def nadd (A B : INat) : INat := ⟨A.lo + B.lo, A.hi + B.hi⟩
@[inline] def nsubClamp (A B : INat) : INat := ⟨A.lo - B.hi, A.hi - B.lo⟩
@[inline] def nmul (A B : INat) : INat := ⟨(A.lo * B.lo) / scaleS, cdivNat (A.hi * B.hi) scaleS⟩
@[inline] def nsq (A : INat) : INat := ⟨(A.lo * A.lo) / scaleS, cdivNat (A.hi * A.hi) scaleS⟩

def nsqDiff (A B : INat) : INat :=
  let dLo :=
    if natLt A.hi B.lo then B.lo - A.hi
    else if natLt B.hi A.lo then A.lo - B.hi
    else 0
  let dHi := maxNat (A.hi - B.lo) (B.hi - A.lo)
  ⟨(dLo * dLo) / scaleS, cdivNat (dHi * dHi) scaleS⟩

@[inline] def ndiv (A B : INat) : INat :=
  ⟨(A.lo * scaleS) / B.hi, cdivNat (A.hi * scaleS) B.lo⟩

@[inline] def nrat (num den : Nat) : INat :=
  ⟨(num * scaleS) / den, cdivNat (num * scaleS) den⟩

@[inline] def u2Hi : Nat := 277338
@[inline] def u2Div3Lo : Nat := 92445
@[inline] def v2Hi : Nat := 1410964
@[inline] def twoV2Hi : Nat := 2821928
@[inline] def uvAbsLo : Nat := 625550
@[inline] def twoUvAbsLo : Nat := 1251100
@[inline] def tailNegLo : Nat := 53287
@[inline] def lamBias : Nat := 67108864

def hpMonoNat (rho c : INat) : INat × INat × INat × INat :=
  let r0 := rho.lo
  let r1 := rho.hi
  let c0 := c.lo
  let c1 := c.hi
  let D00 := scaleS2 + r0 * r0 + 2 * r0 * c0
  let D11 := scaleS2 + r1 * r1 + 2 * r1 * c1
  let D10 := scaleS2 + r1 * r1 + 2 * r1 * c0
  let D01 := scaleS2 + r0 * r0 + 2 * r0 * c1
  let q1Lo := ((scaleS2 - r1 * r1) * scaleS) / D11
  let q1Hi := cdivNat ((scaleS2 - r0 * r0) * scaleS) D00
  (⟨(q1Lo * q1Lo) / scaleS, cdivNat (q1Hi * q1Hi) scaleS⟩,
   ⟨(r0 * r0 * scaleS) / D01, cdivNat (r1 * r1 * scaleS) D10⟩,
   ⟨scaleS3 / D11, cdivNat scaleS3 D00⟩,
   ⟨(2 * r0 * scaleS2) / D01, cdivNat (2 * r1 * scaleS2) D10⟩)

def checkLeafCommonNat (B1 rho c c2 sTh2 sTh2Red qMOverHm2 hm1Iv : INat)
    (apN amN lamB : Nat) (factored : Bool) : Bool :=
  if Nat.beq apN 0 || Nat.beq amN 0 then false
  else
    let two := npt (2 * scaleS)
    let rho2 := nsq rho
    let (f1Iv, f3Iv, f4Iv, fgIv) := hpMonoNat rho c
    let hm3Iv := nmul rho2 qMOverHm2
    let hm4Iv := qMOverHm2
    let hmGIv := nmul (nmul two rho) qMOverHm2
    let cwLo := (11 * (rho.hi * rho.hi + scaleS2)) / (64 * rho.hi)
    let facHi := if factored then B1.hi else scaleS
    let fpSth := if factored then nmul B1 sTh2Red else sTh2
    let hp1Iv := nmul f1Iv fpSth
    let hp3Iv := nmul f3Iv fpSth
    let hp4Iv := nmul f4Iv fpSth
    let hpGIv := nmul fgIv fpSth
    let iapIv := nrat 128 apN
    let iamIv := nrat 128 amN
    let tP1 := nmul hp1Iv iapIv
    let tP3 := nmul hp3Iv iapIv
    let tP4 := nmul hp4Iv iapIv
    let tPg := nmul hpGIv iapIv
    let tM1 := nmul hm1Iv iamIv
    let tM3 := nmul hm3Iv iamIv
    let tM4 := nmul hm4Iv iamIv
    let tMg := nmul hmGIv iamIv
    let mPos := cwLo + u2Div3Lo + tailNegLo
    let mNeg := cdivNat (facHi * (apN * 2048)) scaleS + amN * 2048 + cdivNat (u2Hi * c2.hi) scaleS
    let a11Pos := tP1.hi + tM1.hi + cdivNat (v2Hi * c2.hi) scaleS
    let a11Neg := (twoUvAbsLo * sTh2.lo) / scaleS
    if Nat.ble (mPos + a11Neg) (mNeg + a11Pos) then false
    else
      let P1 := (mPos + a11Neg) - (mNeg + a11Pos)
      if natLt mPos (mNeg + v2Hi) then false
      else
        let R1 := mPos - (mNeg + v2Hi)
        let uvNeg := (uvAbsLo * sTh2.lo) / scaleS
        let a33Pos := tP3.hi + tM3.hi
        if Nat.ble (mPos + uvNeg) (mNeg + a33Pos) then false
        else
          let P2 := (mPos + uvNeg) - (mNeg + a33Pos)
          let a44Pos := tP4.hi + tM4.hi
          if natLt (mPos + uvNeg) (mNeg + a44Pos) then false
          else
            let R2 := (mPos + uvNeg) - (mNeg + a44Pos)
            let twoV2CHi := cdivNat (twoV2Hi * c.hi) scaleS
            let twoTpgLo := 2 * tPg.lo
            let extraHi := if Nat.ble twoTpgLo twoV2CHi then twoV2CHi - twoTpgLo else 0
            let kappaHi := tPg.hi + tMg.hi + extraHi
            let lamScaled := lamB * 16384
            let q1Abs := absDiffNat (kappaHi + lamBias) lamScaled
            let q2Abs := absDiffNat lamScaled lamBias
            Nat.ble (q1Abs * q1Abs) (4 * P1 * R1) && Nat.ble (q2Abs * q2Abs) (4 * P2 * R2)

def checkLeafChart1Nat (B1 B2 : INat) (apN amN lamB : Nat) (factored : Bool) : Bool :=
  if Nat.ble scaleS B1.lo then true
  else
    let one := npt scaleS
    let two := npt (2 * scaleS)
    let rho := nsubClamp one B1
    if Nat.beq rho.hi 0 then true
    else
      let s2Var := nsq B1
      let ts2 := nmul B2 s2Var
      let c := nsubClamp one ts2
      let c2 := nsq c
      let sTh2 := nsubClamp one c2
      let twoMTs2 := nsubClamp two ts2
      let sTh2Red := nmul B2 twoMTs2
      let hm2Red := nadd one (nmul (nmul two rho) B2)
      let tOverHm : INat :=
        ⟨(B2.lo * scaleS2) / (scaleS2 + 2 * rho.hi * B2.lo),
         cdivNat (B2.hi * scaleS2) (scaleS2 + 2 * rho.lo * B2.hi)⟩
      let qMOverHm2 := nmul tOverHm twoMTs2
      let hm1Iv := ndiv (nmul (nsq (nsubClamp two B1)) qMOverHm2) hm2Red
      checkLeafCommonNat B1 rho c c2 sTh2 sTh2Red qMOverHm2 hm1Iv apN amN lamB factored

def checkLeafChart2Nat (B1 B2 : INat) (apN amN lamB : Nat) (factored : Bool) : Bool :=
  let one := npt scaleS
  let two := npt (2 * scaleS)
  let tw := nmul B2 B1
  if Nat.ble scaleS tw.lo then true
  else
    let rho := nsubClamp one tw
    if Nat.beq rho.hi 0 then true
    else
      let w2 := nsq B1
      let c := nsubClamp one w2
      let c2 := nsq c
      let sTh2Red := nsubClamp two w2
      if Nat.beq sTh2Red.lo 0 then false
      else
        let sTh2 := nsubClamp one c2
        let ratioTw := ndiv (nsqDiff B2 B1) sTh2Red
        let qMOverHm2 := ndiv one (nadd one ratioTw)
        let hm1Iv := ndiv (nmul (nsq (nmul B2 (nsubClamp two tw))) (nsq qMOverHm2)) sTh2Red
        checkLeafCommonNat B1 rho c c2 sTh2 sTh2Red qMOverHm2 hm1Iv apN amN lamB factored

def verifyNatStream (chart1 : Bool) : Nat → INat → INat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, B1, B2, stream =>
    let tag := stream % 4
    if Nat.beq tag 1 then
      let m := (B1.lo + B1.hi) / 2
      forceNatK 0 (stream / 4) fun s1 =>
        forceNatK 0 (verifyNatStream chart1 fuel ⟨B1.lo, m⟩ B2 s1) fun s2 =>
          if Nat.beq s2 0 then 0 else verifyNatStream chart1 fuel ⟨m, B1.hi⟩ B2 s2
    else if Nat.beq tag 2 then
      let m := (B2.lo + B2.hi) / 2
      forceNatK 0 (stream / 4) fun s1 =>
        forceNatK 0 (verifyNatStream chart1 fuel B1 ⟨B2.lo, m⟩ s1) fun s2 =>
          if Nat.beq s2 0 then 0 else verifyNatStream chart1 fuel B1 ⟨m, B2.hi⟩ s2
    else if Nat.beq tag 3 then
      let payload := (stream / 4) % 274877906944
      let factored := Nat.beq (payload % 2) 1
      let apN := (payload / 2) % 4096
      let amN := (payload / 8192) % 4096
      let lamB := (payload / 33554432) % 8192
      let ok := if chart1 then checkLeafChart1Nat B1 B2 apN amN lamB factored
                else checkLeafChart2Nat B1 B2 apN amN lamB factored
      if ok then stream / 1099511627776 else 0
    else 0

def checkNatChunk (chart1 : Bool) (B1 B2 : INat) (stream : Nat) : Bool :=
  Nat.beq (verifyNatStream chart1 26 B1 B2 stream) 1

end TruthMines.Results.NavierStokesLeiLinRadius.CertEngine
