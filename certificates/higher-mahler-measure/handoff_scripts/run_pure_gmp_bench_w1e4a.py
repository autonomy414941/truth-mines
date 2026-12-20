import random, subprocess, time

lean_src = """
abbrev kronBase : Nat := 18446744073709551616
abbrev int32Mod : Nat := 4294967296
abbrev int32Bias : Nat := 2147483648

structure FactorLoopState where
  b : Nat
  c : Nat
  pFwd : Nat
  pRev : Nat
  blob : Nat
  xp : Nat
  xm : Nat
  yp : Nat
  ym : Nat
  rxp : Nat
  rxm : Nat
  ryp : Nat
  rym : Nat

def stepFactorOne (r1 rGapB rGapA D2 D3 : Nat) (st : FactorLoopState) : FactorLoopState :=
  let uRe := st.blob % int32Mod
  let blob1 := st.blob / int32Mod
  let uIm := blob1 % int32Mod
  let blob2 := blob1 / int32Mod
  let rePos := Nat.ble int32Bias uRe
  let xp'  := if rePos then st.xp  + (uRe - int32Bias) * st.pFwd else st.xp
  let rxp' := if rePos then st.rxp + (uRe - int32Bias) * st.pRev else st.rxp
  let xm'  := if rePos then st.xm  else st.xm  + (int32Bias - uRe) * st.pFwd
  let rxm' := if rePos then st.rxm else st.rxm + (int32Bias - uRe) * st.pRev
  let imPos := Nat.ble int32Bias uIm
  let yp'  := if imPos then st.yp  + (uIm - int32Bias) * st.pFwd else st.yp
  let ryp' := if imPos then st.ryp + (uIm - int32Bias) * st.pRev else st.ryp
  let ym'  := if imPos then st.ym  else st.ym  + (int32Bias - uIm) * st.pFwd
  let rym' := if imPos then st.rym else st.rym + (int32Bias - uIm) * st.pRev
  let (bNext, cNext, stepP) :=
    if Nat.ble (st.c + 1) D3 then (st.b, st.c + 1, r1)
    else if Nat.ble (st.b + 1) D2 then (st.b + 1, 0, rGapB)
    else (0, 0, rGapA)
  { b := bNext, c := cNext, pFwd := st.pFwd * stepP, pRev := st.pRev / stepP,
    blob := blob2, xp := xp', xm := xm', yp := yp', ym := ym',
    rxp := rxp', rxm := rxm', ryp := ryp', rym := rym' }

def stepFactorLoop (r1 rGapB rGapA D2 D3 : Nat) : Nat → FactorLoopState → FactorLoopState
  | 0, st => st
  | rem + 1, st => stepFactorLoop r1 rGapB rGapA D2 D3 rem (stepFactorOne r1 rGapB rGapA D2 D3 st)

def mulPowR : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => mulPowR k (acc * kronBase)

def evalOneFactor (M r1 rGapB rGapA D2 D3 rNMax blob : Nat) : Nat × Nat × Nat × Nat :=
  let stF := stepFactorLoop r1 rGapB rGapA D2 D3 M
    { b := 0, c := 0, pFwd := 1, pRev := rNMax, blob := blob,
      xp := 0, xm := 0, yp := 0, ym := 0, rxp := 0, rxm := 0, ryp := 0, rym := 0 }
  (stF.xp * stF.rxp + stF.xm * stF.rxm + stF.yp * stF.ryp + stF.ym * stF.rym,
   stF.xp * stF.rxm + stF.xm * stF.rxp + stF.yp * stF.rym + stF.ym * stF.ryp,
   stF.xp * stF.ryp + stF.xm * stF.rym + stF.yp * stF.rxm + stF.ym * stF.rxp,
   stF.xp * stF.rym + stF.xm * stF.ryp + stF.yp * stF.rxp + stF.ym * stF.rxm)

def accumFactorsTree (M r1 rGapB rGapA D2 D3 rNMax : Nat) :
    Nat → (Nat × Nat) → (Nat × Nat × Nat × Nat)
  | 0, (j, blob) =>
      if Nat.beq j 0 then (0, 0, 0, 0)
      else evalOneFactor M r1 rGapB rGapA D2 D3 rNMax blob
  | depth + 1, (j, blob) =>
      if Nat.beq j 0 then (0, 0, 0, 0)
      else if Nat.ble j 1 then evalOneFactor M r1 rGapB rGapA D2 D3 rNMax blob
      else
        let h := j / 2
        let sh := mulPowR (M * h) 1
        let (rp1, rn1, ip1, in1) := accumFactorsTree M r1 rGapB rGapA D2 D3 rNMax depth (h, blob % sh)
        let (rp2, rn2, ip2, in2) := accumFactorsTree M r1 rGapB rGapA D2 D3 rNMax depth (j - h, blob / sh)
        (rp1 + rp2, rn1 + rn2, ip1 + ip2, in1 + in2)

def natSqrtLoop : Nat → (Nat × Nat) → Nat
  | 0, (s, x) => if Nat.ble (x * x) s then x else x - 1
  | k + 1, (s, x) =>
      let x' := (x + s / x) / 2
      if Nat.ble x x' then x else natSqrtLoop k (s, x')

def fastHypotCeil (a b : Nat) : Nat :=
  let s := a * a + b * b
  if Nat.beq s 0 then 0
  else (natSqrtLoop 40 (s - 1, a + b)) + 1

def sumTailSlots : Nat → (Nat × Nat × Nat × Nat × Nat) → Nat
  | 0, (_, _, _, _, acc) => acc
  | rem + 1, (reP, reN, imP, imN, acc) =>
      let rp := reP % kronBase; let rn := reN % kronBase
      let ip := imP % kronBase; let ineg := imN % kronBase
      let dRe := if Nat.ble rn rp then rp - rn else rn - rp
      let dIm := if Nat.ble ineg ip then ip - ineg else ineg - ip
      let h := fastHypotCeil dRe dIm
      sumTailSlots rem (reP / kronBase, reN / kronBase, imP / kronBase, imN / kronBase, acc + h)

def checkKronSOS (D1 D2 D3 J : Nat) (r0Pos r0Neg : Nat)
    (tReP tReN tImP tImN : Nat) (qBlob : Nat) : Bool :=
  let M := (D1 + 1) * (D2 + 1) * (D3 + 1)
  let S2 := 2 * D2 + 1
  let S3 := 2 * D3 + 1
  let nMax := (D1 * S2 + D2) * S3 + D3
  let r1 := kronBase
  let rGapB := mulPowR (D3 + 1) 1
  let rGapA := mulPowR (D2 * S3 + D3 + 1) 1
  let rNMax := mulPowR nMax 1
  let (sReP, sReN, sImP, sImN) := accumFactorsTree M r1 rGapB rGapA D2 D3 rNMax 10 (J, qBlob)
  let shReP := sReP / rNMax; let shReN := sReN / rNMax
  let shImP := sImP / rNMax; let shImN := sImN / rNMax
  let c0SosP := shReP % kronBase
  let c0SosN := shReN % kronBase
  let remReP := tReP + 2 * (shReN / kronBase)
  let remReN := tReN + 2 * (shReP / kronBase)
  let remImP := tImP + 2 * (shImN / kronBase)
  let remImN := tImN + 2 * (shImP / kronBase)
  let tail := sumTailSlots nMax (remReP, remReN, remImP, remImN, 0)
  Nat.ble (tail + r0Neg + c0SosP) (r0Pos + c0SosN)
"""

def pack_blob_hex(ints_list):
    chunks = [f"{int(x) + 2147483648:08x}" for x in reversed(ints_list)]
    return "0x" + ("".join(chunks).lstrip("0") or "0")

for (D1, D2, D3, J) in [(7, 4, 3, 45), (16, 0, 12, 55), (8, 3, 12, 65)]:
    M = (D1+1)*(D2+1)*(D3+1)
    rng = random.Random(200 + M)
    vals = [rng.randint(-5000000, 5000000) for _ in range(2 * J * M)]
    hx = pack_blob_hex(vals)
    fn = f"/tmp/bench_gmp_{M}_w1e4a.lean"
    with open(fn, "w") as f:
        f.write(lean_src + f"\ndef qData : Nat := {hx}\ntheorem t_ok : checkKronSOS {D1} {D2} {D3} {J} 9000000000000000000000 0 0 0 0 0 qData = true := by decide +kernel\n")
    t0 = time.time()
    res = subprocess.run(['/opt/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean', fn], capture_output=True, text=True)
    print(f"PURE-GMP KRONECKER M={M} ({D1}x{D2}x{D3}, J={J}, hex={len(hx)//1024}KB): time={time.time()-t0:.2f}s, rc={res.returncode}", flush=True)
    if res.returncode != 0:
        print(res.stdout[:500], res.stderr[:500], flush=True)
