import random, subprocess, time

lean_src = """
abbrev kronBase : Nat := 18446744073709551616
abbrev int32Mod : Nat := 4294967296
abbrev int32Bias : Nat := 2147483648

-- O(log e) repeated squaring for kronBase^e (fuel = 20 covers e < 2^20; 12 GMP muls instead of 3,520!!):
def powKronLoop : Nat → (Nat × Nat × Nat) → Nat
  | 0, (_, _, acc) => acc
  | fuel + 1, (e, base, acc) =>
      if Nat.beq e 0 then acc
      else
        let acc' := if Nat.beq (e % 2) 1 then acc * base else acc
        powKronLoop fuel (e / 2, base * base, acc')

def powKron (e : Nat) : Nat :=
  powKronLoop 20 (e, kronBase, 1)

-- Divide-and-conquer O(K log K) 1D axis packer (for c in 0..D3, then b in 0..D2, then a in 0..D1)!
-- Even cleaner: pack c (length M3, stride R^1), pack b (length M2, stride R^S3), pack a (length M1, stride R^(S2*S3))!!
-- Look at how clean 3-level tensor tree packing is:
--   Level C (c in 0..D3, stride = R): M3 <= 13! Horner from c=0..D3 on 13 items is TINY (<= 832 bits!)!!
--   Level B (b in 0..D2, stride = R^S3): M2 <= 5! Horner on 5 items is TINY (<= 5600 bits!)!!
--   Level A (a in 0..D1, stride = R^(S2*S3)): M1 <= 19! Binary tree on M1 <= 19 items is 4 levels!!
-- ZERO pFwd / pRev tracking, ZERO 95,000-bit divisions, ZERO wasted zero-gap bits during inner loops!!

structure QuadAcc where
  xp : Nat
  xm : Nat
  yp : Nat
  ym : Nat
  rxp : Nat
  rxm : Nat
  ryp : Nat
  rym : Nat

def unpackLeafC (blob : Nat) : Nat × QuadAcc :=
  let uRe := blob % int32Mod
  let b1 := blob / int32Mod
  let uIm := b1 % int32Mod
  let b2 := b1 / int32Mod
  let rePos := Nat.ble int32Bias uRe
  let reMag := if rePos then uRe - int32Bias else int32Bias - uRe
  let imPos := Nat.ble int32Bias uIm
  let imMag := if imPos then uIm - int32Bias else int32Bias - uIm
  (b2,
   { xp  := if rePos then reMag else 0,
     xm  := if rePos then 0 else reMag,
     yp  := if imPos then imMag else 0,
     ym  := if imPos then 0 else imMag,
     rxp := if rePos then reMag else 0,
     rxm := if rePos then 0 else reMag,
     ryp := if imPos then imMag else 0,
     rym := if imPos then 0 else imMag })

-- Combine left block (indices 0 .. spanL) and right block (shifted by shiftP = R^offset):
-- Forward: left + right * shiftP; Reverse: left * shiftP + right!!
-- LOOK AT THAT SYMMETRY: Forward = left + right * shiftP, Reverse = left * shiftP + right!!
-- ONE shiftP serves BOTH forward AND reverse WITH ZERO DIVISIONS!!
def combineQuad (shiftP : Nat) (L R : QuadAcc) : QuadAcc :=
  { xp  := L.xp  + R.xp  * shiftP,
    xm  := L.xm  + R.xm  * shiftP,
    yp  := L.yp  + R.yp  * shiftP,
    ym  := L.ym  + R.ym  * shiftP,
    rxp := L.rxp * shiftP + R.rxp,
    rxm := L.rxm * shiftP + R.rxm,
    ryp := L.ryp * shiftP + R.ryp,
    rym := L.rym * shiftP + R.rym }

def packAxisC : Nat → (Nat × Nat) → QuadAcc
  | 0, (_, blob) => (unpackLeafC blob).2
  | depth + 1, (cnt, blob) =>
      if Nat.ble cnt 1 then (unpackLeafC blob).2
      else
        let h := cnt / 2
        let shBlob := powKron h
        let shPos  := powKron h
        let L := packAxisC depth (h, blob % shBlob)
        let R := packAxisC depth (cnt - h, blob / shBlob)
        combineQuad shPos L R

def packAxisB (M3 S3 : Nat) : Nat → (Nat × Nat) → QuadAcc
  | 0, (_, blob) => packAxisC 6 (M3, blob)
  | depth + 1, (cnt, blob) =>
      if Nat.ble cnt 1 then packAxisC 6 (M3, blob)
      else
        let h := cnt / 2
        let shBlob := powKron (h * M3)
        let shPos  := powKron (h * S3)
        let L := packAxisB M3 S3 depth (h, blob % shBlob)
        let R := packAxisB M3 S3 depth (cnt - h, blob / shBlob)
        combineQuad shPos L R

def packAxisA (M2 M3 S2 S3 : Nat) : Nat → (Nat × Nat) → QuadAcc
  | 0, (_, blob) => packAxisB M3 S3 5 (M2, blob)
  | depth + 1, (cnt, blob) =>
      if Nat.ble cnt 1 then packAxisB M3 S3 5 (M2, blob)
      else
        let h := cnt / 2
        let shBlob := powKron (h * M2 * M3)
        let shPos  := powKron (h * S2 * S3)
        let L := packAxisA M2 M3 S2 S3 depth (h, blob % shBlob)
        let R := packAxisA M2 M3 S2 S3 depth (cnt - h, blob / shBlob)
        combineQuad shPos L R

def evalOneFactor (M1 M2 M3 S2 S3 blob : Nat) : Nat × Nat × Nat × Nat :=
  let q := packAxisA M2 M3 S2 S3 6 (M1, blob)
  (q.xp * q.rxp + q.xm * q.rxm + q.yp * q.ryp + q.ym * q.rym,
   q.xp * q.rxm + q.xm * q.rxp + q.yp * q.rym + q.ym * q.ryp,
   q.xp * q.ryp + q.xm * q.rym + q.yp * q.rxm + q.ym * q.rxp,
   q.xp * q.rym + q.xm * q.ryp + q.yp * q.rxp + q.ym * q.rxm)

def accumFactorsTree (M1 M2 M3 S2 S3 : Nat) :
    Nat → (Nat × Nat) → (Nat × Nat × Nat × Nat)
  | 0, (j, blob) =>
      if Nat.beq j 0 then (0, 0, 0, 0) else evalOneFactor M1 M2 M3 S2 S3 blob
  | depth + 1, (j, blob) =>
      if Nat.beq j 0 then (0, 0, 0, 0)
      else if Nat.ble j 1 then evalOneFactor M1 M2 M3 S2 S3 blob
      else
        let h := j / 2
        let sh := powKron (M1 * M2 * M3 * h)
        let (rp1, rn1, ip1, in1) := accumFactorsTree M1 M2 M3 S2 S3 depth (h, blob % sh)
        let (rp2, rn2, ip2, in2) := accumFactorsTree M1 M2 M3 S2 S3 depth (j - h, blob / sh)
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

-- Divide-and-conquer O(N log N) tail sum too (instead of 1,487 sequential 95,000-bit divisions!!):
def sumTailTree : Nat → (Nat × Nat × Nat × Nat × Nat) → Nat
  | 0, (cnt, reP, reN, imP, imN) =>
      if Nat.beq cnt 0 then 0
      else
        let rp := reP % kronBase; let rn := reN % kronBase
        let ip := imP % kronBase; let ineg := imN % kronBase
        let dRe := if Nat.ble rn rp then rp - rn else rn - rp
        let dIm := if Nat.ble ineg ip then ip - ineg else ineg - ip
        fastHypotCeil dRe dIm
  | depth + 1, (cnt, reP, reN, imP, imN) =>
      if Nat.beq cnt 0 then 0
      else if Nat.ble cnt 1 then
        let rp := reP % kronBase; let rn := reN % kronBase
        let ip := imP % kronBase; let ineg := imN % kronBase
        let dRe := if Nat.ble rn rp then rp - rn else rn - rp
        let dIm := if Nat.ble ineg ip then ip - ineg else ineg - ip
        fastHypotCeil dRe dIm
      else
        let h := cnt / 2
        let sh := powKron h
        sumTailTree depth (h, reP % sh, reN % sh, imP % sh, imN % sh) +
          sumTailTree depth (cnt - h, reP / sh, reN / sh, imP / sh, imN / sh)

def checkKronSOS (D1 D2 D3 J : Nat) (r0Pos r0Neg : Nat)
    (tReP tReN tImP tImN : Nat) (qBlob : Nat) : Bool :=
  let M1 := D1 + 1; let M2 := D2 + 1; let M3 := D3 + 1
  let S2 := 2 * D2 + 1; let S3 := 2 * D3 + 1
  let nMax := (D1 * S2 + D2) * S3 + D3
  let rNMax := powKron nMax
  let (sReP, sReN, sImP, sImN) := accumFactorsTree M1 M2 M3 S2 S3 10 (J, qBlob)
  let shReP := sReP / rNMax; let shReN := sReN / rNMax
  let shImP := sImP / rNMax; let shImN := sImN / rNMax
  let c0SosP := shReP % kronBase
  let c0SosN := shReN % kronBase
  let remReP := tReP + 2 * (shReN / kronBase)
  let remReN := tReN + 2 * (shReP / kronBase)
  let remImP := tImP + 2 * (shImN / kronBase)
  let remImN := tImN + 2 * (shImP / kronBase)
  let tail := sumTailTree 13 (nMax, remReP, remReN, remImP, remImN)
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
    fn = f"/tmp/bench_tree_{M}_w1e4a.lean"
    with open(fn, "w") as f:
        f.write(lean_src + f"\ndef qData : Nat := {hx}\ntheorem t_ok : checkKronSOS {D1} {D2} {D3} {J} 9000000000000000000000 0 0 0 0 0 qData = true := by decide +kernel\n")
    t0 = time.time()
    res = subprocess.run(['/opt/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean', fn], capture_output=True, text=True)
    print(f"O(N log N) TREE KRONECKER M={M} ({D1}x{D2}x{D3}, J={J}, hex={len(hx)//1024}KB): time={time.time()-t0:.2f}s, rc={res.returncode}", flush=True)
    if res.returncode != 0:
        print(res.stdout[:500], res.stderr[:500], flush=True)
