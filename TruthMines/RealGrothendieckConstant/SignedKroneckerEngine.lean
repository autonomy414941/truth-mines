/-!
# Signed Kronecker Polynomial Engine and Balanced Radix Decoding

Pure kernel data structures and bitwise arithmetic routines (zero external imports) for:
1. Balanced signed carry-propagated base-`2^W` decoding (`signedStepPow2`, `signedDecodePow2`),
   recovering exact signed integer polynomial coefficients from modular Kronecker evaluations.
2. Sparse 4-limb quad-trees (`SignedQuadTree`) supporting skip-zero Hadamard products
   (`hadamardSignedQuadTree`) and unconditional modular two's-complement projection (`toTwosMod`).
3. Parallel SIMD-within-a-register (`SWAR`) `ℓ¹` norm evaluation (`swarSumAbs`) on biased
   `W`-bit packed integer vectors.
-/

namespace TruthMines.RealGrothendieckConstant

/-- Interpret a `(sign, magnitude)` pair `(s, a)` as `-a` when `s = true` and `+a` when `s = false`. -/
def evalSignedLit (neg : Bool) (mag : Nat) : Int :=
  if neg then -(mag : Int) else (mag : Int)

/-- Evaluate a list of signed integer coefficients `[c₀, c₁, …]` at radix `base`:
`c₀ + base * (c₁ + base * …)`. -/
def evalRadixInt (base : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + base * evalRadixInt base cs

/-- Single step of balanced signed carry-propagated base-`2^w` decoding, where
`maskW = 2^w - 1`, `halfW = 2^(w - 1)`, and `baseInt = 2^w`. -/
def signedStepPow2 (w maskW halfW : Nat) (baseInt : Int) (z : Nat) : Int × Nat :=
  let r := z &&& maskW
  let q := z >>> w
  if r < halfW then
    ((r : Int), q)
  else
    ((r : Int) - baseInt, q + 1)

/-- Decode `len` balanced signed coefficients in `[-2^(w-1), 2^(w-1))` from a packed
natural number `z` with carry propagation across adjacent `w`-bit slots. -/
def signedDecodePow2 (w maskW halfW : Nat) (baseInt : Int) : Nat → Nat → List Int
  | 0, _ => []
  | len + 1, z =>
      let step := signedStepPow2 w maskW halfW baseInt z
      step.1 :: signedDecodePow2 w maskW halfW baseInt len step.2

/-- Sparse binary tree of 4-limb leaves for skip-zero Kronecker-packed Hadamard products. -/
inductive SignedQuadTree where
  | zero
  | quad (s0 : Bool) (a0 : Nat) (s1 : Bool) (a1 : Nat)
         (s2 : Bool) (a2 : Nat) (s3 : Bool) (a3 : Nat)
  | node (shift : Nat) (lo hi : SignedQuadTree)

/-- Check whether a `SignedQuadTree` node is identically `.zero`. -/
def isZeroQuadTree : SignedQuadTree → Bool
  | .zero => true
  | _ => false

/-- Build a depth-`d` (`4 * 2^d` capacity) `SignedQuadTree` from a list of `(neg, mag)` pairs,
collapsing all-zero subtrees to `.zero`. Here `halfShift` at depth `d + 1` is `(4 * 2^d) * w`. -/
def buildSignedQuadTree : Nat → Nat → List (Bool × Nat) → SignedQuadTree × List (Bool × Nat)
  | 0, _, xs =>
      match xs with
      | (s0, a0) :: (s1, a1) :: (s2, a2) :: (s3, a3) :: rest =>
          if a0 == 0 && a1 == 0 && a2 == 0 && a3 == 0 then (.zero, rest)
          else (.quad s0 a0 s1 a1 s2 a2 s3 a3, rest)
      | (s0, a0) :: (s1, a1) :: (s2, a2) :: rest =>
          if a0 == 0 && a1 == 0 && a2 == 0 then (.zero, rest)
          else (.quad s0 a0 s1 a1 s2 a2 false 0, rest)
      | (s0, a0) :: (s1, a1) :: rest =>
          if a0 == 0 && a1 == 0 then (.zero, rest)
          else (.quad s0 a0 s1 a1 false 0 false 0, rest)
      | (s0, a0) :: rest =>
          if a0 == 0 then (.zero, rest)
          else (.quad s0 a0 false 0 false 0 false 0, rest)
      | [] => (.zero, [])
  | d + 1, halfShift, xs =>
      let (lo, mid) := buildSignedQuadTree d (halfShift / 2) xs
      let (hi, rest) := buildSignedQuadTree d (halfShift / 2) mid
      if isZeroQuadTree lo && isZeroQuadTree hi then (.zero, rest)
      else (.node halfShift lo hi, rest)

/-- Semantic lookup of coefficient `idx` (`0 ≤ idx < 4 * 2^d`) in a depth-`d` `SignedQuadTree`. -/
def quadTreeCoeff : Nat → SignedQuadTree → Nat → Int
  | 0, .zero, _ => 0
  | 0, .quad s0 a0 s1 a1 s2 a2 s3 a3, idx =>
      if idx == 0 then evalSignedLit s0 a0
      else if idx == 1 then evalSignedLit s1 a1
      else if idx == 2 then evalSignedLit s2 a2
      else if idx == 3 then evalSignedLit s3 a3
      else 0
  | 0, .node _ _ _, _ => 0
  | _ + 1, .zero, _ => 0
  | _ + 1, .quad _ _ _ _ _ _ _ _, _ => 0
  | d + 1, .node _ lo hi, idx =>
      let halfLen := 4 * (1 <<< d)
      if idx < halfLen then quadTreeCoeff d lo idx
      else quadTreeCoeff d hi (idx - halfLen)

/-- Exact skip-zero Hadamard product of two `SignedQuadTree`s at limb width `w`
(`w2 = 2 * w`, `w3 = 3 * w`), returning `(posPart, negPart)` such that
`posPart - negPart = ∑_i (a_i * b_i) * 2^(i * w)`. -/
def hadamardSignedQuadTree (w w2 w3 : Nat) : SignedQuadTree → SignedQuadTree → Nat × Nat
  | .zero, _ => (0, 0)
  | _, .zero => (0, 0)
  | .quad s0 a0 s1 a1 s2 a2 s3 a3, .quad t0 b0 t1 b1 t2 b2 t3 b3 =>
      let m0 := a0 * b0
      let m1 := (a1 * b1) <<< w
      let m2 := (a2 * b2) <<< w2
      let m3 := (a3 * b3) <<< w3
      let p0 := if s0 == t0 then m0 else 0
      let q0 := if s0 == t0 then 0 else m0
      let p1 := if s1 == t1 then p0 + m1 else p0
      let q1 := if s1 == t1 then q0 else q0 + m1
      let p2 := if s2 == t2 then p1 + m2 else p1
      let q2 := if s2 == t2 then q1 else q1 + m2
      let p3 := if s3 == t3 then p2 + m3 else p2
      let q3 := if s3 == t3 then q2 else q2 + m3
      (p3, q3)
  | .node sh lo1 hi1, .node _ lo2 hi2 =>
      let (plo, nlo) := hadamardSignedQuadTree w w2 w3 lo1 lo2
      let (phi, nhi) := hadamardSignedQuadTree w w2 w3 hi1 hi2
      let p := if phi == 0 then plo else plo + (phi <<< sh)
      let n := if nhi == 0 then nlo else nlo + (nhi <<< sh)
      (p, n)
  | _, _ => (0, 0)

/-- Unconditional modular projection `(posPart - negPart) mod modM` for `modM = 2^K`
and `fullMask = modM - 1`. Masking `pn.2 &&& fullMask < modM` guarantees `Nat.sub`
never underflows. -/
def toTwosMod (modM fullMask : Nat) (pn : Nat × Nat) : Nat :=
  (pn.1 + (modM - (pn.2 &&& fullMask))) &&& fullMask

/-- Unconditional modular scalar-multiply-accumulate `acc_q ← (acc_q ± v_q * mVal) mod modM`
for `modM = 2^K` and `fullMask = modM - 1`. -/
def accVecMod (modM fullMask mVal : Nat) : List (Bool × Nat) → List Nat → List Nat
  | (false, v) :: vs, acc :: accs =>
      ((acc + v * mVal) &&& fullMask) :: accVecMod modM fullMask mVal vs accs
  | (true, v) :: vs, acc :: accs =>
      ((acc + (modM - ((v * mVal) &&& fullMask))) &&& fullMask) ::
        accVecMod modM fullMask mVal vs accs
  | _, accs => accs

/-- Replicate a `w`-bit pattern `val` across `count` consecutive `w`-bit limbs in `O(log count)`
doubling steps. -/
def repLimbMaskAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, n, stepW, cur =>
      if n == 0 then 0
      else
        let rest := repLimbMaskAux fuel (n >>> 1) (stepW * 2) ((cur <<< stepW) ||| cur)
        if (n &&& 1) == 1 then (rest <<< stepW) ||| cur else rest

/-- Replicate `val` across `count` limbs of width `w` (`count < 2^16`). -/
def repLimbMask (count w val : Nat) : Nat :=
  repLimbMaskAux 16 count w val

end TruthMines.RealGrothendieckConstant
