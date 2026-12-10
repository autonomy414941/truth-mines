/-!
# Pure-Kernel Fixed-Point Bessel-Hankel & Dyadic Interval Certificate Checker (4D)

Zero-import pure Lean 4 core (`Nat` / `Bool` / `List`) verifier for the 4D unit-distance-avoiding
radial-derivative dual certificate (`B = 447209 / 5000000`):

1. Exact Boolean quadric cut nonnegativity on `{0, 1}^m` for all 21 rational-coordinate 4D
   configurations, exact squared-distance cross-multiplication, and exact rational multiplier
   aggregation over common denominator `W_DEN = 10^13` together with the 120-vertex regular
   600-cell shell cut (`r² = 1/3`, `α = 26`).
2. Certified zero-frequency bound `H(0) ≥ 1`, `[4096, ∞)` Pohlke asymptotic tail positivity, and
   certified prefix-truncation radius tiers (`TierSpec4`).
3. Certified `2^48`-scale enclosures of `r_k = √(r2Num / r2Den)` and `r_k^{-3/2}` (checked via
   exact integer square and fourth-power inequalities), plus scaled weight and curvature bounds.
4. Strict pure-`Nat` fixed-point endpoint evaluator combining:
   - `2^48`-scale 15-term positive even/odd Horner evaluation (`M = 30`) for `x < 16`, and
   - `2^31`-scale range-reduced Horner `(sin, cos)` + point-Hankel `M = 3` WKB evaluation with
     certified uniform error pads (`350` for `H₁`, `465` for `H₂`) for `x ≥ 16`,
   chained continuously across dyadic intervals covering `[0, 4096]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

def W_DEN : Nat := 10000000000000
def B_SUB : Nat := 256
def SCALE_W : Nat := 2560000000000000
def T_GRID : Nat := 256
def T_TAIL : Nat := 4096
def T_TAIL_NUM : Nat := 1048576

def B_HI : Nat := 281474976710656
def TWO_B_HI : Nat := 562949953421312
def B_HI_SQ : Nat := 79228162514264337593543950336
def B_HI_4 : Nat := 6277101735386680763835789423207666416102355444464034512896

def B_LO : Nat := 2147483648
def HI_TO_LO : Nat := 131072
def B_LO_SHIFT40 : Nat := 2361183241434822606848
def MIN_XLO40 : Nat := 16492674416640

def SHIFT28 : Nat := 268435456
def SHIFT30 : Nat := 1073741824
def SHIFT32 : Nat := 4294967296
def SHIFT36 : Nat := 68719476736
def SHIFT44 : Nat := 17592186044416

def PI_HALF_HI : Nat := 442139859501777
def PI_FOURTH_HI : Nat := 221069929750888
def HANKEL_AMP_HI : Nat := 158805249889499

/-- Degree-30 (`15` even + `15` odd terms) alternating series remainders at scale `B_HI = 2^48`
for `0 ≤ z ≤ 64`: `64^30 * 2^48 / (30! 31!) < 198` and `64^30 * 2^48 / (30!)^2 < 6131`. -/
def REM30_OM : Nat := 198
def REM30_J0 : Nat := 6131
def REM30_J2 : Nat := 6329

/-- Certified `B_LO = 2^31`-scale total error pads for point-Hankel `H₁` and `H₂` on `[16, ∞)`. -/
def PAD_H1_BLO : Nat := 350
def PAD_H2_BLO : Nat := 465

structure SInt where
  neg : Bool
  mag : Nat

structure RawCutEntry4 where
  i : Nat
  j : Nat
  cPos : Bool
  cMag : Nat
  radIdx : Nat

structure RawBoolCut4 where
  arity : Nat
  coordDen : Nat
  pts : List (Nat × Nat × Nat × Nat)
  weightNum : Nat
  entries : List RawCutEntry4

structure RadiusEntry4 where
  r2Num : Nat
  r2Den : Nat
  rHi : Nat
  invR32Lo : Nat
  dPos : Bool
  dMag : Nat
  w32Lo : Nat
  w32Ub : Nat
  curvMaxUb : Nat
  curvC1Ub : Nat
  curvC2Ub : Nat

/-- Prefix-truncation tier retaining the first `keepCount` radii on `[minLoNum / 256, 4096]`,
where all dropped radii `k ≥ keepCount` satisfy `r_k * (minLoNum / 256) ≥ 4`. -/
structure TierSpec4 where
  keepCount : Nat
  minLoNum : Nat
  remW32Ub : Nat
  remCurvC1Ub : Nat
  remCurvC2Ub : Nat

structure GlobalCertHeader4 where
  bBoundNum : Nat
  unitNum : Nat
  twoDAbsNum : Nat
  shellWeightNum : Nat
  shellRadIdx : Nat
  c0Num : Nat

/-! ### Pure `Nat` and `SInt` arithmetic helpers -/

@[inline] def cdivNat (a b : Nat) : Nat :=
  Nat.div (Nat.add a (Nat.sub b 1)) b

@[inline] def natAbsDiff (a b : Nat) : Nat :=
  Nat.add (Nat.sub a b) (Nat.sub b a)

@[inline] def sZero : SInt := ⟨false, 0⟩
@[inline] def sOfNat (n : Nat) : SInt := ⟨false, n⟩
@[inline] def sNegNat (n : Nat) : SInt := ⟨true, n⟩
@[inline] def sNeg (a : SInt) : SInt := ⟨!a.neg, a.mag⟩

@[inline] def sDiffNat (pos neg : Nat) : SInt :=
  if Nat.ble neg pos then ⟨false, Nat.sub pos neg⟩
  else ⟨true, Nat.sub neg pos⟩

@[inline] def sAdd (a b : SInt) : SInt :=
  if Bool.beq a.neg b.neg then ⟨a.neg, Nat.add a.mag b.mag⟩
  else if Nat.ble b.mag a.mag then ⟨a.neg, Nat.sub a.mag b.mag⟩
  else ⟨b.neg, Nat.sub b.mag a.mag⟩

@[inline] def sSub (a b : SInt) : SInt :=
  sAdd a (sNeg b)

@[inline] def sMul (a b : SInt) : SInt :=
  ⟨!(Bool.beq a.neg b.neg), Nat.mul a.mag b.mag⟩

@[inline] def sMulNat (a : SInt) (n : Nat) : SInt :=
  ⟨a.neg, Nat.mul a.mag n⟩

@[inline] def sFloorDiv (a : SInt) (b : Nat) : SInt :=
  if a.neg then ⟨true, cdivNat a.mag b⟩
  else ⟨false, Nat.div a.mag b⟩

@[inline] def sCeilDiv (a : SInt) (b : Nat) : SInt :=
  if a.neg then ⟨true, Nat.div a.mag b⟩
  else ⟨false, cdivNat a.mag b⟩

def powNat (base : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.mul base (powNat base k)

def listLenNat {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => listLenNat xs (Nat.add acc 1)

def listNthNat {α : Type} : List α → Nat → Nat → Option α
  | [], _, _ => none
  | x :: xs, cur, target =>
    if Nat.beq cur target then some x else listNthNat xs (Nat.add cur 1) target

def listDropNat {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => listDropNat k xs

def listTakeNat {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: xs => x :: listTakeNat k xs

/-! ### Monomorphic depth-8 binary radix tries (`0 .. 255`) -/

def TRIE_DEPTH4 : Nat := 8

inductive RadTrie4 where
  | empty : RadTrie4
  | leaf : RadiusEntry4 → RadTrie4
  | branch : RadTrie4 → RadTrie4 → RadTrie4

def radTrieGet : Nat → RadTrie4 → Nat → Option RadiusEntry4
  | 0, .leaf v, idx => if Nat.beq idx 0 then some v else none
  | 0, _, _ => none
  | d + 1, .branch l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then radTrieGet d l (Nat.div idx 2)
    else radTrieGet d r (Nat.div idx 2)
  | _ + 1, _, _ => none

def radTrieSet : Nat → Nat → RadiusEntry4 → RadTrie4 → RadTrie4
  | 0, idx, v, t => if Nat.beq idx 0 then .leaf v else t
  | d + 1, idx, v, t =>
    let l := match t with | .branch l _ => l | _ => .empty
    let r := match t with | .branch _ r => r | _ => .empty
    if Nat.beq (Nat.mod idx 2) 0 then .branch (radTrieSet d (Nat.div idx 2) v l) r
    else .branch l (radTrieSet d (Nat.div idx 2) v r)

def buildRadTrie4 : List RadiusEntry4 → Nat → RadTrie4 → RadTrie4
  | [], _, t => t
  | r :: rs, idx, t => buildRadTrie4 rs (Nat.add idx 1) (radTrieSet TRIE_DEPTH4 idx r t)

inductive AccTrie4 where
  | empty : AccTrie4
  | leaf : Nat → Nat → AccTrie4
  | branch : AccTrie4 → AccTrie4 → AccTrie4

def accTrieGet : Nat → AccTrie4 → Nat → Nat × Nat
  | 0, .leaf p n, idx => if Nat.beq idx 0 then (p, n) else (0, 0)
  | 0, _, _ => (0, 0)
  | d + 1, .branch l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then accTrieGet d l (Nat.div idx 2)
    else accTrieGet d r (Nat.div idx 2)
  | _ + 1, _, _ => (0, 0)

def accTrieSet : Nat → Nat → Nat → Nat → AccTrie4 → AccTrie4
  | 0, idx, p, n, t => if Nat.beq idx 0 then .leaf p n else t
  | d + 1, idx, p, n, t =>
    let l := match t with | .branch l _ => l | _ => .empty
    let r := match t with | .branch _ r => r | _ => .empty
    if Nat.beq (Nat.mod idx 2) 0 then .branch (accTrieSet d (Nat.div idx 2) p n l) r
    else .branch l (accTrieSet d (Nat.div idx 2) p n r)

/-! ### Cut, 600-cell shell, radius table, and tier verification -/

def sqDistNatPt4 (a b : Nat × Nat × Nat × Nat) : Nat :=
  let d0 := natAbsDiff a.1 b.1
  let d1 := natAbsDiff a.2.1 b.2.1
  let d2 := natAbsDiff a.2.2.1 b.2.2.1
  let d3 := natAbsDiff a.2.2.2 b.2.2.2
  Nat.add (Nat.add (Nat.mul d0 d0) (Nat.mul d1 d1))
          (Nat.add (Nat.mul d2 d2) (Nat.mul d3 d3))

def maskBit4 (mask idx : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div mask (powNat 2 idx)) 2) 1

def checkCutMask4 (entries : List RawCutEntry4) (mask : Nat) : Bool :=
  let rec loop : List RawCutEntry4 → Nat → Nat → Bool
    | [], posSum, negSum => Nat.ble negSum posSum
    | e :: es, posSum, negSum =>
      if maskBit4 mask e.i && maskBit4 mask e.j then
        if e.cPos then loop es (Nat.add posSum e.cMag) negSum
        else loop es posSum (Nat.add negSum e.cMag)
      else loop es posSum negSum
  loop entries 0 0

def checkAllMasks4 (entries : List RawCutEntry4) : Nat → Bool
  | 0 => checkCutMask4 entries 0
  | m + 1 => checkCutMask4 entries (Nat.add m 1) && checkAllMasks4 entries m

def checkCutEntriesGeom4 (arity divisor : Nat) (pts : List (Nat × Nat × Nat × Nat))
    (radTrie : RadTrie4) : List RawCutEntry4 → Bool
  | [] => true
  | e :: es =>
    let okIdx := Nat.ble e.i e.j && Nat.ble (Nat.add e.j 1) arity
    let okGeom :=
      match listNthNat pts 0 e.i, listNthNat pts 0 e.j with
      | some pi, some pj =>
        let sqd := sqDistNatPt4 pi pj
        if Nat.beq e.radIdx 0 then Nat.beq sqd 0
        else
          match radTrieGet TRIE_DEPTH4 radTrie (Nat.sub e.radIdx 1) with
          | some r => Nat.beq (Nat.mul sqd r.r2Den) (Nat.mul divisor r.r2Num)
          | none => false
      | _, _ => false
    okIdx && okGeom && checkCutEntriesGeom4 arity divisor pts radTrie es

def checkSingleBoolCut4 (radTrie : RadTrie4) (c : RawBoolCut4) : Bool :=
  let divisor := Nat.mul c.coordDen c.coordDen
  Nat.ble 1 c.arity &&
  Nat.ble 1 c.coordDen &&
  Nat.beq (listLenNat c.pts 0) c.arity &&
  checkAllMasks4 c.entries (Nat.sub (powNat 2 c.arity) 1) &&
  checkCutEntriesGeom4 c.arity divisor c.pts radTrie c.entries

def checkAllBoolCuts4 (radTrie : RadTrie4) : List RawBoolCut4 → Bool
  | [] => true
  | c :: cs => checkSingleBoolCut4 radTrie c && checkAllBoolCuts4 radTrie cs

def accumEntriesTrie4 (weightNum : Nat) : List RawCutEntry4 → AccTrie4 → AccTrie4
  | [], acc => acc
  | e :: es, acc =>
    let (pOld, nOld) := accTrieGet TRIE_DEPTH4 acc e.radIdx
    let term := Nat.mul weightNum e.cMag
    let nextAcc :=
      if e.cPos then accTrieSet TRIE_DEPTH4 e.radIdx (Nat.add pOld term) nOld acc
      else accTrieSet TRIE_DEPTH4 e.radIdx pOld (Nat.add nOld term) acc
    accumEntriesTrie4 weightNum es nextAcc

def buildAccTrie4 : List RawBoolCut4 → AccTrie4 → AccTrie4
  | [], acc => acc
  | c :: cs, acc => buildAccTrie4 cs (accumEntriesTrie4 c.weightNum c.entries acc)

def checkAggregationAtRadii4 (unitNum : Nat) (acc : AccTrie4) :
    Nat → List RadiusEntry4 → Bool
  | _, [] => true
  | idx, r :: rs =>
    let (cutPos, cutNeg) := accTrieGet TRIE_DEPTH4 acc (Nat.add idx 1)
    let isUnit := Nat.beq r.r2Num r.r2Den
    let lhs := Nat.add (if isUnit then unitNum else 0) cutNeg
    let okEq :=
      if r.dPos then Nat.beq lhs (Nat.add cutPos r.dMag)
      else Nat.beq (Nat.add lhs r.dMag) cutPos
    okEq && checkAggregationAtRadii4 unitNum acc (Nat.add idx 1) rs

def checkRadiusEntry4 (e : RadiusEntry4) : Bool :=
  let rHi1 := Nat.add e.rHi 1
  let inv1 := Nat.add e.invR32Lo 1
  let okPos := Nat.ble 1 e.r2Num && Nat.ble 1 e.r2Den &&
    Nat.ble 1 e.rHi && Nat.ble rHi1 TWO_B_HI && Nat.ble 1 e.invR32Lo
  let midR2 := Nat.mul B_HI_SQ e.r2Num
  let okSqrt :=
    Nat.ble (Nat.mul (Nat.mul e.rHi e.rHi) e.r2Den) midR2 &&
    Nat.ble midR2 (Nat.mul (Nat.mul rHi1 rHi1) e.r2Den)
  let n3 := powNat e.r2Num 3
  let d3 := powNat e.r2Den 3
  let midInv := Nat.mul B_HI_4 d3
  let okInv32 :=
    Nat.ble (Nat.mul (powNat e.invR32Lo 4) n3) midInv &&
    Nat.ble midInv (Nat.mul (powNat inv1 4) n3)
  let twoSubDMag := Nat.mul (Nat.mul B_SUB 2) e.dMag
  let okW32 :=
    Nat.ble (Nat.mul e.w32Lo B_HI) (Nat.mul twoSubDMag e.invR32Lo) &&
    Nat.ble (Nat.mul twoSubDMag inv1) (Nat.mul e.w32Ub B_HI)
  let okCurvMax :=
    Nat.ble (Nat.mul (Nat.mul B_SUB e.dMag) e.r2Num)
            (Nat.mul (Nat.mul e.curvMaxUb 4) e.r2Den)
  let okCurvC1 :=
    Nat.ble (Nat.mul (Nat.mul twoSubDMag e.r2Num) inv1)
            (Nat.mul (Nat.mul e.curvC1Ub B_HI) e.r2Den)
  let okCurvC2 :=
    Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_SUB 6) e.dMag) rHi1) inv1)
            (Nat.mul e.curvC2Ub B_HI_SQ)
  let okTail4 := Nat.ble e.r2Den (Nat.mul e.r2Num 1048576)
  okPos && okSqrt && okInv32 && okW32 && okCurvMax && okCurvC1 && okCurvC2 && okTail4

def checkAllRadii4 : List RadiusEntry4 → Bool
  | [] => true
  | r :: rs => checkRadiusEntry4 r && checkAllRadii4 rs

def sumZeroRadiiPos4 : List RadiusEntry4 → Nat
  | [] => 0
  | r :: rs => Nat.add (if r.dPos then r.dMag else 0) (sumZeroRadiiPos4 rs)

def sumZeroRadiiNeg4 : List RadiusEntry4 → Nat
  | [] => 0
  | r :: rs => Nat.add (if r.dPos then 0 else r.dMag) (sumZeroRadiiNeg4 rs)

def sumW32Ub4 : List RadiusEntry4 → Nat
  | [] => 0
  | r :: rs => Nat.add r.w32Ub (sumW32Ub4 rs)

def sumCurvC1Ub4 : List RadiusEntry4 → Nat
  | [] => 0
  | r :: rs => Nat.add r.curvC1Ub (sumCurvC1Ub4 rs)

def sumCurvC2Ub4 : List RadiusEntry4 → Nat
  | [] => 0
  | r :: rs => Nat.add r.curvC2Ub (sumCurvC2Ub4 rs)

def checkAllDroppedGe4 (minLo2 : Nat) : List RadiusEntry4 → Bool
  | [] => true
  | r :: rs =>
    Nat.ble (Nat.mul 1048576 r.r2Den) (Nat.mul r.r2Num minLo2) &&
    checkAllDroppedGe4 minLo2 rs

def checkTierSpec4 (nRads : Nat) (rads : List RadiusEntry4) (ts : TierSpec4) : Bool :=
  let dropped := listDropNat ts.keepCount rads
  let minLo2 := Nat.mul ts.minLoNum ts.minLoNum
  Nat.ble ts.keepCount nRads &&
  (Nat.beq ts.keepCount nRads || Nat.ble 1 ts.minLoNum) &&
  checkAllDroppedGe4 minLo2 dropped &&
  Nat.beq ts.remW32Ub (sumW32Ub4 dropped) &&
  Nat.beq ts.remCurvC1Ub (sumCurvC1Ub4 dropped) &&
  Nat.beq ts.remCurvC2Ub (sumCurvC2Ub4 dropped)

def checkAllTiers4 (nRads : Nat) (rads : List RadiusEntry4) : List TierSpec4 → Bool
  | [] => true
  | t :: ts => checkTierSpec4 nRads rads t && checkAllTiers4 nRads rads ts

theorem checkAllTiers4_mem {nRads : Nat} {rads : List RadiusEntry4} {tiers : List TierSpec4}
    (h : checkAllTiers4 nRads rads tiers = true) :
    ∀ ts ∈ tiers, checkTierSpec4 nRads rads ts = true := by
  induction tiers with
  | nil => intro _ hm; simp at hm
  | cons t rest ih =>
    simp only [checkAllTiers4, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

def countUnitRadii4 : List RadiusEntry4 → Nat
  | [] => 0
  | r :: rs => Nat.add (if Nat.beq r.r2Num r.r2Den then 1 else 0) (countUnitRadii4 rs)

def checkGlobalData4 (hdr : GlobalCertHeader4) (boolCuts : List RawBoolCut4)
    (rads : List RadiusEntry4) (tiers : List TierSpec4) : Bool :=
  let nRads := listLenNat rads 0
  let okLen := Nat.ble (Nat.add nRads 1) (powNat 2 TRIE_DEPTH4)
  let radTrie := buildRadTrie4 rads 0 .empty
  let okShellRad :=
    Nat.ble 1 hdr.shellRadIdx &&
    match radTrieGet TRIE_DEPTH4 radTrie (Nat.sub hdr.shellRadIdx 1) with
    | some r => Nat.beq (Nat.mul r.r2Num 3) r.r2Den
    | none => false
  let seedAcc :=
    accTrieSet TRIE_DEPTH4 hdr.shellRadIdx 0 (Nat.mul 120 hdr.shellWeightNum)
      (accTrieSet TRIE_DEPTH4 0 (Nat.mul 26 hdr.shellWeightNum) 0 .empty)
  let accTrie := buildAccTrie4 boolCuts seedAcc
  let (cutPos0, cutNeg0) := accTrieGet TRIE_DEPTH4 accTrie 0
  let okC0 := Nat.beq (Nat.add hdr.bBoundNum cutNeg0) (Nat.add hdr.c0Num cutPos0)
  let okUnit := Nat.beq (countUnitRadii4 rads) 1
  let okAgg := checkAggregationAtRadii4 hdr.unitNum accTrie 0 rads
  let okCuts := checkAllBoolCuts4 radTrie boolCuts
  let okRads := checkAllRadii4 rads
  let okTiers := checkAllTiers4 nRads rads tiers
  let pos0 := Nat.add hdr.c0Num (sumZeroRadiiPos4 rads)
  let neg0 := Nat.add W_DEN (sumZeroRadiiNeg4 rads)
  let okH0 := Nat.ble neg0 pos0
  let tailLhs := Nat.mul B_SUB hdr.c0Num
  let tailRhs :=
    Nat.add (cdivNat (Nat.mul B_SUB hdr.twoDAbsNum) 64)
            (cdivNat (sumW32Ub4 rads) 262144)
  let okTail := Nat.ble tailRhs tailLhs
  okLen && okShellRad && okC0 && okUnit && okAgg && okCuts && okRads && okTiers && okH0 && okTail

/-! ### Fast pure-`Nat` positive even/odd Bessel Horner and point-Hankel evaluators -/

structure SinCosVal4 where
  ok : Bool
  sinVal : SInt
  cosVal : SInt

def evalFromU4 (quad : Nat) (yNeg : Bool) (yAbs u : Nat) : SinCosVal4 :=
  if !(Nat.ble yAbs 1687000000) then ⟨false, sZero, sZero⟩ else
  let c4 := Nat.sub B_LO (Nat.div u 90)
  let c3 := Nat.sub B_LO (Nat.div (Nat.mul u c4) 120259084288)
  let c2 := Nat.sub B_LO (Nat.div (Nat.mul u c3) 64424509440)
  let c1 := Nat.sub B_LO (Nat.div (Nat.mul u c2) 25769803776)
  let c0 := Nat.sub B_LO (Nat.div (Nat.mul u c1) 4294967296)
  let s4 := Nat.sub B_LO (Nat.div u 110)
  let s3 := Nat.sub B_LO (Nat.div (Nat.mul u s4) 154618822656)
  let s2 := Nat.sub B_LO (Nat.div (Nat.mul u s3) 90194313216)
  let s1 := Nat.sub B_LO (Nat.div (Nat.mul u s2) 42949672960)
  let s0 := Nat.sub B_LO (Nat.div (Nat.mul u s1) 12884901888)
  let sMag := Nat.div (Nat.mul yAbs s0) B_LO
  match quad with
  | 0 => ⟨true, ⟨yNeg, sMag⟩, ⟨false, c0⟩⟩
  | 1 => ⟨true, ⟨false, c0⟩, ⟨!yNeg, sMag⟩⟩
  | 2 => ⟨true, ⟨!yNeg, sMag⟩, ⟨true, c0⟩⟩
  | _ => ⟨true, ⟨true, c0⟩, ⟨yNeg, sMag⟩⟩

def evalFromQ4 (xHi q qpi : Nat) : SinCosVal4 :=
  if !(Nat.ble q 7000) then ⟨false, sZero, sZero⟩ else
  let yNeg := !(Nat.ble qpi xHi)
  let diffHi := if yNeg then Nat.sub qpi xHi else Nat.sub xHi qpi
  let yAbs := Nat.div diffHi HI_TO_LO
  let u := Nat.div (Nat.mul yAbs yAbs) B_LO
  evalFromU4 (Nat.mod q 4) yNeg yAbs u

def evalSinCosNat4 (rHi tNum : Nat) : SinCosVal4 :=
  let xHi := Nat.div (Nat.mul rHi tNum) T_GRID
  let q := Nat.div (Nat.add xHi PI_FOURTH_HI) PI_HALF_HI
  evalFromQ4 xHi q (Nat.mul q PI_HALF_HI)

/-- Step denominator `(2j+1)(2j+2)^2(2j+3)`, `(2j+2)(2j+3)^2(2j+4)`, `(2j+1)^2(2j+2)^2`, or
`(2j+2)^2(2j+3)^2` for the 4 positive series (`kind ∈ {0, 1, 2, 3}`). -/
@[inline] def posSeriesStepDen (kind j : Nat) : Nat :=
  let a := Nat.add (Nat.mul 2 j) 1
  let b := Nat.add a 1
  let c := Nat.add a 2
  let d := Nat.add a 3
  match kind with
  | 0 => Nat.mul (Nat.mul a b) (Nat.mul b c)
  | 1 => Nat.mul (Nat.mul b c) (Nat.mul c d)
  | 2 => Nat.mul (Nat.mul a a) (Nat.mul b b)
  | _ => Nat.mul (Nat.mul b b) (Nat.mul c c)

def evalPosHornerLo (kind wLo : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let den := Nat.mul B_HI (posSeriesStepDen kind j)
    let next := Nat.add B_HI (Nat.div (Nat.mul wLo acc) den)
    if Nat.ble 0 next then evalPosHornerLo kind wLo j next else 0

def evalPosHornerHi (kind wHi : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let den := Nat.mul B_HI (posSeriesStepDen kind j)
    let next := Nat.add B_HI (cdivNat (Nat.mul wHi acc) den)
    if Nat.ble 0 next then evalPosHornerHi kind wHi j next else 0

/-- Lower bound at scale `B_HI = 2^48` on `Ω₄(x)` for `0 ≤ x ≤ 16` from `zLo ≤ B_HI * (x^2/4) ≤ zLo + 1`. -/
def evalOmega4SmallLo (zLo : Nat) : SInt :=
  let zHi := Nat.add zLo 1
  let wLo := Nat.div (Nat.mul zLo zLo) B_HI
  let wHi := cdivNat (Nat.mul zHi zHi) B_HI
  let eLo := evalPosHornerLo 0 wLo 14 B_HI
  let o2Hi := evalPosHornerHi 1 wHi 14 B_HI
  let oddHi := cdivNat (Nat.mul zHi o2Hi) TWO_B_HI
  sDiffNat eLo (Nat.add oddHi REM30_OM)

/-- Upper bound at scale `B_HI = 2^48` on `Ω₄(x)` for `0 ≤ x ≤ 16` from `zLo ≤ B_HI * (x^2/4) ≤ zLo + 1`. -/
def evalOmega4SmallHi (zLo : Nat) : SInt :=
  let zHi := Nat.add zLo 1
  let wLo := Nat.div (Nat.mul zLo zLo) B_HI
  let wHi := cdivNat (Nat.mul zHi zHi) B_HI
  let eHi := evalPosHornerHi 0 wHi 14 B_HI
  let o2Lo := evalPosHornerLo 1 wLo 14 B_HI
  let oddLo := Nat.div (Nat.mul zLo o2Lo) TWO_B_HI
  sDiffNat (Nat.add eHi REM30_OM) oddLo

/-- Lower bound at scale `B_HI = 2^48` on `J₀(x)` for `0 ≤ x ≤ 16` from `zLo ≤ B_HI * (x^2/4) ≤ zLo + 1`. -/
def evalJ0SmallLo (zLo : Nat) : SInt :=
  let zHi := Nat.add zLo 1
  let wLo := Nat.div (Nat.mul zLo zLo) B_HI
  let wHi := cdivNat (Nat.mul zHi zHi) B_HI
  let eLo := evalPosHornerLo 2 wLo 14 B_HI
  let oHi := evalPosHornerHi 3 wHi 14 B_HI
  let oddHi := cdivNat (Nat.mul zHi oHi) B_HI
  sDiffNat eLo (Nat.add oddHi REM30_J0)

@[inline] def scaleDivLb (wLo wUb shift denLo denHi : Nat) (val : SInt) : SInt :=
  if val.neg then
    ⟨true, cdivNat (Nat.mul (Nat.mul wUb val.mag) shift) (Nat.mul B_LO denLo)⟩
  else
    ⟨false, Nat.div (Nat.mul (Nat.mul wLo val.mag) shift) (Nat.mul B_LO denHi)⟩

def evalHankelP1Q1 (xLo40 : Nat) : SInt × SInt :=
  let u := Nat.div B_LO_SHIFT40 xLo40
  let u2 := Nat.div (Nat.mul u u) B_LO
  let u3 := Nat.div (Nat.mul u2 u) B_LO
  let u4 := Nat.div (Nat.mul u2 u2) B_LO
  let u5 := Nat.div (Nat.mul u4 u) B_LO
  let p1 := sDiffNat (Nat.add B_LO (Nat.div (Nat.mul 15 u2) 128))
                     (Nat.div (Nat.mul 4725 u4) 32768)
  let q1 := sDiffNat (Nat.add (Nat.div (Nat.mul 3 u) 8) (Nat.div (Nat.mul 72765 u5) 262144))
                     (Nat.div (Nat.mul 105 u3) 1024)
  (p1, q1)

def evalHankelP2Q2 (xLo40 : Nat) : SInt × SInt :=
  let u := Nat.div B_LO_SHIFT40 xLo40
  let u2 := Nat.div (Nat.mul u u) B_LO
  let u3 := Nat.div (Nat.mul u2 u) B_LO
  let u4 := Nat.div (Nat.mul u2 u2) B_LO
  let u5 := Nat.div (Nat.mul u4 u) B_LO
  let p2 := sDiffNat (Nat.add B_LO (Nat.div (Nat.mul 10395 u4) 32768))
                     (Nat.div (Nat.mul 105 u2) 128)
  let q2 := sDiffNat (Nat.add (Nat.div (Nat.mul 15 u) 8) (Nat.div (Nat.mul 315 u3) 1024))
                     (Nat.div (Nat.mul 135135 u5) 262144)
  (p2, q2)

def evalJ2TermLb (twoDAbsNum tNum sqrtT24 : Nat) : Bool × SInt :=
  if !(Nat.ble 1 tNum && Nat.ble tNum T_TAIL_NUM && Nat.ble 1 sqrtT24) then
    (false, sZero)
  else if !(Nat.ble 4096 tNum) then
    let zLo := Nat.mul (Nat.mul tNum tNum) SHIFT30
    let omHi0 := evalOmega4SmallHi zLo
    let j0Lo0 := evalJ0SmallLo zLo
    -- Note omHi0 included +REM30_OM and j0Lo0 included -REM30_J0, so omHi0 - j0Lo0 already encloses B_HI * J₂(t)!
    let j2Hi := sSub omHi0 j0Lo0
    let w := Nat.mul B_SUB twoDAbsNum
    (true, sFloorDiv (sMulNat (sNeg j2Hi) w) B_HI)
  else
    let xLo40 := Nat.mul tNum SHIFT32
    let sc := evalSinCosNat4 B_HI tNum
    if !(Nat.ble MIN_XLO40 xLo40) || !sc.ok then (false, sZero)
    else
      let pq := evalHankelP2Q2 xLo40
      let a := sNeg (sAdd pq.1 pq.2)
      let b := sSub pq.2 pq.1
      let comb := sAdd (sCeilDiv (sMul a sc.cosVal) B_LO) (sCeilDiv (sMul b sc.sinVal) B_LO)
      let h2Hi := sAdd (sCeilDiv (sMulNat comb HANKEL_AMP_HI) B_HI) (sOfNat PAD_H2_BLO)
      let w := Nat.mul B_SUB twoDAbsNum
      (true, scaleDivLb w w SHIFT28 sqrtT24 (Nat.add sqrtT24 1) (sNeg h2Hi))

def evalSingleRadiusLb (tNum t2 denT32Lo denT32Hi : Nat) (r : RadiusEntry4) : Bool × SInt :=
  if !(Nat.ble (Nat.mul 16777216 r.r2Den) (Nat.mul r.r2Num t2)) then
    let zLo := Nat.div (Nat.mul (Nat.mul r.r2Num t2) SHIFT30) r.r2Den
    let w := Nat.mul B_SUB r.dMag
    if r.dPos then
      let omLo := evalOmega4SmallLo zLo
      (true, sFloorDiv (sMulNat omLo w) B_HI)
    else
      let omHi := evalOmega4SmallHi zLo
      (true, sFloorDiv (sMulNat (sNeg omHi) w) B_HI)
  else
    let xLo40 := Nat.div (Nat.mul r.rHi tNum) 65536
    let sc := evalSinCosNat4 r.rHi tNum
    if !(Nat.ble MIN_XLO40 xLo40) || !sc.ok then (false, sZero)
    else
      let pq := evalHankelP1Q1 xLo40
      let a := sSub pq.2 pq.1
      let b := sAdd pq.1 pq.2
      if r.dPos then
        let combLo := sAdd (sFloorDiv (sMul a sc.cosVal) B_LO) (sFloorDiv (sMul b sc.sinVal) B_LO)
        let h1Lo := sSub (sFloorDiv (sMulNat combLo HANKEL_AMP_HI) B_HI) (sOfNat PAD_H1_BLO)
        (true, scaleDivLb r.w32Lo r.w32Ub SHIFT36 denT32Lo denT32Hi h1Lo)
      else
        let combHi := sAdd (sCeilDiv (sMul a sc.cosVal) B_LO) (sCeilDiv (sMul b sc.sinVal) B_LO)
        let h1Hi := sAdd (sCeilDiv (sMulNat combHi HANKEL_AMP_HI) B_HI) (sOfNat PAD_H1_BLO)
        (true, scaleDivLb r.w32Lo r.w32Ub SHIFT36 denT32Lo denT32Hi (sNeg h1Hi))

def evalRadiiTermsLb (tNum t2 denT32Lo denT32Hi : Nat) :
    List RadiusEntry4 → Nat → Nat → Bool × SInt
  | [], posAcc, negAcc => (true, sDiffNat posAcc negAcc)
  | r :: rs, posAcc, negAcc =>
    let (ok, term) := evalSingleRadiusLb tNum t2 denT32Lo denT32Hi r
    if !ok then (false, sZero)
    else
      let nextPos := if term.neg then posAcc else Nat.add posAcc term.mag
      let nextNeg := if term.neg then Nat.add negAcc term.mag else negAcc
      if Nat.ble 0 nextPos && Nat.ble 0 nextNeg then
        evalRadiiTermsLb tNum t2 denT32Lo denT32Hi rs nextPos nextNeg
      else (false, sZero)

def evalEndpointLb (c0Num twoDAbsNum : Nat) (prefRads : List RadiusEntry4) (remW32Ub : Nat)
    (tNum sqrtT24 : Nat) : Bool × SInt :=
  if Nat.beq tNum 0 then
    if !(Nat.beq remW32Ub 0) then (false, sZero)
    else
      let pos := Nat.add c0Num (sumZeroRadiiPos4 prefRads)
      let neg := sumZeroRadiiNeg4 prefRads
      (true, sMulNat (sDiffNat pos neg) B_SUB)
  else
    let (okJ2, j2Lb) := evalJ2TermLb twoDAbsNum tNum sqrtT24
    if !okJ2 then (false, sZero)
    else
      let t2 := Nat.mul tNum tNum
      let denT32Lo := Nat.mul tNum sqrtT24
      let denT32Hi := Nat.mul tNum (Nat.add sqrtT24 1)
      let initPos := Nat.add (Nat.mul B_SUB c0Num) (if j2Lb.neg then 0 else j2Lb.mag)
      let tailDrop :=
        if Nat.beq remW32Ub 0 then 0
        else cdivNat (Nat.mul remW32Ub SHIFT36) denT32Lo
      let initNeg := Nat.add (if j2Lb.neg then j2Lb.mag else 0) tailDrop
      evalRadiiTermsLb tNum t2 denT32Lo denT32Hi prefRads initPos initNeg

def sumCurvMaxUb4 : List RadiusEntry4 → Nat → Nat
  | [], acc => acc
  | r :: rs, acc =>
    let next := Nat.add acc r.curvMaxUb
    if Nat.ble 0 next then sumCurvMaxUb4 rs next else 0

def evalRadiiCurvUb (lo2 denT32Lo denT52Lo : Nat) : List RadiusEntry4 → Nat → Nat
  | [], acc => acc
  | r :: rs, acc =>
    let mx := r.curvMaxUb
    let term :=
      if Nat.ble (Nat.mul 1048576 r.r2Den) (Nat.mul r.r2Num lo2) then
        let dec :=
          Nat.add (cdivNat (Nat.mul r.curvC1Ub SHIFT36) denT32Lo)
                  (cdivNat (Nat.mul r.curvC2Ub SHIFT44) denT52Lo)
        if Nat.ble dec mx then dec else mx
      else mx
    let next := Nat.add acc term
    if Nat.ble 0 next then evalRadiiCurvUb lo2 denT32Lo denT52Lo rs next else 0

def evalCurvatureUb (twoDAbsNum : Nat) (prefRads : List RadiusEntry4)
    (remCurvC1Ub remCurvC2Ub loNum sqrtLo24 : Nat) : Nat :=
  if Nat.beq loNum 0 || Nat.beq sqrtLo24 0 then
    sumCurvMaxUb4 prefRads (Nat.mul B_SUB twoDAbsNum)
  else
    let j2Curv :=
      if Nat.ble 1024 loNum then
        cdivNat (Nat.mul (Nat.mul (Nat.mul B_SUB twoDAbsNum) (Nat.add loNum 256)) SHIFT28)
                (Nat.mul loNum sqrtLo24)
      else
        Nat.mul B_SUB twoDAbsNum
    let lo2 := Nat.mul loNum loNum
    let denT32Lo := Nat.mul loNum sqrtLo24
    let denT52Lo := Nat.mul lo2 sqrtLo24
    let remCurv :=
      Nat.add (cdivNat (Nat.mul remCurvC1Ub SHIFT36) denT32Lo)
              (cdivNat (Nat.mul remCurvC2Ub SHIFT44) denT52Lo)
    evalRadiiCurvUb lo2 denT32Lo denT52Lo prefRads (Nat.add j2Curv remCurv)

@[inline] def checkSqrt24 (tNum s24 : Nat) : Bool :=
  let target := Nat.mul B_HI tNum
  let s1 := Nat.add s24 1
  Nat.ble (Nat.mul s24 s24) target &&
  Nat.ble (Nat.add target 1) (Nat.mul s1 s1)

def checkChainLoop (c0Num twoDAbsNum : Nat) (prefRads : List RadiusEntry4)
    (remW32Ub remCurvC1Ub remCurvC2Ub : Nat)
    (curNum curSqrt24 : Nat) (curLb : SInt) (endNum : Nat) : List (Nat × Nat) → Bool
  | [] => Nat.beq curNum endNum
  | (nextNum, nextSqrt24) :: rest =>
    if !(Nat.ble (Nat.add curNum 1) nextNum && Nat.ble nextNum T_TAIL_NUM &&
         checkSqrt24 nextNum nextSqrt24) then
      false
    else
      let (okNext, nextLb) :=
        evalEndpointLb c0Num twoDAbsNum prefRads remW32Ub nextNum nextSqrt24
      if !okNext || curLb.neg || nextLb.neg then false
      else
        let curv :=
          evalCurvatureUb twoDAbsNum prefRads remCurvC1Ub remCurvC2Ub curNum curSqrt24
        let w := Nat.sub nextNum curNum
        let err := cdivNat (Nat.mul curv (Nat.mul w w)) 524288
        let err1 := Nat.add err 1
        if !(Nat.ble err1 curLb.mag && Nat.ble err1 nextLb.mag) then false
        else
          checkChainLoop c0Num twoDAbsNum prefRads remW32Ub remCurvC1Ub remCurvC2Ub
            nextNum nextSqrt24 nextLb endNum rest

def checkDyadicChain (hdr : GlobalCertHeader4) (rads : List RadiusEntry4)
    (tiers : List TierSpec4) (tierIdx startNum startSqrt24 endNum : Nat)
    (steps : List (Nat × Nat)) : Bool :=
  match listNthNat tiers 0 tierIdx with
  | none => false
  | some ts =>
    let nRads := listLenNat rads 0
    let okStart :=
      Nat.ble startNum endNum && Nat.ble endNum T_TAIL_NUM &&
      Nat.ble ts.minLoNum startNum &&
      (Nat.beq ts.keepCount nRads || Nat.ble 1 startNum) &&
      checkSqrt24 startNum startSqrt24
    if !okStart then false
    else
      let prefRads := listTakeNat ts.keepCount rads
      let (ok0, startLb) :=
        evalEndpointLb hdr.c0Num hdr.twoDAbsNum prefRads ts.remW32Ub startNum startSqrt24
      if !ok0 || startLb.neg then false
      else
        checkChainLoop hdr.c0Num hdr.twoDAbsNum prefRads
          ts.remW32Ub ts.remCurvC1Ub ts.remCurvC2Ub
          startNum startSqrt24 startLb endNum steps

end TruthMines.UnitDistanceDensity4D
