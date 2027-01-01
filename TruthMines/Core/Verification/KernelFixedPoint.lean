module

/-!
# Pure-Kernel Fixed-Point Arithmetic and Range-Reduced Trigonometric Evaluator

Zero-Mathlib Lean 4 core (`Nat` / `Bool` / `List`, no external imports) foundation for fast
kernel reduction (`decide +kernel`) in certified numerical verifiers:

1. **Scale constants** for `2^48`-scale angle reduction (`B_HI`, `PI_HALF_HI`, `PI_FOURTH_HI`)
   and `2^31`-scale Horner evaluation (`B_LO`, `HI_TO_LO = B_HI / B_LO`).
2. **Pure `Nat` helpers**: ceiling division `cdivNat`, minimum `minNat`, absolute difference
   `natAbsDiff`, exponentiation `powNat`, and recursion-friendly list helpers `listLenNat` and
   `listNthNat`.
3. **Sign-magnitude integers `SInt`**: `(-1)^neg * mag` built purely from `Bool` and `Nat`
   primitives to avoid `Int` typeclass and `Decidable` proof-term overhead in kernel reduction,
   with arithmetic (`sZero`, `sOfNat`, `sNegNat`, `sSigned`, `sNeg`, `sDiffNat`, `sAdd`, `sSub`,
   `sMul`, `sMulNat`, `sTdivNat`, `sFloorDiv`, `sCeilDiv`) and order/interval predicates (`sEq`,
   `sGeNat`, `sLeNat`, `sLe`, `sLt`, `sInRange`).
4. **Range-reduced `2^31`-scale `(sin, cos)` Horner evaluator**: `SinCosVal`, `evalFromU`,
   `evalFromQ`, and grid-parameterized `evalSinCosNat tGrid rHi t0Num`.

Real-analytic soundness proofs live in `TruthMines.Core.Verification.TrigHornerSoundness`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.KernelFixedPoint

/-! ### Fixed-Point Scale Constants -/

/-- High-precision angle scale `2^48`. -/
def B_HI : Nat := 281474976710656

/-- Fixed-point trigonometric and polynomial Horner scale `2^31`. -/
def B_LO : Nat := 2147483648

/-- Scale ratio `B_HI / B_LO = 2^17`. -/
def HI_TO_LO : Nat := 131072

/-- Certified floor `⌊(π / 2) * 2^48⌋` (`PI_HALF_HI < (π / 2) * 2^48 < PI_HALF_HI + 1`). -/
def PI_HALF_HI : Nat := 442139859501777

/-- Half of `PI_HALF_HI` (`⌊PI_HALF_HI / 2⌋`). -/
def PI_FOURTH_HI : Nat := 221069929750888

/-! ### Pure `Nat` and List Helpers -/

/-- Ceiling division `⌈a / b⌉` for `b ≥ 1`, using pure `Nat` primitives. -/
@[inline] def cdivNat (a b : Nat) : Nat :=
  Nat.div (Nat.add a (Nat.sub b 1)) b

/-- Minimum of two natural numbers using `Nat.ble`. -/
@[inline] def minNat (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

/-- Absolute difference `|a - b|` in `Nat`. -/
@[inline] def natAbsDiff (a b : Nat) : Nat :=
  Nat.add (Nat.sub a b) (Nat.sub b a)

/-- Structural natural-number exponentiation `base ^ k` avoiding typeclass dispatch. -/
def powNat (base : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.mul base (powNat base k)

/-- Tail-recursive list length accumulator using `Nat.add`. -/
def listLenNat {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => listLenNat xs (Nat.add acc 1)

/-- Indexed list lookup starting from `cur`, returning `xs[target - cur]?`. -/
def listNthNat {α : Type} : List α → Nat → Nat → Option α
  | [], _, _ => none
  | x :: xs, cur, target =>
    if Nat.beq cur target then some x else listNthNat xs (Nat.add cur 1) target

/-! ### Sign-Magnitude Fixed-Point Integers (`SInt`) -/

/-- Sign-magnitude integer `(-1)^neg * mag` built purely from `Bool` and `Nat` primitives for fast
kernel reduction without `Int` typeclass or `Decidable` proof-term overhead. -/
structure SInt where
  neg : Bool
  mag : Nat

/-- Zero as an `SInt`. -/
@[inline] def sZero : SInt := ⟨false, 0⟩

/-- Embed a nonnegative `Nat` as an `SInt`. -/
@[inline] def sOfNat (n : Nat) : SInt := ⟨false, n⟩

/-- Embed `-n` as an `SInt`. -/
@[inline] def sNegNat (n : Nat) : SInt := ⟨true, n⟩

/-- Signed integer with magnitude `n`, positive when `pos = true` and negative otherwise. -/
@[inline] def sSigned (pos : Bool) (n : Nat) : SInt := ⟨!pos, n⟩

/-- Negation `-a` of an `SInt`. -/
@[inline] def sNeg (a : SInt) : SInt := ⟨!a.neg, a.mag⟩

/-- Exact signed difference `pos - neg` of two natural numbers. -/
@[inline] def sDiffNat (pos neg : Nat) : SInt :=
  if Nat.ble neg pos then ⟨false, Nat.sub pos neg⟩
  else ⟨true, Nat.sub neg pos⟩

/-- Exact addition `a + b` of two `SInt` values. -/
@[inline] def sAdd (a b : SInt) : SInt :=
  if Bool.beq a.neg b.neg then ⟨a.neg, Nat.add a.mag b.mag⟩
  else if Nat.ble b.mag a.mag then ⟨a.neg, Nat.sub a.mag b.mag⟩
  else ⟨b.neg, Nat.sub b.mag a.mag⟩

/-- Exact subtraction `a - b` of two `SInt` values. -/
@[inline] def sSub (a b : SInt) : SInt :=
  sAdd a (sNeg b)

/-- Exact product `a * b` of two `SInt` values. -/
@[inline] def sMul (a b : SInt) : SInt :=
  ⟨!(Bool.beq a.neg b.neg), Nat.mul a.mag b.mag⟩

/-- Exact product `a * n` of an `SInt` and a `Nat`. -/
@[inline] def sMulNat (a : SInt) (n : Nat) : SInt :=
  ⟨a.neg, Nat.mul a.mag n⟩

/-- Truncating division toward zero by a positive `Nat` divisor `b`. -/
@[inline] def sTdivNat (a : SInt) (b : Nat) : SInt :=
  ⟨a.neg, Nat.div a.mag b⟩

/-- Floor division `⌊a / b⌋` by a positive `Nat` divisor `b`. -/
@[inline] def sFloorDiv (a : SInt) (b : Nat) : SInt :=
  if a.neg then ⟨true, cdivNat a.mag b⟩
  else ⟨false, Nat.div a.mag b⟩

/-- Ceiling division `⌈a / b⌉` by a positive `Nat` divisor `b`. -/
@[inline] def sCeilDiv (a : SInt) (b : Nat) : SInt :=
  if a.neg then ⟨true, Nat.div a.mag b⟩
  else ⟨false, cdivNat a.mag b⟩

/-- Value equality of two `SInt` representations (treating `±0` as equal). -/
@[inline] def sEq (a b : SInt) : Bool :=
  (Nat.beq a.mag 0 && Nat.beq b.mag 0) ||
  (Bool.beq a.neg b.neg && Nat.beq a.mag b.mag)

/-- Checks `target ≤ a` for `target : Nat`. -/
@[inline] def sGeNat (a : SInt) (target : Nat) : Bool :=
  if a.neg then Nat.beq target 0 && Nat.beq a.mag 0
  else Nat.ble target a.mag

/-- Checks `a ≤ bound` for `bound : Nat`. -/
@[inline] def sLeNat (a : SInt) (bound : Nat) : Bool :=
  if a.neg then true else Nat.ble a.mag bound

/-- Checks `a ≤ b` on `SInt`. -/
@[inline] def sLe (a b : SInt) : Bool :=
  sGeNat (sSub b a) 0

/-- Checks strict inequality `a < b` on `SInt`. -/
@[inline] def sLt (a b : SInt) : Bool :=
  sGeNat (sSub b a) 1

/-- Checks closed integer interval membership `lo ≤ x ≤ hi`. -/
@[inline] def sInRange (lo hi x : SInt) : Bool :=
  sLe lo x && sLe x hi

/-! ### Range-Reduced `2^31`-Scale `(sin, cos)` Horner Evaluator -/

/-- Fixed-point `(sin, cos)` output at scale `B_LO = 2^31` with validity flag `ok`. -/
structure SinCosVal where
  ok : Bool
  sinNeg : Bool
  sinMag : Nat
  cosNeg : Bool
  cosMag : Nat

/-- Degree-10 cosine and degree-11 sine `Nat` Horner evaluator on the reduced quadrant argument
`yAbs ≤ 1687000000` (`z = yAbs / 2^31 ≤ 4/5`) with `u = ⌊yAbs^2 / B_LO⌋`. -/
def evalFromU (quad : Nat) (yNeg : Bool) (yAbs u : Nat) : SinCosVal :=
  if !(Nat.ble yAbs 1687000000) then ⟨false, false, 0, false, 0⟩ else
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
  let sVal := Nat.div (Nat.mul yAbs s0) B_LO
  match quad with
  | 0 => ⟨true, yNeg, sVal, false, c0⟩
  | 1 => ⟨true, false, c0, !yNeg, sVal⟩
  | 2 => ⟨true, !yNeg, sVal, true, c0⟩
  | _ => ⟨true, true, c0, yNeg, sVal⟩

/-- Quadrant-reduced `(sin, cos)` evaluation from `xHi ≈ 2^48 * θ`, quadrant `q ≤ 7000`,
and `qpi = q * PI_HALF_HI`. -/
def evalFromQ (xHi q qpi : Nat) : SinCosVal :=
  if !(Nat.ble q 7000) then ⟨false, false, 0, false, 0⟩ else
  let yNeg := !(Nat.ble qpi xHi)
  let yAbs := Nat.div (if yNeg then Nat.sub qpi xHi else Nat.sub xHi qpi) HI_TO_LO
  evalFromU (Nat.mod q 4) yNeg yAbs (Nat.div (Nat.mul yAbs yAbs) B_LO)

/-- Grid-parameterized fixed-point `(sin, cos)` evaluation at `θ = r * (t0Num / tGrid)` from a
`2^48`-scale floor `rHi ≈ ⌊2^48 * r⌋`. -/
def evalSinCosNat (tGrid rHi t0Num : Nat) : SinCosVal :=
  let xHi := Nat.div (Nat.mul rHi t0Num) tGrid
  let q := Nat.div (Nat.add xHi PI_FOURTH_HI) PI_HALF_HI
  evalFromQ xHi q (Nat.mul q PI_HALF_HI)

/-! ### Zero-Mathlib Normalization and Structural Lemmas -/

@[simp] theorem nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] theorem nat_sub_def (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] theorem nat_mul_def (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] theorem nat_div_def (a b : Nat) : Nat.div a b = a / b := rfl
@[simp] theorem nat_mod_def (a b : Nat) : Nat.mod a b = a % b := rfl
@[simp] theorem bool_beq_def (a b : Bool) : Bool.beq a b = (a == b) := rfl
@[simp] theorem nat_beq_def (a b : Nat) : Nat.beq a b = (a == b) := rfl

theorem minNat_le_left (a b : Nat) : minNat a b ≤ a := by
  unfold minNat
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h]
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))
    simp [hf]; omega

theorem minNat_le_right (a b : Nat) : minNat a b ≤ b := by
  unfold minNat
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, h]
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))
    simp [hf]

theorem le_mul_cdivNat (a b : Nat) (hb : 1 ≤ b) : a ≤ b * cdivNat a b := by
  unfold cdivNat
  simp only [nat_div_def, nat_add_def, nat_sub_def]
  have hlt : a + (b - 1) < b * ((a + (b - 1)) / b + 1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hlt
  omega

theorem sNeg_sNeg (a : SInt) : sNeg (sNeg a) = a := by
  cases a with
  | mk neg mag => simp [sNeg]

theorem sEq_refl (a : SInt) : sEq a a = true := by
  cases a with
  | mk neg mag => simp [sEq]

theorem listLenNat_eq_length_add {α : Type} (xs : List α) (acc : Nat) :
    listLenNat xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [listLenNat]
  | cons _ rest ih =>
    simp only [listLenNat, ih, List.length_cons, nat_add_def]
    omega

theorem listNthNat_eq_getElem?_sub {α : Type} (xs : List α) (cur target : Nat)
    (hle : cur ≤ target) :
    listNthNat xs cur target = xs[target - cur]? := by
  induction xs generalizing cur with
  | nil => simp [listNthNat]
  | cons x rest ih =>
    unfold listNthNat
    by_cases hct : cur = target
    · subst hct; simp
    · have hbeq : Nat.beq cur target = false := by simp [nat_beq_def, hct]
      have hsub : target - cur = (target - (cur + 1)) + 1 := by omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, nat_add_def]
      rw [ih (cur + 1) (by omega), hsub, List.getElem?_cons_succ]

end TruthMines.Core.Verification.KernelFixedPoint
