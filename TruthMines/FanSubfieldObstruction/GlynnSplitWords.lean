import Lean.Elab.Term

/-!
Eight 77-column rows fit in one input literal. The second component has
12-bit digits, enough to sum 210 products without carrying. The split
checker verifies the expanded digits against the original bit planes.
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.GlynnSplitWords
open Lean

macro "rowBlock% " n:num : term => do
  let bits := n.getNat
  let mut wide := 0
  for i in [:8] do
    for k in [:154] do
      let p := 308*i + k%77 + 154*(k/77)
      let digit := ((bits >>> p) % 2) + 2*((bits >>> (p+77)) % 2)
      wide := wide ||| (digit <<< (1848*i + 12*k))
  return ← `((($n : Nat), $(quote wide)))

local macro "pow2% " n:num : term => do
  return Lean.quote ((1 : Nat) <<< n.getNat)

private def p256  : Nat := pow2% 256
private def p512  : Nat := pow2% 512
private def p1024 : Nat := pow2% 1024
private def p2048 : Nat := pow2% 2048
private def p4096 : Nat := pow2% 4096
private def p8192 : Nat := pow2% 8192

/-- Kernel-fast power of two for exponents `< 16384` using one bounded GMP power and six
straight-line multiplications. -/
def pow2Fast (k : Nat) : Nat :=
  let r := Nat.pow 2 (k % 256)
  let r := cond (Nat.beq ((k / 256) % 2) 1) (r * p256) r
  let r := cond (Nat.beq ((k / 512) % 2) 1) (r * p512) r
  let r := cond (Nat.beq ((k / 1024) % 2) 1) (r * p1024) r
  let r := cond (Nat.beq ((k / 2048) % 2) 1) (r * p2048) r
  let r := cond (Nat.beq ((k / 4096) % 2) 1) (r * p4096) r
  cond (Nat.beq ((k / 8192) % 2) 1) (r * p8192) r

private theorem pow2_dbl {a b m n : Nat} (hb : b = a * a) (ha : a = 2 ^ m) (hn : m + m = n) : b = 2 ^ n := by
  rw [← hn, hb, ha, ← Nat.pow_add]

private theorem p256_eq  : p256 = 2 ^ 256 := rfl
private theorem p512_eq  : p512 = 2 ^ 512 := pow2_dbl (n := 512) rfl p256_eq rfl
private theorem p1024_eq : p1024 = 2 ^ 1024 := pow2_dbl (n := 1024) rfl p512_eq rfl
private theorem p2048_eq : p2048 = 2 ^ 2048 := pow2_dbl (n := 2048) rfl p1024_eq rfl
private theorem p4096_eq : p4096 = 2 ^ 4096 := pow2_dbl (n := 4096) rfl p2048_eq rfl
private theorem p8192_eq : p8192 = 2 ^ 8192 := pow2_dbl (n := 8192) rfl p4096_eq rfl

private theorem pow2_step (r p a b k : Nat) (hr : r = 2 ^ a) (hp : p = 2 ^ b) :
    cond (Nat.beq ((k / b) % 2) 1) (r * p) r = 2 ^ (a + b * ((k / b) % 2)) := by
  have hmod : (k / b) % 2 = 0 ∨ (k / b) % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, hr]
  · simp [h1, hr, hp, Nat.pow_add]

theorem pow2Fast_eq (k : Nat) (hk : k < 16384) : pow2Fast k = 2 ^ k := by
  unfold pow2Fast
  have h7 : Nat.pow 2 (k % 256) = 2 ^ (k % 256) := rfl
  have h8 := pow2_step _ p256 _ 256 k h7 p256_eq
  have h9 := pow2_step _ p512 _ 512 k h8 p512_eq
  have h10 := pow2_step _ p1024 _ 1024 k h9 p1024_eq
  have h11 := pow2_step _ p2048 _ 2048 k h10 p2048_eq
  have h12 := pow2_step _ p4096 _ 4096 k h11 p4096_eq
  have h13 := pow2_step _ p8192 _ 8192 k h12 p8192_eq
  rw [h13]
  congr 1
  omega

def compact (blocks : Nat → Nat × Nat) (i : Nat) : Nat :=
  ((blocks (i/8)).1 / pow2Fast (308*(i%8))) % pow2Fast 308

def wide (blocks : Nat → Nat × Nat) (i : Nat) : Nat :=
  ((blocks (i/8)).2 / pow2Fast (1848*(i%8))) % pow2Fast 1848

private theorem testBit_div_mod_pow2Fast (x a b k : Nat) (ha : a < 16384) (hb : b < 16384)
    (hk : k < b) : ((x / pow2Fast a) % pow2Fast b).testBit k = x.testBit (a + k) := by
  rw [pow2Fast_eq a ha, pow2Fast_eq b hb, Nat.testBit_mod_two_pow, decide_eq_true hk,
    Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem compact_lt (blocks : Nat → Nat × Nat) (i : Nat) :
    compact blocks i < 2 ^ 308 := by
  unfold compact
  rw [pow2Fast_eq 308 (by omega)]
  exact Nat.mod_lt _ (Nat.two_pow_pos 308)

theorem wide_lt (blocks : Nat → Nat × Nat) (i : Nat) :
    wide blocks i < 2 ^ 1848 := by
  unfold wide
  rw [pow2Fast_eq 1848 (by omega)]
  exact Nat.mod_lt _ (Nat.two_pow_pos 1848)

theorem compact_testBit (blocks : Nat → Nat × Nat) (i k : Nat) (hk : k < 308) :
    (compact blocks i).testBit k = (blocks (i / 8)).1.testBit (308 * (i % 8) + k) :=
  testBit_div_mod_pow2Fast _ _ 308 k (by omega) (by omega) hk

theorem wide_testBit (blocks : Nat → Nat × Nat) (i k : Nat) (hk : k < 1848) :
    (wide blocks i).testBit k = (blocks (i / 8)).2.testBit (1848 * (i % 8) + k) :=
  testBit_div_mod_pow2Fast _ _ 1848 k (by omega) (by omega) hk

theorem wide_testBit_ge (blocks : Nat → Nat × Nat) (i b : Nat) (hb : 1848 ≤ b) :
    (wide blocks i).testBit b = false := by
  have aux : ∀ (x n : Nat), x < 2 ^ n → n ≤ b → x.testBit b = false :=
    fun x n hx hn => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hn))
  exact aux _ _ (wide_lt blocks i) hb

def unpack308 (w i : Nat) : Nat :=
  (w / pow2Fast (308 * (i % 4))) % pow2Fast 308

def unpack840 (w i : Nat) : Nat :=
  (w / pow2Fast (840 * (i % 4))) % pow2Fast 840

end TruthMines.FanSubfieldObstruction.GlynnSplitWords
