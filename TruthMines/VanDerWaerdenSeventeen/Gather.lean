module

public import Init

/-!
# Reading regularly spaced bits of a packed word

A pass at scale `s` shifts by `a * 2^s` at positions whose index has bit `s`
set. After `n` passes the displacement is `a` times the low `n` bits of the
index. This lets the kernel check multiplication by `a+1` on millions of
residues using shifts and Boolean operations on natural numbers.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenSeventeen

def low (n : Nat) : Nat := (1 <<< n) - 1

theorem bit_low (n i : Nat) : (low n).testBit i = decide (i < n) := by
  rw [low, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

def stripes (s : Nat) : Nat → Nat
  | 0 => low (2^s) <<< (2^s)
  | r+1 =>
    let w := stripes s r
    w ||| (w <<< (2^(s+1+r)))

private theorem bit_stripes (s r i : Nat) :
    (stripes s r).testBit i = (decide (i < 2^(s+1+r)) && i.testBit s) := by
  induction r generalizing i with
  | zero =>
    rw [stripes, Nat.testBit_shiftLeft, bit_low, Nat.add_zero, Nat.pow_succ]
    by_cases h : i < 2^s
    · simp [Nat.testBit_lt_two_pow h, Nat.not_le_of_lt h]
    by_cases hi : i < 2^s * 2
    · have hbit := Nat.testBit_two_pow_add_eq (i - 2^s) s
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt h),
        Nat.testBit_lt_two_pow (by omega : i - 2^s < 2^s)] at hbit
      simp [hi, hbit, Nat.le_of_not_gt h, show i - 2^s < 2^s by omega]
    · simp [hi, show ¬ i - 2^s < 2^s by omega]
  | succ r ih =>
    rw [stripes, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, ← Nat.add_assoc,
      Nat.pow_succ _ (s+1+r)]
    by_cases h : i < 2^(s+1+r)
    · simp [h, Nat.not_le_of_lt h, show i < 2^(s+1+r)*2 by omega]
    · have hbit := Nat.testBit_two_pow_add_gt (by omega : s < s+1+r) (i - 2^(s+1+r))
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at hbit
      simp [h, Nat.le_of_not_gt h, ← hbit,
        show i - 2^(s+1+r) < 2^(s+1+r) ↔ i < 2^(s+1+r)*2 by omega]

/-- Collect bits at stride `a+1`. The masks extend to `2^(n+r)`. -/
def gatherStride (w a : Nat) : Nat → Nat → Nat
  | 0, _ => w
  | n+1, r =>
    let v := gatherStride w a n (r+1)
    v ^^^ ((v ^^^ (v >>> (a*2^n))) &&& stripes n r)

private theorem bit_gather_aux (w a n r i : Nat) (hi : i + a*2^n < 2^(n+r)) :
    (gatherStride w a n r).testBit i = w.testBit (i + a*(i % 2^n)) := by
  induction n generalizing r i with
  | zero => simp [gatherStride, Nat.mod_one]
  | succ n ih =>
    rw [gatherStride, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_shiftRight, bit_stripes, decide_eq_true (by omega : i < 2^(n+1+r))]
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_add]
    rw [Nat.pow_succ _ n, ← Nat.mul_assoc, show n+1+r = n+(r+1) by omega] at hi
    rw [ih (r+1) i (by omega), ih (r+1) (a*2^n + i) (by omega), Nat.mul_add_mod_self_right]
    rw [Nat.testBit_eq_decide_div_mod_eq (x := i) (i := n)]
    rcases Nat.mod_two_eq_zero_or_one (i / 2^n) with h | h
    · simp [h]
    · simp only [h, Nat.mul_one]
      rw [show a*2^n + i + a*(i % 2^n) = i + (a*(i % 2^n) + a*2^n) by omega]
      simp

theorem bit_gatherStride (w a n r i : Nat) (hi : i < 2^n) (hr : a < 2^r) :
    (gatherStride w a n r).testBit i = w.testBit ((a+1)*i) := by
  have bound := Nat.mul_le_mul_right (2^n) (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul, Nat.mul_comm (2^r), ← Nat.pow_add] at bound
  rw [bit_gather_aux w a n r i (by omega), Nat.mod_eq_of_lt hi, Nat.succ_mul, Nat.add_comm]

/-- Collect the even bits of a word in the first `2^n` positions. -/
def gather (w : Nat) := gatherStride w 1

theorem bit_gather (w n i : Nat) (hi : i < 2^n) :
    (gather w n 1).testBit i = w.testBit (2*i) :=
  bit_gatherStride w 1 n 1 i hi (by decide)

end TruthMines.VanDerWaerdenSeventeen
