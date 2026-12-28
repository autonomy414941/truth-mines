module

public import Mathlib.Data.Nat.Bits

/-! Read exactly the first n bits of a Boolean stream as a natural number. -/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.BinaryMask

def encode : ℕ → (ℕ → Bool) → ℕ
  | 0,_ => 0
  | n+1,p => Nat.bit (p 0) (encode n (fun i => p (i+1)))

theorem encode_small (n : ℕ) (p : ℕ → Bool) : encode n p < 2^n := by
  induction n generalizing p with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i => p (i+1))
    cases e : p 0 <;> simp only [encode,e,Nat.bit_false,Nat.bit_true,Nat.pow_succ] <;> omega

theorem bit_encode (n : ℕ) (p : ℕ → Bool) (i : ℕ) (h : i<n) :
    (encode n p).testBit i = p i := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero ..
    | succ i => exact (Nat.testBit_bit_succ ..).trans (ih _ _ (by omega))

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.BinaryMask
