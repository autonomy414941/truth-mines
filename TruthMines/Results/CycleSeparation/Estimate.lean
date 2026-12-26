module

public import TruthMines.Results.CycleSeparation.BlockRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error improvement

If c/n is an admissible deficit at the smaller widths, the new
coefficient is (2c + 1.1)/3, including the loss for rounding down
to a power of two. The limiting coefficient 1.1 is below π²/8.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

def next (c : ℝ) := (2*c + 11/10)/3

def gain (N c : ℝ) := (N+1)/2 - next c/(2*(N+1))
def loss (N c : ℝ) := (c+1/100)/N

variable {N c m : ℝ}

theorem smaller (hN : 2^60 ≤ N) (hm : m+805306375=N)
    (lc : c ≤ 128) :
    0 ≤ m/2 - loss N c ∧ c/m ≤ loss N c := by
  have pm : 0 < m := by linarith
  have pN : 0 < N := by linarith
  unfold loss
  constructor
  · have u := (div_le_iff₀ pN).mpr (show c+1/100 ≤ 1*N by linarith)
    linarith
  · rw [div_le_div_iff₀ pm pN, ← hm]
    nlinarith

theorem gain_one (hN : 2^60 ≤ N) (lc : c ≤ 128) : 1 ≤ gain N c := by
  unfold gain next
  have p : 0 < 2*(N+1) := by linarith
  have v := (div_le_iff₀ p).mpr (show (2*c+11/10)/3 ≤ 1*(2*(N+1)) by linarith)
  linarith

theorem estimate (hN : 2^60 ≤ N) (hc : 0 ≤ c) (lc : c ≤ 128) :
    gain N c ^ 3 ≤ blockValue N (1/10000) (loss N c) := by
  let v := next c / (2*(N+1))
  have p : 0 < 2*(N+1) := by linarith
  have np : 0 < N := by linarith
  have vp : 0 ≤ v := div_nonneg (by unfold next; linarith) p.le
  have vl : v ≤ 1/100 := (div_le_iff₀ p).mpr (by unfold next; linarith)
  have link : (N+1) * v = (2*c+11/10)/6 := by
    have := div_mul_cancel₀ (next c) p.ne'
    unfold v next at *
    linarith
  have vsq : (N+1) * v^2 ≤ (N+1) / 10000 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp vl 2)
      (by linarith : 0 ≤ N+1)]
  have l : N^2 * loss N c = N*(c+1/100) := by
    unfold loss
    rw [sq,mul_assoc,mul_div_cancel₀ _ np.ne']
  change ((N+1)/2 - v)^3 ≤ _
  unfold blockValue
  rw [l]
  have pay := congrArg (fun z => (N+1)*z) link
  linarith [pow_nonneg vp 3, mul_nonneg np.le hc]

end TruthMines.Results.CycleSeparation
