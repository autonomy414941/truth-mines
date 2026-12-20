module

public import TruthMines.SixTermProgressions.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit choices of dimensions and bases

Use 27n linear digits and 4n pairs of quadratic digits. The quadratic
base is a fixed multiple of 2^(8n). The free linear scale is exactly
the square root of the interval for the quadratic construction.
-/

@[expose] public section

open Finset
namespace TruthMines.SixTermProgressions

def numerator : ℤ := 300000^27 * (5760000^2)^4 * 2^16
def denominator : ℤ := 199997^27 * count^4
def overhead (n : ℕ) : ℤ := 2 * fee (27*n) * quadFee (4*n)

theorem overhead_pos (n : ℕ) : 0 < overhead n := by
  exact mul_pos (mul_pos (by decide) (fee_pos _)) (quadFee_pos _)

theorem price : numerator^5 ≤ 2^238 * denominator^5 := by decide +kernel

private theorem capacity (n : ℕ) :
    (2 : ℤ)^(864*n^3) ≤ (300000*(base (2^(8*n)))^(4*n))^(27*n) := by
  have h : (2 : ℤ)^(8*n) ≤ base (2^(8*n)) := by
    unfold base
    exact le_mul_of_one_le_left (by positivity) (by decide)
  calc
    _ = (((2 : ℤ)^(8*n))^(4*n))^(27*n) := by rw [←pow_mul,←pow_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h _).trans
      (le_mul_of_one_le_left (pow_nonneg (base_pos (by positivity)).le _) (by decide))) _

theorem finite_bound {N : ℕ} (hN : 0 < N) (n : ℕ) (hn : (N : ℤ) ≤ 2^(864*n^3)) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 6 → a + i * r ∈ S) → r = 0) ∧
      denominator^n * N ≤ numerator^n * overhead n * #S := by
  let B : ℤ := 2^(8*n)
  have h : 0 < B := by unfold B; positivity
  have hq := base_pos h
  have hc : 0 < count := by decide
  have hf := quadFee_pos (4*n)
  have hl := fee_pos (27*n)
  obtain ⟨A,hA,ha,hr⟩ := quadratic_stage h (4*n)
  have E : ((base B)^(4*n))^2 = (base B)^(2*(4*n)) := by
    rw [←pow_mul, mul_comm (4*n)]
  obtain ⟨C,hC,hc',hr'⟩ := linear_stage (by positivity) (27*n) E.le
    (R := count^(4*n)) (T := (5760000^2)^(4*n)*B^2*quadFee (4*n))
    (by positivity) (by positivity) hA ha hr
  obtain ⟨S,hS,hs,hS'⟩ := finish hN (hn.trans (capacity n))
    (R := 199997^(27*n)*count^(4*n))
    (T := 300000^(27*n)*((5760000^2)^(4*n)*B^2*quadFee (4*n))*fee (27*n))
    (by positivity) hC hc' hr'
  refine ⟨S,hS,hs,?_⟩
  have D : denominator^n = 199997^(27*n)*count^(4*n) := by
    unfold denominator
    rw [mul_pow,←pow_mul,←pow_mul]
  have C' : numerator^n * overhead n =
      2*(300000^(27*n)*((5760000^2)^(4*n)*B^2*quadFee (4*n))*fee (27*n)) := by
    have HB : B^2 = (2:ℤ)^(16*n) := by unfold B; rw [←pow_mul]; ring_nf
    unfold numerator overhead
    rw [mul_pow,mul_pow,←pow_mul (300000 : ℤ),←pow_mul ((5760000:ℤ)^2),←pow_mul (2:ℤ),HB]
    ring
  rwa [D,C']

end TruthMines.SixTermProgressions
