module

public import TruthMines.PermutationArrays.FractionSlopes
public import TruthMines.PermutationArrays.InsertionBound
import Mathlib.Tactic.Linarith

/-!
# Permutation arrays of length one more than a prime

The interval length k is the integer square root of p less twice
the integer fourth root and a constant. Use as many whole intervals
as fit. Their number is bounded by the supply of separating slopes.
-/

@[expose] public section

namespace TruthMines.PermutationArrays

variable {p s z k : ℕ}

/-- The chosen interval length on the prime alphabet. -/
def primeWidth (p : ℕ) := p.sqrt - 2 * (p.sqrt.sqrt + 3)

private lemma enough_slopes (hz : 9 ≤ z) (lo : z ^ 2 ≤ s) (hi : s < (z + 1) ^ 2)
    (w : k + 2 * (z + 3) = s) : (s + 1) ^ 2 ≤ (z + 3) ^ 2 * k := by
  have gap : s + (4 * z + 9) ≤ (z + 3) ^ 2 := by nlinarith
  have spare : (z + 3) ^ 2 * (2 * (z + 3)) + 1 ≤ (4 * z + 7) * z ^ 2 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hz
    nlinarith only [Nat.zero_le u, Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 3)]
  nlinarith only [Nat.mul_le_mul_right s gap, Nat.mul_le_mul_left (4 * z + 7) lo, spare,
    congrArg (fun a => (z + 3) ^ 2 * a) w]

private lemma width_bounds (large : 6561 ≤ p) :
    2 * (p.sqrt.sqrt + 3) < primeWidth p ∧ 2 ≤ primeWidth p ∧
    primeWidth p + 2 * (p.sqrt.sqrt + 3) = p.sqrt := by
  have hs : 81 ≤ p.sqrt := Nat.le_sqrt'.mpr large
  have hz : 9 ≤ p.sqrt.sqrt := Nat.le_sqrt'.mpr hs
  have := Nat.sqrt_le' p.sqrt
  have : 4 * (p.sqrt.sqrt + 3) < p.sqrt := by nlinarith
  unfold primeWidth
  omega

/-- An explicit finite bound, retaining the spare block and all full intervals. -/
theorem prime_successor_array (hp : p.Prime) (large : 6561 ≤ p) :
    HasParallelInsertion p 1 (p / primeWidth p * primeWidth p ^ 2) ∧
      HasArray (p + 1) (p / primeWidth p * primeWidth p ^ 2 + p) := by
  let s := p.sqrt
  let z := s.sqrt
  let D := 2 * (z + 3)
  let k := primeWidth p
  obtain ⟨hD, hk, w⟩ : D < k ∧ 2 ≤ k ∧ k + D = s := width_bounds large
  have hs : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hz : 9 ≤ z := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr large)
  have enough := enough_slopes hz (Nat.sqrt_le' s) (Nat.lt_succ_sqrt' s) w
  have count : p / k < (z + 3) ^ 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    ((Nat.lt_succ_sqrt' p).trans_le enough)
  apply fraction_array hp hD.le hk (Nat.div_mul_le_self p k)
  · rw [← w] at hs
    nlinarith [Nat.mul_lt_mul_of_pos_left hD (show 0 < k+D by omega)]
  · rw [← w] at hs
    nlinarith
  · have := coprimeGrid_lower D
    unfold D at this
    nlinarith only [count, this]

/-- For every sufficiently large prime p, the leading coefficient of the
lower bound on M(p+1,p) is 1, with explicit error at most 2p^(5/4) + 7p. -/
theorem prime_successor_bound (hp : p.Prime) (large : 6561 ≤ p) :
    ∃ m : ℕ, HasParallelInsertion p 1 m ∧ HasArray (p + 1) (m + p) ∧
      (p : ℝ) * (√(p : ℝ) - 2 * √(√(p : ℝ)) - 7) ≤ (m : ℝ) + p ∧ (m : ℝ) ≤ p * √(p : ℝ) := by
  obtain ⟨scheme, array⟩ := prime_successor_array hp large
  refine ⟨_, scheme, array, ?_, scheme.sqrt_bound le_rfl⟩
  let k := primeWidth p
  obtain ⟨_, hk, w⟩ := width_bounds large
  have real_width : √(p : ℝ) - 2 * √(√(p : ℝ)) - 7 ≤ k := by
    have wz : (k : ℝ) + 2 * ((p.sqrt.sqrt : ℝ) + 3) = (p.sqrt : ℝ) := by exact_mod_cast w
    have fourth := (Real.nat_sqrt_le_real_sqrt (a := p.sqrt)).trans
      (Real.sqrt_le_sqrt Real.nat_sqrt_le_real_sqrt)
    linarith [Real.real_sqrt_le_nat_sqrt_succ (a := p)]
  refine (mul_le_mul_of_nonneg_left real_width (Nat.cast_nonneg p)).trans ?_
  have sq : k ^ 2 ≤ p := (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans (Nat.sqrt_le' p)
  have h : p * k ≤ p / k * k ^ 2 + p := by
    have top := Nat.lt_mul_div_succ p (show 0 < k from lt_of_lt_of_le (by decide) hk)
    nlinarith only [Nat.mul_le_mul_right k top.le, sq]
  exact_mod_cast h

end TruthMines.PermutationArrays
