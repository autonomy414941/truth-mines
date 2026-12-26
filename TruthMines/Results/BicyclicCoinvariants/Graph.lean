module

public import TruthMines.Results.BicyclicCoinvariants.Descent
import Mathlib.Tactic.Ring

/-!
# Complete elementary divisor profile of bicyclic coinvariants
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

private def width (p j : ℕ) : ℕ := p^(j+1) - p^j

private def mass (p b t n : ℕ) : ℕ :=
  min n t + ∑ j ∈ range b, width p j * min n (t - (2*j+1))

private theorem widths (b : ℕ) : 1 + ∑ j ∈ range b, width p j = p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ← add_assoc, ih, width]
    exact Nat.add_sub_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ b))

private theorem shift (b t n k : ℕ) (h : 2*b ≤ t) :
    mass p b (t+k) n = p^b * min n k + mass p b t (n-k) := by
  have hi (j : ℕ) (hj : j ∈ range b) :
      width p j * min n (t+k-(2*j+1)) = width p j * min n k +
        width p j * min (n-k) (t-(2*j+1)) := by
    have : j < b := mem_range.mp hj
    rw [← mul_add]
    congr 1
    omega
  rw [mass, mass, sum_congr rfl hi, sum_add_distrib, ← sum_mul,
    show min n (t+k) = min n k + min (n-k) t by omega, ← widths b, add_mul, one_mul]
  ac_rfl

private theorem next_mass (b n : ℕ) :
    mass p (b+1) (b+1+(b+1)) n = p^(b+1)*min n 1 + p^b*min (n-1) 1 +
      mass p b (b+b) (n-2) := by
  have he : mass p (b+1) (b+1+(b+1)) n =
      mass p b ((b+b)+2) n + width p b * min n 1 := by
    rw [show b+1+(b+1) = b+b+2 by omega, mass, sum_range_succ,
      show b+b+2-(2*b+1)=1 by omega, ← add_assoc]
    rfl
  have hw : p^(b+1) = p^b + width p b :=
    (Nat.add_sub_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ b))).symm
  rw [he, shift b (b+b) n 2 (by omega), hw,
    show min n 2 = min n 1 + min (n-1) 1 by omega, mul_add, add_mul]
  ac_rfl

private theorem balanced_order (hp : 3 ≤ p) (H C : Mat p s) (hh : IsUnit (H^p - H)) (b n : ℕ) :
    let T := Y p s * H + (p : Mat p s) * C
    orderAt T b b n =
      p^(s * mass p b (b+b) n) * orderAt T 0 0 (n-(b+b)) := by
  dsimp only
  induction b generalizing n with
  | zero => simp [mass]
  | succ b ih =>
    rw [balanced hp H C hh b n, ih, next_mass, show n-2-(b+b)=n-(b+1+(b+1)) by omega]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    congr 2
    ring

/-- For the two directions of an arbitrary integral power-series matrix
with rationally nonsingular residual tangent pencil, compute every
truncation length of the rectangular coinvariants exactly. -/
theorem graph_order :
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (s : ℕ) (H C : Mat p s), IsUnit (H^p - H) →
    ∀ a b n : ℕ, b ≤ a →
      let T := Y p s * H + (p : Mat p s) * C
      0 < orderAt T a b n ∧
      orderAt T a b n =
        p ^ (s * (min n (a+b) + ∑ j ∈ range b, (p^(j+1) - p^j) *
          min n (a+b - (2*j+1)))) * orderAt T 0 0 (n - (a+b)) := by
  intro p hpr hp s H C hh a b n hba
  let T := Y p s * H + (p : Mat p s)*C
  constructor
  · exact size_pos (regular_at b) (omegaAt a T) n
  · change orderAt T a b n = p^(s * mass p b (a+b) n) * orderAt T 0 0 (n-(a+b))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [rectangle hp H C hh b k n, balanced_order hp H C hh b,
      show b+k+b=b+b+k by omega, shift b (b+b) n k (by omega),
      show n-k-(b+b)=n-(b+b+k) by omega, ← mul_assoc, ← pow_add]
    congr 2
    ring

end TruthMines.Results.BicyclicCoinvariants
