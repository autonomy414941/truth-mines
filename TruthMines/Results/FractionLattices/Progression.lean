module

public import TruthMines.Results.FractionLattices.Cycles
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! A fifth-power construction on a full subprogression of the
Codenotti–Gerace–Resta and Donahue families. -/

@[expose] public noncomputable section

open SimpleGraph TruthMines.Core.Combinatorics
namespace TruthMines.Results.FractionLattices

private theorem fifth_count (j : ℕ) :
    count (16*j + 20) 2 1 5 =
      (j+1) * (32*j+41)^4 +
      4 * ((2*j+2) * (32*j+41)^3 + 4 * ((4*j+5) * (32*j+41)^2)) := by
  have he : width (16*j+20) 2 1 = 32*j+41 := by unfold width; ring
  rw [count, count, count, he]
  norm_num only [Nat.reducePow]
  rw [show (16*j+20) / 16 = j+1 by omega, show (16*j+20) % 16 = 4 by omega,
    show (16*j+20) / 8 = 2*j+2 by omega, show (16*j+20) % 8 = 4 by omega,
    show (16*j+20) / 4 = 4*j+5 by omega, show (16*j+20) % 4 = 0 by omega, zero_mul,
    add_zero]

private theorem fifth (j : ℕ) :
    (128*j+163)^5 < 8^5 * count (16*j+20) 2 1 5 := by
  rw [fifth_count]
  ring_nf
  omega

/-- On C₄₁, C₇₃, C₁₀₅, ... the deficit is strictly less than 1/8. -/
theorem progression_proof (j : ℕ) :
    ((32*j+41 : ℕ) : ℝ) / 2 - 1/8 < shannonCapacity (cycleGraph (32*j+41)) := by
  have h := cycle_capacity (t := 16*j+20) (by omega) (by decide : 0 < 5)
    (by decide : 0 < 8) (fifth j)
  rw [show 2*(16*j+20)+1 = 32*j+41 by omega] at h
  convert h using 1
  push_cast
  ring

/-- The earlier sixteenth-power lower bound lies below the threshold
used in `progression`, even if the negative term is omitted. -/
theorem comparison_proof (j M : ℕ)
    (hM : 16*M + (32*j+41) + 8 = (32*j+41)^2) :
    8^16 * ((M^4 + 6*M^2 + 14) * (32*j+41)^8) < (128*j+163)^16 := by
  have hm : M = 64*j^2 + 162*j + 102 := by
    ring_nf at hM
    omega
  have hs : 16 * (M^4 + 6*M^2 + 14) < (2*M+1)^4 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 4 ≤ M by omega)
    rw [hr]
    ring_nf
    omega
  have ht : 8^4 * (2*M+1) * (32*j+41)^2 < 2 * (128*j+163)^4 := by
    rw [hm]
    ring_nf
    omega
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (16 : ℕ) by decide)
  calc
    _ = 16 * (M^4 + 6*M^2 + 14) * (8^16 * (32*j+41)^8) := by ring
    _ < (2*M+1)^4 * (8^16 * (32*j+41)^8) := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = (8^4 * (2*M+1) * (32*j+41)^2)^4 := by ring
    _ < (2 * (128*j+163)^4)^4 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring

end TruthMines.Results.FractionLattices
