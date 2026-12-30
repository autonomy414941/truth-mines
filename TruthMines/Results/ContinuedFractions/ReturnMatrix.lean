module

public import TruthMines.Results.ContinuedFractions.Tails
public import TruthMines.Results.ContinuedFractions.Window
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The matrix between repeated blocks

Let Mᵢ be the matrix of the first i letters, and write α for the
continued fraction. The return matrix V = Mⱼ adj(Mᵢ) maps the slope
α nearly to itself when the tails at i and j agree for a long time.
In the basis (1,α), (0,1), its lower left entry is the difference
of the tails multiplied by two convergent errors.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Matrix MahlerPeriods Core.Combinatorics.Words

def ret (d : ℕ → ℤ) (i j : ℕ) := word d 0 j * (word d 0 i).adjugate

def Q (d : ℕ → ℤ) (i : ℕ) := (word d 0 i 0 0 : ℝ)

def gap (d : ℕ → ℤ) (α : ℝ) (i : ℕ) :=
  (word d 0 i 1 1 : ℝ) - α * word d 0 i 0 1

variable {b i j n : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ}

theorem Q_eq (d : ℕ → ℤ) (i : ℕ) : Q d i = (q d 0 i : ℝ) := by
  simp [Q, q, product]

theorem ret_left (d : ℕ → ℤ) (i j : ℕ) (r : Fin 2) :
    (ret d i j r 0 : ℝ) = (word d 0 j r 0 : ℝ)*word d 0 i 1 1 -
      (word d 0 j r 1 : ℝ)*word d 0 i 1 0 := by
  simp [ret, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

theorem ret_right (d : ℕ → ℤ) (i j : ℕ) (r : Fin 2) :
    (ret d i j r 1 : ℝ) = (word d 0 j r 1 : ℝ)*word d 0 i 0 0 -
      (word d 0 j r 0 : ℝ)*word d 0 i 0 1 := by
  simp [ret, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

namespace Alphabet

variable (hd : Alphabet d b)
include hd

theorem Q_one (i : ℕ) : 1 ≤ Q d i := by
  rw [Q]
  exact_mod_cast hd.one_le 0 i

theorem Q_pos (i : ℕ) : 0 < Q d i := zero_lt_one.trans_le ((TruthMines.ContinuedFractions.Alphabet.Q_one hd) i)

theorem Q_mono (h : i ≤ j) : Q d i ≤ Q d j := by
  unfold Q
  exact_mod_cast hd.mono 0 h

theorem Q_large (h : window n ≤ i) : scale 1 n ≤ Q d i := by
  apply (two.step_ge n).trans
  apply le_trans _ ((TruthMines.ContinuedFractions.Alphabet.Q_mono hd) h)
  rw [Q_eq]
  have h' := (le_self_pow₀ (zoom_ge n) (by decide : 2 ≠ 0)).trans ((TruthMines.ContinuedFractions.Alphabet.zoom_sq hd) 0 n)
  unfold zoom at h'
  exact_mod_cast h'

theorem Q_entry (i : ℕ) (r s : Fin 2) : |(word d 0 i r s : ℝ)| ≤ Q d i := by
  rw [abs_of_nonneg (by exact_mod_cast hd.nonneg ..), Q]
  exact_mod_cast hd.entry_le ..

theorem ret_trace (h : i ≤ j) : (ret d i j).trace ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ret, word_add, Matrix.trace_mul_comm, ← mul_assoc, adjugate_mul,
    smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, word_det]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) ((hd.pos ..).trans_le (hd.le_trace ..)).ne'

theorem adj_entry (i : ℕ) (u s : Fin 2) :
    |((word d 0 i).adjugate u s : ℝ)| ≤ Q d i := by
  rw [adjugate_fin_two]
  fin_cases u <;> fin_cases s <;> simp <;> exact TruthMines.ContinuedFractions.Alphabet.Q_entry hd ..

theorem ret_size (i j : ℕ) (r s : Fin 2) :
    |(ret d i j r s : ℝ)| ≤ 2 * Q d j * Q d i := by
  rw [ret, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, Int.cast_mul,
    two_mul, add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (TruthMines.ContinuedFractions.Alphabet.Q_entry hd ..) (TruthMines.ContinuedFractions.Alphabet.adj_entry hd ..) (abs_nonneg _) (TruthMines.ContinuedFractions.Alphabet.Q_pos hd ..).le)
    (mul_le_mul (TruthMines.ContinuedFractions.Alphabet.Q_entry hd ..) (TruthMines.ContinuedFractions.Alphabet.adj_entry hd ..) (abs_nonneg _) (TruthMines.ContinuedFractions.Alphabet.Q_pos hd ..).le)

end Alphabet

namespace Expansion

variable (hx : Expansion d x)
include hx

theorem gap_eq (i : ℕ) :
    x 0 * word d 0 i 0 0 - word d 0 i 1 0 = gap d (x 0) i * x i := by
  have he := hx.transfer 0 i
  rw [zero_add] at he
  unfold gap
  linear_combination he

theorem gap_bound (hd : Alphabet d b) (i : ℕ) : |gap d (x 0) i| ≤ (Q d i)⁻¹ := by
  rw [Q_eq, gap, abs_sub_comm]
  exact (hx.errors hd 0 i).2

theorem ret_error (i j : ℕ) :
    (ret d i j 1 0 : ℝ) - x 0 * ret d i j 0 0 +
      x 0 * ((ret d i j 1 1 : ℝ) - x 0 * ret d i j 0 1) =
      gap d (x 0) i * gap d (x 0) j * (x i - x j) := by
  simp only [ret_left, ret_right]
  have hi := (TruthMines.ContinuedFractions.Expansion.gap_eq hx) i
  have hj := (TruthMines.ContinuedFractions.Expansion.gap_eq hx) j
  unfold gap at *
  linear_combination ((word d 0 j 1 1 : ℝ)-x 0*word d 0 j 0 1)*hi -
    ((word d 0 i 1 1 : ℝ)-x 0*word d 0 i 0 1)*hj

end Expansion
end TruthMines.ContinuedFractions
