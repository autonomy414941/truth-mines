module

public import TruthMines.BlackwellConverse.Loss

/-!
# Integer checks for binary log losses

Start with `1 + z / 2^48` and square 48 times, rounding down to a fixed
grid at each step. This gives a lower bound on `exp z`. Cross multiplication
then suffices to check a pair of proposed losses.
-/

@[expose] public section

namespace TruthMines.BMC.Converse.Table

open Real

def scale : ℕ := 100000000000
def unit : ℕ := scale * 2^48

def approx (x : ℕ) : ℕ → ℕ
  | 0 => unit + x
  | n+1 => (approx x n)^2 / unit

theorem unit_pos : 0 < (unit : ℝ) := Nat.cast_pos.mpr (by decide)

private theorem approx_le (x n : ℕ) :
    (approx x n : ℝ) / unit ≤ exp (2^n * (x / (unit : ℝ))) := by
  induction n with
  | zero =>
    rw [approx, Nat.cast_add, add_div, div_self unit_pos.ne', pow_zero, one_mul, add_comm]
    exact add_one_le_exp _
  | succ n ih =>
    rw [approx, pow_succ (2 : ℝ), mul_comm _ (2 : ℝ), mul_assoc, two_mul, exp_add, ← sq]
    refine (div_le_div_of_nonneg_right Nat.cast_div_le unit_pos.le).trans ?_
    rw [Nat.cast_pow, div_div, ← sq, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) ih _

private theorem rescale (x d : ℕ) (n : ℕ) :
    (2:ℝ)^n * (x / ((d * 2^n : ℕ) : ℝ)) = x / (d : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_div]
  exact mul_div_cancel₀ _ (by positivity)

private theorem lower (x : ℕ) : (approx x 48 : ℝ) / unit ≤ exp (x / (scale : ℝ)) := by
  exact (approx_le x 48).trans_eq (congrArg exp (rescale x scale 48))

structure Code where
  z : ℕ
  o : ℕ

noncomputable def Code.loss (p : Code) : Loss :=
  ⟨p.z / (scale : ℝ), p.o / (scale : ℝ)⟩

def Code.check (p : Code) : Bool :=
  let a := approx p.z 48
  let b := approx p.o 48
  p.z.ble (8 * scale) && p.o.ble (8 * scale) &&
    (1 : ℕ).ble a && (1 : ℕ).ble b && ((a+b)*unit).ble (a*b)

theorem Code.valid {p : Code} (h : p.check = true) : p.loss.Valid := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hz, ho⟩, ha⟩, hb⟩, hk⟩ := h
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  refine ⟨?_, (div_le_iff₀ hs).mpr (by exact_mod_cast hz), (div_le_iff₀ hs).mpr (by exact_mod_cast ho)⟩
  let a : ℝ := approx p.z 48
  let b : ℝ := approx p.o 48
  have ha' : 0 < a := by unfold a; exact_mod_cast (show 0 < approx p.z 48 from ha)
  have hb' : 0 < b := by unfold b; exact_mod_cast (show 0 < approx p.o 48 from hb)
  have hk' : (a + b) * (unit : ℝ) ≤ a * b := by unfold a b; exact_mod_cast hk
  have hu := unit_pos
  rw [exp_neg, exp_neg]
  refine (add_le_add (inv_anti₀ (div_pos ha' hu) (lower p.z))
    (inv_anti₀ (div_pos hb' hu) (lower p.o))).trans ?_
  field_simp
  linarith

end TruthMines.BMC.Converse.Table
