module

public import TruthMines.Results.BlackwellConverse.Loss
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Integer checks for binary log losses

Start with `1 + z / 2^48` and square 48 times, rounding down to a fixed
grid at each step via `TruthMines.Core.InformationTheory.DyadicLog`. This
gives a lower bound on `exp z`. Cross multiplication then suffices to
check a pair of proposed losses.
-/

@[expose] public section

namespace TruthMines.BMC.Converse.Table

open Real
open TruthMines.Core.InformationTheory

def scale : ℕ := 100000000000
def unit : ℕ := scale * 2^48

def approx (x : ℕ) : ℕ → ℕ := DyadicLog.steps unit (unit + x)

theorem unit_pos : 0 < (unit : ℝ) := Nat.cast_pos.mpr (by decide)

private theorem lower (x : ℕ) : (approx x 48 : ℝ) / unit ≤ exp (x / (scale : ℝ)) :=
  DyadicLog.steps_add_le_exp (s := scale) (k := 48) (by decide) x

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
