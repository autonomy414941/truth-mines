module

public import TruthMines.Results.PadicDynamics.Statement
public import TruthMines.Results.PadicDynamics.Inverse

/-!
# The shortcut Collatz map and its inverse parity map

The multiplier on odd input may be any odd integer. With multiplier
3 this is exactly x/2 on even x and (3x+1)/2 on odd x.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.Combinatorics.Words Filter BetaExpansions PadicInt

theorem shortcut_apply {m : ℤ} (hm : Odd m) (x : ℤ_[2]) :
    ((shortcut m hm).step x : ℚ_[2]) =
      if toZMod x = 0 then (x : ℚ_[2]) / 2 else (m * (x : ℚ_[2]) + 1) / 2 := by
  have he := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) ((shortcut m hm).eq_step x)
  simp only [PadicInt.coe_mul,PadicInt.coe_add,PadicInt.coe_intCast,
    Nat.cast_ofNat] at he
  split <;> rename_i hh <;> simp only [shortcut,hh,↓reduceIte,Int.cast_one,
    Int.cast_zero,one_mul,add_zero] at he <;> rw [eq_div_iff (by norm_num),mul_comm] <;> exact he

/-- Every 2-adic algebraic start with nonperiodic Collatz parity sequence
has p(n)/n → ∞ for its number of distinct length-n parity blocks. -/
theorem collatz_complexity {x : ℤ_[2]} (ha : IsAlgebraic ℚ (x : ℚ_[2]))
    (hn : ¬ HasPeriodicTail (collatz.symbols x)) :
    Tendsto (fun n : ℕ => (words (collatz.symbols x) n : ℝ) / n) atTop atTop :=
  collatz.complexity ha hn

/-- Transcendence of Φ for every nonperiodic automatic binary word,
with arbitrary base of automaticity. -/
theorem collatz_automatic {e : ℕ → ZMod 2} {q : ℕ} (hq : 1 < q)
    (ha : IsAutomatic q (ResidueMap.digits e)) (hn : ¬ HasPeriodicTail (ResidueMap.digits e)) :
    Transcendental ℚ (collatz.inverse e 0 : ℚ_[2]) :=
  collatz.transcendental e hn (fun h => not_automatic_of_growth hq h ha)

end TruthMines.PadicDynamics
