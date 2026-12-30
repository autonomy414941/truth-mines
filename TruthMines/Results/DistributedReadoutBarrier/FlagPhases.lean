module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Interlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Phases at the even and odd subdivisions of a semicircle. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Interlace

variable {β : Type} [Fintype β] [DecidableEq β]


variable {q j : ℕ}

@[expose] public def step (q : ℕ) : ℂ :=
  Complex.exp ((Real.pi / (2*q) : ℝ) * Complex.I)

@[expose] public def oddPhase (q i : ℕ) : ℂ :=
  if i = 0 then -1 else if i ≤ q then - (step q)^(2*i-1) else 1

@[expose] public def evenPhase (q i : ℕ) : ℂ := - (step q)^(2*i)

public theorem chord_bound (q : ℕ) : chord q ≤ Real.pi / (2*q) := by
  unfold chord
  rw [mul_comm _ Complex.I]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Real.pi / (2*q))
  rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hb

public theorem chord_pos (q : ℕ) : 0 ≤ chord q := norm_nonneg _

public theorem step_norm (q : ℕ) : ‖step q‖ = 1 := by
  rw [step,mul_comm,Complex.norm_exp_I_mul_ofReal]

public theorem odd_norm (q i : ℕ) : ‖oddPhase q i‖ = 1 := by
  unfold oddPhase
  split_ifs <;> simp [norm_pow, step_norm]

public theorem even_norm (q i : ℕ) : ‖evenPhase q i‖ = 1 := by
  simp [evenPhase,norm_pow,step_norm]

public theorem odd_begin (q : ℕ) : oddPhase q 0 = -1 := by simp [oddPhase]
public theorem even_begin (q : ℕ) : evenPhase q 0 = -1 := by simp [evenPhase]
public theorem odd_end (q : ℕ) : oddPhase q (q+1) = 1 := by simp [oddPhase]

public theorem even_end (hq : 0 < q) : evenPhase q q = 1 := by
  rw [evenPhase,step,← Complex.exp_nat_mul]
  have he : (↑(2*q : ℕ) : ℂ) * ((↑(Real.pi/(2*q) : ℝ):ℂ)*Complex.I) = ↑Real.pi*Complex.I := by
    push_cast
    field_simp
    exact div_self (by exact_mod_cast hq.ne')
  rw [he, Complex.exp_pi_mul_I, neg_neg]

public theorem chord_left (hj : j < q) :
    ‖oddPhase q (j+1) - evenPhase q j‖ = chord q := by
  have he : oddPhase q (j+1) - evenPhase q j = - (step q)^(2*j) * (step q - 1) := by
    rw [oddPhase,ite_eq_right (by omega),ite_eq_left (by omega),evenPhase,
      show 2*(j+1)-1 = 2*j+1 by omega,pow_succ]
    ring
  rw [he,norm_mul,norm_neg,norm_pow,step_norm,one_pow,one_mul]
  rfl

public theorem chord_right (hj : j < q) :
    ‖oddPhase q (j+1) - evenPhase q (j+1)‖ = chord q := by
  have he : oddPhase q (j+1) - evenPhase q (j+1) = (step q)^(2*j+1) * (step q - 1) := by
    rw [oddPhase,ite_eq_right (by omega),ite_eq_left (by omega),evenPhase,
      show 2*(j+1)-1 = 2*j+1 by omega,show 2*(j+1) = 2*j+1+1 by omega, pow_succ _ (2*j+1)]
    ring
  rw [he,norm_mul,norm_pow,step_norm,one_pow,one_mul]
  rfl

end Interlace

end
end TruthMines.Results.DistributedReadoutBarrier
