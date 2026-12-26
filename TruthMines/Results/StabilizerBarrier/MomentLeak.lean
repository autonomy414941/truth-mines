module

public import TruthMines.Results.StabilizerBarrier.HighMoment
public import TruthMines.Results.StabilizerBarrier.Leakage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# From moments to a second uniform leakage estimate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {ρ ν : Type} [Fintype ρ] [Fintype ν] {l m k g : ℕ}

namespace Model

variable (M : Model (Sector ρ ν) l m) {T : Finset (Label l)} {v w : Vec (Sector ρ ν)}
    {b δ E : ℝ}

theorem moment_markov (hp : Protected M b) (he : E ≤ (b-δ)*m) (hδ : 0 < δ)
    (t : ℕ) (w : Vec (Sector ρ ν)) :
    ((δ * m)^t)^2 * outside w ≤ ‖(M.centered E ^ t) w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,outside,mul_sum]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_le_sum fun i _ => ?_)
  have ha : δ * m ≤ M.total (.inr i) - E := by linarith only [he,hp.1 i]
  have hn : 0 ≤ δ * m := by positivity
  rw [centered,diag_power,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (hn.trans ha),mul_pow _ ‖w (.inr i)‖]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ hn ha t) 2) (sq_nonneg _)

theorem high_leakage (hm : 0 < m) (hδ : 0 < δ) (hl : M.Local k g) (hp : Protected M b)
    (hv : M.Outcome T v) (hv' : energy (diag M.total) v ≤ (b-δ)*m)
    (hw : w ∈ M.frame.fixed v T) (t : ℕ) (ht : 6 * t * Real.sqrt (g * (m : ℝ)) ≤ δ * m) :
    outside w ≤ (4 ^ t : ℝ)⁻¹ * ‖w‖^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((δ * m)^t)^2)
  refine (M.moment_markov hp hv' hδ t w).trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (M.high_moment hl hv hw t) 2).trans ?_
  have he : 3 * t * Real.sqrt (g * (m : ℝ)) ≤ (δ * m) / 2 := by linarith
  have h₁ := pow_le_pow_left₀ (by positivity) he t
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg w)) 2).trans_eq ?_
  have e : ((2:ℝ)^t)^2 = 4^t := by rw [← pow_mul,Nat.mul_comm t 2,pow_mul]; norm_num
  rw [mul_pow _ ‖w‖,div_pow,div_pow,e,div_eq_mul_inv,mul_assoc]

end Model

end TruthMines.Results.StabilizerBarrier
