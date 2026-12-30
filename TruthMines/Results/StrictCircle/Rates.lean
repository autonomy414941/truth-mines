module

public import TruthMines.Core.Combinatorics.PentagonKernel
public import TruthMines.Results.StrictCircle.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In logarithms the linear terms in the two tilted rates cancel.
Taking a sufficiently high root of 1/β makes the loss smaller than
the saving on the set of occupied output words. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel TruthMines.Results.FractionalSpectrum Real
namespace TruthMines.Results.StrictCircle

variable {n m k : ℕ} {u r c : ℝ} {I : Type} [Fintype I] [Nonempty I]

private theorem root {d : ℝ} (hd : 0 < d) :
    ∃ (m : ℕ) (u : ℝ), 1 ≤ u ∧ u ≤ 2*beta ∧ u^m = 1/beta ∧ 8*m*(u-1)^2 ≤ d := by
  obtain ⟨m,hm⟩ := exists_nat_gt (100+8/d)
  have he : (100 : ℝ) < m := by linarith [div_pos (by norm_num : (0:ℝ) < 8) hd]
  have hp : (0 : ℝ) < m := by linarith
  have hn := (Nat.cast_pos.mp hp).ne'
  let u := (1/beta) ^ (m : ℝ)⁻¹
  have hD : 1 ≤ 1/beta := (le_div_iff₀ beta_pos).mpr (by linarith [beta_ub])
  have hu : 1 ≤ u := Real.one_le_rpow hD (by positivity)
  have hu' : u^m = 1/beta := Real.rpow_inv_natCast_pow (by linarith) hn
  have h₁ := one_add_mul_le_pow (show -2 ≤ u-1 by linarith) m
  rw [show 1+(u-1) = u by ring, hu'] at h₁
  have q : 1/beta ≤ 2 := (div_le_iff₀ beta_pos).mpr (by linarith [beta_lb])
  have p : m * (u-1) ≤ 1 := by linarith
  have s : 8/d < (m:ℝ) := by linarith
  rw [div_lt_iff₀ hd] at s
  refine ⟨m,u,hu,by nlinarith [beta_lb],hu',?_⟩
  apply (mul_le_mul_iff_right₀ hp).mp
  have e := pow_le_pow_left₀ (mul_nonneg hp.le (sub_nonneg.mpr hu)) p 2
  linarith

private theorem tilted (h : 1 ≤ u) :
    log (rowWeight (beta*u)) + log (rowWeight (beta/u)) - 2*log (rowWeight beta) ≤ (u-1)^2 := by
  have p : 0 < u := by linarith
  have q := beta_pos
  have e : rowWeight (beta*u)*rowWeight (beta/u) = (rowWeight beta)^2 + (2*beta/u)*(u-1)^2 := by
    unfold rowWeight
    field_simp
    ring
  have a : 2*beta/u ≤ (rowWeight beta)^2 := by
    refine le_trans (div_le_self (by linarith) h) ?_
    unfold rowWeight
    nlinarith
  have t := rowWeight_pos q.le
  have s := rowWeight_pos (mul_pos q p).le
  have w := rowWeight_pos (div_pos q p).le
  have g : rowWeight (beta*u)*rowWeight (beta/u)/rowWeight beta ^ 2 ≤ 1+(u-1)^2 := by
    rw [div_le_iff₀ (by positivity),e]
    linarith [mul_le_mul_of_nonneg_right a (sq_nonneg (u-1))]
  have b := log_le_log (by positivity) g
  rw [log_div (by positivity) (by positivity),log_mul s.ne' w.ne',log_pow] at b
  push_cast at b
  linarith [log_le_sub_one_of_pos (show 0 < 1+(u-1)^2 by positivity)]

namespace Block

variable (B : Block I n)

theorem log_outputs (h : Tuning k r c) :
    log #B.outputs - n * log 5 ≤ - (log (1+c)/(4*k)) * n := by
  have p := mass_pos B.outputs_pos
  have a := h.pos
  have t := log_le_log (by positivity) (B.outputs_bound h)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, mass,
    card_word, Fintype.card_fin,log_one] at t
  push_cast at t
  have e : (0:ℝ) < #B.outputs := Nat.cast_pos.mpr (card_pos.mpr B.outputs_pos)
  rw [log_div e.ne' (by positivity),log_pow] at t
  have l : (0:ℝ) < k := Nat.cast_pos.mpr h.length
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div]
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem log_X (a : 1 ≤ u) (b : u ≤ 2*beta) :
    log (total (B.Xtilt u)) ≤ log (Fintype.card I) + n*log (rowWeight (beta*u)) := by
  have p := zero_lt_one.trans_le a
  have t := log_le_log (B.X_pos p) (B.X_upper a (by linarith [beta_ub]))
  have q := rowWeight_pos (mul_pos beta_pos p).le
  rwa [log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (by positivity),log_pow] at t

theorem log_Y (a : 1 ≤ u) (b : u ≤ 2*beta) :
    log (total (B.K (beta/u))) ≤ log (Fintype.card I) + n*log (rowWeight (beta/u)) := by
  have p := zero_lt_one.trans_le a
  have e := div_pos beta_pos p
  have t := log_le_log (B.K_pos e.le) (B.K_upper ((le_div_iff₀ p).mpr (by linarith))
    (div_le_self beta_pos.le a))
  have q := rowWeight_pos e.le
  rwa [log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (by positivity),log_pow] at t

theorem log_T :
    2*log (Fintype.card I) + n*(log (rowWeight beta) - log 5) ≤ log (total (B.K beta)) := by
  have q := rowWeight_pos beta_pos.le
  have p : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have t := log_le_log (by positivity) B.K_lower
  rw [log_mul p.ne' (by positivity),log_mul p.ne' (by positivity),log_pow,
    log_div q.ne' (by norm_num)] at t
  linarith

theorem log_Z :
    4*log (total B.Z) ≤ 3*log (Fintype.card I) + log #B.outputs + 4*(n*log (rowWeight beta)) := by
  have e : (0:ℝ) < #B.outputs := Nat.cast_pos.mpr (card_pos.mpr B.outputs_pos)
  have q := rowWeight_pos beta_pos.le
  have p : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have t := log_le_log (pow_pos B.Z_pos 4) B.Z_upper
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_mul e.ne' (by positivity),
    log_pow,log_pow] at t
  push_cast at t
  linarith

theorem rate (a : 1 ≤ u) (b : u ≤ 2*beta) (e : u^m = 1/beta) :
    (8*(m:ℝ)+5) * (log (Fintype.card I) - n*log 5) ≤
      n*(4*m*(u-1)^2) + (log #B.outputs - n*log 5) := by
  have p := B.balance (zero_lt_one.trans_le a) e
  have q := mul_le_mul_of_nonneg_left B.log_T (show 0 ≤ 2*(m:ℝ)+1 by positivity)
  have x := mul_le_mul_of_nonneg_left (add_le_add (B.log_X a b) (B.log_Y a b)) (Nat.cast_nonneg m)
  have t := mul_le_mul_of_nonneg_left (tilted a) (show (0:ℝ) ≤ m*(n:ℝ) by positivity)
  linarith only [p,q,x,t,B.log_Z]

end Block

/-- The gap is uniform over the length, input tags, site map and offsets. -/
theorem block_bound :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (I : Type) [Fintype I] (n : ℕ) (_ : Block I n),
      (Fintype.card I : ℝ) ≤ (5*ρ)^n := by
  obtain ⟨k,r,c,h⟩ := tuning
  let d := log (1+c)/(4*k)
  have hc := h.pos
  have hk := h.length
  have hd : 0 < d := div_pos (log_pos (by linarith)) (by positivity)
  obtain ⟨m,u,a,b,e,s⟩ := root hd
  let l := d/(2*(8*(m:ℝ)+5))
  have hl : 0 < l := by unfold l; positivity
  refine ⟨exp (-l),exp_pos _,exp_lt_one_iff.mpr (by linarith),?_⟩
  intro J _ j B
  by_cases hj : Nonempty J
  · have p : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
    rw [← log_le_log_iff p (by positivity),log_pow,log_mul (by norm_num)
      (exp_pos _).ne',log_exp]
    have w : log #B.outputs - j * log 5 ≤ -d * j := B.log_outputs h
    have q := B.rate a b e
    have t : l * (2*(8*(m:ℝ)+5)) = d := div_mul_cancel₀ _ (by positivity)
    apply (mul_le_mul_iff_right₀ (show 0 < 8*(m:ℝ)+5 by positivity)).mp
    linarith only [q,w,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg j),
      congrArg (fun z => z * (j:ℝ)) t]
  · have : IsEmpty J := not_nonempty_iff.mp hj
    rw [Fintype.card_eq_zero,Nat.cast_zero]
    positivity

end TruthMines.Results.StrictCircle
