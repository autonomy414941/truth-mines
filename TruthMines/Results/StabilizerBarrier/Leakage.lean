module

public import TruthMines.Results.StabilizerBarrier.Tilt
public import TruthMines.Results.StabilizerBarrier.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform leakage outside a protected sector
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {ρ ν : Type} [Fintype ρ] [Fintype ν] {l m k g : ℕ}

def outside (w : Vec (Sector ρ ν)) : ℝ := ∑ i : ν, ‖w (.inr i)‖^2

theorem outside_nonneg (w : Vec (Sector ρ ν)) : 0 ≤ outside w :=
  sum_nonneg fun _ _ => sq_nonneg _

namespace Model

variable (M : Model (Sector ρ ν) l m) {T : Finset (Label l)} {v w : Vec (Sector ρ ν)}
    {b δ : ℝ}

theorem markov (hp : Protected M b) (w : Vec (Sector ρ ν)) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (b * m * t) * outside w ≤ M.moment w t := by
  rw [moment,Fintype.sum_sum_type,outside,mul_sum]
  refine le_add_of_nonneg_of_le (sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le
    (sq_nonneg _)) (sum_le_sum fun i _ => ?_)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [mul_comm _ t]
  exact mul_le_mul_of_nonneg_left (hp.1 i) ht

theorem leakage (hk : 0 < k) (hg : 0 < g) (hδ : 0 < δ)
    (hl : M.Local k g) (hp : Protected M b) (hv : M.Outcome T v)
    (hv' : energy (diag M.total) v ≤ (b-δ)*m) (hw : w ∈ M.frame.fixed v T) :
    outside w ≤ Real.exp (-(δ^2 * m / (128 * g * Real.sqrt (2 * k)))) * ‖w‖^2 := by
  let r := Real.sqrt (2 * k)
  have hr : 0 < r := by unfold r; positivity
  let t := δ / (64 * g * r)
  have ht : 0 < t := by unfold t; positivity
  let c := (b - δ/2) * m
  have hb (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      energy (diag M.total) (M.tilt (s/2) w) ≤ c * ‖M.tilt (s/2) w‖^2 := by
    refine (M.tilted_energy hl hv hw (div_nonneg hs.1 (by norm_num : (0:ℝ) ≤ 2))).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hd := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * g * r)).mp hs.2
    have he : 2 * (s/2) * g * r ≤ δ/2 := by linarith only [hd,hδ]
    unfold c
    change energy (diag M.total) v + m * (2 * (s/2) * g * r) ≤ _
    linarith only [hv',mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]
  have h := (M.markov hp w ht.le).trans (M.moment_estimate w c ht.le hb)
  have hh : c * t - b * m * t = -(δ^2 * m / (128 * g * Real.sqrt (2 * k))) := by
    unfold c t r
    ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos (b * m * t))
  rw [← hh,← mul_assoc,← Real.exp_add,add_sub_cancel]
  exact h

end Model

end TruthMines.Results.StabilizerBarrier
