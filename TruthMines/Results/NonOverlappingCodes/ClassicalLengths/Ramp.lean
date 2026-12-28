/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Surplus
public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Reserve

/-!
# An increasing lower bound on the deficit

If the right mass runs low, keep a bonus d/100 from the residual
mass two steps back. This pays for increasing the deficit by d/1024
per step up to a total of 8d, even using just sixteen coefficients.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

private def ramp (r : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  (min (j-(r+3)) 8192 : ℕ)*d/1024

private lemma ramp_bounds (hd : 0 ≤ d) (r j : ℕ) :
    0 ≤ ramp r d j ∧ ramp r d j ≤ 8*d := by
  unfold ramp
  refine ⟨by positivity,?_⟩
  have hm : ((min (j-(r+3)) 8192:ℕ):ℝ) ≤ 8192 := by exact_mod_cast min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_right hm hd]

private lemma weighted_geo (x a : ℝ) (m : ℕ) :
    ∑ i ∈ Icc 1 m, (1/2:ℝ)^i*(x-i*a) = x-2*a-(1/2:ℝ)^m*(x-(m+2:ℝ)*a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega),ih,pow_succ]
    push_cast
    ring

namespace Close

variable (p : Close k n r A B W d t)
include p

private lemma ramp_sum (j : ℕ) :
    ramp r d j ≤ d/400 + ∑ i ∈ Icc 1 16, A i * ramp r d (j-i) := by
  have h1 : ∑ i ∈ Icc (1:ℕ) 16, (1/2:ℝ)^i * (ramp r d j-i*(d/1024)) ≤
      ∑ i ∈ Icc 1 16, A i * ramp r d (j-i) := by
    refine sum_le_sum fun i hi => ?_
    have := mem_Icc.mp hi
    have := p.r_big
    rw [p.a _ (by omega) (by omega)]
    have hl : ramp r d j - i*(d/1024) ≤ ramp r d (j-i) := by
      have hh : ((min (j-(r+3)) 8192:ℕ):ℝ) ≤ (min (j-i-(r+3)) 8192:ℕ) + (i:ℝ) := by
        exact_mod_cast (show min (j-(r+3)) 8192 ≤ min (j-i-(r+3)) 8192+i by omega)
      unfold ramp
      linarith only [mul_le_mul_of_nonneg_right hh p.pos.le]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) p.t_lo i)
        (ramp_bounds p.pos.le _ _).1)
  rw [weighted_geo] at h1
  norm_num at h1
  linarith only [h1,(ramp_bounds p.pos.le r j).2,p.pos]

private lemma ramp_gap (hy : rest B (n/2) < 1/20) (hj : r+2 ≤ j) (hu : j ≤ 2*r+20000) :
    rest A j + ramp r d j ≤ ceiling k d-W j := by
  have hn := p.many
  have hr := p.r_big
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j ≤ r+3
    · have he : ramp r d j = 0 := by simp [ramp,Nat.sub_eq_zero_of_le h]
      rw [he]
      linarith only [p.surplus hj (by omega),p.pos]
    have hgap (i : ℕ) (hi : r+2 ≤ i) (hij : i < j) :
        rest A i + ramp r d i ≤ ceiling k d-W i :=
      ih i hij hi (by omega)
    have hbase (i : ℕ) (hi : 1 ≤ i) (hij : i < j) :
        ramp r d i ≤ ceiling k d-W i := by
      rcases lt_or_ge i (r+2) with hlt | hge
      · have he : ramp r d i = 0 := by simp [ramp,Nat.sub_eq_zero_of_le (by omega : i ≤ r+3)]
        rw [he]
        exact sub_nonneg.mpr (p.start p.target hi hlt)
      exact (le_add_of_nonneg_left (p.f.rem_nonneg (i := i) (by omega))).trans (hgap i hge hij)
    have hw (i : ℕ) (hi : 1 ≤ i) (hij : i < j) : W i ≤ ceiling k d :=
      sub_nonneg.mp ((ramp_bounds p.pos.le r i).1.trans (hbase i hi hij))
    apply gaps p.w (by omega) (by omega)
    · let G (i : ℕ) := ramp r d (j-i) + if i=2 then d/100 else 0
      have hs : ∑ i ∈ Icc 1 16, A i * G i =
          (∑ i ∈ Icc 1 16, A i * ramp r d (j-i)) + t^2*(d/100) := by
        unfold G
        simp_rw [mul_add,mul_ite,mul_zero]
        rw [sum_add_distrib,sum_ite_eq' _ 2]
        simp [p.a2]
      refine le_trans ?_ (p.propagate_left (by omega) hw (m := 16) (by decide)
        (by omega) G ?_ ?_)
      · rw [hs]
        have ht : 1/4 ≤ t^2 := by nlinarith [p.t_lo]
        linarith only [p.ramp_sum j,mul_le_mul_of_nonneg_right ht p.pos.le]
      · simpa [G] using hgap (j-1) (by omega) (by omega)
      · intro i hi hu'
        by_cases hi2 : i = 2
        · subst i
          simp only [G,ite_true]
          linarith only [hgap (j-2) (by omega) (by omega),
            p.reserve hy (i := j-2) (by omega)]
        simpa [G,hi2] using hbase (j-i) (by omega) (by omega)
    · have hb := p.y_early (i := j-1) (by omega) (by omega)
      refine le_trans ?_ (p.b_safe (by omega) (by omega) (by linarith only [hb]) hw)
      linarith only [p.x_cap (i := j) (by omega),p.tiny,(ramp_bounds p.pos.le r j).2]

lemma bonus (hy : rest B (n/2) < 1/20) (hj : r+10000 ≤ j) (hu : j ≤ 2*r+20000) :
    rest A j + 8*d ≤ ceiling k d-W j := by
  have he : ramp r d j = 8*d := by
    unfold ramp
    rw [min_eq_right (by omega)]
    norm_num
    ring
  rw [← he]
  exact p.ramp_gap hy (by omega) hu

end Close

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
