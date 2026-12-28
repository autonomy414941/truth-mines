/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Early

/-!
# Residual mass and one-step bounds

After a long initial run, the remaining mass on the left is
small. This also limits how fast the right side can grow.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

lemma rest_unit (ha : ∀ i, 0 ≤ A i) (j : ℕ) : rest A j ≤ 1 :=
  (rest_anti ha (Nat.zero_le j)).trans (rest_zero A).le

lemma rest_drop (hij : i ≤ j) (hb : ∀ u, i < u → u ≤ j → A u ≤ M) :
    rest A i - rest A j ≤ ((j-i:ℕ):ℝ)*M := by
  rw [rest_diff A hij]
  calc
    _ ≤ ∑ _u ∈ Icc (i+1) j, M := sum_le_sum fun u hu =>
      hb u (mem_Icc.mp hu).1 (mem_Icc.mp hu).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_add_right]

/-- First departure after at least fifteen left assignments. -/
structure Long (k n r : ℕ) (A B W : ℕ → ℝ) (d t : ℝ) : Prop
    extends Departure k n r A B W d t where
  wide : 16 ≤ r

private lemma exp_dominates (hr : 16 ≤ r) : 1000*(r+3) ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ _ => rw [pow_succ]; omega

namespace Long

variable (p : Long k n r A B W d t)
include p

lemma xr_nonneg : 0 ≤ rest A r := p.f.rem_nonneg (by have := p.room; have := p.rmax; omega)

lemma xr_upper : rest A r ≤ 3*t^r := by
  linarith only [p.xr,p.pos,mul_le_mul_of_nonneg_right p.t_hi p.xr_nonneg,p.xr_nonneg]

lemma combo : ((r:ℝ)+3)*(d+rest A r) ≤ 1/100 := by
  have he : 1000*((r:ℝ)+3) ≤ 2^r := by exact_mod_cast exp_dominates p.wide
  have hs := mul_le_mul_of_nonneg_right he (pow_nonneg p.t_pos.le r)
  have hr : (r:ℝ) ≤ k := by exact_mod_cast p.rmax
  have hg := p.geom (i := r) (by have := p.rmax; omega)
  linarith only [hg,hs,p.kd,p.tiny,mul_le_mul_of_nonneg_right hr p.pos.le,
    mul_le_mul_of_nonneg_left p.xr_upper (by positivity : 0 ≤ (r:ℝ)+3)]

lemma small_mass : d + rest A r ≤ 1/100 := by
  linarith only [p.combo,p.pos,p.xr_nonneg,mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
    (add_nonneg p.pos.le p.xr_nonneg)]

lemma xsmall (hi : r-1 ≤ i) : rest A i ≤ 1/100 := by
  refine (rest_anti p.f.left hi).trans ?_
  rw [← p.xeq]
  linarith [p.small_mass,p.pos]

lemma available (hi : r ≤ i) (hu : i ≤ n/2) : A i + B i ≤ d + rest A r := by
  have hr := p.rmin
  refine (p.f.available (by omega) hu).trans (add_le_add_right ?_ _)
  have hx : rest A (i-1) ≤ rest A r := by
    rw [p.xeq]
    exact rest_anti p.f.left (by omega)
  exact (mul_le_of_le_one_right (p.f.rem_nonneg (by omega)) (rest_unit p.f.right _)).trans hx

lemma right (hi : 2 ≤ i) (hu : i ≤ n/2) : B i ≤ d + rest A r := by
  rcases le_or_gt r i with hr|hr
  · exact (le_add_of_nonneg_left (p.f.left i)).trans (p.available hr hu)
  rw [p.zero i hi hr]
  exact add_nonneg p.pos.le p.xr_nonneg

lemma recent (hi : 1 ≤ i) (hij : i ≤ j) (hu : j ≤ n/2) (hl : j-i ≤ r+3) :
    rest B i ≤ rest B j + 1/100 := by
  have h : ((j-i:ℕ):ℝ) ≤ (r:ℝ)+3 := by exact_mod_cast hl
  have hs := rest_drop hij (A := B) (fun u hui huj => p.right (by omega) (by omega))
  linarith only [hs,p.combo,mul_le_mul_of_nonneg_right h (add_nonneg p.pos.le p.xr_nonneg)]

lemma ylarge (hi : 1 ≤ i) (hu : i ≤ r+4) : 2/5 ≤ rest B i := by
  have := p.room
  have := p.rmax
  have hs := p.recent le_rfl hi (by omega) (by omega)
  rw [rest_one,p.b] at hs
  linarith [p.t_hi]

end Long

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
