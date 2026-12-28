/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Average

/-!
# Departures in the first sixteen levels

Once both sides have a second coefficient, a positive cost on
either side requires its remaining mass to be small.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

lemma tail_charge {E : ℕ → ℝ}
    (hh : 0 ≤ rest A h) (hm : m ≤ h) (hp : 0 ≤ M)
    (hc : ∀ i, m < i → i ≤ h → E i ≤ A i)
    (hz : ∀ i, m < i → i ≤ h → M < rest A (i-1) → E i ≤ 0) :
    ∑ i ∈ Icc (m+1) h, E i ≤ M := by
  suffices (∑ i ∈ Icc (m+1) h, E i) ≤ min (rest A m) M from
    this.trans (min_le_right _ _)
  induction hm using Nat.decreasingInduction with
  | self => simpa using le_min hh hp
  | of_succ j hj ih =>
    specialize ih (fun i hi => hc i (by omega)) (fun i hi => hz i (by omega))
    have he : Icc (j+1) h = insert (j+1) (Icc (j+2) h) := by
      ext i; simp only [mem_insert,mem_Icc]; omega
    rw [he,sum_insert (by simp)]
    have hu := ih.trans (min_le_left _ _)
    have hl := ih.trans (min_le_right _ _)
    have hb : E (j+1) + ∑ i ∈ Icc (j+2) h, E i ≤ rest A j := by
      linarith [hc (j+1) (by omega) hj,rest_step A j]
    refine le_min hb ?_
    rcases le_or_gt (rest A j) M with hle|hgt
    · exact hb.trans hle
    linarith [hz (j+1) (by omega) hj (by simpa using hgt)]

private lemma early_cost (f : Capped h A B (1/2) d) (hh : 16 ≤ h)
    (hi : 2 ≤ i) (hi' : i ≤ 16) (hb : 1/65536 ≤ B i) :
    ∑ j ∈ Icc 1 h, excess A (1/2) j ≤ 65552*d := by
  have he : rest B 16 ≤ 1/2 - 1/65536 := by
    have hu := rest_anti f.right hi'
    have hv := rest_anti f.right (by omega : 1 ≤ i-1)
    rw [rest_one] at hv
    have hs := rest_step B (i-1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith [f.right_one]
  have htail : ∑ j ∈ Icc (16+1) h, excess A (1/2) j ≤ 65536*d := by
    refine tail_charge f.capL hh (by linarith [f.positive]) ?_ ?_
    · intro j hj hju
      exact max_le (f.left _) (sub_le_self _ (mul_nonneg (by norm_num) (f.rem_nonneg (by omega))))
    · intro j hj hju hr
      have hy := (rest_anti f.right (by omega : 16 ≤ j-1)).trans he
      refine max_le le_rfl ?_
      linarith only [f.available (m := j) (by omega) hju,f.right j,hr,
        mul_le_mul_of_nonneg_left hy (f.rem_nonneg (i := j-1) (by omega))]
  have hs : ∑ j ∈ Icc 1 16, excess A (1/2) j ≤ 16*d := by
    have hh' : ∑ j ∈ Icc 1 16, excess A (1/2) j ≤ ∑ _j ∈ Icc 1 16, d := by
      exact sum_le_sum fun j hj => f.charge_le (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans hh)
    simpa [Nat.card_Icc] using hh'
  have hr := rest_diff (excess A (1/2)) hh
  unfold rest at hr
  linarith only [htail, hs, hr]

namespace Departure
variable (p : Departure k n r A B W d t)
include p

theorem short (hr : r ≤ 16) : total n A B W ≤ d*goal k d := by
  have hh : 16 ≤ n/2 := by have := p.room; omega
  have h1 : 1/65536 ≤ B r := by
    rw [p.bx]
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hr
    exact (by norm_num : (1:ℝ)/65536 ≤ (1/2)^16).trans
      (h.trans (pow_le_pow_left₀ (by norm_num) p.t_lo r))
  have h2 : 1/65536 ≤ A 2 := by rw [p.a2]; nlinarith [p.t_lo]
  have hc : ∑ j ∈ Icc 1 (n/2), cost A B (1/2) j ≤ 131104*d := by
    calc
      _ ≤ ∑ j ∈ Icc 1 (n/2), (excess A (1/2) j + excess B (1/2) j) := by
        exact sum_le_sum fun j _ => max_le (le_add_of_nonneg_right (le_max_left _ _))
          (le_add_of_nonneg_left (le_max_left _ _))
      _ ≤ _ := by
        rw [sum_add_distrib]
        linarith only [early_cost p.f hh (by have := p.rmin; omega) hr h1,
          early_cost p.f.flip hh le_rfl (by decide) h2]
  apply p.uniform
  intro i hi hu
  refine (crude p.f p.w hc hi hu).trans ?_
  unfold goal ceiling
  linarith only [mul_le_mul_of_nonneg_right p.k_big p.pos.le,p.pos]

end Departure

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
