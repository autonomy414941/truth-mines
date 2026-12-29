module

public import TruthMines.Results.SphericalPoints.Cell

/-!
# An error estimate uniform in the period

For tiny grids there is no nonzero lattice vector in the bounding box.
This gives a single estimate on all scales with a summable exponent.
-/

@[expose] public section

open Finset Real

noncomputable section

namespace SphericalPoints.Region

variable (S : Region) {m : ℕ} [NeZero m] (z : ZMod m × ZMod m) {X : ℝ}

lemma cell_error (hX : 0 < X) :
    |(#(S.cell z X):ℝ) - S.area * (X/m)^2| ≤ S.cost * (4*S.R*X/m + 2) := by
  have hm := NeZero.pos m
  have hh := S.approximate (S.lattice z hX)
  rw [mass_lattice] at hh
  have he := mul_le_mul_of_nonneg_right hh (sq_nonneg (X/(m:ℝ)))
  rw [← abs_of_nonneg (sq_nonneg (X/(m:ℝ))),← abs_mul,
    abs_of_nonneg (sq_nonneg (X/(m:ℝ))),sub_mul] at he
  rw [show ((m:ℝ)/X)^2 * #(S.cell z X) * (X/(m:ℝ))^2 = (#(S.cell z X):ℝ) by
    field_simp] at he
  refine he.trans_eq ?_
  change S.cost * (4*S.R+2*(m/X))*(m/X)*(X/(m:ℝ))^2 = _
  field_simp

omit [NeZero m] in
lemma cell_tiny (hX : 0 < X) (ht : S.R*X < 1) : S.cell z X = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨_,hh⟩ := (S.mem_cell hX).mp hu
  obtain ⟨ha,hb⟩ := S.bound hX hh
  have he (a : ℤ) (h : |(a:ℝ)| ≤ S.R*X) : a = 0 := by
    have hl : |a| < 1 := by exact_mod_cast h.trans_lt ht
    rw [abs_lt] at hl
    omega
  apply S.zero_out
  change S.test (0,0)
  simpa [scaleDown,he u.1 ha,he u.2 hb] using hh

lemma refined (hX : 0 < X) :
    |(#(S.cell z X):ℝ) - S.area * (X/m)^2| ≤
      15*S.cost * (S.R*X)^(3/2:ℝ) := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hr := S.pos
  have hc := S.cost_pos
  rcases le_or_gt 1 (S.R*X) with h|h
  · have hh := self_le_rpow_of_one_le h (by norm_num : (1:ℝ) ≤ 3/2)
    refine (S.cell_error z hX).trans ?_
    rw [mul_comm 15, mul_assoc S.cost 15]
    exact mul_le_mul_of_nonneg_left (by
      linarith [div_le_self (show 0 ≤ 4*S.R*X by positivity) hm]) hc.le
  · have hu : (S.R*X)^2 ≤ (S.R*X)^(3/2:ℝ) := by
      rw [← Real.rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge (by positivity) h.le (by norm_num)
    rw [S.cell_tiny z hX h,card_empty,Nat.cast_zero,zero_sub,abs_neg,
      abs_of_nonneg (mul_nonneg S.area_nonneg (sq_nonneg _))]
    calc
      _ ≤ (15*S.cost*S.R^2) * X^2 :=
        mul_le_mul S.area_bound (by gcongr; exact div_le_self hX.le hm)
          (sq_nonneg _) (by positivity)
      _ = 15*S.cost*(S.R*X)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

end SphericalPoints.Region
