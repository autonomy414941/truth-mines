/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Propagation

/-!
# Departures at least 22 levels before the end of the run

Once both sides have at most 5d left, charge each new coefficient
at its full value. Their total is small enough in this range.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

namespace Long

variable (p : Long k n r A B W d t)
include p

private lemma with_budget (z : Target r d M) (hj : 1 ≤ j) (hu : j ≤ n/2) :
    W j ≤ M + max 0 (10*d - rest A j - rest B j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases le_or_gt (5*d) (max (rest A (j-1)) (rest B (j-1))) with hl|hs
    · exact (p.before z hj hu hl).1.trans (le_add_of_nonneg_right (le_max_left _ _))
    let P := M + (10*d - rest A (j-1) - rest B (j-1))
    have ht := max_lt_iff.mp hs
    have hg : M ≤ P := by unfold P; linarith
    have hp : 0 ≤ P := by linarith [z.lower,p.pos]
    have hw (i : ℕ) (hi : 1 ≤ i) (hij : i < j) : W i ≤ P := by
      refine (ih i hij hi (by omega)).trans (add_le_add_right (max_le ?_ ?_) _)
      · linarith
      · exact sub_le_sub (sub_le_sub_left (rest_anti p.f.left (by omega)) _)
          (rest_anti p.f.right (by omega))
    have hgap : -(A j + B j) ≤ P-W j := by
      apply gaps p.w hj hu
      · linarith only [credit_nonneg p.f.left hw,p.f.right j,
          mul_nonneg hp (p.f.rem_nonneg (i := j-1) (by omega))]
      · linarith only [credit_nonneg p.f.right hw,p.f.left j,
          mul_nonneg hp (p.f.flip.rem_nonneg (i := j-1) (by omega))]
    apply le_trans _ (add_le_add_right (le_max_right _ _) _)
    unfold P at hgap
    linarith only [hgap,prev A hj,prev B hj]

theorem far (h : r+22 ≤ k) : total n A B W ≤ d*goal k d := by
  have hr : (r:ℝ)+22 ≤ k := by exact_mod_cast h
  have z : Target r d (goal k d - 10*d) := by
    constructor <;> unfold goal ceiling
    · linarith only [mul_le_mul_of_nonneg_right p.k_big p.pos.le,p.pos]
    · linarith only [mul_le_mul_of_nonneg_right hr p.pos.le,p.pos]
  apply p.uniform
  intro i hi hu
  have hl : max 0 (10*d-rest A i-rest B i) ≤ 10*d := by
    exact max_le (by linarith [p.pos]) (by linarith [p.f.rem_nonneg hu,p.f.flip.rem_nonneg hu])
  linarith only [p.with_budget z hi hu,hl]

end Long

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
