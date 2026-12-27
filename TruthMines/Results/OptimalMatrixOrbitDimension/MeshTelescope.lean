module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic

/-! # Accumulating radial transport along an explicit positive mesh -/

@[expose] public section

namespace TruthMines.Results.OptimalMatrixOrbitDimension

theorem mesh_telescope {H : Type*} [NormedAddCommGroup H] (C : ℝ → H)
    (q L : ℕ) (hq : q≤L) {v u : ℝ} (hv : 0≤v) (hL : 0<L)
    (hnear : ‖C ((q:ℝ)/L)-C 0‖≤u)
    (hstep : ∀ j : ℕ, q≤j → j<L →
      ‖C (((j:ℝ)+1)/L)-C ((j:ℝ)/L)‖≤v) :
    ‖C 1-C 0‖≤u+(L:ℝ)*v := by
  have asc (k : ℕ) (hk : q+k≤L) :
      ‖C (((q+k:ℕ):ℝ)/L)-C 0‖ ≤ u+(k:ℝ)*v := by
    induction k with
    | zero => simpa using hnear
    | succ k ih =>
      have hsmall : q+k<L := by omega
      have hdist := hstep (q+k) (by omega) hsmall
      have ht := norm_sub_le (C ((((q+k:ℕ):ℝ)+1)/L)-C ((q+k:ℕ)/L))
        (C 0-C ((q+k:ℕ)/L))
      have heq : C ((((q+k:ℕ):ℝ)+1)/L)-C ((q+k:ℕ)/L)-(C 0-C ((q+k:ℕ)/L)) =
          C ((((q+k:ℕ):ℝ)+1)/L)-C 0 := by abel
      rw [heq,norm_sub_rev (C 0)] at ht
      have ihh := ih (by omega)
      push_cast at hdist ht ihh ⊢
      rw [← add_assoc (q:ℝ) (k:ℝ) 1]
      linarith
  have hh := asc (L-q) (by omega)
  rw [show q+(L-q)=L by omega, div_self (by exact_mod_cast Nat.ne_of_gt hL)] at hh
  have hmax := mul_le_mul_of_nonneg_right (show ((L-q:ℕ):ℝ)≤(L:ℝ) by
    exact_mod_cast Nat.sub_le L q) hv
  linarith

end TruthMines.Results.OptimalMatrixOrbitDimension
