module

public import TruthMines.Results.RecoveringLower.Budget

/-!
# Absorbing the middle-layer loss and selecting a family
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

private theorem surplus {m : ℕ} (hm : 101000 ≤ m) :
    (137920*m+1)*2^50431 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : 137920*101000+1 ≤ 2^34 := by decide
    apply (Nat.mul_le_mul_right (2^50431) h).trans
    simpa only [pow_add] using Nat.pow_le_pow_right (n := 2) (by decide)
      (show 34 + 50431 ≤ 101000 by decide)
  | succ m hm ih =>
    have h : 137920*(m+1)+1 ≤ (137920*m+1)*2 := by omega
    apply (Nat.mul_le_mul_right (2^50431) h).trans
    rw [mul_right_comm,pow_succ 2 m]
    exact Nat.mul_le_mul_right _ ih

private theorem pool_size {m : ℕ} (hm : 101000 ≤ m) :
    2^(50430*m + 50431) * 2^(118529*m) ≤ (pool (31040*m) (137920*m)).card := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (137920*m))
  have hs := pool_lower (31040*m) (68960*m)
  rw [show 2*(68960*m) = 137920*m by omega] at hs
  apply le_trans _ hs
  rw [pow_add,mul_assoc (2^(50430*m)),mul_left_comm _ (2^(50430*m)),← mul_assoc _ (2^50431)]
  apply (Nat.mul_le_mul_left (2^(50430*m)) (Nat.mul_le_mul_right _ (surplus hm))).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem many {m : ℕ} (hm : 101000 ≤ m) :
    (2:ℝ)^(50430*m + 50431) ≤ (pool (31040*m) (137920*m)).card * density m := by
  rw [density,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast pool_size hm

private theorem extra (m : ℕ) :
    (2:ℝ)^(50430*m+50430) + 5*2^(50430*m) ≤ 2^(50430*m + 50431) := by
  have hh : (5:ℝ) ≤ 2^50430 :=
    le_trans (show (5:ℝ) ≤ 2^3 by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))
  apply (add_le_add_right (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^(50430*m))) _).trans
  rw [mul_comm (2^50430),← pow_add,← mul_two,← pow_succ]

theorem select {m : ℕ} (hm : 101000 ≤ m) :
    ∃ S ⊆ pool (31040*m) (137920*m), (∀ e ∈ forbidden (31040*m) (137920*m), ¬ e ⊆ S) ∧
      2^(50430*m+50430) ≤ S.card := by
  obtain ⟨S,hs,hf,hc⟩ := alteration (pool (31040*m) (137920*m)) (forbidden _ _)
    (fun _ ↦ forbidden_nonempty) (density_pos m) (density_lt (by omega))
  refine ⟨S,hs,hf,?_⟩
  have hh := (extra m).trans ((many hm).trans (hc.trans (add_le_add_right (budget m) _)))
  exact_mod_cast le_of_add_le_add_right hh

end TruthMines.RecoveringLower
