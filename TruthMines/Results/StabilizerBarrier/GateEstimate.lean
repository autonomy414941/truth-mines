module

public import TruthMines.Results.StabilizerBarrier.AnalyticRows
public import TruthMines.Results.StabilizerBarrier.HighMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Norm bounds for the filter away from the boundary
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate


namespace Boundary

theorem gate_mono {z K x y : ℝ} (hK : 0 < K) (h : x ≤ y) :
    gate z K y ≤ gate z K x :=
  Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (sub_le_sub_right h z) hK.le)))

theorem far_gate {z K x E : ℝ} (hK : 0 < K) (hz : E + 8*K ≤ z) :
    |1 - gate z K x| ≤ 1/64 + |x-E|/K := by
  have hg : gate z K x ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
  rw [abs_of_nonneg (sub_nonneg.mpr hg)]
  by_cases he : x ≤ E+K
  · have ht : (x-z)/K ≤ -7 := by rw [div_le_iff₀ hK]; linarith
    have hs : (64:ℝ) ≤ Real.exp 7 := by
      have h₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+1 by norm_num)
        (Real.add_one_le_exp 1) 7
      rw [← Real.exp_nat_mul] at h₁
      norm_num at h₁
      linarith
    have hu := Real.exp_le_exp.mpr ht
    rw [Real.exp_neg] at hu
    have hl : Real.exp (-(Real.exp ((x-z)/K))) ≥ 1 - Real.exp ((x-z)/K) := by
      linarith [Real.add_one_le_exp (-Real.exp ((x-z)/K))]
    rw [gate]
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 64) hs
    rw [one_div (Real.exp _)] at hi
    linarith only [hi,hu,hl,div_nonneg (abs_nonneg (x-E)) hK.le]
  · have h₁ : 1 ≤ |x-E|/K := by
      apply (le_div_iff₀ hK).mpr
      linarith only [le_abs_self (x-E),he]
    linarith only [h₁, show 0 < gate z K x from Real.exp_pos _]

end Boundary

namespace Model

open Boundary
variable {Ω : Type} [Fintype Ω] {l m : ℕ} (M : Model Ω l m)
  {E R z : ℝ}

theorem smooth_error {x : Vec Ω} (he : ‖M.centered E x‖ ≤ R*‖x‖)
    (hR : 0 < R) (hz : E + 8*(64*R) ≤ z) :
    ‖x - M.smooth z (64*R) x‖ ≤ ‖x‖ / 32 := by
  have hK : 0 < 64*R := by positivity
  have hd : x - M.smooth z (64*R) x =
      diag (fun j => 1 - gate z (64*R) (M.total j)) x := by
    ext j
    simp [smooth,sub_mul]
  have hb (j : Ω) : (1 - gate z (64*R) (M.total j))^2 ≤
      (1:ℝ)/2048 + (M.total j - E)^2 / (2048 * R^2) := by
    have hf := pow_le_pow_left₀ (abs_nonneg _)
      (far_gate (x := M.total j) hK hz) 2
    rw [sq_abs] at hf
    refine hf.trans ?_
    have hh := sq_nonneg ((1:ℝ)/64 - |M.total j - E|/(64*R))
    field_simp at hh ⊢
    nlinarith only [hh,sq_abs (M.total j-E)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hd,diagonal_norm]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j) (sq_nonneg ‖x j‖)).trans ?_
  have hf : (1:ℝ)/2048*‖x‖^2 + (2048*R^2)⁻¹ * ‖M.centered E x‖^2 ≤ (‖x‖/32)^2 := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) he 2) (by positivity))).trans ?_
    field_simp
    exact le_of_eq (by ring)
  rw [EuclideanSpace.norm_sq_eq,centered,diagonal_norm,mul_sum,mul_sum,← sum_add_distrib] at hf
  refine le_trans (le_of_eq ?_) hf
  apply sum_congr rfl
  intro j _
  ring

end Model

end TruthMines.Results.StabilizerBarrier
