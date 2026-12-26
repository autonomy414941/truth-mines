module

public import TruthMines.Results.TwistDivisors.Arch.Quotient

/-! # Contraction in the normalized boundary logarithm -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch LocalTheory
variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V W : Profile)

def change (i : Twist) (z : ℂ) :=
  A.adjustment V (dual i) (-z) - A.adjustment V i z

lemma split_quotient (i : Twist) (z : ℂ) :
    A.quotient F V i z =
      (F.phase i * F.factor (dual i) (-z) / F.factor i z) * cexp (A.change V i z) := by
  rw [quotient, reflected, side, side, change, exp_sub, div_mul_div_comm, mul_assoc]

lemma change_lip (i : Twist) {z : ℂ} (hz : |z.re| ≤ h) :
    ‖A.change V i z - A.change W i z‖ ≤ 2 * (dist V W / 1000 * ℓ L i z.im) := by
  rw [change, change, sub_sub_sub_comm, two_mul]
  have he : ℓ L (dual i) (-z).im = ℓ L i z.im := by simp [ℓ, dual]
  exact (norm_sub_le _ _).trans (add_le_add
    ((A.adjustment_lip V W (dual i) (A.neg_strip hz).le).trans_eq (by rw [he]))
    (A.adjustment_lip V W i (A.strip hz).le))

lemma quotient_lip (i : Twist) (t : ℝ) :
    ‖A.quotient F V i (pt h t) - A.quotient F W i (pt h t)‖ ≤
      E L i t * (2 * (dist V W / 1000 * ℓ L i t)) := by
  have h₁ := A.boundary_decay F V i t
  have h₂ := A.boundary_decay F W i t
  rw [A.split_quotient, norm_mul] at h₁ h₂
  rw [A.split_quotient, A.split_quotient, ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_exp_sub_exp_le _ _) (norm_nonneg _)).trans ?_
  rw [← mul_assoc, mul_max_of_nonneg _ _ (norm_nonneg _)]
  have hl := A.change_lip V W i (z := pt h t) (by rw [pt_re, abs_of_pos A.pos])
  rw [pt_im] at hl
  exact mul_le_mul (max_le h₁ h₂) hl (norm_nonneg _) (Real.exp_pos _).le

lemma jump_le (i : Twist) (t : ℝ) :
    ‖A.jump F V i (pt h t)‖ ≤ 2 * envelope L (i,t) := by
  have h₁ := A.boundary_decay F V i t
  have h₂ := norm_log_one_add_half_le_self (h₁.trans (E_half A.base.weight i t))
  refine h₂.trans ?_
  change _ ≤ 2 * (E L i t * ℓ L i t)
  linarith [le_mul_of_one_le_right ((norm_nonneg _).trans h₁) (A.base.one i t), norm_nonneg
    (A.quotient F V i (pt h t))]

lemma jump_lip (i : Twist) (t : ℝ) :
    ‖A.jump F V i (pt h t) - A.jump F W i (pt h t)‖ ≤
      1/2 * dist V W * envelope L (i,t) := by
  have h₁ := E_half A.base.weight i t
  refine (log_lipschitz ((A.boundary_decay F V _ _).trans h₁)
    ((A.boundary_decay F W _ _).trans h₁)).trans
      ((mul_le_mul_of_nonneg_left (A.quotient_lip F V W i t) zero_le_two).trans ?_)
  change _ ≤ 1/2 * dist V W * (E L i t * ℓ L i t)
  have hpp : 0 ≤ E L i t := (Real.exp_pos _).le
  linarith [mul_nonneg (dist_nonneg (x := V) (y := W))
    (mul_nonneg hpp (zero_le_one.trans (A.base.one i t)))]

end TruthMines.Results.TwistDivisors.Boundary.System
