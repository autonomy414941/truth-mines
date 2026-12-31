module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace
public import TruthMines.Results.AverageTrace.Frequencies

/-!
# Stable complex weights for deletion inversion
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}

/-- The distance from one is charged against radial decay. The
budget r adds when several filters act on the same input gap. -/
structure Disk (a δ : ℝ) (r : ℕ) (z : ℂ) : Prop where
  decay : ‖z‖ ≤ exp (-a)
  angle : ‖1-z‖^2 ≤ r*δ*(1-‖z‖)

private lemma two_cs {A B R S X Y : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hx : X^2 ≤ R*A) (hy : Y^2 ≤ S*B) :
    (X+Y)^2 ≤ (R+S)*(A+B) := by
  have he : 2*X*Y ≤ R*B+S*A := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul hx hy (sq_nonneg _) (by positivity),sq_nonneg (R*B-S*A)]
  linarith

namespace Disk

lemma unit (hz : Disk a δ r z) (ha : 0 ≤ a) : ‖z‖ ≤ 1 :=
  hz.decay.trans (exp_le_one_iff.mpr (by linarith))

lemma conjugate (hz : Disk a δ r z) : Disk a δ r (conj z) := by
  constructor
  · rw [Complex.norm_conj]; exact hz.decay
  rw [freq_conj,Complex.norm_conj]
  exact hz.angle

lemma weaken (hz : Disk a δ r z) (ha : 0 ≤ b) (hb : b ≤ a) (hδ : 0 ≤ δ) (hr : r ≤ R) :
    Disk b δ R z := by
  refine ⟨hz.decay.trans (exp_le_exp.mpr (by linarith)),hz.angle.trans ?_⟩
  have := sub_nonneg.mpr (hz.unit (ha.trans hb))
  gcongr

lemma mul (hz : Disk a δ r z) (hv : Disk a δ s v) (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Disk a δ (r+s) (z*v) := by
  have hu := hz.unit ha
  have hw := hv.unit ha
  constructor
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans hz.decay
  have h : ‖1-z*v‖ ≤ ‖1-z‖+‖z‖*‖1-v‖ := by
    rw [show 1-z*v = (1-z)+z*(1-v) by ring]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
  have he : (‖z‖*‖1-v‖)^2 ≤ s*δ*(‖z‖*(1-‖v‖)) := by
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul (by nlinarith [norm_nonneg z]) hv.angle (sq_nonneg _) (norm_nonneg _)
  have hc := two_cs (sub_nonneg.mpr hu) (mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hw))
    (by positivity) (by positivity) hz.angle he
  rw [norm_mul,Nat.cast_add]
  refine ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans hc).trans_eq ?_
  ring

end Disk

end

end TruthMines.Results.AverageTrace
