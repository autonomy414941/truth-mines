module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.PortMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A unit-circle extension whose disturbance is at most π times the fraction of excluded ports. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {β : Type} {A : SignedPorts β}


namespace SignedPorts

private theorem ratios {t d r s : ℝ} (ht : 0 ≤ t) (hd : t < d) (hs : 0 ≤ s)
    (hu : s ≤ d-t) (hl : s ≤ r) (hr : r ≤ s+t) :
    |r/d - s/(d-t)| ≤ t/d := by
  have dp := sub_pos.mpr hd
  have hp := lt_of_le_of_lt ht hd
  rw [abs_le]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hl dp.le, mul_le_mul_of_nonneg_right hu ht]
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hr dp.le, mul_nonneg hs ht]

private theorem exp_diff (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x-y| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)
  rw [Real.norm_eq_abs] at h
  have he : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      (Complex.exp (Complex.I * (↑(x-y) : ℂ)) - 1) * Complex.exp (Complex.I * y) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub, mul_sub, sub_add_cancel]
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact h

private def unitAngle (A : SignedPorts β) (F : Finset (Fin A.count)) (x : β) : ℝ :=
  (A.distTo F x : ℝ) / ((A.d - F.card : ℕ) : ℝ)

private def extendPhase (A : SignedPorts β) (F : Finset (Fin A.count)) (x : β) : ℂ :=
  Complex.exp (Complex.I * (↑(Real.pi * A.unitAngle F x) : ℂ))

private theorem angle_range (A : SignedPorts β) (F : Finset (Fin A.count))
    (hf : F.card < A.d) (x : β) :
    |A.unitAngle ∅ x - A.unitAngle F x| ≤ (F.card : ℝ)/A.d := by
  obtain ⟨hs,hr⟩ := dist_limits A F x
  have hu := upper A F x
  unfold unitAngle
  simp only [card_empty, tsub_zero, Nat.cast_sub hf.le]
  apply ratios (by positivity) (by exact_mod_cast hf) (by positivity)
  · exact_mod_cast (show (A.distTo F x : ℝ) ≤ (A.d : ℝ)-F.card by
      rw [← Nat.cast_sub hf.le]; exact_mod_cast hu)
  · exact_mod_cast hs
  · exact_mod_cast hr

private theorem phase_fits (ha : A.valid) (F : Finset (Fin A.count)) (hf : F.card < A.d) :
    A.fits (A.extendPhase F) ∧ A.ignores F (A.extendPhase F) := by
  refine ⟨⟨fun x => Complex.norm_exp_I_mul_ofReal _,?_,?_⟩,?_⟩
  · intro x hx
    simp [extendPhase, unitAngle, A.pos_zero F hx]
  · intro x hx
    have he : ((A.d - F.card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hf).ne'
    simp only [extendPhase, unitAngle, neg_full ha F hx, div_self he, mul_one]
    rw [mul_comm, Complex.exp_pi_mul_I]
  · intro x y h
    simp only [extendPhase, unitAngle, A.local_dist F h]

public theorem construct (ha : A.valid) :
    ∃ f : β → ℂ, A.fits f ∧ A.ignores ∅ f ∧
      ∀ F : Finset (Fin A.count), F.card < A.d →
        ∃ g : β → ℂ, A.fits g ∧ A.ignores F g ∧
          ∀ x, ‖f x - g x‖ ≤ Real.pi * F.card / A.d := by
  obtain ⟨h1,h2⟩ := phase_fits ha ∅ (by simpa using ha.1)
  refine ⟨_,h1,h2,?_⟩
  intro F hf
  obtain ⟨h3,h4⟩ := phase_fits ha F hf
  refine ⟨_,h3,h4,?_⟩
  intro x
  unfold extendPhase
  apply (exp_diff _ _).trans
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (angle_range A F hf x) Real.pi_pos.le

end SignedPorts

public theorem port_phase_verified : Claim.port_phase := fun _ _ => SignedPorts.construct

end
end TruthMines.Results.DistributedReadoutBarrier
