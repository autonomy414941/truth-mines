module

public import TruthMines.Results.StabilizerEnergy.InverseBound
import Mathlib.Tactic.Linarith

/-!
# Bounding relative entropy of coherence by max-relative entropy to a diagonal state
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

namespace Density

theorem inverse_log {p R q w : ℝ} (hp : 0 < p) (hr : 0 < R)
    (hw : 0 ≤ w) (hq : 0 < w → 0 < q) :
    w * Real.log p - w * Real.log q - w * Real.log R ≤
      (p / R) * (q⁻¹ * w) - w := by
  rcases hw.eq_or_lt with h | h
  · simp [← h]
  have hl := Real.log_le_sub_one_of_pos (div_pos (div_pos hp hr) (hq h))
  rw [Real.log_div (div_pos hp hr).ne' (hq h).ne', Real.log_div hp.ne' hr.ne',
    div_eq_mul_inv (p / R) q] at hl
  linarith only [mul_le_mul_of_nonneg_left hl hw]

variable {n : ℕ} {ρ ω : Density n} {R : ℝ}

theorem below.row_log (h : ρ.below ω R) (hr : 0 < R) (hd : ω.diagonal)
    (i : Eig n) (hp : 0 < ρ.p i) :
    Real.log (ρ.p i) - ∑ x, ‖ρ.b i x‖ ^ 2 * Real.log (ω.d x) ≤ Real.log R := by
  have h₁ := sum_le_sum (s := univ) fun x _ =>
    inverse_log hp hr (sq_nonneg _) (h.row_support hr i hp x)
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    ← mul_sum, ← EuclideanSpace.norm_sq_eq, ρ.b.orthonormal.1, one_pow, one_mul, one_mul] at h₁
  have h₂ : (ρ.p i / R) * ω.inverseWeight (ρ.b i) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hr]
    exact h.inverse hr hd i
  unfold inverseWeight at h₂
  linarith only [h₁, h₂]

theorem below.weight_log (h : ρ.below ω R) (hr : 0 < R) (hd : ω.diagonal)
    (i : Eig n) :
    ρ.p i * Real.log (ρ.p i) - (∑ x, ρ.p i * ‖ρ.b i x‖ ^ 2 * Real.log (ω.d x)) ≤
      ρ.p i * Real.log R := by
  rcases (ρ.p_pos i).eq_or_lt with hp | hp
  · simp [← hp]
  have e := mul_le_mul_of_nonneg_left (h.row_log hr hd i hp) hp.le
  simpa only [mul_sub, mul_sum, mul_assoc] using e

/-- No faithfulness assumption is needed on either density. -/
theorem below.coherence_le (h : ρ.below ω R) (hr : 0 < R) (hd : ω.diagonal) :
    ρ.coherence ≤ Real.log R := by
  let P : Law (Bits n) := ⟨ρ.d, ρ.d_nonneg, ρ.dimmass⟩
  have hg := P.gibbs ω.d ω.d_nonneg ω.dimmass.le (h.support hr)
  change (∑ x, ρ.d x * -Real.log (ρ.d x)) ≤ ∑ x, ρ.d x * -Real.log (ω.d x) at hg
  simp only [mul_neg, sum_neg_distrib] at hg
  have h₁ := sum_le_sum (s := univ) fun i _ => h.weight_log hr hd i
  rw [sum_sub_distrib, ← sum_mul, ρ.p_sum, one_mul, sum_comm (f := fun i x =>
    ρ.p i * ‖ρ.b i x‖ ^ 2 * Real.log (ω.d x))] at h₁
  have e x : (∑ i, ρ.p i * ‖ρ.b i x‖ ^ 2 * Real.log (ω.d x)) =
      ρ.d x * Real.log (ω.d x) := by
    unfold d
    rw [← sum_mul, ρ.energy_spec]
    simp_rw [std_inner]
  simp_rw [e] at h₁
  change (∑ x, -(ρ.d x * Real.log (ρ.d x))) - (∑ i, -(ρ.p i * Real.log (ρ.p i))) ≤ _
  rw [sum_neg_distrib, sum_neg_distrib]
  linarith only [h₁, hg]

end Density

end TruthMines.Results.StabilizerEnergy
