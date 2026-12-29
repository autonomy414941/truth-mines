module

public import TruthMines.Results.StabilizerEnergy.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl
noncomputable section

variable {n m : ℕ}

/-! ## Homogeneous energy, normalization and variation -/

theorem energy_sum {ι : Type} (I : Finset ι) (F : ι → Op n) (v : Vec n) :
    energy (∑ i ∈ I, F i) v = ∑ i ∈ I, energy (F i) v := by
  simp only [energy, LinearMap.sum_apply, inner_sum, Complex.re_sum]

theorem energy_smul (H : Op n) (c : ℂ) (v : Vec n) :
    energy H (c • v) = ‖c‖ ^ 2 * energy H v := by
  rw [energy, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

theorem energy_bound {H : Op n} (h : ∀ x, ‖H x‖ ≤ ‖x‖) (v : Vec n) :
    |energy H v| ≤ ‖v‖ ^ 2 := by
  rw [sq]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h v) (norm_nonneg v)))

theorem energy_change {H : Op n} (h : ∀ x, ‖H x‖ ≤ ‖x‖) {v w : Vec n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : energy H v - energy H w ≤ 2 * ‖v - w‖ := by
  have h₁ : (⟪v - w, H v⟫_ℂ).re ≤ ‖v - w‖ := by
    apply (le_abs_self _).trans
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_inner_le_norm _ _).trans
    simpa [hv] using mul_le_mul_of_nonneg_left (h v) (norm_nonneg (v - w))
  have h₂ : (⟪w, H (v - w)⟫_ℂ).re ≤ ‖v - w‖ := by
    apply (le_abs_self _).trans
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_inner_le_norm _ _).trans
    simpa [hw] using h (v - w)
  rw [inner_sub_left, Complex.sub_re] at h₁
  rw [map_sub, inner_sub_right, Complex.sub_re] at h₂
  unfold energy
  linarith only [h₁, h₂]

def normalized (v : Vec n) : Vec n := ((‖v‖⁻¹ : ℝ) : ℂ) • v

theorem norm_normalized {v : Vec n} (h : v ≠ 0) : ‖normalized v‖ = 1 := by
  rw [normalized, norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

theorem energy_normalized (H : Op n) (v : Vec n) :
    ‖v‖ ^ 2 * energy H (normalized v) = energy H v := by
  by_cases h : v = 0
  · simp [h, energy]
  rw [normalized, energy_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)), one_mul]

theorem normalized_overlap {v w : Vec n} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ⟪v, w⟫_ℂ = ⟪v, v⟫_ℂ) :
    (⟪normalized v, normalized w⟫_ℂ).re = ‖v‖ / ‖w‖ := by
  rw [normalized, normalized, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, h]
  have hs : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [hs]
  have hv' := norm_ne_zero_iff.mpr hv
  have hw' := norm_ne_zero_iff.mpr hw
  field_simp

/-- v is an orthogonal projection of w. The estimate uses the logarithm
of the mass ratio, avoiding any dependence on the number of fine cells. -/
theorem normalized_distance {v w : Vec n} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ⟪v, w⟫_ℂ = ⟪v, v⟫_ℂ) :
    ‖normalized v - normalized w‖ ^ 2 ≤ Real.log (‖w‖ ^ 2) - Real.log (‖v‖ ^ 2) := by
  have hv' := norm_pos_iff.mpr hv
  have hw' := norm_pos_iff.mpr hw
  have he := Real.log_le_sub_one_of_pos (div_pos hv' hw')
  rw [Real.log_div hv'.ne' hw'.ne'] at he
  have hi : RCLike.re ⟪normalized v, normalized w⟫_ℂ = ‖v‖ / ‖w‖ :=
    normalized_overlap hv hw h
  rw [norm_sub_sq (𝕜 := ℂ), norm_normalized hv, norm_normalized hw, hi,
    Real.log_pow, Real.log_pow]
  push_cast
  linarith only [he]

theorem Model.bounds {S : Model n m} (h : S.Effects) (v : Vec n) :
    0 ≤ energy S.hamiltonian v ∧ energy S.hamiltonian v ≤ (m : ℝ) * ‖v‖ ^ 2 := by
  rw [Model.hamiltonian, energy_sum]
  refine ⟨sum_nonneg fun i _ => h.nonneg i v, ?_⟩
  calc
    _ ≤ ∑ _ : Fin m, ‖v‖ ^ 2 :=
      sum_le_sum fun i _ => (le_abs_self _).trans (energy_bound (h.contract i) v)
    _ = _ := by simp

end
end TruthMines.Results.StabilizerEnergy
