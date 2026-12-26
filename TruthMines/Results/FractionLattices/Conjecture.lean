module

public import TruthMines.Results.FractionLattices.Perturbation
public import TruthMines.Results.FractionLattices.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.FractionLattices
open Matrix

namespace Bohman


private def e {d : ℕ} (i : Fin d) : Fin d → ℤ := Pi.single i 1

private def short (k : ℕ) : Fin (k + 3) → ℤ :=
  (2 : ℤ) • e ⟨0, by omega⟩ - e ⟨1, by omega⟩

private theorem relation (k ℓ : ℕ) :
    basis (half k ℓ) 2 1 (k + 3) *ᵥ short k =
      (m k ℓ : ℤ) • e ⟨0, by omega⟩ := by
  rw [short, mulVec_sub, mulVec_smul, e, e, mulVec_single_one, mulVec_single_one]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, basis, of_apply,
    Pi.single_apply, Fin.ext_iff, Fin.lt_def]
  rcases Nat.eq_zero_or_pos i.val with h | h
  · simp [h, m_eq, width]
  rcases eq_or_lt_of_le (show 1 ≤ i.val from h) with h | h
  · have hh : 2 * (half k ℓ / 2) = half k ℓ :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    simp only [← h, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, pow_one, pow_zero,
      mul_one, mul_zero, Nat.cast_ofNat]
    exact sub_eq_zero.mpr (by exact_mod_cast hh)
  · have hi : i.val ≠ 0 := by omega
    simp only [hi, (by omega : 0 < i.val), h, Nat.ne_of_gt h, ↓reduceIte, pow_one, pow_zero,
      mul_one, mul_zero, Nat.cast_ofNat]
    ring

private theorem upper (k ℓ : ℕ) :
    ∃ z, (basis (half k ℓ) 2 1 (k + 3)).adjugate *ᵥ z ≠ 0 ∧
      ∀ i, |((basis (half k ℓ) 2 1 (k + 3)).adjugate *ᵥ z) i| ≤ (q k ℓ : ℤ) := by
  let B := basis (half k ℓ) 2 1 (k + 3)
  let f : Fin (k + 3) := ⟨0, by omega⟩
  have he : (m k ℓ : ℤ) • (B.adjugate *ᵥ e f) = (p k ℓ : ℤ) • short k := by
    rw [← mulVec_smul, show (m k ℓ : ℤ) • e f = B *ᵥ short k from (relation k ℓ).symm,
      mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    unfold B
    rw [det_basis (half_pos k ℓ) (by decide), count_eq]
  have hi (i : Fin (k + 3)) :
      (m k ℓ : ℤ) * (B.adjugate *ᵥ e f) i = (p k ℓ : ℤ) * short k i := congrFun he i
  refine ⟨e f, ?_, ?_⟩
  · intro hn
    have hh := hi f
    have hs : short k f = 2 := by simp [short, e, f]
    change B.adjugate *ᵥ e f = 0 at hn
    rw [hn, Pi.zero_apply, mul_zero, hs] at hh
    have hp := p_pos k ℓ
    omega
  · intro i
    have hs : |short k i| ≤ 2 := by
      simp only [short, e, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> norm_num
    have hm : 0 < (m k ℓ : ℤ) := by exact_mod_cast m_pos k ℓ
    apply le_of_mul_le_mul_left _ hm
    change (m k ℓ : ℤ) * |(B.adjugate *ᵥ e f) i| ≤ _
    rw [← abs_of_pos hm, ← abs_mul, hi i, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
      abs_of_pos hm]
    exact (mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg _)).trans_eq (by
      rw [mul_comm]; exact_mod_cast (ratio k ℓ).symm)

private theorem lower_bound (k ℓ : ℕ) (z : Fin (k + 3) → ℤ) (hz : z ≠ 0) :
    ∃ i, (q k ℓ : ℤ) ≤ |((basis (half k ℓ) 2 1 (k + 3)).adjugate *ᵥ z) i| := by
  obtain ⟨i, hi⟩ := minimum (half_pos k ℓ) (by decide : 0 < 2) 1 z hz
  rw [← m_eq, count_eq, ← Nat.cast_mul, ← ratio, Nat.cast_mul] at hi
  exact ⟨i, le_of_mul_le_mul_left hi (by exact_mod_cast m_pos k ℓ)⟩

/-- Both perturbation conjectures in Section 5 of Buys, Polak and Zuiddam,
including attainment of the lattice minimum. -/
theorem perturbation (k ℓ : ℕ) :
    ∃ A B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ,
      overR B = perturbed k ℓ ∧
      overR A = (p k ℓ : ℝ) • (perturbed k ℓ)⁻¹ ∧
      B.det = p k ℓ ∧ A * B = (p k ℓ : ℤ) • (1 : Matrix _ _ ℤ) ∧
      P0 (overR A - (q k ℓ : ℝ) • (1 : Matrix _ _ ℝ)) ∧
      (∀ z ≠ 0, ∃ i, (q k ℓ : ℤ) ≤ |(A *ᵥ z) i|) ∧
      (∃ z, A *ᵥ z ≠ 0 ∧ ∀ i, |(A *ᵥ z) i| ≤ (q k ℓ : ℤ)) := by
  let B := basis (half k ℓ) 2 1 (k + 3)
  have hd : B.det = p k ℓ := by
    unfold B
    rw [det_basis (half_pos k ℓ) (by decide), count_eq]
  rw [perturbed_eq]
  refine ⟨B.adjugate, B, rfl, adj_inverse hd (p_pos k ℓ), hd, ?_, ?_,
    lower_bound k ℓ, upper k ℓ⟩
  · rw [adjugate_mul, hd]
  · have h := lattice_p0 (half_pos k ℓ) (by decide : 0 < 2) 1 (k + 3)
    rw [count_eq, ← m_eq, Nat.cast_ofNat, ratio_real] at h
    exact h

theorem independent_subgroup (k ℓ : ℕ) :
    ∃ H : AddSubgroup (Fin (k + 3) → ZMod (p k ℓ)), Nat.card H = p k ℓ ∧
      ∀ w ∈ H, w ≠ 0 → ∀ v : Fin (k + 3) → ℤ, (∀ i, (v i : ZMod (p k ℓ)) = w i) →
        ∃ i, (q k ℓ : ℤ) ≤ |v i| := by
  have h := subgroup_proof (half_pos k ℓ) (by decide : 0 < 2) 1 (k + 3)
  rw [count_eq, ← m_eq] at h
  obtain ⟨H, hc, hs⟩ := h
  refine ⟨H, hc, ?_⟩
  intro w hw hn v hv
  obtain ⟨i, hi⟩ := hs w hw hn v hv
  rw [← Nat.cast_mul, ← ratio, Nat.cast_mul] at hi
  exact ⟨i, le_of_mul_le_mul_left hi (by exact_mod_cast m_pos k ℓ)⟩

end Bohman
end TruthMines.Results.FractionLattices
