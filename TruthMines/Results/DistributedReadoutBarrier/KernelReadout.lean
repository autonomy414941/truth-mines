module
public import TruthMines.Results.DistributedReadoutBarrier.OpenChart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Visible rejection inside the dressed edge kernel, uniformly for small
and large scalar weights on the nonidentity sectors. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {l : ℕ} {G : Op (Fin l)} {s t : Fin l → Bool} {μ ρ : ℝ}


public theorem terminal_nonneg (s : Fin l → Bool) (v : Fin l → ℂ) :
    0 ≤ sector s v := by
  apply sum_nonneg
  intro p _
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem norm_upper (s t : Fin l → Bool) (ρ : ℝ) (u : Fin l → ℂ) :
    vectorNormSq (attenuation ρ s t u) ≤
      ρ^4 * vectorNormSq u + ρ^2 * sector s u + ρ^2 * sector t u + sector (both s t) u := by
  unfold vectorNormSq sector
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hn : (0:ℝ) ≤ ρ^4 * ‖u p‖^2 := by positivity
  have hm : (0:ℝ) ≤ ρ^2 * ‖u p‖^2 := by positivity
  cases hs : s p <;> cases ht : t p <;>
    simp [attenuation, both, hs, ht, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] <;> nlinarith [sq_nonneg ‖u p‖]

private theorem rejection_lower (s t o : Fin l → Bool) (ρ : ℝ) (u : Fin l → ℂ) :
    ρ^4 * (sector o u - sector s u - sector t u) ≤ sector o (attenuation ρ s t u) := by
  unfold sector
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro p _
  by_cases he : s p = true ∨ t p = true
  · apply le_trans _ (show (0 : ℝ) ≤ _ from ?_)
    · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      rcases he with h|h <;> rw [ite_eq_left h] <;> split_ifs <;> linarith [sq_nonneg ‖u p‖]
    · split
      · exact sq_nonneg _
      · exact le_rfl
  · have hs := not_or.mp he
    simp only [ite_eq_right hs.1, ite_eq_right hs.2, sub_zero]
    split
    · simp [attenuation, hs.1, hs.2, mul_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact le_of_eq (by ring)
    · simp

public theorem uniform_kernel {Y : EdgeRead l}
    (hY : Y.valid ρ μ) (hr : 0 < ρ) (hm : 0 ≤ μ) (hu : μ ≤ 1/8)
    {v : Fin l → ℂ} (hv : Y.edge *ᵥ v = 0) :
    (ρ^2 / (ρ^2 + μ))^2 * vectorNormSq v ≤ 4 * sector Y.reject v := by
  obtain ⟨_,_,G,s,t,_,_,he,hterm,h1,h2,h3⟩ := hY
  obtain ⟨u,hg,rfl⟩ := (he v).mp hv
  have hsu := chart_bound h1 hg
  have htu := chart_bound h2 hg
  have htu' := chart_bound h3 hg
  have hnorm : vectorNormSq (attenuation ρ s t u) ≤ (ρ^2+μ)^2 * vectorNormSq u := by
    apply le_trans (norm_upper s t ρ u)
    have h := add_le_add (add_le_add (add_le_add (le_refl (ρ^4 * vectorNormSq u))
      (mul_le_mul_of_nonneg_left hsu (sq_nonneg ρ)))
        (mul_le_mul_of_nonneg_left htu (sq_nonneg ρ))) htu'
    exact h.trans_eq (by ring)
  have hlo : ρ^4 * vectorNormSq u ≤ 4 * sector Y.reject (attenuation ρ s t u) := by
    have nn : 0 ≤ vectorNormSq u := sum_nonneg fun _ _ => sq_nonneg _
    have h : vectorNormSq u ≤ 4 * (sector Y.reject u - sector s u - sector t u) := by
      linarith [hterm u hg, mul_le_mul_of_nonneg_right hu nn]
    apply le_trans (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ ρ^4 by positivity))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rejection_lower s t Y.reject ρ u) (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))
  have hpos : 0 < ρ^2 + μ := by positivity
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hpos.ne', ← pow_mul]
  exact hlo

end
end TruthMines.Results.DistributedReadoutBarrier
