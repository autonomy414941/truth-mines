module

public import TruthMines.Results.AngularLehmer.Radial

/-!
# Comparing a root tuple with its angular projection
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

open Core.NumberTheory.MahlerMeasure.LogKernel (phase)

variable {d : ℕ} (z : Fin d → ℂ) {M : ℝ}

private theorem folded_small (i : Fin d) : ‖folded z 1 i‖ ≤ 1 := by
  simpa using folded_bound z (S := 1) le_rfl i 1 i.pos

private theorem folded_ne (hz : ∀ i, z i ≠ 0) (i : Fin d) : folded z 1 i ≠ 0 := by
  unfold folded
  split <;> simp [hz]

private theorem folded_phase (hz : ∀ i, z i ≠ 0) (i : Fin d) :
    phase (folded z 1 i) = phase (z i) := by
  unfold folded
  split
  · have h := phase_times_conj (hz i)
    rw [phase,map_inv₀,norm_inv,Complex.norm_conj,Complex.ofReal_inv,div_inv_eq_mul,mul_comm,
      ← eq_mul_inv_iff_mul_eq₀ (show conj (z i) ≠ 0 by simp [hz]) |>.mpr h]
  · rfl

private def second : Series := ∏ i, project (folded z 1 i)

private theorem second_log (hz : ∀ i, z i ≠ 0) :
    second z * (powers (phase ∘ z) - powers (folded z 1)) = -euler (second z) := by
  rw [powers,powers,← sum_sub_distrib]
  apply euler_prod
  intro i _
  rw [Function.comp_apply,← folded_phase z hz i]
  exact project_log (folded_ne z hz i)

private theorem second_lower (hz : ∀ i, z i ≠ 0) (h0 : 1 ≤ ∏ i, ‖z i‖)
    (ht : ∏ i, max 1 ‖z i‖ ≤ M) :
    1 ≤ M^2 * ‖constantCoeff (second z)‖ := by
  have hc : (∏ i, max 1 ‖z i‖)^2 ≤ M^2 :=
    pow_le_pow_left₀ (by positivity) ht 2
  refine h0.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
  rw [second,map_prod,norm_prod,← prod_pow,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [project_constant (folded_ne z hz i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show ‖folded z 1 i‖ ≤ (1+‖folded z 1 i‖)/2 by linarith [folded_small z i]) (sq_nonneg _))
  by_cases hi : i ∈ large z 1
  · rw [max_eq_right (large_gt z le_rfl hi).le,folded,ite_eq_left hi,Complex.norm_conj,
      norm_inv,sq,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hz i)),mul_one]
  · have hc : ‖z i‖ ≤ 1 := by simpa [folded,hi] using folded_small z i
    rw [folded,ite_eq_right hi,max_eq_left hc,one_pow,one_mul]

private theorem flat_of_lower {B : Series} (hc : Contractive B) (hM : 1 ≤ M)
    (hl : 1 ≤ M^2 * ‖constantCoeff B‖) : Flat B (4*(M-1)) := by
  refine ⟨hc,?_⟩
  let x := ‖constantCoeff B‖
  have hx : 1 - 2*(M-1) ≤ x := by
    apply le_of_mul_le_mul_left _ (show 0 < M^2 by nlinarith)
    refine le_trans ?_ hl
    nlinarith only [mul_nonneg (sq_nonneg (M-1)) (show 0 ≤ 2*M+1 by linarith)]
  change 1 - 4*(M-1) ≤ x^2
  nlinarith only [hx,sq_nonneg (x-1)]

theorem transfer (hz : ∀ i, z i ≠ 0) (h0 : 1 ≤ ∏ i, ‖z i‖)
    (ht : ∏ i, max 1 ‖z i‖ ≤ M) (hM : 1 ≤ M) (V : Series) :
    Controlled (powers z - V) (powers (phase ∘ z) - V) (4*(M-1)) := by
  have h₁ := mask_lower z ht (S := 1) le_rfl
  have h₂ : Contractive (second z) := Contractive.prod _ _ fun i _ =>
    project_contractive (folded_ne z hz i) (folded_small z i)
  refine ⟨?_,mask z 1,second z,flat_of_lower (mask_contractive z le_rfl) hM ?_,
    flat_of_lower h₂ hM (second_lower z hz h0 ht),?_⟩
  · simp [powers,moment,Core.NumberTheory.MahlerMeasure.SeriesFilter.resolvent]
  · exact h₁.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hM]) (norm_nonneg _))
  · linear_combination second z * mask_log z (S := 1) le_rfl - mask z 1 * second_log z hz

end TruthMines.Results.AngularLehmer
