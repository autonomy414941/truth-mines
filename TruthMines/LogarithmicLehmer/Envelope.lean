module

public import TruthMines.LogarithmicLehmer.Height

/-!
# A common outer denominator for the two bounded series
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

variable {P Q D : ℤ[X]} {T : ℂ[X]}

private theorem test_polynomial (h₀ : D.coeff 0 = 1) :
    ∃ J : ℂ[X], J.coeff 0 = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖J.eval z‖ ≤ ‖(liftC D).eval z‖ := by
  have hn : D ≠ 0 := by rintro rfl; simp at h₀
  have hl := leadingCoeff_ne_zero.mpr hn
  have hc : 1 ≤ ‖(D.leadingCoeff : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hl
  refine ⟨C (D.leadingCoeff:ℂ)⁻¹ * liftC D.reverse,?_,?_⟩
  · rw [coeff_C_mul,liftC,coeff_map,coeff_zero_reverse,Int.coe_castRingHom,
      inv_mul_cancel₀ (by exact_mod_cast hl)]
  · intro z hz
    rw [eval_mul,eval_C,norm_mul,reverse_modulus D hz,norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)

private theorem dom_ne {Y : ℂ[X]} (h : Y.coeff 0 = 1)
    (ht : ∀ z : ℂ, ‖z‖ = 1 → ‖Y.eval z‖ ≤ ‖T.eval z‖) : T ≠ 0 := by
  intro he
  have hh := (prefix_sq Y 1).trans (squares_mono ht)
  norm_num [he,h,squares] at hh

theorem envelope (P : ℤ[X]) (h₀ : D.coeff 0 = 1)
    (he : ∀ z : ℂ, ‖z‖ = 1 → ‖(liftC D).eval z‖ = ‖(liftC Q).eval z‖) :
    ∃ J R : ℂ[X], J.coeff 0 = 1 ∧ combined P Q ≠ 0 ∧ Approx R ∧
      ‖R.coeff 0‖ = (combined P Q).mahlerMeasure ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖(liftC P * J).eval z‖ ≤ ‖R.eval z‖) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖(liftC D * J).eval z‖ ≤ ‖R.eval z‖) := by
  obtain ⟨J,hj,hb⟩ := test_polynomial h₀
  have h₁ : (liftC D * J).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
      hj,liftC,coeff_map,h₀,map_one,one_mul]
  have h₂ (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(liftC D * J).eval z‖ ≤ ‖(combined P Q).eval z‖ := by
    rw [combined_norm P Q hz,eval_mul,norm_mul]
    refine (mul_le_mul_of_nonneg_left (hb _ hz) (norm_nonneg _)).trans ?_
    rw [he z hz,← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hn := dom_ne h₁ h₂
  obtain ⟨R,hr,hc,hm⟩ := outer hn
  refine ⟨J,R,hj,hn,hr,hc,?_,fun z hz => (h₂ z hz).trans_eq (hm z hz).symm⟩
  intro z hz
  rw [hm z hz,combined_norm P Q hz,eval_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (hb _ hz) (norm_nonneg _)).trans ?_
  rw [he z hz]
  nlinarith only [sq_nonneg (‖(liftC P).eval z‖ - ‖(liftC Q).eval z‖),
    sq_nonneg ‖(liftC P).eval z‖,sq_nonneg ‖(liftC Q).eval z‖]

end TruthMines.LogarithmicLehmer
