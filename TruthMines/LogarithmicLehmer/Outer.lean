module

public import TruthMines.LogarithmicLehmer.Approximation
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reflecting the zeros inside the unit disk
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

variable {P : ℂ[X]}

private theorem reflect_norm {z : ℂ} (hz : ‖z‖ = 1) (b : ℂ) :
    ‖1 - conj b*z‖ = ‖z-b‖ := by
  have he : conj (z-b) * z = 1 - conj b*z := by
    rw [map_sub,sub_mul,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  rw [← he,norm_mul,Complex.norm_conj,hz,mul_one]

private theorem ray_approx {R : ℂ[X]} (h : Approx R) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    Approx ((1 - C (conj b) * X) * R) := by
  by_cases hn : b = 0
  · simpa [hn]
  have hc : conj b ≠ 0 := by simp [hn]
  have he : 1 - C (conj b) * X = C (-conj b) * (X-C (conj b)⁻¹) := by
    rw [mul_sub,map_neg,neg_mul,neg_mul,← map_mul,mul_inv_cancel₀ hc,map_one]
    ring
  have hi : 1 ≤ ‖(conj b)⁻¹‖ := by
    rw [norm_inv,Complex.norm_conj]
    exact one_le_inv₀ (norm_pos_iff.mpr hn) |>.mpr hb
  rw [he,mul_assoc]
  exact (h.adjoin hi).scale (neg_ne_zero.mpr hc)

private def Companion (P : ℂ[X]) :=
  ∃ R : ℂ[X], Approx R ∧ ‖R.eval 0‖ = P.mahlerMeasure ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ = ‖P.eval z‖

private theorem next (h : Companion P) (b : ℂ) : Companion ((X-C b)*P) := by
  obtain ⟨R,ha,h₀,he⟩ := h
  rcases le_total ‖b‖ 1 with hb|hb
  · refine ⟨(1-C (conj b)*X)*R,ray_approx ha hb,?_,?_⟩
    · simp [mahlerMeasure_mul,mahlerMeasure_X_sub_C,max_eq_left hb,h₀]
    · intro z hz
      simp only [eval_mul,eval_sub,eval_X,eval_one,eval_C,norm_mul,reflect_norm hz,he z hz]
  · refine ⟨(X-C b)*R,ha.adjoin hb,?_,?_⟩
    · simp [mahlerMeasure_mul,mahlerMeasure_X_sub_C,max_eq_right hb,h₀]
    · intro z hz; simp only [eval_mul,norm_mul,he z hz]

private theorem factored (s : Multiset ℂ) :
    Companion (s.map (fun b => X-C b)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,approx_one,by simp,by simp⟩
  | cons b s ih => simpa only [Multiset.map_cons,Multiset.prod_cons] using next ih b

/-- An outer polynomial with the same boundary modulus. The approximation
property also covers multiple roots on the unit circle. -/
theorem outer (hp : P ≠ 0) :
    ∃ R : ℂ[X], Approx R ∧ ‖R.coeff 0‖ = P.mahlerMeasure ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ = ‖P.eval z‖ := by
  have hh : Companion P := by
    rw [(IsAlgClosed.splits P).eq_prod_roots]
    obtain ⟨R,ha,h₀,he⟩ := factored P.roots
    refine ⟨C P.leadingCoeff * R,ha.scale (leadingCoeff_ne_zero.mpr hp),?_,?_⟩
    · rw [eval_mul,eval_C,norm_mul,h₀,mahlerMeasure_mul,mahlerMeasure_const]
    · intro z hz; rw [eval_mul,eval_mul,norm_mul,norm_mul,he z hz]
  simpa only [Companion,coeff_zero_eq_eval_zero] using hh

end TruthMines.LogarithmicLehmer
