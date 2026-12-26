module

public import TruthMines.Results.HybridDensity.Inverse
public import TruthMines.Results.HybridDensity.BandShift
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! # Size of the pole after weighting, uniformly in deleted Euler factors -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open Complex DirichletCharacter HybridDensity
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical

theorem one_add_ne {u : ℝ} (hu : 0 < u) : 1 + (u : ℂ) ≠ 1 := by
  simpa using hu.ne'

theorem zeta_upper {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    u * ‖riemannZeta (1 + (u:ℂ))‖ ≤ 162 := by
  have he := regularL_coarse (1 : DirichletCharacter ℂ 1) (w := 1 + (u:ℂ))
    (by simp; linarith)
  rw [regularL_eq _ (one_add_ne hu), add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hu, LFunction_modOne_eq] at he
  have h : ‖1 + (u:ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by simp [abs_of_pos hu]; linarith)
  refine he.trans ?_
  norm_num
  calc
    _ ≤ 6 * (2 + (1:ℝ)) ^ 3 := by gcongr
    _ = _ := by norm_num

theorem zeta_inv_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, 0 < u → ‖(riemannZeta (1 + (u:ℂ)))⁻¹‖ ≤ C * u := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hc : ContinuousOn (fun u : ℝ => (poleFreeLFunction χ (1 + u))⁻¹) (Set.Icc 0 1) := by
    apply ContinuousOn.inv₀
    · exact ((differentiable_poleFreeLFunction χ).continuous.comp
        (continuous_const.add Complex.continuous_ofReal)).continuousOn
    · intro u hu
      exact poleFreeLFunction_ne_zero_of_one_le_re χ (by simp [hu.1])
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B,hB,hl⟩ := uniformL
  refine ⟨max B D,hB.trans (le_max_left _ _),fun u hu => ?_⟩
  rw [← LFunction_modOne_eq (χ := χ)]
  rcases le_total u 1 with hub|hub
  · rw [← invChar_eq χ (one_add_ne hu),invChar,ite_eq_left (show χ = 1 from rfl),
      add_sub_cancel_left, div_eq_mul_inv,norm_mul,norm_real,Real.norm_eq_abs,
      abs_of_pos hu,mul_comm u]
    exact mul_le_mul_of_nonneg_right ((hD u ⟨hu.le,hub⟩).trans (le_max_right _ _)) hu.le
  have hz := (hl _ χ (1 + (u:ℂ)) (by simp; linarith)).2
  have hn : 0 < ‖LFunction χ (1+u)‖ := pos_of_mul_pos_left
    (lt_of_lt_of_le zero_lt_one hz) (by linarith : 0 ≤ B)
  rw [norm_inv]
  refine (le_trans ((inv_le_iff_one_le_mul₀ hn).mpr (by rwa [mul_comm] : 1 ≤ B * _))
    (le_max_left B D)).trans ?_
  exact le_mul_of_one_le_right (le_trans (by linarith) (le_max_left B D)) hub

private theorem deleted_bound (q : ℕ) {h : ℝ} (hh : 0 < h) :
    ‖∏ p ∈ q.primeFactors, (1 - (p:ℂ)⁻¹)‖ ≤
      ‖∏ p ∈ q.primeFactors, (1 - (p:ℂ) ^ (-(1+(h:ℂ))))‖ := by
  rw [norm_prod,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have h2 : (p:ℝ)^(-(1+h)) ≤ (p:ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h3 := inv_le_one_of_one_le₀ h1
  rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← ofReal_add,← ofReal_neg,
    ← ofReal_cpow (Nat.cast_nonneg _), ← ofReal_inv,← ofReal_sub,← ofReal_sub,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h3),
    abs_of_nonneg (sub_nonneg.mpr (h2.trans h3))]
  linarith

theorem residue_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (h : ℝ), 0 < h →
      ‖regularL χ 1 * invChar χ (1 + h)‖ ≤ if χ = 1 then C*h else 0 := by
  obtain ⟨C,hC,hz⟩ := zeta_inv_bound
  refine ⟨C,hC,?_⟩
  intro q _ χ h hh
  by_cases hc : χ = 1
  · subst χ
    rw [ite_eq_left rfl, invChar_eq _ (one_add_ne hh), norm_mul]
    simp only [regularL, poleFreeLFunction, ite_true, LFunctionTrivChar₁, Function.update_self]
    rw [← show LFunctionTrivChar q = LFunction (1 : DirichletCharacter ℂ q) from rfl,
      LFunctionTrivChar_eq_mul_riemannZeta (N := q) (one_add_ne hh), mul_inv,
      norm_mul, ← mul_assoc]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hz _ hh)
    rw [norm_inv]
    refine (mul_le_mul_of_nonneg_right (deleted_bound q hh) (by positivity)).trans ?_
    exact mul_inv_le_one
  · simp [regularL,hc]

end TruthMines.Results.HybridDensity.LogFree
