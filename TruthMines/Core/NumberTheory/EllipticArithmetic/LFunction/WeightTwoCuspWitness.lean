module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoAnalyticL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete weight-two Fricke cusp-form witness on `Γ₀(24)`

Constructs the classical weight-two cusp form
`f₂₄(z) = (1 / 4) (θ(2z)² θ(12z)² - θ(4z)² θ(6z)²) ∈ S₂(Γ₀(24))`
directly from Mathlib's `jacobiTheta`, proves unconditionally (with zero `sorry` and no
import outside `Core` and Mathlib) that:

* `f₂₄` is holomorphic, `Γ₀(24)`-invariant, and vanishes at every cusp of `Γ₀(24)`;
* `weightTwoCoeffs f₂₄ 1 = 1`, hence `f₂₄ ≠ 0`;
* `IsFrickeEigenform f₂₄ (-1)` (global root number `w = +1`);
* `analyticL f₂₄` and `completedL f₂₄` satisfy the Fricke functional equation and have even
  finite analytic order of vanishing at `s = 1`;
* twisting by the primitive quadratic Dirichlet character `χ₁₃` modulo `13` (coprime to `24`,
  with `χ₁₃(-24) = χ₁₃(2) = -1`) gives `twistedAnalyticL f₂₄ χ₁₃ 1 = 0` and odd finite
  analytic order of vanishing at `s = 1`.

This provides a self-contained non-vacuous instantiation of `WeightTwoAnalyticL` inside
`TruthMines/Core` (it does not prove modularity of an elliptic curve). A related level-24
theta-product construction (`x024CuspForm`) also exists outside `Core` in
`TruthMines/CyclicCubicTwoPartBsd/X024ModularFormAndPeriod.lean`, which `Core` cannot import.
-/

public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoCuspWitness

open Complex Filter Set Topology UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open scoped BigOperators MatrixGroups Real
open TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist.AnalyticCompletion
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAnalyticL

private def chi4 (n : ℤ) : ℂ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private theorem chi4_one : chi4 1 = 1 := by norm_num [chi4]
private theorem chi4_neg (n : ℤ) : chi4 (-n) = -chi4 n := by
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hn with h | h | h | h <;> simp [chi4, h, show (-n) % 4 = (4 - n % 4) % 4 by omega]

private theorem chi4_add_two_mul (n c : ℤ) (hn : n % 2 = 1) (hc : c % 2 = 0) :
    chi4 (n + 2 * c) = chi4 n := by
  unfold chi4
  have : (n + 2 * c) % 4 = n % 4 := by omega
  rw [this]

private theorem chi4_mul (m n : ℤ) : chi4 (m * n) = chi4 m * chi4 n := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hprod : (m * n) % 4 = ((m % 4) * (n % 4)) % 4 := Int.mul_emod m n 4
  unfold chi4
  rw [hprod]
  rcases hm with h1 | h1 | h1 | h1 <;> rcases hn with h2 | h2 | h2 | h2 <;>
    simp [h1, h2]

private theorem chi4_sq_of_odd {n : ℤ} (hn : n % 2 = 1) : chi4 n * chi4 n = 1 := by
  have : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases this with h | h <;> simp [chi4, h]

private theorem chi4_of_even {n : ℤ} (hn : n % 2 = 0) : chi4 n = 0 := by
  have : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases this with h | h <;> simp [chi4, h]

private theorem chi4_congr {m n : ℤ} (h : m % 4 = n % 4) : chi4 m = chi4 n := by
  simp [chi4, h]

private theorem chi4_add_mul_two_of_even {n c : ℤ} (hn : n % 2 = 1) (hc : c % 2 = 0) :
    chi4 (n + c) = chi4 n * (if c % 4 = 2 then -1 else 1) := by
  have hn' : n % 4 = 1 ∨ n % 4 = 3 := by omega
  have hc' : c % 4 = 0 ∨ c % 4 = 2 := by omega
  rcases hn' with h1 | h1 <;> rcases hc' with h2 | h2 <;>
    simp [chi4, h1, h2, show (n + c) % 4 = (n % 4 + c % 4) % 4 by omega]

/-! ### Section 1: `θ(z)²` and its weight-one slash transformations -/

private theorem tendsto_im_atImInfty' : Tendsto UpperHalfPlane.im atImInfty atTop :=
  tendsto_comap

private theorem denom_SL_eq (γ : SL(2, ℤ)) (z : ℍ) :
    denom (γ : GL (Fin 2) ℝ) z = (γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ) := by
  simp [denom]

private theorem SL_smul_coe' (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) / denom (γ : GL (Fin 2) ℝ) z := by
  have hdet : 0 < ((γ : GL (Fin 2) ℝ)).det.val := by
    change 0 < (γ.1.map (Int.castRingHom ℝ)).det
    have h1 := γ.prop
    rw [Matrix.det_fin_two] at h1 ⊢
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    exact_mod_cast (show (0 : ℤ) < γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 by omega)
  change (((γ : GL (Fin 2) ℝ) • z : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [num, denom]

private theorem denom_T_zpow' (n : ℤ) (z : ℍ) :
    denom ((ModularGroup.T ^ n : SL(2, ℤ)) : GL (Fin 2) ℝ) z = 1 := by
  rw [denom_SL_eq, ModularGroup.coe_T_zpow]
  simp

private theorem denom_T' (z : ℍ) :
    denom ((ModularGroup.T : SL(2, ℤ)) : GL (Fin 2) ℝ) z = 1 := by
  simpa using denom_T_zpow' 1 z

private theorem SL_neg_one_smul' (z : ℍ) : (-1 : SL(2, ℤ)) • z = z := by
  apply UpperHalfPlane.ext
  rw [SL_smul_coe', denom_SL_eq]
  simp

private def thetaSq (z : ℍ) : ℂ := jacobiTheta (z : ℂ) ^ 2

private theorem thetaSq_S_slash : thetaSq ∣[(1 : ℤ)] ModularGroup.S = (-Complex.I) • thetaSq := by
  ext z
  rw [SL_slash_apply, ModularGroup.denom_S, zpow_neg_one]
  simp only [Pi.smul_apply, smul_eq_mul, thetaSq]
  have hS := jacobiTheta_S_smul z
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hsq : ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -Complex.I * (z : ℂ) := by
    rw [sq, ← Complex.cpow_add _ _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz)]
    norm_num
  rw [hS, mul_pow, hsq]
  field_simp [hz]

private theorem thetaSq_T_sq_slash : thetaSq ∣[(1 : ℤ)] (ModularGroup.T ^ 2) = thetaSq := by
  ext z
  have hden : denom ((ModularGroup.T ^ 2 : SL(2, ℤ)) : GL (Fin 2) ℝ) z = 1 :=
    denom_T_zpow' 2 z
  rw [SL_slash_apply, hden, zpow_neg_one, inv_one, mul_one, thetaSq, thetaSq,
    jacobiTheta_T_sq_smul]

private theorem thetaSq_neg_one_slash : thetaSq ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • thetaSq := by
  ext z
  have hden : denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) z = -1 := by
    rw [denom_SL_eq]; simp
  rw [SL_slash_apply, hden, SL_neg_one_smul']
  simp

private theorem jacobiTheta_add_one_eq {w : ℂ} (hw : 0 < w.im) :
    jacobiTheta (w + 1) = 2 * jacobiTheta (4 * w) - jacobiTheta w := by
  have hw1 : 0 < (w + 1).im := by simpa using hw
  have hw4 : 0 < (4 * w).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hw
  have hs0 := hasSum_nat_jacobiTheta hw
  have hs1 := hasSum_nat_jacobiTheta hw1
  have hs4 := hasSum_nat_jacobiTheta hw4
  have hsum : HasSum
      (fun n : ℕ ↦ cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * w) +
        cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * (w + 1)))
      ((jacobiTheta w - 1) / 2 + (jacobiTheta (w + 1) - 1) / 2) := hs0.add hs1
  have hterm (n : ℕ) :
      cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * w) +
        cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * (w + 1)) =
      if Odd (n + 1) then 0 else 2 * cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * w) := by
    have hsplit : cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * (w + 1)) =
        (-1 : ℂ) ^ ((n + 1) ^ 2) * cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * w) := by
      rw [mul_add, mul_one, Complex.exp_add, mul_comm (cexp _)]
      congr 1
      have : π * Complex.I * ((n : ℂ) + 1) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℂ) * (π * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hsplit]
    by_cases hodd : Odd (n + 1)
    · rw [ite_eq_left hodd, (hodd.pow (n := 2)).neg_one_pow]; ring
    · have hev : Even ((n + 1) ^ 2) := (Nat.not_odd_iff_even.mp hodd).pow_of_ne_zero (by decide)
      rw [ite_eq_right hodd, hev.neg_one_pow]; ring
  have hev_sum : HasSum (fun k : ℕ ↦ 2 * cexp (π * Complex.I * ((k : ℂ) + 1) ^ 2 * (4 * w)))
      (2 * ((jacobiTheta (4 * w) - 1) / 2)) := hs4.mul_left 2
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by dsimp at h; omega
  have heq_f : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1) →
      (if Odd (n + 1) then (0 : ℂ) else 2 * cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * w)) = 0 := by
    intro n hn
    apply ite_eq_left
    by_contra hno
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hno
    have hm_pos : 0 < m := by omega
    exact hn ⟨m - 1, by dsimp; omega⟩
  have hcomp : HasSum
      (fun n : ℕ ↦ if Odd (n + 1) then (0 : ℂ)
        else 2 * cexp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * w))
      (2 * ((jacobiTheta (4 * w) - 1) / 2)) := by
    refine (Function.Injective.hasSum_iff hinj heq_f).mp ?_
    refine hev_sum.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_def]
    have hnot : ¬ Odd (2 * k + 1 + 1) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by ring⟩
    rw [ite_eq_right hnot]
    congr 2; push_cast; ring
  have hlim := (hsum.congr_fun fun n ↦ (hterm n).symm).unique hcomp
  linear_combination 2 * hlim

private theorem tendsto_jacobiTheta_comp_atImInfty {g : ℍ → ℂ}
    (hg : Tendsto (fun z : ℍ ↦ (g z).im) atImInfty atTop) :
    Tendsto (fun z : ℍ ↦ jacobiTheta (g z)) atImInfty (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hexp : Tendsto (fun z : ℍ ↦ Real.exp (-π * (g z).im)) atImInfty (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hg.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
  have hbound : Tendsto (fun z : ℍ ↦ (2 / (1 - Real.exp (-π * (1 : ℝ)))) *
      Real.exp (-π * (g z).im)) atImInfty (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul (2 / (1 - Real.exp (-π * (1 : ℝ))))
  filter_upwards [hg.eventually_ge_atTop (1 : ℝ),
    hbound.eventually (gt_mem_nhds hε)] with z hz1 hzε
  have hpos : 0 < (g z).im := lt_of_lt_of_le zero_lt_one hz1
  rw [Complex.dist_eq]
  have h1 := norm_jacobiTheta_sub_one_le hpos
  have hden_pos : 0 < 1 - Real.exp (-π * (1 : ℝ)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  have hden_le : 1 - Real.exp (-π * (1 : ℝ)) ≤ 1 - Real.exp (-π * (g z).im) := by
    linarith [Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : -π * (g z).im ≤ -π * (1 : ℝ))]
  calc ‖jacobiTheta (g z) - 1‖
      ≤ 2 / (1 - Real.exp (-π * (g z).im)) * Real.exp (-π * (g z).im) := h1
    _ ≤ 2 / (1 - Real.exp (-π * (1 : ℝ))) * Real.exp (-π * (g z).im) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le)
          (Real.exp_pos _).le
    _ < ε := hzε

private theorem tendsto_thetaSq_atImInfty : Tendsto thetaSq atImInfty (𝓝 1) := by
  have h := (tendsto_jacobiTheta_comp_atImInfty tendsto_im_atImInfty').pow 2
  simpa only [one_pow] using (show Tendsto thetaSq atImInfty (𝓝 (1 ^ 2)) from h)

private theorem tendsto_thetaSq_T_atImInfty :
    Tendsto (thetaSq ∣[(1 : ℤ)] ModularGroup.T) atImInfty (𝓝 1) := by
  have heq : (thetaSq ∣[(1 : ℤ)] ModularGroup.T) = fun z : ℍ ↦ jacobiTheta ((z : ℂ) + 1) ^ 2 := by
    ext z
    rw [SL_slash_apply, denom_T', zpow_neg_one, inv_one, mul_one, thetaSq]
    have hsm : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; simp [add_comm]
    change jacobiTheta ((ModularGroup.T • z : ℍ) : ℂ) ^ 2 = _
    rw [hsm]
  rw [heq]
  have him : Tendsto (fun z : ℍ ↦ ((z : ℂ) + 1).im) atImInfty atTop := by
    simpa using tendsto_im_atImInfty'
  simpa only [one_pow] using (tendsto_jacobiTheta_comp_atImInfty him).pow 2

private theorem tendsto_thetaSq_TS_atImInfty :
    Tendsto (thetaSq ∣[(1 : ℤ)] (ModularGroup.T * ModularGroup.S)) atImInfty (𝓝 0) := by
  have heq : (thetaSq ∣[(1 : ℤ)] (ModularGroup.T * ModularGroup.S)) =
      fun z : ℍ ↦ (-Complex.I) * (jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)) ^ 2 := by
    ext z
    rw [SlashAction.slash_mul, SL_slash_apply]
    have hcoe_ts : ((ModularGroup.T • (ModularGroup.S • z) : ℍ) : ℂ) = (-(z : ℂ)⁻¹) + 1 := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.modular_S_smul]
      simp [add_comm]
    have hw_im : 0 < (-(z : ℂ)⁻¹).im := by
      have h1 : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
        rw [UpperHalfPlane.modular_S_smul]; simp
      rw [← h1]
      exact (ModularGroup.S • z).im_pos
    have hj := jacobiTheta_add_one_eq hw_im
    have hS1 : jacobiTheta (-(z : ℂ)⁻¹) = (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta (z : ℂ) := by
      have h := jacobiTheta_S_smul z
      have h1 : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
        rw [UpperHalfPlane.modular_S_smul]; simp
      rwa [h1] at h
    let z4 : ℍ := ⟨(z : ℂ) / 4, by simpa using div_pos z.im_pos (by norm_num : (0 : ℝ) < 4)⟩
    have hS4 : jacobiTheta (4 * -(z : ℂ)⁻¹) =
        (-Complex.I * (z4 : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta (z4 : ℂ) := by
      have h := jacobiTheta_S_smul z4
      have h1 : ((ModularGroup.S • z4 : ℍ) : ℂ) = 4 * -(z : ℂ)⁻¹ := by
        rw [UpperHalfPlane.modular_S_smul]
        change (-(z4 : ℂ))⁻¹ = 4 * -(z : ℂ)⁻¹
        change (-((z : ℂ) / 4))⁻¹ = 4 * -(z : ℂ)⁻¹
        field_simp [z.ne_zero]
      rwa [h1] at h
    have hsqrt4 : (-Complex.I * (z4 : ℂ)) ^ (1 / 2 : ℂ) =
        (1 / 2 : ℂ) * (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) := by
      have hw_ne : -Complex.I * (z : ℂ) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero
      have harg : -Complex.I * (z4 : ℂ) = ((1 / 4 : ℝ) : ℂ) * (-Complex.I * (z : ℂ)) := by
        change -Complex.I * ((z : ℂ) / 4) = _; push_cast; ring
      rw [harg, Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hw_ne),
        Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4) hw_ne,
        add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hw_ne]
      congr 1
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        ← Real.sqrt_eq_rpow]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [h4]
    rw [hS4, hS1, hsqrt4] at hj
    have hval : jacobiTheta (-(z : ℂ)⁻¹ + 1) =
        (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * (jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)) := by
      change _ = _ * (jacobiTheta (z4 : ℂ) - jacobiTheta (z : ℂ))
      linear_combination hj
    have hsq : ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -Complex.I * (z : ℂ) := by
      rw [sq, ← Complex.cpow_add _ _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero)]
      norm_num
    have hden_s : denom (ModularGroup.S : SL(2, ℤ)) z = (z : ℂ) := by simp [ModularGroup.denom_S]
    change (thetaSq ∣[(1 : ℤ)] ModularGroup.T) (ModularGroup.S • z) *
      (denom (ModularGroup.S : SL(2, ℤ)) z) ^ (-1 : ℤ) = _
    rw [SL_slash_apply, denom_T', zpow_neg_one, inv_one, mul_one, thetaSq,
      show ((ModularGroup.T • (ModularGroup.S • z) : ℍ) : ℂ) = -(z : ℂ)⁻¹ + 1 from hcoe_ts,
      hval, mul_pow, hsq, hden_s, zpow_neg_one]
    field_simp [z.ne_zero]
  rw [heq]
  have h1 := tendsto_jacobiTheta_comp_atImInfty
    (show Tendsto (fun z : ℍ ↦ ((z : ℂ) / 4).im) atImInfty atTop by
      have : (fun z : ℍ ↦ ((z : ℂ) / 4).im) = fun z : ℍ ↦ z.im * (1 / 4 : ℝ) := by
        funext z; simp [div_eq_mul_inv]
      rw [this]
      exact tendsto_im_atImInfty'.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4))
  have h2 := tendsto_jacobiTheta_comp_atImInfty tendsto_im_atImInfty'
  simpa using ((h1.sub h2).pow 2).const_mul (-Complex.I)

private def thetaCuspLimit (a c : ℤ) : ℂ :=
  if c % 2 = 0 then chi4 a else if a % 2 = 0 then -Complex.I * chi4 c else 0

private theorem thetaCuspLimit_neg (a c : ℤ) :
    thetaCuspLimit (-a) (-c) = -thetaCuspLimit a c := by
  unfold thetaCuspLimit
  have hc : (-c) % 2 = 0 ↔ c % 2 = 0 := by omega
  have ha : (-a) % 2 = 0 ↔ a % 2 = 0 := by omega
  simp only [hc, ha, chi4_neg]
  split_ifs <;> ring

private theorem thetaCuspLimit_S (a c : ℤ) :
    thetaCuspLimit (-c) a = -Complex.I * thetaCuspLimit a c := by
  unfold thetaCuspLimit
  by_cases hc : c % 2 = 0
  · have hnc : (-c) % 2 = 0 := by omega
    by_cases ha : a % 2 = 0
    · simp [hc, ha, chi4_of_even ha, chi4_of_even (show (-c) % 2 = 0 from hnc)]
    · simp [hc, hnc, ha]
  · have hnc : ¬ (-c) % 2 = 0 := by omega
    by_cases ha : a % 2 = 0
    · simp only [hc, ha, ↓reduceIte, chi4_neg]
      linear_combination -chi4 c * Complex.I_sq
    · simp [hc, ha]

private theorem thetaCuspLimit_T_sq (a c : ℤ) (hdet : ¬ (a % 2 = 0 ∧ c % 2 = 0)) :
    thetaCuspLimit (a + 2 * c) c = thetaCuspLimit a c := by
  unfold thetaCuspLimit
  by_cases hc : c % 2 = 0
  · have ha : a % 2 = 1 := by omega
    simp [hc, chi4_add_two_mul a c ha hc]
  · simp [hc]

private theorem thetaSq_T_zpow_two_mul (k : ℤ) :
    thetaSq ∣[(1 : ℤ)] ((ModularGroup.T ^ 2) ^ k) = thetaSq := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, SlashAction.slash_mul, ih, thetaSq_T_sq_slash]
  | pred n ih =>
    rw [zpow_sub_one, SlashAction.slash_mul, ih]
    have h := congrArg (fun f : ℍ → ℂ ↦ f ∣[(1 : ℤ)] (ModularGroup.T ^ 2)⁻¹) thetaSq_T_sq_slash
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] at h
    exact h.symm

private theorem tendsto_thetaSq_slash_atImInfty (γ : SL(2, ℤ)) :
    Tendsto (thetaSq ∣[(1 : ℤ)] γ) atImInfty (𝓝 (thetaCuspLimit (γ 0 0) (γ 1 0))) := by
  suffices ∀ n : ℕ, ∀ g : SL(2, ℤ), (g 1 0).natAbs = n →
      Tendsto (thetaSq ∣[(1 : ℤ)] g) atImInfty (𝓝 (thetaCuspLimit (g 0 0) (g 1 0))) by
    exact this (γ 1 0).natAbs γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hgn
    set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
    have hdet : a * d - b * c = 1 := by
      have := g.prop; rwa [Matrix.det_fin_two] at this
    have hnot_even : ¬ (a % 2 = 0 ∧ c % 2 = 0) := by
      rintro ⟨ha, hc⟩
      have ha2 : 2 ∣ a := Int.dvd_of_emod_eq_zero ha
      have hc2 : 2 ∣ c := Int.dvd_of_emod_eq_zero hc
      have h21 : (2 : ℤ) ∣ 1 := by rw [← hdet]; exact dvd_sub (dvd_mul_of_dvd_left ha2 d) (dvd_mul_of_dvd_right hc2 b)
      norm_num at h21
    by_cases hc0 : c = 0
    · have had : a * d = 1 := by rw [hc0, mul_zero, sub_zero] at hdet; exact hdet
      have ha_pm : a = 1 ∨ a = -1 := Int.eq_one_or_neg_one_of_mul_eq_one had
      have hT_form (h : SL(2, ℤ)) (h00 : h 0 0 = 1) (h10 : h 1 0 = 0) (h11 : h 1 1 = 1) :
          ∃ m : ℤ, h = ModularGroup.T ^ m := by
        refine ⟨h 0 1, ?_⟩
        ext i j
        rw [ModularGroup.coe_T_zpow]
        fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
      have hpos_case (h : SL(2, ℤ)) (h00 : h 0 0 = 1) (h10 : h 1 0 = 0) (h11 : h 1 1 = 1) :
          Tendsto (thetaSq ∣[(1 : ℤ)] h) atImInfty (𝓝 1) := by
        obtain ⟨m, rfl⟩ := hT_form h h00 h10 h11
        let k : ℤ := m / 2
        have hm : m = 2 * k + m % 2 := by omega
        rw [hm, zpow_add, show (ModularGroup.T ^ (2 * k) : SL(2, ℤ)) = (ModularGroup.T ^ 2) ^ k by
          rw [← zpow_natCast ModularGroup.T 2, ← zpow_mul]; norm_num,
          SlashAction.slash_mul, thetaSq_T_zpow_two_mul]
        have hr : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hr with hr | hr
        · rw [hr, zpow_zero, SlashAction.slash_one]; exact tendsto_thetaSq_atImInfty
        · rw [hr, zpow_one]; exact tendsto_thetaSq_T_atImInfty
      rcases ha_pm with ha1 | ha1
      · have hd1 : d = 1 := by rw [ha1, one_mul] at had; exact had
        simpa [thetaCuspLimit, hc0, ha1, chi4_one] using hpos_case g ha1 hc0 hd1
      · have hd1 : d = -1 := by rw [ha1, neg_one_mul] at had; omega
        have hng := hpos_case (-g) (by simp [a, ha1]) (by simp [c, hc0]) (by simp [d, hd1])
        have heq : (thetaSq ∣[(1 : ℤ)] g) = (-1 : ℂ) • (thetaSq ∣[(1 : ℤ)] (-g)) := by
          have hg_eq : g = (-1 : SL(2, ℤ)) * (-g) := by simp
          conv_lhs => rw [hg_eq]
          rw [SlashAction.slash_mul, thetaSq_neg_one_slash, SL_smul_slash]
        rw [heq]
        have hlim : Tendsto ((-1 : ℂ) • (thetaSq ∣[(1 : ℤ)] (-g))) atImInfty (𝓝 (-1)) := by
          have h1 : Tendsto (-(thetaSq ∣[(1 : ℤ)] (-g))) atImInfty (𝓝 (-1)) := hng.neg
          rw [← neg_one_smul ℂ] at h1
          exact h1
        have hrhs : thetaCuspLimit a c = -1 := by
          simp [thetaCuspLimit, hc0, ha1, chi4_neg, chi4_one]
        rw [hrhs]
        exact hlim
    · -- `c ≠ 0`: choose `k` so `|a + 2 * k * c| ≤ |c|`.
      have hc_abs_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
      let r : ℤ := a % (2 * c.natAbs)
      have hr_nn : 0 ≤ r := Int.emod_nonneg a (by omega)
      have hr_lt : r < 2 * c.natAbs := Int.emod_lt_of_pos a (by omega)
      let k₀ : ℤ := -(a / (2 * c.natAbs)) + (if r ≤ c.natAbs then 0 else -1)
      let k : ℤ := if 0 ≤ c then k₀ else -k₀
      let a' : ℤ := a + 2 * k * c
      have hdiv : a = (2 * c.natAbs) * (a / (2 * c.natAbs)) + r := (Int.mul_ediv_add_emod a _).symm
      have ha'_abs : a'.natAbs ≤ c.natAbs := by
        have hkc : k * c = k₀ * (c.natAbs : ℤ) := by
          dsimp [k]; split_ifs with hcpos
          · rw [Int.natAbs_of_nonneg hcpos]
          · have hneg : (c.natAbs : ℤ) = -c := by omega
            rw [hneg]; ring
        have ha'_eq : a' = r + (if r ≤ c.natAbs then 0 else -2 * (c.natAbs : ℤ)) := by
          dsimp [a']; rw [mul_assoc, hkc]; dsimp [k₀]
          split_ifs <;> linarith [hdiv]
        split_ifs at ha'_eq <;> omega
      let g₁ : SL(2, ℤ) := (ModularGroup.T ^ 2) ^ k * g
      have hT2k : ((ModularGroup.T ^ 2) ^ k).1 = !![1, 2 * k; 0, 1] := by
        rw [show ((ModularGroup.T ^ 2) ^ k : SL(2, ℤ)) = ModularGroup.T ^ (2 * k) by
          rw [← zpow_natCast ModularGroup.T 2, ← zpow_mul]; norm_num, ModularGroup.coe_T_zpow]
      have hg₁_00 : g₁ 0 0 = a' := by
        change (((ModularGroup.T ^ 2) ^ k).1 * g.1) 0 0 = a'
        rw [hT2k]; simp [Matrix.mul_apply, Fin.sum_univ_two, a', a, c]
      have hg₁_10 : g₁ 1 0 = c := by
        change (((ModularGroup.T ^ 2) ^ k).1 * g.1) 1 0 = c
        rw [hT2k]; simp [Matrix.mul_apply, Fin.sum_univ_two, c]
      have hslash_g₁ : thetaSq ∣[(1 : ℤ)] g₁ = thetaSq ∣[(1 : ℤ)] g := by
        rw [show g₁ = (ModularGroup.T ^ 2) ^ k * g from rfl, SlashAction.slash_mul,
          thetaSq_T_zpow_two_mul]
      have hlim_eq : thetaCuspLimit (g₁ 0 0) (g₁ 1 0) = thetaCuspLimit a c := by
        rw [hg₁_00, hg₁_10]
        dsimp [a']
        rw [mul_assoc, mul_comm k c, ← mul_assoc]
        induction k using Int.induction_on with
        | zero => simp
        | succ j ihj =>
          rw [show a + 2 * c * ((j : ℤ) + 1) = (a + 2 * c * (j : ℤ)) + 2 * c by ring,
            thetaCuspLimit_T_sq _ _ (by
              rintro ⟨h1, h2⟩
              exact hnot_even ⟨Int.emod_eq_zero_of_dvd (by
                have h1' : (2 : ℤ) ∣ (a + 2 * c * (j : ℤ)) := Int.dvd_of_emod_eq_zero h1
                have hsub := dvd_sub h1' (dvd_mul_right 2 (c * (j : ℤ)))
                simpa [mul_assoc] using hsub), h2⟩), ihj]
        | pred j ihj =>
          have h := thetaCuspLimit_T_sq (a + 2 * c * (-(j : ℤ) - 1)) c (by
            rintro ⟨h1, h2⟩
            exact hnot_even ⟨Int.emod_eq_zero_of_dvd (by
              have h1' : (2 : ℤ) ∣ (a + 2 * c * (-(j : ℤ) - 1)) := Int.dvd_of_emod_eq_zero h1
              have hsub := dvd_sub h1' (dvd_mul_right 2 (c * (-(j : ℤ) - 1)))
              simpa [mul_assoc] using hsub), h2⟩)
          rw [show a + 2 * c * (-(j : ℤ) - 1) + 2 * c = a + 2 * c * (-(j : ℤ)) by ring] at h
          exact h.symm.trans ihj
      rw [← hslash_g₁, ← hlim_eq]
      by_cases hlt : a'.natAbs < c.natAbs
      · let g₂ : SL(2, ℤ) := ModularGroup.S * g₁
        have hg₂_00 : g₂ 0 0 = -c := by
          change (ModularGroup.S.1 * g₁.1) 0 0 = -c
          simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hg₁_10]
        have hg₂_10 : g₂ 1 0 = a' := by
          change (ModularGroup.S.1 * g₁.1) 1 0 = a'
          simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hg₁_00]
        have hrec := ih a'.natAbs (hgn ▸ hlt) g₂ (by rw [hg₂_10])
        rw [hg₂_00, hg₂_10, ← hg₁_10, ← hg₁_00, thetaCuspLimit_S] at hrec
        have hS_inv : thetaSq ∣[(1 : ℤ)] g₁ = Complex.I • (thetaSq ∣[(1 : ℤ)] g₂) := by
          change thetaSq ∣[(1 : ℤ)] g₁ = Complex.I • (thetaSq ∣[(1 : ℤ)] (ModularGroup.S * g₁))
          have hmul_s : thetaSq ∣[(1 : ℤ)] (ModularGroup.S * g₁) =
              (thetaSq ∣[(1 : ℤ)] ModularGroup.S) ∣[(1 : ℤ)] g₁ := SlashAction.slash_mul _ _ _ _
          rw [hmul_s, thetaSq_S_slash, SL_smul_slash, smul_smul,
            show Complex.I * (-Complex.I) = 1 by simp, one_smul]
        rw [hS_inv]
        have hmul := hrec.const_mul Complex.I
        rwa [← mul_assoc, show Complex.I * (-Complex.I) = 1 by simp, one_mul] at hmul
      · have heq_abs : a'.natAbs = c.natAbs := le_antisymm ha'_abs (not_lt.mp hlt)
        have hdet₁ : g₁ 0 0 * g₁ 1 1 - g₁ 0 1 * g₁ 1 0 = 1 := by
          have := g₁.prop; rwa [Matrix.det_fin_two] at this
        rw [hg₁_00, hg₁_10] at hdet₁
        have hc1 : c.natAbs = 1 := by
          have hdvd : (c.natAbs : ℤ) ∣ 1 := by
            rw [← hdet₁]
            exact dvd_sub (dvd_mul_of_dvd_left (by
              rcases Int.natAbs_eq_natAbs_iff.mp heq_abs with h | h
              · exact h ▸ Int.natCast_dvd.mpr dvd_rfl
              · exact h ▸ (Int.natCast_dvd.mpr dvd_rfl).neg_right) _)
              (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr dvd_rfl) _)
          have hle : (c.natAbs : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
          omega
        have ha1 : a' = 1 ∨ a' = -1 := by
          have : a'.natAbs = 1 := heq_abs.trans hc1
          exact Int.natAbs_eq_iff.mp this
        have hc_pm : c = 1 ∨ c = -1 := Int.natAbs_eq_iff.mp hc1
        -- Handle `(a', c) = (1, 1), (-1, -1), (1, -1), (-1, 1)` via `T * S`!
        have hTS_case (h : SL(2, ℤ)) (h00 : h 0 0 = 1) (h10 : h 1 0 = 1) :
            Tendsto (thetaSq ∣[(1 : ℤ)] h) atImInfty (𝓝 0) := by
          let m : ℤ := h 1 1
          have hdeth : 1 * m - h 0 1 * 1 = 1 := by
            have := h.prop; rw [Matrix.det_fin_two, h00, h10] at this; exact this
          have hfac : h = (ModularGroup.T * ModularGroup.S) * ModularGroup.T ^ m := by
            ext i j
            change h.1 i j = ((ModularGroup.T.1 * ModularGroup.S.1) * (ModularGroup.T ^ m).1) i j
            rw [ModularGroup.coe_T, ModularGroup.coe_S, ModularGroup.coe_T_zpow]
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, m]
            linarith
          rw [hfac, SlashAction.slash_mul]
          have hshift : Tendsto (fun z : ℍ ↦ ModularGroup.T ^ m • z) atImInfty atImInfty := by
            rw [atImInfty, tendsto_comap_iff]
            refine tendsto_im_atImInfty'.congr fun z ↦ ?_
            have hsm : ModularGroup.T ^ m • z = (m : ℝ) +ᵥ z := UpperHalfPlane.modular_T_zpow_smul z m
            change z.im = (ModularGroup.T ^ m • z).im
            rw [hsm]; simp
          refine (tendsto_thetaSq_TS_atImInfty.comp hshift).congr fun z ↦ ?_
          rw [SL_slash_apply, denom_T_zpow', zpow_neg_one, inv_one, mul_one]
          rfl
        have h11_zero : thetaCuspLimit (g₁ 0 0) (g₁ 1 0) = 0 := by
          rw [hg₁_00, hg₁_10]
          rcases ha1 with ha1 | ha1 <;> rcases hc_pm with hc1' | hc1' <;>
            simp [thetaCuspLimit, ha1, hc1']
        rw [h11_zero]
        rcases ha1 with ha1 | ha1 <;> rcases hc_pm with hc1' | hc1'
        · exact hTS_case g₁ (hg₁_00.trans ha1) (hg₁_10.trans hc1')
        · have hS := hTS_case (ModularGroup.S * g₁)
            (by change (ModularGroup.S.1 * g₁.1) 0 0 = 1
                simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hg₁_10, hc1'])
            (by change (ModularGroup.S.1 * g₁.1) 1 0 = 1
                simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hg₁_00, ha1])
          rw [SlashAction.slash_mul, thetaSq_S_slash, SL_smul_slash] at hS
          have hmul := hS.const_mul Complex.I
          simpa [Pi.smul_def, smul_eq_mul, ← mul_assoc, show Complex.I * (-Complex.I) = 1 by simp] using hmul
        · have hS := hTS_case (-(ModularGroup.S * g₁))
            (by change -((ModularGroup.S.1 * g₁.1) 0 0) = 1
                simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hg₁_10, hc1'])
            (by change -((ModularGroup.S.1 * g₁.1) 1 0) = 1
                simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hg₁_00, ha1])
          have heq : thetaSq ∣[(1 : ℤ)] (-(ModularGroup.S * g₁)) =
              Complex.I • (thetaSq ∣[(1 : ℤ)] g₁) := by
            rw [show -(ModularGroup.S * g₁) = (-1 : SL(2, ℤ)) * (ModularGroup.S * g₁) by simp,
              SlashAction.slash_mul, thetaSq_neg_one_slash, SL_smul_slash,
              SlashAction.slash_mul, thetaSq_S_slash, SL_smul_slash, smul_smul,
              show (-1 : ℂ) * (-Complex.I) = Complex.I by ring]
          rw [heq] at hS
          have hmul := hS.const_mul (-Complex.I)
          simpa [Pi.smul_def, smul_eq_mul, ← mul_assoc,
            show (-Complex.I) * Complex.I = 1 by simp] using hmul
        · have hn := hTS_case (-g₁) (by simp [hg₁_00, ha1]) (by simp [hg₁_10, hc1'])
          have heq : thetaSq ∣[(1 : ℤ)] (-g₁) = (-1 : ℂ) • (thetaSq ∣[(1 : ℤ)] g₁) := by
            rw [show -g₁ = (-1 : SL(2, ℤ)) * g₁ by simp, SlashAction.slash_mul,
              thetaSq_neg_one_slash, SL_smul_slash]
          rw [heq] at hn
          have hmul := hn.const_mul (-1 : ℂ)
          simpa [Pi.smul_def, smul_eq_mul, ← mul_assoc] using hmul

/-! ### Section 2: `Γ₀(4)` generation and `θ(2m z)²` nebentypus -/

private def gamma0U : SL(2, ℤ) := ⟨!![1, 0; 4, 1], by norm_num [Matrix.det_fin_two]⟩

private theorem thetaSq2_U_slash :
    (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) ^ 2) ∣[(1 : ℤ)] gamma0U =
      fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) ^ 2 := by
  ext z
  rw [SL_slash_apply]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hden : denom (gamma0U : GL (Fin 2) ℝ) z = 4 * (z : ℂ) + 1 := by
    rw [denom_SL_eq]; simp [gamma0U]
  have hden_ne : 4 * (z : ℂ) + 1 ≠ 0 := hden ▸ denom_ne_zero (gamma0U : GL (Fin 2) ℝ) z
  let w : ℍ := ⟨2 * (z : ℂ), by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) z.im_pos⟩
  have hsmul : 2 * ((gamma0U • z : ℍ) : ℂ) =
      ((ModularGroup.S • (ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w)) : ℍ) : ℂ) := by
    simp only [SL_smul_coe', hden, UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_T_zpow_smul,
      UpperHalfPlane.coe_vadd, w]
    simp only [gamma0U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    field_simp [hz, hden_ne]
    rw [show (-(2 ^ 2 * (z : ℂ)) + -1) = -((z : ℂ) * 4 + 1) by ring, div_neg, neg_neg, add_zero]
  change jacobiTheta (2 * ((gamma0U • z : ℍ) : ℂ)) ^ 2 *
    (denom (gamma0U : GL (Fin 2) ℝ) z) ^ (-1 : ℤ) = jacobiTheta (w : ℂ) ^ 2
  rw [hsmul, hden, zpow_neg_one]
  change thetaSq (ModularGroup.S • (ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w))) *
    (4 * (z : ℂ) + 1)⁻¹ = thetaSq w
  have h1 := congrFun thetaSq_S_slash (ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w))
  simp only [SL_slash_apply, ModularGroup.denom_S, zpow_neg_one, Pi.smul_apply, smul_eq_mul] at h1
  have hT_inv : (ModularGroup.T ^ 2 : SL(2, ℤ))⁻¹ = ModularGroup.T ^ (-2 : ℤ) := by
    rw [← zpow_natCast ModularGroup.T 2, ← zpow_neg]; norm_num
  have h2' : thetaSq (ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w)) = thetaSq (ModularGroup.S • w) := by
    have := congrFun (congrArg (fun f : ℍ → ℂ ↦ f ∣[(1 : ℤ)] (ModularGroup.T ^ 2)⁻¹) thetaSq_T_sq_slash)
      (ModularGroup.S • w)
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] at this
    rw [hT_inv, SL_slash_apply, denom_T_zpow', zpow_neg_one, inv_one, mul_one] at this
    exact this.symm
  have h3 := congrFun thetaSq_S_slash w
  simp only [SL_slash_apply, ModularGroup.denom_S, zpow_neg_one, Pi.smul_apply, smul_eq_mul] at h3
  have hw_ne : (w : ℂ) ≠ 0 := w.ne_zero
  have htw_ne : ((ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w) : ℍ) : ℂ) ≠ 0 :=
    UpperHalfPlane.ne_zero _
  have htw_val : ((ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w) : ℍ) : ℂ) =
      (-2 : ℂ) + -(2 * (z : ℂ))⁻¹ := by
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.modular_S_smul]
    simp [w]
  have hprod : ((ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w) : ℍ) : ℂ) * (w : ℂ) =
      -(4 * (z : ℂ) + 1) := by
    rw [htw_val]; change _ * (2 * (z : ℂ)) = _; field_simp [hz]; ring
  have hstep1 : thetaSq (ModularGroup.S • (ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w))) =
      (-Complex.I) * ((ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w) : ℍ) : ℂ) *
        thetaSq (ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w)) := by
    have hmul := congrArg (· * ((ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w) : ℍ) : ℂ)) h1
    simp only [mul_assoc, inv_mul_cancel₀ htw_ne, mul_one] at hmul
    rw [hmul]; ring
  have hstep3 : thetaSq (ModularGroup.S • w) = (-Complex.I) * (w : ℂ) * thetaSq w := by
    have hmul := congrArg (· * (w : ℂ)) h3
    simp only [mul_assoc, inv_mul_cancel₀ hw_ne, mul_one] at hmul
    rw [hmul]; ring
  rw [hstep1, h2', hstep3]
  have hci : (-Complex.I) * (-Complex.I) = -1 := by simp
  calc (-Complex.I) * ((ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w) : ℍ) : ℂ) *
          ((-Complex.I) * (w : ℂ) * thetaSq w) * (4 * (z : ℂ) + 1)⁻¹
      = ((-Complex.I) * (-Complex.I)) *
          (((ModularGroup.T ^ (-2 : ℤ) • (ModularGroup.S • w) : ℍ) : ℂ) * (w : ℂ)) *
          thetaSq w * (4 * (z : ℂ) + 1)⁻¹ := by ring
    _ = (4 * (z : ℂ) + 1) * thetaSq w * (4 * (z : ℂ) + 1)⁻¹ := by rw [hci, hprod]; ring
    _ = thetaSq w := by field_simp [hden_ne]

private def thetaSqScale (m : ℕ) (z : ℍ) : ℂ := jacobiTheta ((m : ℂ) * (z : ℂ)) ^ 2

private theorem thetaSq2_slash_gamma0_four (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 4) :
    thetaSqScale 2 ∣[(1 : ℤ)] γ = chi4 (γ 1 1) • thetaSqScale 2 := by
  have hT : thetaSqScale 2 ∣[(1 : ℤ)] ModularGroup.T = thetaSqScale 2 := by
    ext z
    rw [SL_slash_apply, denom_T', zpow_neg_one, inv_one, mul_one]
    have hsm : ((ModularGroup.T • z : ℍ) : ℂ) = (1 : ℂ) + (z : ℂ) := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; simp
    simp only [thetaSqScale, Nat.cast_ofNat]
    change jacobiTheta (2 * ((ModularGroup.T • z : ℍ) : ℂ)) ^ 2 = _
    rw [hsm, show (2 : ℂ) * ((1 : ℂ) + (z : ℂ)) = 2 + 2 * (z : ℂ) by ring, jacobiTheta_two_add]
  have hneg : thetaSqScale 2 ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • thetaSqScale 2 := by
    ext z
    have hden : denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) z = -1 := by
      rw [denom_SL_eq]; simp
    rw [SL_slash_apply, hden, SL_neg_one_smul']
    simp
  have hmul_law : ∀ g₁ g₂ : SL(2, ℤ), g₁ ∈ Gamma0 4 → g₂ ∈ Gamma0 4 →
      thetaSqScale 2 ∣[(1 : ℤ)] g₁ = chi4 (g₁ 1 1) • thetaSqScale 2 →
      thetaSqScale 2 ∣[(1 : ℤ)] g₂ = chi4 (g₂ 1 1) • thetaSqScale 2 →
      thetaSqScale 2 ∣[(1 : ℤ)] (g₁ * g₂) = chi4 ((g₁ * g₂) 1 1) • thetaSqScale 2 := by
    intro g₁ g₂ hg₁ _ h1 h2
    rw [SlashAction.slash_mul, h1, SL_smul_slash, h2, smul_smul, ← chi4_mul]
    have hc1 : (4 : ℤ) ∣ g₁ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp hg₁)
    obtain ⟨k, hk⟩ := hc1
    have h11 : (g₁ * g₂) 1 1 % 4 = (g₁ 1 1 * g₂ 1 1) % 4 := by
      change (g₁.1 * g₂.1) 1 1 % 4 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hk, show 4 * k * g₂ 0 1 + g₁ 1 1 * g₂ 1 1 = g₁ 1 1 * g₂ 1 1 + (k * g₂ 0 1) * 4 by ring,
        Int.add_mul_emod_self_right]
    rw [chi4_congr h11]
  have hT_zpow (k : ℤ) : thetaSqScale 2 ∣[(1 : ℤ)] (ModularGroup.T ^ k) = thetaSqScale 2 := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, SlashAction.slash_mul, ih, hT]
    | pred n ih =>
      rw [zpow_sub_one, SlashAction.slash_mul, ih]
      have h := congrArg (fun f : ℍ → ℂ ↦ f ∣[(1 : ℤ)] ModularGroup.T⁻¹) hT
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] at h
      exact h.symm
  have hU_zpow (k : ℤ) : thetaSqScale 2 ∣[(1 : ℤ)] (gamma0U ^ k) = thetaSqScale 2 := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, SlashAction.slash_mul, ih]; exact thetaSq2_U_slash
    | pred n ih =>
      rw [zpow_sub_one, SlashAction.slash_mul, ih]
      have h := congrArg (fun f : ℍ → ℂ ↦ f ∣[(1 : ℤ)] gamma0U⁻¹) thetaSq2_U_slash
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] at h
      exact h.symm
  have hT_mem (k : ℤ) : ModularGroup.T ^ k ∈ Gamma0 4 := by
    rw [Gamma0_mem]
    simp [ModularGroup.coe_T_zpow]
  have hU_expl (k : ℤ) : (gamma0U ^ k).1 = !![1, 0; 4 * k, 1] := by
    induction k using Int.induction_on with
    | zero => ext p q; fin_cases p <;> fin_cases q <;> simp
    | succ n ih =>
      rw [zpow_add_one]
      change (gamma0U ^ (n : ℤ)).1 * gamma0U.1 = _
      rw [ih]
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [gamma0U, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    | pred n ih =>
      rw [zpow_sub_one]
      change (gamma0U ^ (-(n : ℤ))).1 * (gamma0U⁻¹).1 = _
      have hUinv : (gamma0U⁻¹).1 = !![1, 0; -4, 1] := by
        ext p q; rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
        fin_cases p <;> fin_cases q <;> simp [gamma0U]
      rw [ih, hUinv]
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hU_mem (k : ℤ) : gamma0U ^ k ∈ Gamma0 4 := by
    rw [Gamma0_mem]
    rw [hU_expl]; change ((4 * k : ℤ) : ZMod 4) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨k, rfl⟩
  have hT_11 (k : ℤ) : (ModularGroup.T ^ k : SL(2, ℤ)) 1 1 = 1 := by
    simp [ModularGroup.coe_T_zpow]
  -- Induction on `|(γ 1 0) / 4|`!
  suffices ∀ n : ℕ, ∀ g : SL(2, ℤ), g ∈ Gamma0 4 → (g 1 0 / 4).natAbs = n →
      thetaSqScale 2 ∣[(1 : ℤ)] g = chi4 (g 1 1) • thetaSqScale 2 by
    exact this (γ 1 0 / 4).natAbs γ hγ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hg hgn
    have h4c : (4 : ℤ) ∣ g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp hg)
    set a := g 0 0; set b := g 0 1; set c' := g 1 0 / 4; set d := g 1 1
    have hc_eq : g 1 0 = 4 * c' := (Int.mul_ediv_cancel' h4c).symm
    have hdet : a * d - b * (4 * c') = 1 := by
      have := g.prop; rw [Matrix.det_fin_two, hc_eq] at this; exact this
    by_cases hc0 : c' = 0
    · have h10 : g 1 0 = 0 := by rw [hc_eq, hc0, mul_zero]
      have had : a * d = 1 := by rw [hc0, mul_zero, mul_zero, sub_zero] at hdet; exact hdet
      have hpos (h : SL(2, ℤ)) (h00 : h 0 0 = 1) (hh10 : h 1 0 = 0) (hh11 : h 1 1 = 1) :
          thetaSqScale 2 ∣[(1 : ℤ)] h = chi4 (h 1 1) • thetaSqScale 2 := by
        have hheq : h = ModularGroup.T ^ (h 0 1) := by
          ext p q
          rw [ModularGroup.coe_T_zpow]
          fin_cases p <;> fin_cases q <;> simp [h00, hh10, hh11]
        rw [hheq, hT_zpow, show ((ModularGroup.T ^ h 0 1 : SL(2, ℤ)) 1 1) = 1 from hT_11 _,
          chi4_one, one_smul]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one had with ha1 | ha1
      · exact hpos g ha1 h10 (by rw [ha1, one_mul] at had; exact had)
      · have hd1 : d = -1 := by rw [ha1, neg_one_mul] at had; omega
        have hn := hpos (-g) (by simp [a, ha1]) (by simp [h10]) (by simp [d, hd1])
        have heq : g = (-1 : SL(2, ℤ)) * (-g) := by simp
        rw [heq, SlashAction.slash_mul, hneg, SL_smul_slash, hn, smul_smul]
        simp [d, hd1, chi4_neg, chi4_one]
    · have hc'_pos : 0 < c'.natAbs := Int.natAbs_pos.mpr hc0
      have ha_odd : a % 2 = 1 := by
        have h2a : ¬ (2 : ℤ) ∣ a := by
          intro h2
          have h21 : (2 : ℤ) ∣ 1 := by
            rw [← hdet]
            exact dvd_sub (dvd_mul_of_dvd_left h2 d)
              (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by norm_num : (2 : ℤ) ∣ 4) c') b)
          norm_num at h21
        omega
      -- Step 1: reduce `a` mod `4 * c'` via `T ^ k` on the left so `|a'| < 2 * |c'|`.
      let r : ℤ := a % (4 * c'.natAbs)
      have hr_nn : 0 ≤ r := Int.emod_nonneg a (by omega)
      have hr_lt : r < 4 * c'.natAbs := Int.emod_lt_of_pos a (by omega)
      let k₀ : ℤ := -(a / (4 * c'.natAbs)) + (if r ≤ 2 * c'.natAbs then 0 else -1)
      let k : ℤ := if 0 ≤ c' then k₀ else -k₀
      let a' : ℤ := a + k * (4 * c')
      have hdiv : a = (4 * c'.natAbs) * (a / (4 * c'.natAbs)) + r := (Int.mul_ediv_add_emod a _).symm
      have ha'_abs : a'.natAbs < 2 * c'.natAbs := by
        have hkc : k * c' = k₀ * (c'.natAbs : ℤ) := by
          dsimp [k]; split_ifs with hcpos
          · rw [Int.natAbs_of_nonneg hcpos]
          · have hneg : (c'.natAbs : ℤ) = -c' := by omega
            rw [hneg]; ring
        have ha'_eq : a' = r + (if r ≤ 2 * c'.natAbs then 0 else -4 * (c'.natAbs : ℤ)) := by
          dsimp [a']; rw [show k * (4 * c') = 4 * (k * c') by ring, hkc]; dsimp [k₀]
          split_ifs <;> linarith [hdiv]
        have ha'_odd : a' % 2 = 1 := by
          have : a' - a = (2 * k * c') * 2 := by dsimp [a']; ring
          omega
        have hr_odd : r % 2 = 1 := by
          let q : ℤ := c'.natAbs * (a / (4 * c'.natAbs))
          have hq : a = r + 4 * q := by dsimp [q]; linarith [hdiv]
          omega
        split_ifs at ha'_eq <;> omega
      have ha'_pos : 0 < a'.natAbs := by
        have ha'_odd : a' % 2 = 1 := by
          have : a' - a = (2 * k * c') * 2 := by dsimp [a']; ring
          omega
        omega
      -- Step 2: reduce `c'` mod `a'` via `gamma0U ^ m` on the left so `|c''| < |a'| / 2 < |c'|`.
      let s : ℤ := c' % a'.natAbs
      have hs_nn : 0 ≤ s := Int.emod_nonneg c' (by omega)
      have hs_lt : s < a'.natAbs := Int.emod_lt_of_pos c' (by omega)
      let m₀ : ℤ := -(c' / a'.natAbs) + (if 2 * s ≤ a'.natAbs then 0 else -1)
      let m : ℤ := if 0 ≤ a' then m₀ else -m₀
      let c'' : ℤ := c' + m * a'
      have hsdiv : c' = (a'.natAbs : ℤ) * (c' / a'.natAbs) + s := (Int.mul_ediv_add_emod c' _).symm
      have hc''_abs : c''.natAbs < c'.natAbs := by
        have hma : m * a' = m₀ * (a'.natAbs : ℤ) := by
          dsimp [m]; split_ifs with hapos
          · rw [Int.natAbs_of_nonneg hapos]
          · have hneg : (a'.natAbs : ℤ) = -a' := by omega
            rw [hneg]; ring
        have hc''_eq : c'' = s + (if 2 * s ≤ a'.natAbs then 0 else -(a'.natAbs : ℤ)) := by
          dsimp [c'']; rw [hma]; dsimp [m₀]; split_ifs <;> linarith [hsdiv]
        split_ifs at hc''_eq <;> omega
      let g₁ : SL(2, ℤ) := ModularGroup.T ^ k * g
      have hg₁_00 : g₁ 0 0 = a' := by
        change ((ModularGroup.T ^ k).1 * g.1) 0 0 = a'
        rw [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
        simp [hc_eq, a', a]
      have hg₁_10 : g₁ 1 0 = 4 * c' := by
        change ((ModularGroup.T ^ k).1 * g.1) 1 0 = 4 * c'
        rw [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
        simp [hc_eq]
      let g₂ : SL(2, ℤ) := gamma0U ^ m * g₁
      have hg₂_10 : g₂ 1 0 = 4 * c'' := by
        change ((gamma0U ^ m).1 * g₁.1) 1 0 = 4 * c''
        rw [hU_expl, Matrix.mul_apply, Fin.sum_univ_two, hg₁_00, hg₁_10]
        simp [c'']; ring
      have hg₂_mem : g₂ ∈ Gamma0 4 := Subgroup.mul_mem _ (hU_mem m) (Subgroup.mul_mem _ (hT_mem k) hg)
      have hdiv_g₂ : g₂ 1 0 / 4 = c'' := by rw [hg₂_10]; omega
      have hih := ih c''.natAbs (hgn ▸ hc''_abs) g₂ hg₂_mem (by rw [hdiv_g₂])
      have hg_fac : g = ModularGroup.T ^ (-k) * (gamma0U ^ (-m) * g₂) := by
        simp [g₂, g₁, ← mul_assoc, zpow_neg]
      rw [hg_fac]
      have hUm : thetaSqScale 2 ∣[(1 : ℤ)] (gamma0U ^ (-m) * g₂) =
          chi4 ((gamma0U ^ (-m) * g₂) 1 1) • thetaSqScale 2 :=
        hmul_law _ _ (hU_mem (-m)) hg₂_mem
          (by rw [hU_zpow, hU_expl]; simp [chi4_one]) hih
      have hres := hmul_law _ _ (hT_mem (-k)) (Subgroup.mul_mem _ (hU_mem (-m)) hg₂_mem)
        (by rw [hT_zpow, hT_11 (-k), chi4_one, one_smul]) hUm
      have hd_eq : d = (ModularGroup.T ^ (-k) * (gamma0U ^ (-m) * g₂)) 1 1 :=
        congrArg (fun M : SL(2, ℤ) ↦ M 1 1) hg_fac
      rw [hd_eq]
      exact hres

private theorem thetaSqScale_two_mul_slash_gamma0 (m : ℕ) (hm : 0 < m)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (4 * m)) :
    thetaSqScale (2 * m) ∣[(1 : ℤ)] γ = chi4 (γ 1 1) • thetaSqScale (2 * m) := by
  have hdvd : ((4 * m : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨k, hk⟩ := hdvd
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, (m : ℤ) * γ 0 1; 4 * k, γ 1 1], by
    have hd := γ.prop; rw [Matrix.det_fin_two] at hd ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast at hk; rw [hk] at hd; linear_combination hd⟩
  have hγ' : γ' ∈ Gamma0 4 :=
    Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨k, rfl⟩)
  have hbase := thetaSq2_slash_gamma0_four γ' hγ'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext z
  let w : ℍ := ⟨(m : ℂ) * (z : ℂ), by
    simpa using mul_pos (Nat.cast_pos.mpr hm) z.im_pos⟩
  have hbw := congrFun hbase w
  simp only [SL_slash_apply, Pi.smul_apply, smul_eq_mul, thetaSqScale] at hbw ⊢
  have hden : denom (γ' : GL (Fin 2) ℝ) w = denom (γ : GL (Fin 2) ℝ) z := by
    rw [denom_SL_eq, denom_SL_eq]
    change ((4 * k : ℤ) : ℂ) * ((m : ℂ) * (z : ℂ)) + (γ 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)
    push_cast at hk; rw [hk]; push_cast; ring
  have harg : (2 : ℂ) * ((γ' • w : ℍ) : ℂ) = ((2 * m : ℕ) : ℂ) * ((γ • z : ℍ) : ℂ) := by
    rw [SL_smul_coe', SL_smul_coe', hden]
    have hnum : ((γ'.1 0 0 : ℂ) * (w : ℂ) + (γ'.1 0 1 : ℂ)) =
        (m : ℂ) * ((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) := by
      simp [γ', w]; ring
    rw [← mul_div_assoc, ← mul_div_assoc, hnum]
    push_cast; ring
  rw [show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, harg, hden] at hbw
  simpa only [show ((2 * m : ℕ) : ℂ) * (z : ℂ) = 2 * (w : ℂ) by
    change ((2 * m : ℕ) : ℂ) * (z : ℂ) = 2 * ((m : ℂ) * (z : ℂ)); push_cast; ring,
    show γ'.1 1 1 = γ.1 1 1 from rfl] using hbw

/-! ### Section 3: Cusp limits of `θ(m z)²` and all-cusp vanishing for `f₂₄` -/

private def thetaScaleLimit (m : ℕ) (a c : ℤ) : ℂ :=
  let g := Nat.gcd m c.natAbs
  ((g : ℂ) / (m : ℂ)) * thetaCuspLimit (((m / g : ℕ) : ℤ) * a) (c / (g : ℤ))

private theorem tendsto_thetaSqScale_slash_atImInfty (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ)) :
    Tendsto (thetaSqScale m ∣[(1 : ℤ)] γ) atImInfty (𝓝 (thetaScaleLimit m (γ 0 0) (γ 1 0))) := by
  set a := γ 0 0; set b := γ 0 1; set c := γ 1 0; set d := γ 1 1
  have hdet : a * d - b * c = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  let g := Nat.gcd m c.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m c.natAbs
  have hg_dvd_c : (g : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right m c.natAbs)
  let m' := m / g
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hg_dvd_m
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by
    have : g * m' = 0 := by rw [h0, mul_zero]
    omega
  let c' : ℤ := c / (g : ℤ)
  have hc_eq : (g : ℤ) * c' = c := Int.mul_ediv_cancel' hg_dvd_c
  have hcop_mc : Nat.Coprime m' c'.natAbs := by
    have hc'_abs : g * c'.natAbs = c.natAbs := by
      have h1 := congrArg Int.natAbs hc_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hgcd := Nat.gcd_mul_left g m' c'.natAbs
    rw [hm_eq, hc'_abs] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_one]; exact hgcd) |>.symm
  have hcop_z1 : IsCoprime (m' : ℤ) c' := by
    have h_abs := Nat.isCoprime_iff_coprime.mpr hcop_mc
    rcases Int.natAbs_eq c' with hc' | hc'
    · convert h_abs using 1
    · convert h_abs.neg_right using 1
  have hcop_z2 : IsCoprime a c' :=
    ⟨d, -b * (g : ℤ), by calc d * a + (-b * (g : ℤ)) * c' = a * d - b * ((g : ℤ) * c') := by ring
      _ = 1 := by rw [hc_eq, hdet]⟩
  obtain ⟨v, u_neg, hbez⟩ := hcop_z1.mul_left hcop_z2
  let u : ℤ := -u_neg
  have hdet_t : ((m' : ℤ) * a) * v - u * c' = 1 := by dsimp [u]; linear_combination hbez
  let γt : SL(2, ℤ) := ⟨!![(m' : ℤ) * a, u; c', v], by rw [Matrix.det_fin_two]; exact hdet_t⟩
  let β : ℤ := v * (m : ℤ) * b - u * d
  have hm_z : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by exact_mod_cast hm_eq.symm
  have hdet' : a * d - b * ((g : ℤ) * c') = 1 := by rw [hc_eq]; exact hdet
  have hmat00 : (m : ℤ) * a = (m' : ℤ) * a * (g : ℤ) := by rw [hm_z]; ring
  have hmat01 : (m : ℤ) * b = (m' : ℤ) * a * β + u * (m' : ℤ) := by
    dsimp [β]; rw [hm_z]
    linear_combination -((g : ℤ) * (m' : ℤ) * b) * hdet_t + ((m' : ℤ) * u) * hdet'
  have hmat10 : c = c' * (g : ℤ) := by linarith [hc_eq]
  have hmat11 : d = c' * β + v * (m' : ℤ) := by
    dsimp [β]; rw [hm_z]
    linear_combination ((m' : ℤ) * v) * hdet' - d * hdet_t
  have htri_im (z : ℍ) : (((g : ℂ) * (z : ℂ) + (β : ℂ)) / (m' : ℂ)).im =
      (g : ℝ) / (m' : ℝ) * z.im := by
    have hm'_c : ((m' : ℂ))⁻¹ = (((m' : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [div_eq_mul_inv, hm'_c, Complex.mul_im]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im, Complex.natCast_im,
      Complex.natCast_re, mul_zero, zero_mul, add_zero, sub_zero, div_eq_mul_inv,
      UpperHalfPlane.coe_im]
    ring
  let tri (z : ℍ) : ℍ := ⟨((g : ℂ) * (z : ℂ) + (β : ℂ)) / (m' : ℂ), by
    rw [htri_im]; have : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    have : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'_pos; positivity⟩
  have hfun : (thetaSqScale m ∣[(1 : ℤ)] γ) =
      fun z : ℍ ↦ ((g : ℂ) / (m : ℂ)) * (thetaSq ∣[(1 : ℤ)] γt) (tri z) := by
    ext z
    have hm'_ne : (m' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_pos.ne'
    have hg_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hden_eq : denom (γ : GL (Fin 2) ℝ) z = (m' : ℂ) * denom (γt : GL (Fin 2) ℝ) (tri z) := by
      rw [denom_SL_eq, denom_SL_eq]
      change (c : ℂ) * (z : ℂ) + (d : ℂ) =
        (m' : ℂ) * ((c' : ℂ) * (((g : ℂ) * (z : ℂ) + (β : ℂ)) / (m' : ℂ)) + (v : ℂ))
      field_simp [hm'_ne]
      have h1 : (c : ℂ) = (c' : ℂ) * (g : ℂ) := by exact_mod_cast hmat10
      have h2 : (d : ℂ) = (c' : ℂ) * (β : ℂ) + (v : ℂ) * (m' : ℂ) := by exact_mod_cast hmat11
      rw [h1, h2]; ring
    have hnum_eq : (m : ℂ) * ((a : ℂ) * (z : ℂ) + (b : ℂ)) =
        (m' : ℂ) * (((m' : ℤ) * a : ℂ) * (((g : ℂ) * (z : ℂ) + (β : ℂ)) / (m' : ℂ)) + (u : ℂ)) := by
      field_simp [hm'_ne]
      have h1 : (m : ℂ) * (a : ℂ) = ((m' : ℤ) * a : ℂ) * (g : ℂ) := by exact_mod_cast hmat00
      have h2 : (m : ℂ) * (b : ℂ) = ((m' : ℤ) * a : ℂ) * (β : ℂ) + (u : ℂ) * (m' : ℂ) := by
        exact_mod_cast hmat01
      linear_combination (z : ℂ) * h1 + h2
    have harg_eq : (m : ℂ) * ((γ • z : ℍ) : ℂ) = ((γt • tri z : ℍ) : ℂ) := by
      rw [SL_smul_coe', SL_smul_coe', ← mul_div_assoc, hnum_eq, hden_eq,
        mul_div_mul_left _ _ hm'_ne]
      simp [γt, tri]
    simp only [SL_slash_apply, thetaSqScale, thetaSq, zpow_neg_one]
    rw [harg_eq, hden_eq]
    have hgm : (g : ℂ) / (m : ℂ) = (m' : ℂ)⁻¹ := by
      have : (m : ℂ) = (g : ℂ) * (m' : ℂ) := by exact_mod_cast hm_eq.symm
      rw [this]; field_simp [hg_ne, hm'_ne]
    rw [hgm]; ring
  rw [hfun]
  have htri : Tendsto tri atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    have him : Tendsto (fun z : ℍ ↦ (g : ℝ) / (m' : ℝ) * z.im) atImInfty atTop :=
      tendsto_im_atImInfty'.const_mul_atTop
        (div_pos (Nat.cast_pos.mpr hg_pos) (Nat.cast_pos.mpr hm'_pos))
    exact him.congr fun z ↦ (htri_im z).symm
  exact ((tendsto_thetaSq_slash_atImInfty γt).comp htri).const_mul ((g : ℂ) / (m : ℂ))

private theorem gcd_mul_three (a n : ℕ) (ha : a.Coprime 3) :
    (a * 3).gcd n = a.gcd n * (3).gcd n := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    have hcop_am : a.gcd (3 * m) = a.gcd m := by
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3))
      have hcop3 : (a.gcd (3 * m)).Coprime 3 := ha.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (hcop3.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _))
    rw [Nat.gcd_eq_left (dvd_mul_right 3 m), hcop_am, mul_comm a 3, Nat.gcd_mul_left, mul_comm]
  · have hcop_n : (3).Coprime n := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3
    rw [hcop_n.gcd_eq_one, mul_one]
    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) 3) (Nat.gcd_dvd_right _ _))
    have hcop_g : ((a * 3).gcd n).Coprime 3 := (hcop_n.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _))
    exact Nat.dvd_gcd (hcop_g.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)

private theorem gcd_mul_of_coprime' {a b n : ℕ} (ha : a = 2 ∨ a = 4) (hb : b = 3) :
    (a * b).gcd n = a.gcd n * b.gcd n := by
  subst hb
  rcases ha with rfl | rfl
  · exact gcd_mul_three 2 n (by decide)
  · exact gcd_mul_three 4 n (by decide)

private theorem dvd_two_of_emod_zero {x : ℤ} (hx : x % 2 = 0) : (2 : ℤ) ∣ x :=
  Int.dvd_of_emod_eq_zero hx

private theorem gcd_three_cases (m : ℕ) : Nat.gcd 3 m = 1 ∨ Nat.gcd 3 m = 3 := by
  have hd := Nat.gcd_dvd_left 3 m
  exact (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hd

private theorem thetaScaleLimit_f24_cancel (a c : ℤ) (hdet : ¬ (a % 2 = 0 ∧ c % 2 = 0)) :
    thetaScaleLimit 2 a c * thetaScaleLimit 12 a c =
      thetaScaleLimit 4 a c * thetaScaleLimit 6 a c := by
  unfold thetaScaleLimit
  by_cases hc2 : c % 2 = 0
  · have ha_odd : a % 2 = 1 := by omega
    by_cases hc4 : c % 4 = 0
    · by_cases hc8 : c % 8 = 0
      · -- Case `8 ∣ c`: all four `c / g` are even.
        have h2d : 2 ∣ c.natAbs := by omega
        have h4d : 4 ∣ c.natAbs := by omega
        have h8d : 8 ∣ c.natAbs := by omega
        have hg2 : Nat.gcd 2 c.natAbs = 2 := Nat.gcd_eq_left h2d
        have hg4 : Nat.gcd 4 c.natAbs = 4 := Nat.gcd_eq_left h4d
        set g3 := Nat.gcd 3 c.natAbs
        have hg6 : Nat.gcd 6 c.natAbs = 2 * g3 := by
          simpa [hg2, g3] using gcd_mul_of_coprime' (a := 2) (b := 3) (n := c.natAbs) (Or.inl rfl) rfl
        have hg12 : Nat.gcd 12 c.natAbs = 4 * g3 := by
          simpa [hg4, g3] using gcd_mul_of_coprime' (a := 4) (b := 3) (n := c.natAbs) (Or.inr rfl) rfl
        have hg3_odd : g3 = 1 ∨ g3 = 3 := gcd_three_cases c.natAbs
        have h8z : (8 : ℤ) ∣ c := Int.dvd_of_emod_eq_zero hc8
        obtain ⟨t, ht⟩ := h8z
        have hcg2 : (c / (2 : ℤ)) % 2 = 0 := by rw [ht]; omega
        have hcg4 : (c / (4 : ℤ)) % 2 = 0 := by rw [ht]; omega
        have hcg6 : (c / ((2 * g3 : ℕ) : ℤ)) % 2 = 0 := by
          rcases hg3_odd with h | h
          · rw [h]; norm_num; rw [ht]; omega
          · rw [h]; norm_num
            have h3d : (3 : ℤ) ∣ c := Int.natCast_dvd.mpr (by
  have hdv : Nat.gcd 3 c.natAbs ∣ c.natAbs := Nat.gcd_dvd_right 3 c.natAbs
  change g3 ∣ c.natAbs at hdv; rwa [h] at hdv)
            have h3t : (3 : ℤ) ∣ t := (by decide : IsCoprime (3 : ℤ) 8).dvd_of_dvd_mul_left (ht ▸ h3d)
            obtain ⟨u, hu⟩ := h3t
            rw [ht, hu, show (8 : ℤ) * (3 * u) = 6 * (4 * u) by ring,
              Int.mul_ediv_cancel_left _ (by decide)]; omega
        have hcg12 : (c / ((4 * g3 : ℕ) : ℤ)) % 2 = 0 := by
          rcases hg3_odd with h | h
          · rw [h]; norm_num; rw [ht]; omega
          · rw [h]; norm_num
            have h3d : (3 : ℤ) ∣ c := Int.natCast_dvd.mpr (by
  have hdv : Nat.gcd 3 c.natAbs ∣ c.natAbs := Nat.gcd_dvd_right 3 c.natAbs
  change g3 ∣ c.natAbs at hdv; rwa [h] at hdv)
            have h3t : (3 : ℤ) ∣ t := (by decide : IsCoprime (3 : ℤ) 8).dvd_of_dvd_mul_left (ht ▸ h3d)
            obtain ⟨u, hu⟩ := h3t
            rw [ht, hu, show (8 : ℤ) * (3 * u) = 12 * (2 * u) by ring,
              Int.mul_ediv_cancel_left _ (by decide)]; omega
        dsimp only
        rw [hg2, hg4, hg6, hg12]
        simp only [thetaCuspLimit, show (c / ((2 : ℕ) : ℤ)) % 2 = 0 from hcg2,
          show (c / ((4 : ℕ) : ℤ)) % 2 = 0 from hcg4, hcg6, hcg12, ↓reduceIte]
        have hm2 : 2 / 2 = 1 := by decide
        have hm6 : 6 / (2 * g3) = 3 / g3 := by rcases hg3_odd with h | h <;> simp [h]
        have hm12 : 12 / (4 * g3) = 3 / g3 := by rcases hg3_odd with h | h <;> simp [h]
        rw [hm2, hm6, hm12]
        push_cast; ring
      · -- Case `4 ∣ c` and `¬ 8 ∣ c`: `m = 4` and `m = 12` both give `0`!
        have h4d : 4 ∣ c.natAbs := by omega
        have hg4 : Nat.gcd 4 c.natAbs = 4 := Nat.gcd_eq_left h4d
        set g3 := Nat.gcd 3 c.natAbs
        have hg12 : Nat.gcd 12 c.natAbs = 4 * g3 := by
          simpa [hg4, g3] using gcd_mul_of_coprime' (a := 4) (b := 3) (n := c.natAbs) (Or.inr rfl) rfl
        have hg3_odd : g3 = 1 ∨ g3 = 3 := gcd_three_cases c.natAbs
        have h4z : (4 : ℤ) ∣ c := Int.dvd_of_emod_eq_zero hc4
        obtain ⟨t, ht⟩ := h4z
        have ht_odd : ¬ t % 2 = 0 := by intro h; apply hc8; rw [ht]; omega
        have hc4_odd : ¬ (c / (4 : ℤ)) % 2 = 0 := by
          rw [ht, Int.mul_ediv_cancel_left _ (by decide)]; exact ht_odd
        have hc12_odd : ¬ (c / ((4 * g3 : ℕ) : ℤ)) % 2 = 0 := by
          rcases hg3_odd with h | h
          · rw [h]; norm_num; omega
          · rw [h]; norm_num
            have h3d : (3 : ℤ) ∣ c := Int.natCast_dvd.mpr (by
  have hdv : Nat.gcd 3 c.natAbs ∣ c.natAbs := Nat.gcd_dvd_right 3 c.natAbs
  change g3 ∣ c.natAbs at hdv; rwa [h] at hdv)
            have h3t : (3 : ℤ) ∣ t := (by decide : IsCoprime (3 : ℤ) 4).dvd_of_dvd_mul_left (ht ▸ h3d)
            obtain ⟨u, hu⟩ := h3t
            rw [ht, hu, show (4 : ℤ) * (3 * u) = 12 * u by ring,
              Int.mul_ediv_cancel_left _ (by decide)]
            have : ¬ u % 2 = 0 := fun hu2 ↦ by apply ht_odd; rw [hu]; omega
            omega
        have hm4 : (4 / 4 : ℕ) = 1 := by decide
        have hm12_odd : ¬ (((12 / (4 * g3) : ℕ) : ℤ) * a) % 2 = 0 := by
          rcases hg3_odd with h | h <;> simp [h] <;> omega
        have hL0 : thetaCuspLimit (((12 / (4 * g3) : ℕ) : ℤ) * a) (c / ((4 * g3 : ℕ) : ℤ)) = 0 := by
          unfold thetaCuspLimit; rw [ite_eq_right hc12_odd, ite_eq_right hm12_odd]
        have hR0 : thetaCuspLimit (((4 / 4 : ℕ) : ℤ) * a) (c / ((4 : ℕ) : ℤ)) = 0 := by
          unfold thetaCuspLimit
          rw [ite_eq_right (show ¬ (c / ((4 : ℕ) : ℤ)) % 2 = 0 from hc4_odd),
            ite_eq_right (by rw [hm4]; norm_num; omega)]
        dsimp only
        rw [hg4, hg12, hL0, hR0]; ring
    · -- Case `2 ∣ c` and `¬ 4 ∣ c`: `m = 2` and `m = 6` both give `0`!
      have h2d : 2 ∣ c.natAbs := by omega
      have hg2 : Nat.gcd 2 c.natAbs = 2 := Nat.gcd_eq_left h2d
      set g3 := Nat.gcd 3 c.natAbs
      have hg6 : Nat.gcd 6 c.natAbs = 2 * g3 := by
        simpa [hg2, g3] using gcd_mul_of_coprime' (a := 2) (b := 3) (n := c.natAbs) (Or.inl rfl) rfl
      have hg3_odd : g3 = 1 ∨ g3 = 3 := gcd_three_cases c.natAbs
      have h2z : (2 : ℤ) ∣ c := Int.dvd_of_emod_eq_zero hc2
      obtain ⟨t, ht⟩ := h2z
      have ht_odd : ¬ t % 2 = 0 := by intro h; apply hc4; rw [ht]; omega
      have hc2_odd : ¬ (c / (2 : ℤ)) % 2 = 0 := by
        rw [ht, Int.mul_ediv_cancel_left _ (by decide)]; exact ht_odd
      have hc6_odd : ¬ (c / ((2 * g3 : ℕ) : ℤ)) % 2 = 0 := by
        rcases hg3_odd with h | h
        · rw [h]; norm_num; omega
        · rw [h]; norm_num
          have h3d : (3 : ℤ) ∣ c := Int.natCast_dvd.mpr (by
  have hdv : Nat.gcd 3 c.natAbs ∣ c.natAbs := Nat.gcd_dvd_right 3 c.natAbs
  change g3 ∣ c.natAbs at hdv; rwa [h] at hdv)
          have h3t : (3 : ℤ) ∣ t := (by decide : IsCoprime (3 : ℤ) 2).dvd_of_dvd_mul_left (ht ▸ h3d)
          obtain ⟨u, hu⟩ := h3t
          rw [ht, hu, show (2 : ℤ) * (3 * u) = 6 * u by ring,
            Int.mul_ediv_cancel_left _ (by decide)]
          have : ¬ u % 2 = 0 := fun hu2 ↦ by apply ht_odd; rw [hu]; omega
          omega
      have hm2 : (2 / 2 : ℕ) = 1 := by decide
      have hm6_odd : ¬ (((6 / (2 * g3) : ℕ) : ℤ) * a) % 2 = 0 := by
        rcases hg3_odd with h | h <;> simp [h] <;> omega
      have hL0 : thetaCuspLimit (((2 / 2 : ℕ) : ℤ) * a) (c / ((2 : ℕ) : ℤ)) = 0 := by
        unfold thetaCuspLimit
        rw [ite_eq_right (show ¬ (c / ((2 : ℕ) : ℤ)) % 2 = 0 from hc2_odd),
          ite_eq_right (by rw [hm2]; norm_num; omega)]
      have hR0 : thetaCuspLimit (((6 / (2 * g3) : ℕ) : ℤ) * a) (c / ((2 * g3 : ℕ) : ℤ)) = 0 := by
        unfold thetaCuspLimit; rw [ite_eq_right hc6_odd, ite_eq_right hm6_odd]
      dsimp only
      rw [hg2, hg6, hL0, hR0]; ring
  · -- Case `c` odd: `g₂ = g₄ = 1`, `g₆ = g₁₂ = gcd(3, c)`, all `m'` are even!
    have hcop2 : Nat.Coprime 2 c.natAbs := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop4 : Nat.Coprime 4 c.natAbs := by
      have : (4 : ℕ) = 2 ^ 2 := by decide
      rw [this]; exact hcop2.pow_left 2
    have hg2 : Nat.gcd 2 c.natAbs = 1 := hcop2
    have hg4 : Nat.gcd 4 c.natAbs = 1 := hcop4
    set g3 := Nat.gcd 3 c.natAbs
    have hg6 : Nat.gcd 6 c.natAbs = g3 := by
      simpa [hg2, g3] using gcd_mul_of_coprime' (a := 2) (b := 3) (n := c.natAbs) (Or.inl rfl) rfl
    have hg12 : Nat.gcd 12 c.natAbs = g3 := by
      simpa [hg4, g3] using gcd_mul_of_coprime' (a := 4) (b := 3) (n := c.natAbs) (Or.inr rfl) rfl
    have hg3_odd : g3 = 1 ∨ g3 = 3 := gcd_three_cases c.natAbs
    have hcg3_odd : ¬ (c / (g3 : ℤ)) % 2 = 0 := by
      rcases hg3_odd with h | h
      · rw [h]; norm_num; omega
      · rw [h]; norm_num
        have h3d : (3 : ℤ) ∣ c := Int.natCast_dvd.mpr (by
  have hdv : Nat.gcd 3 c.natAbs ∣ c.natAbs := Nat.gcd_dvd_right 3 c.natAbs
  change g3 ∣ c.natAbs at hdv; rwa [h] at hdv)
        obtain ⟨u, hu⟩ := h3d
        rw [hu, Int.mul_ediv_cancel_left _ (by decide)]
        have : ¬ u % 2 = 0 := fun hu2 ↦ by apply hc2; rw [hu]; omega
        omega
    have hm2_ev : (((2 / 1 : ℕ) : ℤ) * a) % 2 = 0 := by omega
    have hm4_ev : (((4 / 1 : ℕ) : ℤ) * a) % 2 = 0 := by omega
    have hm6_ev : (((6 / g3 : ℕ) : ℤ) * a) % 2 = 0 := by
      rcases hg3_odd with h | h <;> (simp [h]; try omega)
    have hm12_ev : (((12 / g3 : ℕ) : ℤ) * a) % 2 = 0 := by
      rcases hg3_odd with h | h <;> simp [h] <;> omega
    dsimp only
    rw [hg2, hg4, hg6, hg12]
    simp only [Nat.cast_one, Int.ediv_one, thetaCuspLimit, hc2, hcg3_odd,
      hm2_ev, hm4_ev, hm6_ev, hm12_ev, ↓reduceIte]
    ring

/-! ### Section 4: The explicit cusp form `f₂₄ ∈ S₂(Γ₀(24))` and its witness theorems -/

private def f24Fn (z : ℍ) : ℂ :=
  (1 / 4 : ℂ) * (thetaSqScale 2 z * thetaSqScale 12 z - thetaSqScale 4 z * thetaSqScale 6 z)

private theorem sub_slash_SL2_two (F G : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (F - G) ∣[(2 : ℤ)] γ = F ∣[(2 : ℤ)] γ - G ∣[(2 : ℤ)] γ := by
  ext z; simp only [SL_slash_apply, Pi.sub_apply]; ring

private theorem mul_slash_SL2_weight_one (F G : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (fun z : ℍ ↦ F z * G z) ∣[(2 : ℤ)] γ =
      fun z : ℍ ↦ (F ∣[(1 : ℤ)] γ) z * (G ∣[(1 : ℤ)] γ) z := by
  ext z
  simp only [SL_slash_apply]
  have hz : denom γ z ≠ 0 := denom_ne_zero (γ : GL (Fin 2) ℝ) z
  rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by decide, zpow_add₀ hz]
  ring

private theorem mdifferentiable_thetaSqScale (m : ℕ) (hm : 0 < m) :
    MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) (thetaSqScale m) := by
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ jacobiTheta ((m : ℂ) * w) ^ 2) upperHalfPlaneSet := by
    intro w hw
    have him : 0 < ((m : ℂ) * w).im := by
      simpa using mul_pos (Nat.cast_pos.mpr hm) (show 0 < w.im from hw)
    exact (((differentiableAt_jacobiTheta him).comp w
      ((differentiable_id.const_mul (m : ℂ)) w)).pow 2).differentiableWithinAt
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine hd.congr fun w hw ↦ ?_
  simp [thetaSqScale, ofComplex_apply_of_im_pos hw]

/-- Explicit nonzero weight-two cusp form on `Γ₀(24)`:
`f₂₄(z) = (1 / 4) (θ(2z)² θ(12z)² - θ(4z)² θ(6z)²)`. -/
def f24 : CuspForm (Gamma0 24) 2 where
  toFun := f24Fn
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    change f24Fn ∣[(2 : ℤ)] γ = f24Fn
    have hdiv (k : ℕ) (hk : 4 * k ∣ 24) : γ ∈ Gamma0 (4 * k) := by
      rw [Gamma0_mem] at hγ ⊢
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (dvd_trans (Int.natCast_dvd_natCast.mpr hk)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp hγ))
    have hs2 := thetaSqScale_two_mul_slash_gamma0 1 (by decide) γ (hdiv 1 (by decide))
    have hs4 := thetaSqScale_two_mul_slash_gamma0 2 (by decide) γ (hdiv 2 (by decide))
    have hs6 := thetaSqScale_two_mul_slash_gamma0 3 (by decide) γ (hdiv 3 (by decide))
    have hs12 := thetaSqScale_two_mul_slash_gamma0 6 (by decide) γ (hdiv 6 (by decide))
    have hd_odd : γ 1 1 % 2 = 1 := by
      have hd := γ.prop; rw [Matrix.det_fin_two] at hd
      have hc : (24 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp (Gamma0_mem.mp hγ)
      have h2d : ¬ (2 : ℤ) ∣ γ 1 1 := by
        intro h2
        have h21 : (2 : ℤ) ∣ 1 := by
          rw [← hd]
          exact dvd_sub (dvd_mul_of_dvd_right h2 _)
            (dvd_mul_of_dvd_right (dvd_trans (by norm_num : (2 : ℤ) ∣ 24) hc) _)
        norm_num at h21
      omega
    have hsq := chi4_sq_of_odd hd_odd
    ext z
    have hfn : f24Fn = (1 / 4 : ℂ) •
        ((fun w : ℍ ↦ thetaSqScale 2 w * thetaSqScale 12 w) -
          (fun w : ℍ ↦ thetaSqScale 4 w * thetaSqScale 6 w)) := by
      ext w; simp [f24Fn]
    rw [hfn, SL_smul_slash]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [sub_slash_SL2_two]
    simp only [Pi.sub_apply]
    rw [mul_slash_SL2_weight_one, mul_slash_SL2_weight_one]
    change (1 / 4 : ℂ) * ((thetaSqScale (2 * 1) ∣[(1 : ℤ)] γ) z * (thetaSqScale (2 * 6) ∣[(1 : ℤ)] γ) z -
      (thetaSqScale (2 * 2) ∣[(1 : ℤ)] γ) z * (thetaSqScale (2 * 3) ∣[(1 : ℤ)] γ) z) = _
    rw [hs2, hs12, hs4, hs6]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc (1 / 4 : ℂ) * ((chi4 (γ 1 1) * thetaSqScale 2 z) * (chi4 (γ 1 1) * thetaSqScale 12 z) -
            (chi4 (γ 1 1) * thetaSqScale 4 z) * (chi4 (γ 1 1) * thetaSqScale 6 z))
        = (1 / 4 : ℂ) * ((chi4 (γ 1 1) * chi4 (γ 1 1)) *
            (thetaSqScale 2 z * thetaSqScale 12 z - thetaSqScale 4 z * thetaSqScale 6 z)) := by ring
      _ = _ := by rw [hsq, one_mul]
  holo' := mdifferentiable_const.mul
    (((mdifferentiable_thetaSqScale 2 (by decide)).mul (mdifferentiable_thetaSqScale 12 (by decide))).sub
      ((mdifferentiable_thetaSqScale 4 (by decide)).mul (mdifferentiable_thetaSqScale 6 (by decide))))
  zero_at_cusps' {c} hc := by
    have hc_sl : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Gamma0 24 : Subgroup (GL (Fin 2) ℝ))).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc_sl]
    intro γ _
    rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
    have hnot_even : ¬ (γ 0 0 % 2 = 0 ∧ γ 1 0 % 2 = 0) := by
      rintro ⟨ha, hc'⟩
      have hd := γ.prop; rw [Matrix.det_fin_two] at hd
      have h2a : (2 : ℤ) ∣ γ 0 0 := Int.dvd_of_emod_eq_zero ha
      have h2c : (2 : ℤ) ∣ γ 1 0 := Int.dvd_of_emod_eq_zero hc'
      have h21 : (2 : ℤ) ∣ 1 := by
        rw [← hd]
        exact dvd_sub (dvd_mul_of_dvd_left h2a _) (dvd_mul_of_dvd_right h2c _)
      norm_num at h21
    have hexpr : f24Fn ∣[(2 : ℤ)] γ = fun z : ℍ ↦ (1 / 4 : ℂ) *
        ((thetaSqScale 2 ∣[(1 : ℤ)] γ) z * (thetaSqScale 12 ∣[(1 : ℤ)] γ) z -
          (thetaSqScale 4 ∣[(1 : ℤ)] γ) z * (thetaSqScale 6 ∣[(1 : ℤ)] γ) z) := by
      ext z
      have hfn : f24Fn = (1 / 4 : ℂ) •
          ((fun w : ℍ ↦ thetaSqScale 2 w * thetaSqScale 12 w) -
            (fun w : ℍ ↦ thetaSqScale 4 w * thetaSqScale 6 w)) := by
        ext w; simp [f24Fn]
      rw [hfn, SL_smul_slash]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [sub_slash_SL2_two]
      simp only [Pi.sub_apply]
      rw [mul_slash_SL2_weight_one, mul_slash_SL2_weight_one]
    rw [hexpr]
    have hlim := (((tendsto_thetaSqScale_slash_atImInfty 2 (by decide) γ).mul
        (tendsto_thetaSqScale_slash_atImInfty 12 (by decide) γ)).sub
      ((tendsto_thetaSqScale_slash_atImInfty 4 (by decide) γ).mul
        (tendsto_thetaSqScale_slash_atImInfty 6 (by decide) γ))).const_mul (1 / 4 : ℂ)
    rwa [thetaScaleLimit_f24_cancel (γ 0 0) (γ 1 0) hnot_even, sub_self, mul_zero] at hlim

/-- `f₂₄` is a Fricke eigenform of eigenvalue `-1` (global root number `+1`). -/
theorem isFrickeEigenform_f24 : IsFrickeEigenform f24 (-1) := by
  rw [isFrickeEigenform_iff_slash]
  refine ⟨Or.inr rfl, ?_⟩
  ext z
  have hdet : (fricke 24).toGL.det.val = 1 := (fricke 24).property
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hs24_pos : 0 < Real.sqrt (24 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs24_ne : (Real.sqrt (24 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs24_pos.ne'
  have hs24_sq : (Real.sqrt (24 : ℝ) : ℂ) ^ 2 = 24 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)
  have hpair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a * b = 24) :
      thetaSqScale a ((fricke 24).toGL • z) * thetaSqScale b ((fricke 24).toGL • z) =
        -(24 : ℂ) * (z : ℂ) ^ 2 * (thetaSqScale a z * thetaSqScale b z) := by
    have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hsm : ((fricke 24).toGL • z : ℍ) = -(24 * (z : ℂ))⁻¹ := by
      rw [coe_smul_of_det_pos (hdet ▸ zero_lt_one)]
      change (0 * (z : ℂ) + (-(Real.sqrt 24)⁻¹ : ℝ)) / ((Real.sqrt 24 : ℝ) * (z : ℂ) + 0) = _
      push_cast; field_simp [hs24_ne, hz]
      ring_nf; rw [hs24_sq]
    let za : ℍ := ⟨(a : ℂ) * (z : ℂ), by simpa using mul_pos (Nat.cast_pos.mpr ha) z.im_pos⟩
    let zb : ℍ := ⟨(b : ℂ) * (z : ℂ), by simpa using mul_pos (Nat.cast_pos.mpr hb) z.im_pos⟩
    have harg_a : (a : ℂ) * ((fricke 24).toGL • z : ℍ) = ((ModularGroup.S • zb : ℍ) : ℂ) := by
      rw [hsm, UpperHalfPlane.modular_S_smul]
      change (a : ℂ) * -(24 * (z : ℂ))⁻¹ = (-((b : ℂ) * (z : ℂ)))⁻¹
      have hab_c : (a : ℂ) * (b : ℂ) = 24 := by exact_mod_cast hab
      field_simp [hb_ne, hz]; rw [← hab_c]
    have harg_b : (b : ℂ) * ((fricke 24).toGL • z : ℍ) = ((ModularGroup.S • za : ℍ) : ℂ) := by
      rw [hsm, UpperHalfPlane.modular_S_smul]
      change (b : ℂ) * -(24 * (z : ℂ))⁻¹ = (-((a : ℂ) * (z : ℂ)))⁻¹
      have hab_c : (a : ℂ) * (b : ℂ) = 24 := by exact_mod_cast hab
      field_simp [ha_ne, hz]; rw [← hab_c]; ring
    have hSa := congrFun thetaSq_S_slash za
    have hSb := congrFun thetaSq_S_slash zb
    simp only [SL_slash_apply, ModularGroup.denom_S, zpow_neg_one, Pi.smul_apply, smul_eq_mul] at hSa hSb
    have hSa' : thetaSq (ModularGroup.S • za) = (-Complex.I) * (za : ℂ) * thetaSq za := by
      have := congrArg (· * (za : ℂ)) hSa
      simp only [mul_assoc, inv_mul_cancel₀ za.ne_zero, mul_one] at this; rw [this]; ring
    have hSb' : thetaSq (ModularGroup.S • zb) = (-Complex.I) * (zb : ℂ) * thetaSq zb := by
      have := congrArg (· * (zb : ℂ)) hSb
      simp only [mul_assoc, inv_mul_cancel₀ zb.ne_zero, mul_one] at this; rw [this]; ring
    have hta : thetaSqScale a ((fricke 24).toGL • z) = thetaSq (ModularGroup.S • zb) :=
      congrArg (fun x : ℂ ↦ jacobiTheta x ^ 2) harg_a
    have htb : thetaSqScale b ((fricke 24).toGL • z) = thetaSq (ModularGroup.S • za) :=
      congrArg (fun x : ℂ ↦ jacobiTheta x ^ 2) harg_b
    rw [hta, htb, hSb', hSa']
    have hab_c : (a : ℂ) * (b : ℂ) = 24 := by exact_mod_cast hab
    have hci : (-Complex.I) * (-Complex.I) = -1 := by simp
    change ((-Complex.I) * ((b : ℂ) * (z : ℂ)) * thetaSqScale b z) *
      ((-Complex.I) * ((a : ℂ) * (z : ℂ)) * thetaSqScale a z) = _
    calc ((-Complex.I) * ((b : ℂ) * (z : ℂ)) * thetaSqScale b z) *
          ((-Complex.I) * ((a : ℂ) * (z : ℂ)) * thetaSqScale a z)
        = ((-Complex.I) * (-Complex.I)) * ((a : ℂ) * (b : ℂ)) * (z : ℂ) ^ 2 *
            (thetaSqScale a z * thetaSqScale b z) := by ring
      _ = -(24 : ℂ) * (z : ℂ) ^ 2 * (thetaSqScale a z * thetaSqScale b z) := by rw [hci, hab_c]; ring
  have hden : denom (fricke 24).toGL z = (Real.sqrt 24 : ℂ) * (z : ℂ) := by
    change ((Real.sqrt 24 : ℝ) : ℂ) * (z : ℂ) + 0 = _; simp
  rw [ModularForm.slash_apply]
  simp only [UpperHalfPlane.σ, hdet, zero_lt_one, ite_true, ContinuousAlgEquiv.refl_apply,
    abs_one, Complex.ofReal_one, one_zpow, mul_one, Pi.smul_apply, smul_eq_mul,
    hden, zpow_neg, zpow_ofNat, mul_pow, hs24_sq]
  change (1 / 4 : ℂ) * (thetaSqScale 2 ((fricke 24).toGL • z) * thetaSqScale 12 ((fricke 24).toGL • z) -
    thetaSqScale 4 ((fricke 24).toGL • z) * thetaSqScale 6 ((fricke 24).toGL • z)) *
    (24 * (z : ℂ) ^ 2)⁻¹ = (-1 : ℂ) * f24Fn z
  rw [hpair 2 12 (by decide) (by decide) (by decide),
    hpair 4 6 (by decide) (by decide) (by decide)]
  have hz2 : (24 : ℂ) * (z : ℂ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)
  dsimp [f24Fn]
  field_simp [hz2]
  ring

/-- The leading Fourier coefficient of `f₂₄` is `1`. -/
theorem weightTwoCoeffs_f24_one : weightTwoCoeffs f24 1 = 1 := by
  have hlim : Tendsto (fun t : ℝ ↦
      Real.exp (2 * π * t) * f24 (ofComplex (Complex.I * (t : ℂ)))) atTop (𝓝 1) := by
    have hθ (m : ℕ) (hm : 0 < m) :
        Tendsto (fun t : ℝ ↦ (jacobiTheta ((m : ℂ) * (Complex.I * (t : ℂ))) - 1) /
          Real.exp (-π * (m : ℝ) * t)) atTop (𝓝 2) := by
      have hterm_eq (t : ℝ) (ht : 0 < t) :
          (jacobiTheta ((m : ℂ) * (Complex.I * (t : ℂ))) - 1) / Real.exp (-π * (m : ℝ) * t) =
            2 + 2 * (∑' n : ℕ, cexp (π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) *
              ((m : ℂ) * (Complex.I * (t : ℂ)))) / Real.exp (-π * (m : ℝ) * t)) := by
        have him : 0 < ((m : ℂ) * (Complex.I * (t : ℂ))).im := by
          simpa using mul_pos (Nat.cast_pos.mpr hm) ht
        have hs := (hasSum_nat_jacobiTheta him).tsum_eq
        have hsum := (hasSum_nat_jacobiTheta him).summable
        have hshift := hsum.tsum_eq_zero_add
        have h0 : cexp (π * Complex.I * ((0 : ℂ) + 1) ^ 2 * ((m : ℂ) * (Complex.I * (t : ℂ)))) =
            Real.exp (-π * (m : ℝ) * t) := by
          rw [Complex.ofReal_exp]; congr 1
          have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
          push_cast; linear_combination (π * (m : ℂ) * (t : ℂ)) * hI
        have hj_eq : jacobiTheta ((m : ℂ) * (Complex.I * (t : ℂ))) - 1 =
            2 * ∑' b : ℕ, cexp (π * Complex.I * ((b : ℂ) + 1) ^ 2 * ((m : ℂ) * (Complex.I * (t : ℂ)))) := by
          linear_combination -2 * hs
        rw [hj_eq, hshift]; simp only [Nat.cast_zero]; rw [h0]
        have he_ne : (Real.exp (-π * (m : ℝ) * t) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (Real.exp_pos _).ne'
        have hcast : (fun n : ℕ ↦ cexp (π * Complex.I * (((n + 1 : ℕ) : ℂ) + 1) ^ 2 *
            ((m : ℂ) * (Complex.I * (t : ℂ))))) =
            fun n : ℕ ↦ cexp (π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) *
              ((m : ℂ) * (Complex.I * (t : ℂ)))) := by
          funext n; congr 2; push_cast; ring
        rw [hcast, mul_add, add_div, mul_div_assoc, div_self he_ne, mul_one,
          mul_div_assoc, tsum_div_const]
      have htail : Tendsto (fun t : ℝ ↦
          ∑' n : ℕ, cexp (π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) *
            ((m : ℂ) * (Complex.I * (t : ℂ)))) / Real.exp (-π * (m : ℝ) * t)) atTop (𝓝 0) := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hbound_lim : Tendsto (fun t : ℝ ↦
            Real.exp (-3 * π * (m : ℝ) * t) / (1 - Real.exp (-π * (m : ℝ) * (1 : ℝ)))) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos, hm_pos] :
              -3 * π * (m : ℝ) < 0))).div_const (1 - Real.exp (-π * (m : ℝ) * (1 : ℝ)))
        refine squeeze_zero_norm' ?_ hbound_lim
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have hden_pos : 0 < 1 - Real.exp (-π * (m : ℝ) * (1 : ℝ)) := by
          rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, hm_pos]
        have hpt (n : ℕ) :
            ‖cexp (π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) *
              ((m : ℂ) * (Complex.I * (t : ℂ)))) / Real.exp (-π * (m : ℝ) * t)‖ ≤
              Real.exp (-3 * π * (m : ℝ) * t) * Real.exp (-π * (m : ℝ) * (1 : ℝ)) ^ n := by
          rw [norm_div, Complex.norm_exp, Complex.norm_of_nonneg (Real.exp_pos _).le,
            ← Real.exp_sub, ← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hre : (π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) *
              ((m : ℂ) * (Complex.I * (t : ℂ)))).re = -π * (m : ℝ) * t * ((n + 2 : ℕ) : ℝ) ^ 2 := by
            have harg : π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) * ((m : ℂ) * (Complex.I * (t : ℂ))) =
                ((-π * (m : ℝ) * t * ((n + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
              have : π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) * ((m : ℂ) * (Complex.I * (t : ℂ))) =
                  Complex.I ^ 2 * (π * (m : ℂ) * (t : ℂ) * (((n + 2 : ℕ) : ℂ) ^ 2)) := by ring
              rw [this, Complex.I_sq]; push_cast; ring
            rw [harg, Complex.ofReal_re]
          rw [hre]
          have hsq : (4 : ℝ) + (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith
          have hpm_pos : 0 < π * (m : ℝ) := mul_pos Real.pi_pos hm_pos
          have h1 : -π * (m : ℝ) * t * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) ≤
              -π * (m : ℝ) * t * (3 + (n : ℝ)) := by
            nlinarith [mul_pos hpm_pos (lt_of_lt_of_le zero_lt_one ht)]
          have h2 : -π * (m : ℝ) * t * (n : ℝ) ≤ -π * (m : ℝ) * (n : ℝ) := by
            nlinarith [mul_nonneg hpm_pos.le (Nat.cast_nonneg n)]
          linarith
        have hgeom : HasSum (fun n : ℕ ↦
            Real.exp (-3 * π * (m : ℝ) * t) * Real.exp (-π * (m : ℝ) * (1 : ℝ)) ^ n)
            (Real.exp (-3 * π * (m : ℝ) * t) / (1 - Real.exp (-π * (m : ℝ) * (1 : ℝ)))) := by
          rw [div_eq_mul_inv]
          exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le (by
            rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, hm_pos])).mul_left _
        have hsum_n : Summable (fun n : ℕ ↦
            ‖cexp (π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) *
              ((m : ℂ) * (Complex.I * (t : ℂ)))) / Real.exp (-π * (m : ℝ) * t)‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hgeom.summable
        exact (norm_tsum_le_tsum_norm hsum_n).trans
          ((hsum_n.tsum_le_tsum hpt hgeom.summable).trans_eq hgeom.tsum_eq)
      have hlim2 : Tendsto (fun t : ℝ ↦
          2 + 2 * ∑' n : ℕ, cexp (π * Complex.I * (((n + 2 : ℕ) : ℂ) ^ 2) *
            ((m : ℂ) * (Complex.I * (t : ℂ)))) / Real.exp (-π * (m : ℝ) * t)) atTop (𝓝 2) := by
        simpa only [mul_zero, add_zero] using (htail.const_mul (2 : ℂ)).const_add (2 : ℂ)
      refine hlim2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hterm_eq t ht).symm
    have hv (m : ℕ) (hm : 0 < m) :
        Tendsto (fun t : ℝ ↦
          let u := (jacobiTheta ((m : ℂ) * (Complex.I * (t : ℂ))) - 1) /
            Real.exp (-π * (m : ℝ) * t)
          2 * u + (Real.exp (-π * (m : ℝ) * t) : ℂ) * u ^ 2) atTop (𝓝 4) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have he0 : Tendsto (fun t : ℝ ↦ (Real.exp (-π * (m : ℝ) * t) : ℂ)) atTop (𝓝 0) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos, hm_pos])))
      have hu := hθ m hm
      simpa only [zero_mul, add_zero, show (2 : ℂ) * 2 = 4 by norm_num] using
        (hu.const_mul (2 : ℂ)).add (he0.mul (hu.pow 2))
    let uFn (m : ℕ) (t : ℝ) : ℂ :=
      (jacobiTheta ((m : ℂ) * (Complex.I * (t : ℂ))) - 1) / Real.exp (-π * (m : ℝ) * t)
    let eFn (k : ℕ) (t : ℝ) : ℂ := (Real.exp (-π * (k : ℝ) * t) : ℂ)
    let vFn (m : ℕ) (t : ℝ) : ℂ := 2 * uFn m t + eFn m t * (uFn m t) ^ 2
    have heq_main : ∀ᶠ t : ℝ in atTop,
        Real.exp (2 * π * t) * f24 (ofComplex (Complex.I * (t : ℂ))) =
          (1 / 4 : ℂ) * (vFn 2 t + eFn 10 t * vFn 12 t + eFn 12 t * vFn 2 t * vFn 12 t -
            eFn 2 t * vFn 4 t - eFn 4 t * vFn 6 t - eFn 8 t * vFn 4 t * vFn 6 t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hcoe : ((ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ) = Complex.I * (t : ℂ) :=
        congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos (by simpa using ht))
      have hθsq (m : ℕ) :
          jacobiTheta ((m : ℂ) * (Complex.I * (t : ℂ))) ^ 2 = 1 + eFn m t * vFn m t := by
        have hne : (Real.exp (-π * (m : ℝ) * t) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (Real.exp_pos _).ne'
        dsimp only [eFn, vFn, uFn]
        field_simp [hne]; ring
      have hexp_mul (a b : ℝ) : (Real.exp a : ℂ) * (Real.exp b : ℂ) = (Real.exp (a + b) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
      have hE (a b : ℕ) (hab : 2 + b = a) :
          (Real.exp (2 * π * t) : ℂ) * eFn a t = eFn b t := by
        dsimp only [eFn]; rw [hexp_mul]; congr 2
        have : (a : ℝ) = 2 + (b : ℝ) := by exact_mod_cast hab.symm
        rw [this]; ring
      have hEmul (a b c : ℕ) (habc : a + b = c) : eFn a t * eFn b t = eFn c t := by
        dsimp only [eFn]; rw [hexp_mul]; congr 2
        have : (c : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast habc.symm
        rw [this]; ring
      have hE0 : (Real.exp (2 * π * t) : ℂ) * eFn 2 t = 1 := by
        dsimp only [eFn]; rw [hexp_mul]
        have : 2 * π * t + -π * ((2 : ℕ) : ℝ) * t = 0 := by norm_num; ring
        rw [this, Real.exp_zero, Complex.ofReal_one]
      change (Real.exp (2 * π * t) : ℂ) *
        ((1 / 4 : ℂ) * (jacobiTheta ((2 : ℂ) * ((ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ)) ^ 2 *
          jacobiTheta ((12 : ℂ) * ((ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ)) ^ 2 -
          jacobiTheta ((4 : ℂ) * ((ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ)) ^ 2 *
          jacobiTheta ((6 : ℂ) * ((ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ)) ^ 2)) = _
      rw [hcoe, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
        show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num,
        show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num,
        show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num,
        hθsq 2, hθsq 12, hθsq 4, hθsq 6]
      calc (Real.exp (2 * π * t) : ℂ) *
            ((1 / 4 : ℂ) * ((1 + eFn 2 t * vFn 2 t) * (1 + eFn 12 t * vFn 12 t) -
              (1 + eFn 4 t * vFn 4 t) * (1 + eFn 6 t * vFn 6 t)))
          = (1 / 4 : ℂ) * (
              ((Real.exp (2 * π * t) : ℂ) * eFn 2 t) * vFn 2 t +
              ((Real.exp (2 * π * t) : ℂ) * eFn 12 t) * vFn 12 t +
              ((Real.exp (2 * π * t) : ℂ) * eFn 2 t) * eFn 12 t * vFn 2 t * vFn 12 t -
              ((Real.exp (2 * π * t) : ℂ) * eFn 4 t) * vFn 4 t -
              ((Real.exp (2 * π * t) : ℂ) * eFn 6 t) * vFn 6 t -
              ((Real.exp (2 * π * t) : ℂ) * (eFn 4 t * eFn 6 t)) * vFn 4 t * vFn 6 t) := by ring
        _ = (1 / 4 : ℂ) * (vFn 2 t + eFn 10 t * vFn 12 t + eFn 12 t * vFn 2 t * vFn 12 t -
              eFn 2 t * vFn 4 t - eFn 4 t * vFn 6 t - eFn 8 t * vFn 4 t * vFn 6 t) := by
            rw [hE0, hE 12 10 (by decide), hE 4 2 (by decide), hE 6 4 (by decide),
              hEmul 4 6 10 (by decide), hE 10 8 (by decide)]
            ring
    have hzero (k : ℕ) (hk : 0 < k) : Tendsto (eFn k) atTop (𝓝 0) := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos, hk_pos])))
    have hv2 := hv 2 (by decide); have hv4 := hv 4 (by decide)
    have hv6 := hv 6 (by decide); have hv12 := hv 12 (by decide)
    have hRHS : Tendsto (fun t : ℝ ↦
        (1 / 4 : ℂ) * (vFn 2 t + eFn 10 t * vFn 12 t + eFn 12 t * vFn 2 t * vFn 12 t -
          eFn 2 t * vFn 4 t - eFn 4 t * vFn 6 t - eFn 8 t * vFn 4 t * vFn 6 t)) atTop (𝓝 1) := by
      have hterm1 := hv2
      have hterm2 := (hzero 10 (by decide)).mul hv12
      have hterm3 := ((hzero 12 (by decide)).mul hv2).mul hv12
      have hterm4 := (hzero 2 (by decide)).mul hv4
      have hterm5 := (hzero 4 (by decide)).mul hv6
      have hterm6 := ((hzero 8 (by decide)).mul hv4).mul hv6
      simpa only [zero_mul, add_zero, sub_zero, show (1 / 4 : ℂ) * 4 = 1 by norm_num] using
        (((((hterm1.add hterm2).add hterm3).sub hterm4).sub hterm5).sub hterm6).const_mul (1 / 4 : ℂ)
    exact hRHS.congr' (heq_main.mono fun _ h ↦ h.symm)
  -- Compare with `qExpansion`: `f24(it) / q(it) → (qExpansion 1 f24).coeff 1`.
  have hF_an : AnalyticAt ℂ (cuspFunction 1 f24) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f24 (by simp) (by simp)
  have hF0 : cuspFunction 1 f24 0 = 0 :=
    (CuspFormClass.zero_at_infty f24).cuspFunction_apply_zero one_pos
  have hslope : Tendsto (fun q : ℂ ↦ cuspFunction 1 f24 q / q) (𝓝[≠] 0)
      (𝓝 (deriv (cuspFunction 1 f24) 0)) := by
    have hd := hF_an.differentiableAt.hasDerivAt
    simpa [slope_def_field, hF0, div_eq_inv_mul] using hd.tendsto_slope_zero
  have hq_lim : Tendsto (fun t : ℝ ↦ Function.Periodic.qParam 1 (Complex.I * (t : ℂ)))
      atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun _ ↦ Function.Periodic.qParam_ne_zero _⟩
    have : Tendsto (fun t : ℝ ↦ ofComplex (Complex.I * (t : ℂ))) atTop atImInfty := by
      rw [atImInfty, tendsto_comap_iff]
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [ofComplex_apply_of_im_pos, ht, ← coe_im]
    exact (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).comp this |>.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [ofComplex_apply_of_im_pos, ht])
  have hq_lim_val : Tendsto (fun t : ℝ ↦
      Real.exp (2 * π * t) * f24 (ofComplex (Complex.I * (t : ℂ))))
      atTop (𝓝 (weightTwoCoeffs f24 1)) := by
    have hc1 : weightTwoCoeffs f24 1 = deriv (cuspFunction 1 f24) 0 := by
      rw [weightTwoCoeffs, UpperHalfPlane.qExpansion_coeff]
      simp [iteratedDeriv_one]
    rw [hc1]
    refine (hslope.comp hq_lim).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hq_val : Function.Periodic.qParam 1 (Complex.I * (t : ℂ)) =
        (Real.exp (-2 * π * t) : ℂ) := by
      rw [Function.Periodic.qParam, Complex.ofReal_exp]
      congr 1; push_cast; linear_combination (2 * π * (t : ℂ)) * Complex.I_sq
    have hper : Function.Periodic ((f24 : ℍ → ℂ) ∘ ofComplex) 1 := by
      simpa [strictWidthInfty_Gamma0] using
        SlashInvariantFormClass.periodic_comp_ofComplex f24
          (Gamma0 24 : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty_mem_strictPeriods
    have hf_eq := UpperHalfPlane.eq_cuspFunction (ofComplex (Complex.I * (t : ℂ))) one_ne_zero hper
    change cuspFunction 1 f24 (Function.Periodic.qParam 1 (Complex.I * (t : ℂ))) /
      Function.Periodic.qParam 1 (Complex.I * (t : ℂ)) = _
    have hcoe : ((ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ) = Complex.I * (t : ℂ) :=
      congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos (by simpa using ht))
    have hf_eq' : cuspFunction 1 f24 (Function.Periodic.qParam 1 (Complex.I * (t : ℂ))) =
        f24 (ofComplex (Complex.I * (t : ℂ))) := by
      simpa only [hcoe] using hf_eq
    rw [hf_eq', hq_val, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg]
    simp [mul_comm]
  exact tendsto_nhds_unique hq_lim_val hlim

theorem f24_ne_zero : f24 ≠ 0 := by
  intro h
  have h1 := weightTwoCoeffs_f24_one
  rw [h] at h1
  change (PowerSeries.coeff 1) (UpperHalfPlane.qExpansion 1 (0 : ℍ → ℂ)) = 1 at h1
  simp [UpperHalfPlane.qExpansion_zero] at h1

theorem completedL_f24_functionalEquation (s : ℂ) :
    completedL f24 s = (24 : ℂ) ^ (1 - s) * completedL f24 (2 - s) := by
  simpa [frickeRootNumber] using completedL_functionalEquation_of_fricke isFrickeEigenform_f24 s

theorem normalizedCompletedL_f24_functionalEquation (s : ℂ) :
    normalizedCompletedL f24 (2 - s) = normalizedCompletedL f24 s := by
  simpa [frickeRootNumber] using
    normalizedCompletedL_functionalEquation_of_fricke isFrickeEigenform_f24 s

theorem even_analyticOrderAt_f24_one :
    Even (analyticOrderAt (analyticL f24) 1).toNat :=
  (even_analyticOrderAt_iff_of_fricke f24_ne_zero isFrickeEigenform_f24).mpr
    (by norm_num [frickeRootNumber])

/-! ### Section 5: Odd-root-number quadratic twist witness `χ₁₃` -/

private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The primitive quadratic Dirichlet character modulo `13`, sending `2 ↦ -1`. -/
def chi13 : DirichletCharacter ℂ 13 where
  toFun x := ((quadraticChar (ZMod 13) x : ℤ) : ℂ)
  map_one' := by simp
  map_mul' a b := by
    change ((quadraticChar (ZMod 13) (a * b) : ℤ) : ℂ) =
      ((quadraticChar (ZMod 13) a : ℤ) : ℂ) * ((quadraticChar (ZMod 13) b : ℤ) : ℂ)
    rw [map_mul]; push_cast; rfl
  map_nonunit' a ha := by simp [MulChar.map_nonunit _ ha]

theorem chi13_inv : chi13⁻¹ = chi13 := by
  ext x
  rw [MulChar.inv_apply_eq_inv']
  change ((quadraticChar (ZMod 13) x : ℤ) : ℂ)⁻¹ = ((quadraticChar (ZMod 13) x : ℤ) : ℂ)
  rcases quadraticChar_isQuadratic (ZMod 13) x with h | h | h <;> simp [h]

theorem chi13_isPrimitive : chi13.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive]
  have hdvd : chi13.conductor ∣ 13 := DirichletCharacter.conductor_dvd_level chi13
  have hne1 : chi13.conductor ≠ 1 := by
    intro h1
    have htriv : chi13 = 1 :=
      (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := chi13)).mpr h1
    have h2 : chi13 (2 : ZMod 13) = 1 := by
      rw [htriv, MulChar.one_apply (by decide)]
    have h2' : quadraticChar (ZMod 13) 2 = -1 := by
      rw [quadraticChar_neg_one_iff_not_isSquare]
      decide
    have hval : chi13 (2 : ZMod 13) = -1 := by
      change ((quadraticChar (ZMod 13) 2 : ℤ) : ℂ) = -1; rw [h2']; norm_num
    rw [hval] at h2; norm_num at h2
  rcases (by decide : Nat.Prime 13).eq_one_or_self_of_dvd _ hdvd with h | h
  · exact (hne1 h).elim
  · exact h

theorem chi13_neg_twentyfour : chi13 (-(24 : ZMod 13)) = -1 := by
  have heq : (-(24 : ZMod 13)) = (2 : ZMod 13) := by decide
  rw [heq]
  have h2 : quadraticChar (ZMod 13) 2 = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]; decide
  change ((quadraticChar (ZMod 13) 2 : ℤ) : ℂ) = -1
  rw [h2]; norm_num

/-- Non-vacuous odd-root-number twist witness: `L(f₂₄, χ₁₃, 1) = 0`. -/
theorem twistedAnalyticL_f24_chi13_one_eq_zero : twistedAnalyticL f24 chi13 1 = 0 :=
  twistedAnalyticL_one_eq_zero_of_quadratic_rootNumber_neg_one
    isFrickeEigenform_f24 (by decide : Nat.Coprime 13 24) chi13_isPrimitive chi13_inv
    (by simp [frickeRootNumber, chi13_neg_twentyfour])

/-- The analytic order of vanishing of `L(f₂₄, χ₁₃, s)` at `s = 1` is finite and odd. -/
theorem odd_analyticOrderAt_f24_chi13_one :
    analyticOrderAt (twistedAnalyticL f24 chi13) 1 ≠ ⊤ ∧
      Odd (analyticOrderAt (twistedAnalyticL f24 chi13) 1).toNat := by
  have hp := twisted_rootNumber_parity_of_quadratic
    isFrickeEigenform_f24 (by decide : Nat.Coprime 13 24) chi13_isPrimitive chi13_inv
    ⟨1, Nat.coprime_one_left 13, by rw [weightTwoCoeffs_f24_one]; exact one_ne_zero⟩
  refine ⟨hp.1, Nat.odd_iff.mpr ?_⟩
  by_contra h
  have hev : Even (analyticOrderAt (twistedAnalyticL f24 chi13) 1).toNat :=
    Nat.even_iff.mpr (by omega)
  have hpar := hp.2
  rw [hev.neg_one_pow, frickeRootNumber, show ((24 : ℕ) : ZMod 13) = (24 : ZMod 13) by norm_num,
    chi13_neg_twentyfour] at hpar
  norm_num at hpar

end TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoCuspWitness
