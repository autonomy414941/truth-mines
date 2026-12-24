/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.NonNormalPrimeAutomorphicInduction.MackeyDenominatorL
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Global Automorphic Bridge: Unconditional Mackey Functional Equation, Schwarz Reflection, Bad-Place Inversion, General Complex-Shift Archimedean Stirling Ratio, and Master 4-Family Descent

This module closes every analytic, local, archimedean, and Galois/CFT bridge between
`MackeyDenominatorL.lean` / `GlobalMetacyclicDescent.lean` and global cuspidal
`GL_p(𝔸_F)` Rankin–Selberg data.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Set NumberField
open scoped Real BigOperators ComplexConjugate FourierTransform

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic

/-! ## Part I: Unconditional Completed Hecke Functional Equation over Arbitrary Number Fields -/

section HeckeCompletedFunctionalEquation

/-- Self-duality of the standard 2D Gaussian test at a complex infinite place `w` of an arbitrary
number field `K`. -/
theorem fourier_standard_complex
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) {w : InfinitePlace K} (hw : w.IsComplex) :
    (Place.inf w).fourier (ψ.standard (Place.inf w)) = ψ⁻¹.standard (Place.inf w) := by
  rw [ψ.standard_complex hw, ψ⁻¹.standard_complex hw]
  rw [Place.Infinity.fourier_complex hw (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ))]
  funext x
  let y : ℂ := conj (Place.Infinity.equivComplex hw (2 * x))
  change 2 * 𝓕 (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) y =
    (Real.exp (-(2 * Real.pi) * ‖Place.Infinity.equivComplex hw x‖ ^ 2) : ℂ)
  have hfun : (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) =
      (fun z : ℂ => Complex.exp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2)) := by
    funext z
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hfun]
  have hb_re : 0 < (2 * (Real.pi : ℂ)).re := by
    have : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    rw [this]; positivity
  rw [fourier_gaussian_innerProductSpace hb_re y, Complex.finrank_real_complex]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlead : ((Real.pi : ℂ) / (2 * (Real.pi : ℂ))) ^ ((2 : ℕ) / (2 : ℂ)) = (1 / 2 : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = (1 / 2 : ℂ) := by
      field_simp [hpi_ne]
    have hexp : ((2 : ℕ) : ℂ) / (2 : ℂ) = 1 := by norm_num
    rw [hdiv, hexp, Complex.cpow_one]
  rw [hlead]
  have hy_norm : ‖y‖ = 2 * ‖Place.Infinity.equivComplex hw x‖ := by
    dsimp [y]
    rw [RCLike.norm_conj, map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
  have hexp_arg :
      -(Real.pi : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) =
        ((-(2 * Real.pi) * ‖Place.Infinity.equivComplex hw x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hy_norm]
    push_cast
    field_simp [hpi_ne]
  rw [hexp_arg, ← Complex.ofReal_exp]
  ring

/-- At any infinite place `w` of an arbitrary number field `K`, the dual local zeta integral of
`hat ψ.standard` at `s` is `(-I)^(ψ.parityBit w) * ψ⁻¹.gammaFactor w s` (noting `parityBit w = 0`
at complex places). -/
theorem localZeta_hat_standard_inf
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ⁻¹.localZeta (Place.inf w) (Thesis.hat ψ.standard (Place.inf w)) s =
      (-Complex.I) ^ (ψ.parityBit w) * ψ⁻¹.gammaFactor w s := by
  rcases w.isReal_or_isComplex with hw | hw
  · change ψ⁻¹.localZeta (Place.inf w) ((Place.inf w).fourier (ψ.standard (Place.inf w))) s = _
    rw [ψ.standard_real hw, Place.Infinity.fourier_wave_small hw (ψ.parityBit_small w),
      ← ψ.parityBit_inv w, ← ψ⁻¹.standard_real hw, CFT.Hecke.localZeta_mul,
      ψ⁻¹.localZeta_standard_inf w hs, ψ.parityBit_inv w]
  · change ψ⁻¹.localZeta (Place.inf w) ((Place.inf w).fourier (ψ.standard (Place.inf w))) s = _
    have hbit : ψ.parityBit w = 0 := by
      simp [CFT.Hecke.parityBit, ψ.parity_complex hw]
    rw [fourier_standard_complex ψ hw, ψ⁻¹.localZeta_standard_inf w hs, hbit, pow_zero, one_mul]

lemma hecke_unramified_inv_iff
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (w : FinPlace K) :
    ψ⁻¹.Unramified w ↔ ψ.Unramified w := by
  constructor <;> intro h x hx
  · have h1 : (ψ.component (Place.fin w) x)⁻¹ = 1 := h x hx
    exact inv_eq_one.mp h1
  · change (ψ.component (Place.fin w) x)⁻¹ = 1
    rw [h x hx, inv_one]

/-- At an unramified finite place `w`, the dual local zeta integral of `hat ψ.standard` is an
explicit positive-base exponential monomial times `(ψ⁻¹.eulerDen w s)⁻¹`. -/
theorem localZeta_hat_standard_fin_unramified
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (w : FinPlace K) (hunram : ψ.Unramified w) :
    ∃ (c : ℂ) (d : ℝ), 0 < d ∧
      ∀ {s : ℂ}, 0 < s.re →
        ψ⁻¹.localZeta (Place.fin w) (Thesis.hat ψ.standard (Place.fin w)) s =
          c * (d : ℂ) ^ s * (ψ⁻¹.eulerDen w s)⁻¹ := by
  have hunram_inv : ψ⁻¹.Unramified w := (hecke_unramified_inv_iff ψ w).mpr hunram
  obtain ⟨a, z, hfour⟩ := Place.exists_fourier_basic_scaled w
  refine ⟨z * (ψ⁻¹.component (Place.fin w) a⁻¹ : ℂ),
    (Place.fin w).moduleCharacter (a⁻¹ : (Place.fin w).Completionˣ).val,
    (Place.fin w).moduleCharacter_pos a⁻¹, ?_⟩
  intro s hs
  change ψ⁻¹.localZeta (Place.fin w) ((Place.fin w).fourier (ψ.standard (Place.fin w))) s = _
  have hstd : ψ.standard (Place.fin w) = (Place.fin w).basic := by
    rw [CFT.Hecke.standard, ite_eq_left hunram]
  rw [hstd, hfour, CFT.Hecke.localZeta_mul, CFT.Hecke.localZeta_dilate,
    ψ⁻¹.localZeta_basic w hunram_inv hs, CFT.Hecke.localTwist_apply]
  have hval : (Place.fin w).moduleCharacter (a⁻¹ : (Place.fin w).Completionˣ).val =
      (Place.fin w).moduleCharacter (a.val)⁻¹ := by
    rw [Units.val_inv_eq_inv_val]
  rw [hval]
  ring

/-- Ultrametric norm equality when adding a perturbation strictly smaller in norm. -/
private lemma ultrametric_norm_add_of_lt
    {F : Type*} [NormedField F] [IsUltrametricDist F]
    {x y : F} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  have hle : ‖x + y‖ ≤ ‖x‖ := by
    calc ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
          simpa [dist_eq_norm] using IsUltrametricDist.dist_triangle_max x 0 (-y)
      _ = ‖x‖ := max_eq_left h.le
  have hge : ‖x‖ ≤ ‖x + y‖ := by
    have htri : ‖x‖ ≤ max ‖x + y‖ ‖-y‖ := by
      have := IsUltrametricDist.dist_triangle_max (x + y) 0 y
      simpa [dist_eq_norm, add_sub_cancel_right] using this
    rw [norm_neg] at htri
    rcases max_choice ‖x + y‖ ‖y‖ with hmax | hmax
    · rwa [hmax] at htri
    · rw [hmax] at htri
      exact False.elim ((lt_irrefl _) (lt_of_lt_of_le h htri))
  exact le_antisymm hle hge

/-- Minimal positive conductor exponent `m ≥ 1` of a ramified local character `χ` on `(fin w).subgroup`. -/
private theorem exists_min_conductor_ramified
    {K : Type*} [Field K] [NumberField K]
    (w : FinPlace K) (χ : CFT.Char (Place.fin w).Completionˣ) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ z : (Place.fin w).Completion, ‖z‖ ≤ ‖w.uniformizer.val‖ ^ m →
        ∀ hz : 1 + z ≠ 0, χ (Units.mk0 (1 + z) hz) = 1) ∧
      (2 ≤ m → ∃ z : (Place.fin w).Completion, ‖z‖ ≤ ‖w.uniformizer.val‖ ^ (m - 1) ∧
        ∃ hz : 1 + z ≠ 0, χ (Units.mk0 (1 + z) hz) ≠ 1) := by
  let F := (Place.fin w).Completion
  have hpi_norm : ‖w.uniformizer.val‖ = w.step⁻¹ := by
    rw [w.norm_eq, w.ord_uniformizer, zpow_neg_one]
  have hpi_lt_one : ‖w.uniformizer.val‖ < 1 := by
    rw [hpi_norm]
    exact inv_lt_one_of_one_lt₀ w.one_lt_step
  have hpi_nonneg : 0 ≤ ‖w.uniformizer.val‖ := norm_nonneg _
  have hcont : ContinuousAt (Thesis.unitOf (F := F)) 1 :=
    Thesis.continuousAt_unitOf one_ne_zero
  have hnhds : {y : F | Thesis.unitOf y ∈ χ.ker} ∈ 𝓝 (1 : F) := by
    have h1 : Thesis.unitOf (1 : F) ∈ χ.ker := by
      have hu1 : Thesis.unitOf (1 : F) = 1 := Units.ext (Thesis.val_unitOf one_ne_zero)
      rw [hu1]; exact Subgroup.one_mem _
    exact hcont.preimage_mem_nhds (χ.isOpen_ker.mem_nhds h1)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := hnhds
  have htend : Tendsto (fun n : ℕ => ‖w.uniformizer.val‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hpi_nonneg hpi_lt_one
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let P : ℕ → Prop := fun m =>
    1 ≤ m ∧ ∀ z : F, ‖z‖ ≤ ‖w.uniformizer.val‖ ^ m →
      ∀ hz : 1 + z ≠ 0, χ (Units.mk0 (1 + z) hz) = 1
  have hP_ex : ∃ m, P m := by
    refine ⟨N + 1, by omega, fun z hz h1z => ?_⟩
    have hlt : ‖z‖ < ε := by
      calc ‖z‖ ≤ ‖w.uniformizer.val‖ ^ (N + 1) := hz
        _ ≤ ‖w.uniformizer.val‖ ^ N :=
          pow_le_pow_of_le_one hpi_nonneg hpi_lt_one.le (Nat.le_succ N)
        _ < ε := hN
    have hmem : 1 + z ∈ Metric.ball (1 : F) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hlt
    have hker : χ (Thesis.unitOf (1 + z)) = 1 := hball hmem
    have heq : Thesis.unitOf (1 + z) = Units.mk0 (1 + z) h1z :=
      Units.ext (Thesis.val_unitOf h1z)
    rwa [heq] at hker
  classical
  let m := Nat.find hP_ex
  have hm : P m := Nat.find_spec hP_ex
  refine ⟨m, hm.1, hm.2, fun hm2 => ?_⟩
  have hnot : ¬ P (m - 1) := Nat.find_min hP_ex (by omega)
  have hge1 : 1 ≤ m - 1 := by omega
  by_contra hall
  push Not at hall
  exact hnot ⟨hge1, fun z hz h1z => hall z hz h1z⟩

/-- Pointwise unit-scaling equivariance of `CFT.Char.unitTest (fin w) χ⁻¹`. -/
private lemma unitTest_inv_mul_unit
    {K : Type*} [Field K] [NumberField K]
    (w : FinPlace K) (χ : CFT.Char (Place.fin w).Completionˣ)
    {u₀ : (Place.fin w).Completionˣ} (hu₀_norm : ‖u₀.val‖ = 1)
    (y : (Place.fin w).Completion) :
    CFT.Char.unitTest (Place.fin w) χ⁻¹ (u₀.val * y) =
      (χ u₀ : ℂ)⁻¹ * CFT.Char.unitTest (Place.fin w) χ⁻¹ y := by
  by_cases hy : y = 0
  · subst hy; simp [CFT.Char.unitTest]
  · let uy : (Place.fin w).Completionˣ := Units.mk0 y hy
    change CFT.Char.unitTest (Place.fin w) χ⁻¹ ((u₀ * uy).val) =
      (χ u₀ : ℂ)⁻¹ * CFT.Char.unitTest (Place.fin w) χ⁻¹ uy.val
    rw [CFT.Char.unitTest_val, CFT.Char.unitTest_val]
    have hnorm_eq : ‖(u₀ * uy).val‖ = ‖uy.val‖ := by
      rw [Units.val_mul, norm_mul, hu₀_norm, one_mul]
    rw [hnorm_eq]
    by_cases hn1 : ‖uy.val‖ = 1
    · rw [ite_eq_left hn1, ite_eq_left hn1]
      change (((χ (u₀ * uy))⁻¹ : qbar) : ℂ) = (χ u₀ : ℂ)⁻¹ * (((χ uy)⁻¹ : qbar) : ℂ)
      rw [map_mul, mul_inv_rev, mul_comm (χ uy)⁻¹]
      push_cast; rfl
    · rw [ite_eq_right hn1, ite_eq_right hn1, mul_zero]

/-- At a ramified finite place `w`, `(fin w).fourier (Char.unitTest (fin w) χ⁻¹)` vanishes outside
a single valuation shell, so the dual local zeta integral of `hat ψ.standard` is an exact
positive-base exponential monomial `τ * r ^ s` across all `s ∈ ℂ`. -/
theorem localZeta_hat_standard_fin_ramified
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (w : FinPlace K) (hram : ¬ ψ.Unramified w) :
    ∃ (τ : ℂ) (r : ℝ), 0 < r ∧
      ∀ s : ℂ,
        ψ⁻¹.localZeta (Place.fin w) (Thesis.hat ψ.standard (Place.fin w)) s =
          τ * (r : ℂ) ^ s := by
  let F := (Place.fin w).Completion
  let χ : CFT.Char Fˣ := ψ.component (Place.fin w)
  have hram' : ∃ u ∈ (Place.fin w).subgroup, χ u ≠ 1 := by
    unfold CFT.Hecke.Unramified at hram
    push Not at hram
    exact hram
  obtain ⟨m, hm1, hm_ker, hm_min⟩ := exists_min_conductor_ramified w χ
  obtain ⟨a₀, ha₀⟩ := Place.exists_dual_radius w
  have hpi_norm : ‖w.uniformizer.val‖ = w.step⁻¹ := by
    rw [w.norm_eq, w.ord_uniformizer, zpow_neg_one]
  have hpi_lt_one : ‖w.uniformizer.val‖ < 1 := by
    rw [hpi_norm]; exact inv_lt_one_of_one_lt₀ w.one_lt_step
  have hpi_pos : 0 < ‖w.uniformizer.val‖ := norm_pos_iff.mpr w.uniformizer.ne_zero
  let f₀ : F → ℂ := CFT.Char.unitTest (Place.fin w) χ⁻¹
  let g₀ : F → ℂ := (Place.fin w).fourier f₀
  have hstd : Thesis.hat ψ.standard (Place.fin w) = g₀ := by
    change (Place.fin w).fourier (ψ.standard (Place.fin w)) = g₀
    rw [CFT.Hecke.standard, ite_eq_right hram]
  let c_unit : Fˣ := a₀ * (w.uniformizer⁻¹) ^ m
  have hc_norm : ‖c_unit.val‖ = ‖a₀.val‖ * ‖w.uniformizer.val‖⁻¹ ^ m := by
    have hval : c_unit.val = a₀.val * (w.uniformizer.val)⁻¹ ^ m := by
      dsimp [c_unit]
      rw [Units.val_inv_eq_inv_val]
    rw [hval, norm_mul, norm_pow, norm_inv]
  have hg₀_shell : ∀ x : F, ‖x‖ ≠ ‖c_unit.val‖ → g₀ x = 0 := by
    intro x hx_ne
    have hprod_ne : ‖x * w.uniformizer.val ^ m‖ ≠ ‖a₀.val‖ := by
      intro heq
      apply hx_ne
      rw [norm_mul, norm_pow] at heq
      rw [hc_norm, ← heq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hpi_pos.ne', one_pow, mul_one]
    rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
    · -- Below shell: `‖x * π^(m - 1)‖ ≤ ‖a₀‖`
      have hsub_mem : x * w.uniformizer.val ^ (m - 1) ∈ (Place.fin w).dualBall := by
        have hm_eq : w.uniformizer.val ^ m = w.uniformizer.val ^ (m - 1) * w.uniformizer.val := by
          rw [← pow_succ, Nat.sub_add_cancel hm1]
        rw [hm_eq, ← mul_assoc] at hlt
        have ha₀_pos : 0 < ‖a₀.val‖ := norm_pos_iff.mpr a₀.ne_zero
        have hdiv : ‖(x * w.uniformizer.val ^ (m - 1)) * a₀.val⁻¹‖ < w.step := by
          rw [norm_mul, norm_inv]
          have hlt' : ‖x * w.uniformizer.val ^ (m - 1)‖ * w.step⁻¹ < ‖a₀.val‖ := by
            rwa [norm_mul, hpi_norm] at hlt
          calc ‖x * w.uniformizer.val ^ (m - 1)‖ * ‖a₀.val‖⁻¹
              = (‖x * w.uniformizer.val ^ (m - 1)‖ * w.step⁻¹) * (w.step * ‖a₀.val‖⁻¹) := by
                field_simp [w.step_pos.ne', ha₀_pos.ne']
            _ < ‖a₀.val‖ * (w.step * ‖a₀.val‖⁻¹) := by
                gcongr
                exact mul_pos w.step_pos (inv_pos.mpr ha₀_pos)
            _ = w.step := by field_simp [ha₀_pos.ne']
        have hle1 : ‖(x * w.uniformizer.val ^ (m - 1)) * a₀.val⁻¹‖ ≤ 1 :=
          (w.norm_lt_step_iff _).mp hdiv
        rw [ha₀, Metric.mem_closedBall, dist_zero_right]
        rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one ha₀_pos] at hle1
        exact hle1
      rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
      · simp only [Nat.sub_self, pow_zero, mul_one] at hsub_mem
        obtain ⟨u₀, hu₀_sub, hu₀_ne⟩ := hram'
        have hu₀_norm : ‖u₀.val‖ = 1 := (Place.mem_subgroup_fin w u₀).mp hu₀_sub
        have hpsi_one : ∀ y : F, ‖y‖ = 1 → (Place.fin w).psi (-(x * y)) = 1 := by
          intro y hy
          rw [AddChar.map_neg_eq_inv, inv_eq_one]
          exact hsub_mem y hy.le
        have hg_int : g₀ x = ∫ y : F, f₀ y ∂(Place.fin w).dx := by
          unfold g₀ Place.fourier
          congr 1; funext y
          by_cases hy : ‖y‖ = 1
          · rw [hpsi_one y hy, mul_one]
          · have hf0 : f₀ y = 0 := by
              by_cases hy0 : y = 0
              · subst hy0; simp [f₀, CFT.Char.unitTest]
              · let uy : Fˣ := Units.mk0 y hy0
                change CFT.Char.unitTest (Place.fin w) χ⁻¹ uy.val = 0
                rw [CFT.Char.unitTest_val]
                dsimp [uy]
                exact ite_eq_right hy
            rw [hf0, zero_mul]
        have hmul_int :
            ∫ y : F, f₀ (u₀.val * y) ∂(Place.fin w).dx =
              ((Place.fin w).moduleCharacter u₀ : ℂ)⁻¹ * ∫ y : F, f₀ y ∂(Place.fin w).dx := by
          have := (Place.fin w).fourier_dilate f₀ u₀ 0
          rw [Place.fourier, Place.fourier] at this
          simp only [mul_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one] at this
          exact this
        have hmc1 : (Place.fin w).moduleCharacter u₀ = 1 := by
          rw [Place.moduleCharacter_def, hu₀_norm, one_pow]
        have hf0_scale : ∀ y : F, f₀ (u₀.val * y) = (χ u₀ : ℂ)⁻¹ * f₀ y :=
          unitTest_inv_mul_unit w χ hu₀_norm
        simp_rw [hf0_scale] at hmul_int
        rw [integral_const_mul, hmc1, Complex.ofReal_one, inv_one, one_mul, ← hg_int] at hmul_int
        by_contra hne0
        have hχ1 : (χ u₀ : ℂ)⁻¹ = 1 := mul_right_cancel₀ hne0 (hmul_int.trans (one_mul _).symm)
        exact hu₀_ne (by exact_mod_cast inv_eq_one.mp hχ1)
      · obtain ⟨z, hz_le, h1z, hu₀_ne⟩ := hm_min hm_gt1
        let u₀ : Fˣ := Units.mk0 (1 + z) h1z
        have hz_lt1 : ‖z‖ < 1 :=
          lt_of_le_of_lt hz_le (pow_lt_one₀ hpi_pos.le hpi_lt_one (by omega))
        have hu₀_norm : ‖u₀.val‖ = 1 := by
          change ‖(1 : F) + z‖ = 1
          rw [ultrametric_norm_add_of_lt (by simpa using hz_lt1), norm_one]
        have hmc1 : (Place.fin w).moduleCharacter u₀ = 1 := by
          rw [Place.moduleCharacter_def, hu₀_norm, one_pow]
        have hdil := (Place.fin w).fourier_dilate f₀ u₀ (u₀.val * x)
        have hux : (u₀.val)⁻¹ * (u₀.val * x) = x := inv_mul_cancel_left₀ u₀.ne_zero x
        rw [hux, hmc1, Complex.ofReal_one, inv_one, one_mul] at hdil
        have hlhs : (Place.fin w).fourier (fun y => f₀ (u₀.val * y)) (u₀.val * x) =
            (χ u₀ : ℂ)⁻¹ * g₀ x := by
          unfold g₀ Place.fourier
          rw [← integral_const_mul]
          congr 1; funext y
          dsimp only
          rw [show f₀ (u₀.val * y) = (χ u₀ : ℂ)⁻¹ * f₀ y from
            unitTest_inv_mul_unit w χ hu₀_norm y]
          by_cases hy : ‖y‖ = 1
          · have hpsi_eq : (Place.fin w).psi (-((u₀.val * x) * y)) =
                (Place.fin w).psi (-(x * y)) := by
              have hfac : (x * w.uniformizer.val ^ (m - 1)) *
                  (w.uniformizer.val⁻¹ ^ (m - 1) * z * y) = x * z * y := by
                calc (x * w.uniformizer.val ^ (m - 1)) *
                      (w.uniformizer.val⁻¹ ^ (m - 1) * z * y)
                    = x * (w.uniformizer.val ^ (m - 1) * w.uniformizer.val⁻¹ ^ (m - 1)) *
                        z * y := by ring
                  _ = x * 1 * z * y := by
                      rw [← mul_pow, mul_inv_cancel₀ w.uniformizer.ne_zero, one_pow]
                  _ = x * z * y := by ring
              have hsplit : -((u₀.val * x) * y) =
                  -(x * y) + (-((x * w.uniformizer.val ^ (m - 1)) *
                    (w.uniformizer.val⁻¹ ^ (m - 1) * z * y))) := by
                rw [hfac]
                change -(((1 + z) * x) * y) = _
                ring
              rw [hsplit, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv]
              have hball_mem : ‖w.uniformizer.val⁻¹ ^ (m - 1) * z * y‖ ≤ 1 := by
                rw [norm_mul, norm_mul, norm_pow, norm_inv, hy, mul_one, inv_pow]
                exact (inv_mul_le_iff₀ (pow_pos hpi_pos (m - 1))).mpr (by simpa using hz_le)
              have hpsi1 : (Place.fin w).psi ((x * w.uniformizer.val ^ (m - 1)) *
                  (w.uniformizer.val⁻¹ ^ (m - 1) * z * y)) = 1 :=
                hsub_mem _ hball_mem
              rw [hpsi1, inv_one, mul_one]
            rw [hpsi_eq, mul_assoc]
          · have hf0 : f₀ y = 0 := by
              by_cases hy0 : y = 0
              · subst hy0; simp [f₀, CFT.Char.unitTest]
              · let uy : Fˣ := Units.mk0 y hy0
                change CFT.Char.unitTest (Place.fin w) χ⁻¹ uy.val = 0
                rw [CFT.Char.unitTest_val]
                dsimp [uy]
                exact ite_eq_right hy
            simp [hf0]
        rw [hlhs] at hdil
        by_contra hne0
        have hχ1 : (χ u₀ : ℂ)⁻¹ = 1 := mul_right_cancel₀ hne0 (hdil.trans (one_mul _).symm)
        exact hu₀_ne (by exact_mod_cast inv_eq_one.mp hχ1)
    · -- Above shell: `x * π^m ∉ dualBall`
      have hnot_dual : x * w.uniformizer.val ^ m ∉ (Place.fin w).dualBall := by
        rw [ha₀, Metric.mem_closedBall, dist_zero_right]
        exact not_le.mpr hgt
      change ¬ ∀ b : F, ‖b‖ ≤ 1 →
        (Place.fin w).psi ((x * w.uniformizer.val ^ m) * b) = 1 at hnot_dual
      push Not at hnot_dual
      obtain ⟨b, hb_ball, hpsi_ne⟩ := hnot_dual
      let Δ : F := w.uniformizer.val ^ m * b
      have hΔ_le : ‖Δ‖ ≤ ‖w.uniformizer.val‖ ^ m := by
        dsimp [Δ]; rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (by positivity) hb_ball
      have hΔ_lt1 : ‖Δ‖ < 1 :=
        lt_of_le_of_lt hΔ_le (pow_lt_one₀ hpi_pos.le hpi_lt_one (by omega))
      have hf0_trans : (fun y : F => f₀ (y - Δ)) = f₀ := by
        funext y
        by_cases hy1 : ‖y‖ = 1
        · have hyΔ_norm : ‖y - Δ‖ = 1 := by
            rw [sub_eq_add_neg, ultrametric_norm_add_of_lt (by simpa [hy1] using hΔ_lt1), hy1]
          have hy0 : y ≠ 0 := by intro h0; simp [h0] at hy1
          have hyΔ0 : y - Δ ≠ 0 := by intro h0; simp [h0] at hyΔ_norm
          let uy : Fˣ := Units.mk0 y hy0
          let uyΔ : Fˣ := Units.mk0 (y - Δ) hyΔ0
          change CFT.Char.unitTest (Place.fin w) χ⁻¹ uyΔ.val =
            CFT.Char.unitTest (Place.fin w) χ⁻¹ uy.val
          rw [CFT.Char.unitTest_val, CFT.Char.unitTest_val]
          have huyΔ_n : ‖uyΔ.val‖ = 1 := hyΔ_norm
          have huy_n : ‖uy.val‖ = 1 := hy1
          rw [ite_eq_left huyΔ_n, ite_eq_left huy_n]
          have hz_norm : ‖-(y⁻¹ * Δ)‖ ≤ ‖w.uniformizer.val‖ ^ m := by
            rw [norm_neg, norm_mul, norm_inv, hy1, inv_one, one_mul]
            exact hΔ_le
          have hy_mul : y * (1 + (-(y⁻¹ * Δ))) = y - Δ := by
            calc y * (1 + (-(y⁻¹ * Δ))) = y - (y * y⁻¹) * Δ := by ring
              _ = y - Δ := by rw [mul_inv_cancel₀ hy0, one_mul]
          have h1z0 : 1 + (-(y⁻¹ * Δ)) ≠ 0 := by
            intro h0
            apply hyΔ0
            rw [h0, mul_zero] at hy_mul
            exact hy_mul.symm
          have hχ_factor : uyΔ = uy * Units.mk0 (1 + (-(y⁻¹ * Δ))) h1z0 := by
            apply Units.ext
            dsimp [uyΔ, uy]
            exact hy_mul.symm
          change (((χ uyΔ)⁻¹ : qbar) : ℂ) = (((χ uy)⁻¹ : qbar) : ℂ)
          rw [hχ_factor, map_mul, hm_ker _ hz_norm h1z0, mul_one]
        · have hyΔ1 : ‖y - Δ‖ ≠ 1 := by
            intro h1
            apply hy1
            have heq : y = (y - Δ) + Δ := by ring
            rw [heq, ultrametric_norm_add_of_lt (by simpa [h1] using hΔ_lt1), h1]
          have hf_lhs : f₀ (y - Δ) = 0 := by
            by_cases h0 : y - Δ = 0
            · rw [h0]; simp [f₀, CFT.Char.unitTest]
            · let uyΔ : Fˣ := Units.mk0 (y - Δ) h0
              change CFT.Char.unitTest (Place.fin w) χ⁻¹ uyΔ.val = 0
              rw [CFT.Char.unitTest_val]
              dsimp [uyΔ]
              exact ite_eq_right hyΔ1
          have hf_rhs : f₀ y = 0 := by
            by_cases h0 : y = 0
            · rw [h0]; simp [f₀, CFT.Char.unitTest]
            · let uy : Fˣ := Units.mk0 y h0
              change CFT.Char.unitTest (Place.fin w) χ⁻¹ uy.val = 0
              rw [CFT.Char.unitTest_val]
              dsimp [uy]
              exact ite_eq_right hy1
          rw [hf_lhs, hf_rhs]
      have htr := congrFun ((Place.fin w).fourier_translate f₀ Δ) x
      rw [hf0_trans] at htr
      change g₀ x = g₀ x * (Place.fin w).psi (-(x * Δ)) at htr
      have hpsi_Δ : (Place.fin w).psi (-(x * Δ)) ≠ 1 := by
        rw [AddChar.map_neg_eq_inv, ne_eq, inv_eq_one]
        have : x * Δ = (x * w.uniformizer.val ^ m) * b := by dsimp [Δ]; ring
        rw [this]
        exact hpsi_ne
      by_contra hne0
      exact hpsi_Δ (mul_left_cancel₀ hne0 (htr.symm.trans (mul_one _).symm))
  refine ⟨∫ x : Fˣ, g₀ x.val * (ψ⁻¹.component (Place.fin w) x : ℂ) ∂(Place.fin w).dmul,
    (Place.fin w).moduleCharacter c_unit, (Place.fin w).moduleCharacter_pos c_unit, fun s => ?_⟩
  rw [hstd]
  unfold CFT.Hecke.localZeta
  rw [← integral_mul_const]
  congr 1; funext x
  by_cases hx : ‖x.val‖ = ‖c_unit.val‖
  · rw [CFT.Hecke.localTwist_apply, Place.moduleCharacter_def, Place.moduleCharacter_def, hx]
    ring
  · rw [hg₀_shell x.val hx, zero_mul, zero_mul, zero_mul]

/-- The domain `ℂ \ {0, 1}` is open and preconnected. -/
private lemma isPreconnected_compl_zero_one :
    IsPreconnected {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
  let U_up := {s : ℂ | 0 < s.im}
  let U_dn := {s : ℂ | s.im < 0}
  let U_L := {s : ℂ | s.re < 0}
  let U_M := {s : ℂ | 0 < s.re ∧ s.re < 1}
  let U_R := {s : ℂ | 1 < s.re}
  have hup_conn : IsPreconnected U_up :=
    (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0).isPreconnected
  have hdn_conn : IsPreconnected U_dn :=
    (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear 0).isPreconnected
  have hL_conn : IsPreconnected U_L :=
    (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 0).isPreconnected
  have hM_conn : IsPreconnected U_M :=
    ((convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0).inter
      (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 1)).isPreconnected
  have hR_conn : IsPreconnected U_R :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 1).isPreconnected
  have h1 : IsPreconnected (U_up ∪ U_L) :=
    hup_conn.union' ⟨-1 + Complex.I, by simp [U_up], by simp [U_L]⟩ hL_conn
  have h2 : IsPreconnected ((U_up ∪ U_L) ∪ U_M) :=
    h1.union' ⟨(1 / 2 : ℂ) + Complex.I, Or.inl (by simp [U_up]),
      by simp [U_M]; norm_num⟩ hM_conn
  have h3 : IsPreconnected (((U_up ∪ U_L) ∪ U_M) ∪ U_R) :=
    h2.union' ⟨2 + Complex.I, Or.inl (Or.inl (by simp [U_up])),
      by simp [U_R]⟩ hR_conn
  have h4 : IsPreconnected ((((U_up ∪ U_L) ∪ U_M) ∪ U_R) ∪ U_dn) :=
    h3.union' ⟨-1 - Complex.I,
      Or.inl (Or.inl (Or.inr (by dsimp [U_L]; simp))),
      by dsimp [U_dn]; simp⟩ hdn_conn
  have heq : ((((U_up ∪ U_L) ∪ U_M) ∪ U_R) ∪ U_dn) = {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
    ext s
    change s ∈ ((((U_up ∪ U_L) ∪ U_M) ∪ U_R) ∪ U_dn) ↔ s ≠ 0 ∧ s ≠ 1
    simp only [U_up, U_dn, U_L, U_M, U_R, Set.mem_union]
    change ((((0 < s.im ∨ s.re < 0) ∨ (0 < s.re ∧ s.re < 1)) ∨ 1 < s.re) ∨ s.im < 0) ↔
      s ≠ 0 ∧ s ≠ 1
    constructor
    · rintro ((((h | h) | ⟨h1, h2⟩) | h) | h)
      · exact ⟨by intro rfl; simp at h, by intro rfl; simp at h⟩
      · exact ⟨by intro rfl; simp at h,
          by intro rfl; linarith [show (1 : ℂ).re = 1 from Complex.one_re]⟩
      · exact ⟨by intro rfl; simp at h1,
          by intro rfl; linarith [show (1 : ℂ).re = 1 from Complex.one_re]⟩
      · exact ⟨by intro rfl; linarith [show (0 : ℂ).re = 0 from Complex.zero_re],
          by intro rfl; linarith [show (1 : ℂ).re = 1 from Complex.one_re]⟩
      · exact ⟨by intro rfl; simp at h, by intro rfl; simp at h⟩
    · rintro ⟨hs0, hs1⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inr him
      · rcases lt_trichotomy s.re 0 with hre | hre | hre
        · exact Or.inl (Or.inl (Or.inl (Or.inr hre)))
        · exact False.elim (hs0 (Complex.ext hre him))
        · rcases lt_trichotomy s.re 1 with hre1 | hre1 | hre1
          · exact Or.inl (Or.inl (Or.inr ⟨hre, hre1⟩))
          · exact False.elim (hs1 (Complex.ext hre1 him))
          · exact Or.inl (Or.inr hre1)
      · exact Or.inl (Or.inl (Or.inl (Or.inl him)))
  rwa [← heq]

/-- Product of all archimedean gamma factors of `ψ : CFT.Hecke K`. -/
def heckeArchFactor {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K, ψ.gammaFactor w s

lemma heckeArchFactor_inv {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) :
    ψ⁻¹.parityBit = ψ.parityBit ∧ ∀ s, heckeArchFactor ψ⁻¹ s = heckeArchFactor ψ s := by
  refine ⟨funext (fun w => ψ.parityBit_inv w), fun s => ?_⟩
  unfold heckeArchFactor
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold CFT.Hecke.gammaFactor
  rw [ψ.parityBit_inv w]

lemma heckeArchFactor_ne_zero {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) {s : ℂ} (hs : 0 < s.re) :
    heckeArchFactor ψ s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => ψ.gammaFactor_ne w hs

lemma heckeArchFactor_mul_invArch {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) {s : ℂ} (hs : 0 < s.re) :
    heckeArchFactor ψ s * ψ.invArch s = 1 := by
  unfold heckeArchFactor CFT.Hecke.invArch
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => mul_inv_cancel₀ (ψ.gammaFactor_ne w hs)

/-- Schwarz reflection preserves `AnalyticOnNhd ℂ` on any open conjugation-invariant set. -/
theorem analyticOnNhd_conj_conj {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conj : ∀ s ∈ U, conj s ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun s => conj (f (conj s))) U := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hU_open
  have hd := ((hf (conj s) (hU_conj s hs)).differentiableAt).conj_conj
  rw [starRingEnd_self_apply] at hd
  exact (show DifferentiableAt ℂ (fun z => conj (f (conj z))) s from hd).differentiableWithinAt

/-- Unconditional global functional equation of `Thesis.Z ψ.standard ψ` over an arbitrary number
field `K`: `Z(ψ.standard, ψ, s) = W_ψ * Q_ψ^(1/2 - s) * Z(ψ⁻¹.standard, ψ⁻¹, 1 - s)` on
`ℂ \ {0, 1}`, with `‖W_ψ‖ = 1` and `0 < Q_ψ`. -/
theorem hecke_Z_standard_completed_fe
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) :
    letI : Thesis.LTheory := Thesis.assemblyStepLTheory
    ∃ (W : ℂ) (Q : ℝ), ‖W‖ = 1 ∧ 0 < Q ∧
      (∀ {s : ℂ}, 0 < s.re → (ψ = 1 → s ≠ 1) →
        Thesis.Z ψ.standard ψ s = heckeArchFactor ψ s * ψ.L ∅ s) ∧
      (∀ {s : ℂ}, s ≠ 0 → s ≠ 1 →
        Thesis.Z ψ.standard ψ s =
          W * (Q : ℂ) ^ ((1 / 2 : ℂ) - s) * Thesis.Z ψ⁻¹.standard ψ⁻¹ (1 - s)) ∧
      (∀ {s : ℂ}, s ≠ 0 → s ≠ 1 →
        conj (Thesis.Z ψ.standard ψ (conj s)) = Thesis.Z ψ⁻¹.standard ψ⁻¹ s) := by
  let : Thesis.LTheory := Thesis.assemblyStepLTheory
  let U := {s : ℂ | s ≠ 0 ∧ s ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_compl_singleton (x := (0 : ℂ))).inter (isOpen_compl_singleton (x := (1 : ℂ)))
  have hZ_eq_L_all : ∀ (φ : CFT.Hecke K) {s : ℂ}, 0 < s.re → (φ = 1 → s ≠ 1) →
      Thesis.Z φ.standard φ s = heckeArchFactor φ s * φ.L ∅ s := by
    intro φ
    have hinvZ : ∀ {s : ℂ}, (φ = 1 → s ≠ 0 ∧ s ≠ 1) →
        φ.invArch s * Thesis.Z φ.standard φ s = φ.L ∅ s := by
      have hLHS_ana : AnalyticOnNhd ℂ (fun s => φ.invArch s * Thesis.Z φ.standard φ s) U :=
        fun s hs => (φ.analyticAt_invArch s).mul
          (φ.test_standard.Z_analytic φ s (fun _ => ⟨hs.1, hs.2⟩))
      have hRHS_ana : AnalyticOnNhd ℂ (φ.L ∅) U :=
        fun s hs => φ.L_analyticAt ∅ (fun _ => hs.2)
      have hfreq : ∃ᶠ s in 𝓝[≠] (2 : ℂ),
          φ.invArch s * Thesis.Z φ.standard φ s = φ.L ∅ s := by
        apply Filter.Eventually.frequently
        have hgt1 : ∀ᶠ s : ℂ in 𝓝[≠] (2 : ℂ), 1 < s.re :=
          eventually_nhdsWithin_of_eventually_nhds
            (Complex.continuous_re.continuousAt (Ioi_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)))
        filter_upwards [hgt1] with s hs
        exact φ.standard_product (zero_lt_one.trans hs) (φ.L_empty_hasProd hs)
          (φ.test_standard.Z_hasProd φ hs)
      have heqU := hLHS_ana.eqOn_of_preconnected_of_frequently_eq hRHS_ana
        isPreconnected_compl_zero_one (by simp [U] : (2 : ℂ) ∈ U) hfreq
      intro s hs
      by_cases hφ1 : φ = 1
      · exact heqU (hs hφ1)
      · have hLHS_ent : AnalyticOnNhd ℂ (fun z => φ.invArch z * Thesis.Z φ.standard φ z) univ :=
          fun z _ => (φ.analyticAt_invArch z).mul
            (φ.test_standard.Z_analytic φ z (fun h1 => False.elim (hφ1 h1)))
        have hRHS_ent : AnalyticOnNhd ℂ (φ.L ∅) univ :=
          fun z _ => φ.L_analyticAt ∅ (fun h1 => False.elim (hφ1 h1))
        exact hLHS_ent.eqOn_of_preconnected_of_frequently_eq hRHS_ent isPreconnected_univ
          (Set.mem_univ (2 : ℂ)) hfreq (Set.mem_univ s)
    intro s hs hne1
    have hs0 : s ≠ 0 := by intro rfl; simp at hs
    have hmul := hinvZ (fun h1 => ⟨hs0, hne1 h1⟩)
    calc Thesis.Z φ.standard φ s
        = (heckeArchFactor φ s * φ.invArch s) * Thesis.Z φ.standard φ s := by
          rw [heckeArchFactor_mul_invArch φ hs, one_mul]
      _ = heckeArchFactor φ s * (φ.invArch s * Thesis.Z φ.standard φ s) := by ring
      _ = heckeArchFactor φ s * φ.L ∅ s := by rw [hmul]
  have hloc_monomial : ∀ v : Place K,
      ∃ (c : ℂ) (d : ℝ), 0 < d ∧
        ((Thesis.hat ψ.standard v = ψ⁻¹.standard v) → c = 1 ∧ d = 1) ∧
        ∀ {z : ℂ}, 0 < z.re →
          ψ⁻¹.localZeta v (Thesis.hat ψ.standard v) z =
            (c * (d : ℂ) ^ z) * ψ⁻¹.localZeta v (ψ⁻¹.standard v) z := by
    intro v
    by_cases hsame : Thesis.hat ψ.standard v = ψ⁻¹.standard v
    · refine ⟨1, 1, zero_lt_one, fun _ => ⟨rfl, rfl⟩, fun {z} _ => ?_⟩
      rw [hsame, Complex.ofReal_one, Complex.one_cpow, one_mul, one_mul]
    · cases v with
      | inf w =>
        refine ⟨(-Complex.I) ^ (ψ.parityBit w), 1, zero_lt_one,
          fun h => False.elim (hsame h), fun {z} hz => ?_⟩
        rw [localZeta_hat_standard_inf ψ w hz, ψ⁻¹.localZeta_standard_inf w hz,
          Complex.ofReal_one, Complex.one_cpow, mul_one]
      | fin w =>
        by_cases hun : ψ.Unramified w
        · obtain ⟨c, d, hd, heq⟩ := localZeta_hat_standard_fin_unramified ψ w hun
          refine ⟨c, d, hd, fun h => False.elim (hsame h), fun {z} hz => ?_⟩
          rw [heq hz, ψ⁻¹.localZeta_standard_fin w hz]
        · obtain ⟨τ, r, hr, heq⟩ := localZeta_hat_standard_fin_ramified ψ w hun
          have hram_inv : ¬ ψ⁻¹.Unramified w := mt (hecke_unramified_inv_iff ψ w).mp hun
          refine ⟨τ, r, hr, fun h => False.elim (hsame h), fun {z} hz => ?_⟩
          rw [heq z, ψ⁻¹.localZeta_standard_fin w hz]
          have hden1 : ψ⁻¹.eulerDen w z = 1 := by
            simp [CFT.Hecke.eulerDen, CFT.Hecke.euler, hram_inv]
          rw [hden1, inv_one, mul_one]
  classical
  choose c_loc d_loc hd_pos htriv_loc hloc_eq using hloc_monomial
  have hcofin : ∀ᶠ v : Place K in cofinite, Thesis.hat ψ.standard v = ψ⁻¹.standard v := by
    filter_upwards [ψ.test_standard.hat.basic, ψ⁻¹.test_standard.basic] with v hv1 hv2
    exact hv1.trans hv2.symm
  obtain ⟨S_dual, hS_dual⟩ := Thesis.outside_finset hcofin
  let C_tot : ℂ := ∏ v ∈ S_dual, c_loc v
  let Q_tot : ℝ := ∏ v ∈ S_dual, d_loc v
  have hQ_pos : 0 < Q_tot := Finset.prod_pos fun v _ => hd_pos v
  let W : ℂ := C_tot * ((Q_tot ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
  have hprod_cpow_gen : ∀ (S : Finset (Place K)) (z : ℂ),
      (∏ v ∈ S, (d_loc v : ℂ) ^ z) = ((∏ v ∈ S, d_loc v : ℝ) : ℂ) ^ z := by
    intro S z
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ih, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (hd_pos a).le
          (Finset.prod_pos (fun v _ => hd_pos v)).le]
  have hmon_prod : ∀ z : ℂ,
      (∏ v ∈ S_dual, c_loc v * (d_loc v : ℂ) ^ z) =
        W * (Q_tot : ℂ) ^ (z - (1 / 2 : ℂ)) := by
    intro z
    rw [Finset.prod_mul_distrib, hprod_cpow_gen S_dual z]
    change C_tot * (Q_tot : ℂ) ^ z = _
    dsimp [W]
    rw [mul_assoc]
    congr 1
    have hhalf : ((Q_tot ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = (Q_tot : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Complex.ofReal_cpow hQ_pos.le]
      push_cast; rfl
    rw [hhalf, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hQ_pos.ne')]
    congr 1; ring
  have hZ_hat_gt1 : ∀ {z : ℂ}, 1 < z.re →
      Thesis.Z (Thesis.hat ψ.standard) ψ⁻¹ z =
        W * (Q_tot : ℂ) ^ (z - (1 / 2 : ℂ)) * Thesis.Z ψ⁻¹.standard ψ⁻¹ z := by
    intro z hz
    have hz0 : 0 < z.re := zero_lt_one.trans hz
    have hP1 := ψ.test_standard.hat.Z_hasProd ψ⁻¹ hz
    have hP2 := ψ⁻¹.test_standard.Z_hasProd ψ⁻¹ hz
    have hP_fin : HasProd (fun v : Place K =>
        if v ∈ S_dual then c_loc v * (d_loc v : ℂ) ^ z else 1)
        (∏ v ∈ S_dual, c_loc v * (d_loc v : ℂ) ^ z) := by
      have heq_p : (∏ v ∈ S_dual, if v ∈ S_dual then c_loc v * (d_loc v : ℂ) ^ z else 1) =
          ∏ v ∈ S_dual, c_loc v * (d_loc v : ℂ) ^ z :=
        Finset.prod_congr rfl fun v hv => ite_eq_left hv
      rw [← heq_p]
      exact hasProd_prod_of_ne_finset_one fun v hv => ite_eq_right hv
    have hP_comb := hP_fin.mul hP2
    have hfun_eq : (fun v : Place K =>
        (if v ∈ S_dual then c_loc v * (d_loc v : ℂ) ^ z else 1) *
          ψ⁻¹.localZeta v (ψ⁻¹.standard v) z) =
        (fun v : Place K => ψ⁻¹.localZeta v (Thesis.hat ψ.standard v) z) := by
      funext v
      rw [hloc_eq v hz0]
      by_cases hv : v ∈ S_dual
      · rw [ite_eq_left hv]
      · obtain ⟨hc1, hd1⟩ := htriv_loc v (hS_dual v hv)
        rw [ite_eq_right hv, hc1, hd1, Complex.ofReal_one, Complex.one_cpow, mul_one]
    rw [hfun_eq] at hP_comb
    rw [hP1.unique hP_comb, hmon_prod z]
  have hFE_compl : ∀ {s : ℂ}, s ≠ 0 → s ≠ 1 →
      Thesis.Z ψ.standard ψ s =
        W * (Q_tot : ℂ) ^ ((1 / 2 : ℂ) - s) * Thesis.Z ψ⁻¹.standard ψ⁻¹ (1 - s) := by
    have hLHS_ana : AnalyticOnNhd ℂ (Thesis.Z ψ.standard ψ) U :=
      fun s hs => ψ.test_standard.Z_analytic ψ s (fun _ => ⟨hs.1, hs.2⟩)
    have hRHS_ana : AnalyticOnNhd ℂ
        (fun s => W * (Q_tot : ℂ) ^ ((1 / 2 : ℂ) - s) * Thesis.Z ψ⁻¹.standard ψ⁻¹ (1 - s)) U := by
      intro s hs
      have h1s_0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.symm
      have h1s_1 : 1 - s ≠ 1 := by intro h; exact hs.1 (by linear_combination -h)
      have hZ_1s : AnalyticAt ℂ (fun z => Thesis.Z ψ⁻¹.standard ψ⁻¹ (1 - z)) s :=
        (ψ⁻¹.test_standard.Z_analytic ψ⁻¹ (1 - s) (fun _ => ⟨h1s_0, h1s_1⟩)).comp
          (analyticAt_const.sub analyticAt_id)
      have hcpow_ana : AnalyticAt ℂ (fun z => (Q_tot : ℂ) ^ ((1 / 2 : ℂ) - z)) s := by
        have hQ_ne : (Q_tot : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ_pos.ne'
        have heq_exp : (fun z : ℂ => (Q_tot : ℂ) ^ ((1 / 2 : ℂ) - z)) =
            (fun z : ℂ => Complex.exp (Complex.log (Q_tot : ℂ) * ((1 / 2 : ℂ) - z))) := by
          funext z
          exact Complex.cpow_def_of_ne_zero hQ_ne _
        rw [heq_exp]
        exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).cexp
      exact (analyticAt_const.mul hcpow_ana).mul hZ_1s
    have hfreq : ∃ᶠ s in 𝓝[≠] (-1 : ℂ),
        Thesis.Z ψ.standard ψ s =
          W * (Q_tot : ℂ) ^ ((1 / 2 : ℂ) - s) * Thesis.Z ψ⁻¹.standard ψ⁻¹ (1 - s) := by
      apply Filter.Eventually.frequently
      have hlt0 : ∀ᶠ s : ℂ in 𝓝[≠] (-1 : ℂ), s.re < 0 :=
        eventually_nhdsWithin_of_eventually_nhds
          (Complex.continuous_re.continuousAt (Iio_mem_nhds (by simp : (-1 : ℂ).re < 0)))
      filter_upwards [hlt0] with s hs
      have h1s : 1 < (1 - s).re := by simp; linarith
      rw [ψ.test_standard.Z_fe ψ s, hZ_hat_gt1 h1s]
      have : (1 - s) - (1 / 2 : ℂ) = (1 / 2 : ℂ) - s := by ring
      rw [this]
    have hm1_U : (-1 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
    have heqU := hLHS_ana.eqOn_of_preconnected_of_frequently_eq hRHS_ana
      isPreconnected_compl_zero_one hm1_U hfreq
    intro s hs0 hs1
    exact heqU ⟨hs0, hs1⟩
  -- Schwarz conjugation symmetry `conj(Z ψ.standard ψ (conj s)) = Z ψ⁻¹.standard ψ⁻¹ s`
  have hconj_euler : ∀ (w : FinPlace K) (x : ℝ),
      conj (ψ.eulerDen w (x : ℂ)) = ψ⁻¹.eulerDen w (x : ℂ) := by
    intro w x
    by_cases hun : ψ.Unramified w
    · have hun_inv : ψ⁻¹.Unramified w := (hecke_unramified_inv_iff ψ w).mpr hun
      unfold CFT.Hecke.eulerDen
      rw [map_sub, map_one, map_mul]
      congr 1
      have hq_pos : 0 < (w.asIdeal.absNorm : ℝ) := by
        exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w))
      have hq_real : conj ((w.asIdeal.absNorm : ℂ) ^ (-(x : ℂ))) =
          (w.asIdeal.absNorm : ℂ) ^ (-(x : ℂ)) := by
        have : (w.asIdeal.absNorm : ℂ) ^ (-(x : ℂ)) =
            (((w.asIdeal.absNorm : ℝ) ^ (-x) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cpow hq_pos.le]; push_cast; rfl
        rw [this, Complex.conj_ofReal]
      rw [hq_real]
      congr 1
      rw [hun.euler_eq, hun_inv.euler_eq]
      let u_val : ℂ := (ψ.component (Place.fin w) w.uniformizer : ℂ)
      have hnorm1 : ‖u_val‖ = 1 := CFT.Hecke.norm_coe_component _ _ _
      have hu_ne : u_val ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
      have hinv_eq : (ψ⁻¹.component (Place.fin w) w.uniformizer : ℂ) = u_val⁻¹ := by
        dsimp [u_val]
        change (((ψ.component (Place.fin w) w.uniformizer)⁻¹ : qbar) : ℂ) = _
        exact map_inv₀ qbar.val.toRingHom _
      have hconj_mul : conj u_val * u_val = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
          Complex.ofReal_one]
      rw [hinv_eq]
      exact mul_right_cancel₀ hu_ne (hconj_mul.trans (inv_mul_cancel₀ hu_ne).symm)
    · have hram_inv : ¬ ψ⁻¹.Unramified w := mt (hecke_unramified_inv_iff ψ w).mp hun
      simp [CFT.Hecke.eulerDen, CFT.Hecke.euler, hun, hram_inv]
  have hconj_L_real : ∀ {x : ℝ}, 1 < x →
      conj (ψ.L ∅ (x : ℂ)) = ψ⁻¹.L ∅ (x : ℂ) := by
    intro x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    have h1 := (ψ.L_empty_hasProd hx').map (starRingEnd ℂ) Complex.continuous_conj
    have h2 := ψ⁻¹.L_empty_hasProd hx'
    have hfun : ((starRingEnd ℂ) ∘ fun w : FinPlace K => (ψ.eulerDen w (x : ℂ))⁻¹) =
        (fun w : FinPlace K => (ψ⁻¹.eulerDen w (x : ℂ))⁻¹) := by
      funext w
      change conj ((ψ.eulerDen w (x : ℂ))⁻¹) = _
      rw [map_inv₀, hconj_euler w x]
    rw [hfun] at h1
    exact h1.unique h2
  have hconj_arch_real : ∀ {x : ℝ}, 0 < x →
      conj (heckeArchFactor ψ (x : ℂ)) = heckeArchFactor ψ⁻¹ (x : ℂ) := by
    intro x hx
    rw [(heckeArchFactor_inv ψ).2]
    unfold heckeArchFactor
    rw [map_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold CFT.Hecke.gammaFactor
    have hgammaR_real : ∀ k : ℕ, conj (Complex.Gammaℝ ((x : ℂ) + (k : ℂ))) =
        Complex.Gammaℝ ((x : ℂ) + (k : ℂ)) := by
      intro k
      rw [Complex.Gammaℝ_def]
      have hpi : ((Real.pi : ℂ) ^ (-((x : ℂ) + (k : ℂ)) / 2)) =
          (((Real.pi ^ (-(x + (k : ℝ)) / 2) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; congr 1
      have hG : Complex.Gamma (((x : ℂ) + (k : ℂ)) / 2) =
          ((Real.Gamma ((x + (k : ℝ)) / 2) : ℝ) : ℂ) := by
        have : ((x : ℂ) + (k : ℂ)) / 2 = (((x + (k : ℝ)) / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.Gamma_ofReal]
      rw [hpi, hG, ← Complex.ofReal_mul, Complex.conj_ofReal]
    split
    · exact hgammaR_real (ψ.parityBit w)
    · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, map_mul, map_mul, Complex.conj_ofReal]
      have h0 := hgammaR_real 0
      have h1 := hgammaR_real 1
      simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
      rw [h0, h1]
  let g_schwarz : ℂ → ℂ := fun s => conj (Thesis.Z ψ.standard ψ (conj s))
  have hU_conj : ∀ s ∈ U, conj s ∈ U := fun s hs =>
    ⟨fun h0 => hs.1 (by simpa using congrArg conj h0),
      fun h1 => hs.2 (by simpa using congrArg conj h1)⟩
  have hg_ana : AnalyticOnNhd ℂ g_schwarz U :=
    analyticOnNhd_conj_conj hU_open hU_conj
      (fun s hs => ψ.test_standard.Z_analytic ψ s (fun _ => ⟨hs.1, hs.2⟩))
  have hZinv_ana : AnalyticOnNhd ℂ (Thesis.Z ψ⁻¹.standard ψ⁻¹) U :=
    fun s hs => ψ⁻¹.test_standard.Z_analytic ψ⁻¹ s (fun _ => ⟨hs.1, hs.2⟩)
  have hg_freq : ∃ᶠ s in 𝓝[≠] (2 : ℂ), g_schwarz s = Thesis.Z ψ⁻¹.standard ψ⁻¹ s := by
    let seq : ℕ → ℂ := fun n => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_ ?_
      · have hreal : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hc : Tendsto (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))
            atTop (𝓝 ((2 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
        simpa [seq] using hc
      · refine Eventually.of_forall fun n => ?_
        change seq n ≠ 2
        intro heq
        have hre := congrArg Complex.re heq
        have hre_val : (seq n).re = 2 + 1 / ((n : ℝ) + 1) := by dsimp [seq]
        rw [hre_val, show (2 : ℂ).re = 2 by norm_num] at hre
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently ((Filter.Frequently.of_forall fun n => by
      let x : ℝ := 2 + 1 / ((n : ℝ) + 1)
      have hx_gt2 : 2 < x := by
        dsimp [x]; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      change g_schwarz (x : ℂ) = Thesis.Z ψ⁻¹.standard ψ⁻¹ (x : ℂ)
      dsimp [g_schwarz]
      rw [Complex.conj_ofReal]
      have hx_re : 0 < (x : ℂ).re := by simp; linarith
      have hx_ne1 : (x : ℂ) ≠ 1 := by
        intro h1; have := congrArg Complex.re h1; simp at this; linarith
      rw [hZ_eq_L_all ψ hx_re (fun _ => hx_ne1), hZ_eq_L_all ψ⁻¹ hx_re (fun _ => hx_ne1),
        map_mul, hconj_arch_real (by linarith), hconj_L_real (by linarith)]))
  have hg_eq : EqOn g_schwarz (Thesis.Z ψ⁻¹.standard ψ⁻¹) U :=
    hg_ana.eqOn_of_preconnected_of_frequently_eq hZinv_ana
      isPreconnected_compl_zero_one (by simp [U] : (2 : ℂ) ∈ U) hg_freq
  have hex_t₀ : ∃ t₀ : ℝ, Thesis.Z ψ.standard ψ ((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hfreq0 : ∃ᶠ s in 𝓝[≠] (1 / 2 : ℂ), Thesis.Z ψ.standard ψ s = 0 := by
      let seq : ℕ → ℂ := fun n => (1 / 2 : ℂ) + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * Complex.I
      have htend : Tendsto seq atTop (𝓝[≠] (1 / 2 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_ ?_
        · have h0 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * Complex.I)
              atTop (𝓝 0) := by
            have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            simpa using hr.mul tendsto_const_nhds
          simpa [seq] using tendsto_const_nhds.add h0
        · refine Eventually.of_forall fun n => ?_
          change seq n ≠ 1 / 2
          intro heq
          have him := congrArg Complex.im heq
          have him_val : (seq n).im = ((1 / ((n : ℝ) + 1) : ℝ)) := by
            change (1 / 2 : ℂ).im + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im = _
            rw [show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
          rw [him_val, show (1 / 2 : ℂ).im = 0 by norm_num] at him
          have hpos : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
          linarith
      exact htend.frequently (Filter.Frequently.of_forall fun n => hall0 (1 / ((n : ℝ) + 1)))
    have hhalf_U : (1 / 2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
    have hZ_zero := (show AnalyticOnNhd ℂ (Thesis.Z ψ.standard ψ) U from
      fun s hs => ψ.test_standard.Z_analytic ψ s (fun _ => ⟨hs.1, hs.2⟩)).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_compl_zero_one hhalf_U hfreq0
    have hZ2_zero : Thesis.Z ψ.standard ψ 2 = 0 := hZ_zero (by simp [U] : (2 : ℂ) ∈ U)
    rw [hZ_eq_L_all ψ (by norm_num) (fun _ => by norm_num)] at hZ2_zero
    exact mul_ne_zero (heckeArchFactor_ne_zero ψ (by norm_num))
      (ψ.L_ne_zero ∅ (by norm_num)) hZ2_zero
  obtain ⟨t₀, ht₀⟩ := hex_t₀
  let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I
  have hs₀_0 : s₀ ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; dsimp [s₀] at this; simp at this
  have hs₀_1 : s₀ ≠ 1 := by
    intro h1; have := congrArg Complex.re h1; dsimp [s₀] at this; simp at this
  have h1s₀_conj : 1 - s₀ = conj s₀ := by
    dsimp [s₀]
    apply Complex.ext
    · simp; ring
    · simp
  have h1s₀_U : 1 - s₀ ∈ U :=
    ⟨sub_ne_zero.mpr hs₀_1.symm, fun h => hs₀_0 (by linear_combination -h)⟩
  have hZ_conj_s₀ : Thesis.Z ψ⁻¹.standard ψ⁻¹ (1 - s₀) = conj (Thesis.Z ψ.standard ψ s₀) := by
    have h1 := (hg_eq h1s₀_U).symm
    dsimp [g_schwarz] at h1
    rw [show conj (1 - s₀) = s₀ by rw [h1s₀_conj, starRingEnd_self_apply]] at h1
    exact h1
  have hfe_s₀ := hFE_compl hs₀_0 hs₀_1
  rw [hZ_conj_s₀] at hfe_s₀
  have hQ_norm1 : ‖(Q_tot : ℂ) ^ ((1 / 2 : ℂ) - s₀)‖ = 1 := by
    have hexp : (1 / 2 : ℂ) - s₀ = -(t₀ : ℂ) * Complex.I := by dsimp [s₀]; ring
    rw [hexp, Complex.norm_cpow_eq_rpow_re_of_pos hQ_pos]
    have hre0 : (-(t₀ : ℂ) * Complex.I).re = 0 := by simp
    rw [hre0, Real.rpow_zero]
  have hW_norm1 : ‖W‖ = 1 := by
    have hnorm_eq := congrArg Norm.norm hfe_s₀
    rw [norm_mul, norm_mul, hQ_norm1, mul_one, RCLike.norm_conj] at hnorm_eq
    have hpos_Z : ‖Thesis.Z ψ.standard ψ s₀‖ ≠ 0 := norm_ne_zero_iff.mpr ht₀
    exact mul_right_cancel₀ hpos_Z (hnorm_eq.symm.trans (one_mul _).symm)
  exact ⟨W, Q_tot, hW_norm1, hQ_pos, hZ_eq_L_all ψ, hFE_compl,
    fun {s} hs0 hs1 => hg_eq ⟨hs0, hs1⟩⟩

/-- Bad-place critical-line coefficient `u_ψ(v) = conj(ψ.euler v) * |v|^{-1/2}` (automatically
zero when `ψ` is ramified at `v`, since `ψ.euler v = 0` then). -/
def heckeBadCoeff {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (v : FinPlace K) : ℂ :=
  conj (ψ.euler v : ℂ) * (((v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

lemma norm_heckeBadCoeff_lt_one {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (v : FinPlace K) :
    ‖heckeBadCoeff ψ v‖ < 1 := by
  unfold heckeBadCoeff
  by_cases hun : ψ.Unramified v
  · rw [norm_mul, RCLike.norm_conj, Complex.norm_real]
    have h1 : ‖(ψ.euler v : ℂ)‖ = 1 := by
      rw [hun.euler_eq]
      exact CFT.Hecke.norm_coe_component _ _ _
    have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hq_pos : 0 < (v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans hq1) _
    rw [h1, one_mul, Real.norm_of_nonneg hq_pos.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num)
  · simp [CFT.Hecke.euler, hun]

lemma eulerDen_criticalLine_eq_heckeBadCoeff {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (v : FinPlace K) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ψ.eulerDen v s =
      1 - conj (heckeBadCoeff ψ v) *
        Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I) ∧
    conj (ψ.eulerDen v s) =
      1 - heckeBadCoeff ψ v *
        Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I) := by
  intro s
  have hfirst : ψ.eulerDen v s =
      1 - conj (heckeBadCoeff ψ v) *
        Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I) := by
    unfold CFT.Hecke.eulerDen heckeBadCoeff
    by_cases hun : ψ.Unramified v
    · rw [map_mul, starRingEnd_self_apply, Complex.conj_ofReal, mul_assoc]
      congr 2
      have hq_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
        exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
      have habs_log : Real.log (v.asIdeal.absNorm : ℝ) =
          (v.f : ℝ) * Real.log (v.resPrime.val : ℝ) := by
        rw [v.absNorm_eq, Nat.cast_pow, Real.log_pow]
      rw [← Complex.ofReal_natCast (Ideal.absNorm v.asIdeal),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
        ← Complex.ofReal_log hq_pos.le,
        Real.rpow_def_of_pos hq_pos, Complex.ofReal_exp, ← Complex.exp_add, habs_log]
      congr 1
      dsimp [s]
      push_cast
      ring
    · simp [CFT.Hecke.euler, hun]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, map_sub, map_one, map_mul, starRingEnd_self_apply, ← Complex.exp_conj]
  congr 3
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Unconditional critical-line functional equation for any finite-order Hecke `L`-function
`ψ.L S` over an arbitrary number field `K` (`s = 1/2 + i t`, valid identically for all `t ∈ ℝ`). -/
theorem hecke_L_criticalLine_fe
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) :
    letI : Thesis.LTheory := Thesis.assemblyStepLTheory
    ∃ (W : ℂ) (b : ℝ), ‖W‖ = 1 ∧
      ∀ t : ℝ,
        let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
        heckeArchFactor ψ s * ψ.L S s *
          (∏ v ∈ S, (1 - heckeBadCoeff ψ v *
            Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) =
        W * Complex.exp (↑(b * t) * Complex.I) *
          heckeArchFactor ψ (1 - s) * conj (ψ.L S s) *
          (∏ v ∈ S, (1 - conj (heckeBadCoeff ψ v) *
            Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) := by
  let : Thesis.LTheory := Thesis.assemblyStepLTheory
  obtain ⟨W, Q, hW, hQ, hZ_eq_L, hFE, hSchwarz⟩ := hecke_Z_standard_completed_fe ψ
  obtain ⟨_, _, _, _, hZinv_eq_L, _, _⟩ := hecke_Z_standard_completed_fe ψ⁻¹
  refine ⟨W, -Real.log Q, hW, fun t => ?_⟩
  intro s
  have hs_re : 0 < s.re := by dsimp [s]; simp
  have h1s_re : 0 < (1 - s).re := by dsimp [s]; simp; norm_num
  have hs_0 : s ≠ 0 := by intro h0; have := congrArg Complex.re h0; dsimp [s] at this; simp at this
  have hs_1 : s ≠ 1 := by intro h1; have := congrArg Complex.re h1; dsimp [s] at this; simp at this
  have h1s_0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs_1.symm
  have h1s_1 : 1 - s ≠ 1 := by intro h; exact hs_0 (by linear_combination -h)
  have h1s_conj : 1 - s = conj s := by
    dsimp [s]; apply Complex.ext
    · simp; ring
    · simp
  -- Relate `Z ψ⁻¹.standard ψ⁻¹ (1 - s)` to `heckeArchFactor ψ (1 - s) * conj (ψ.L ∅ s)`
  have hconj_arch : conj (heckeArchFactor ψ s) = heckeArchFactor ψ (1 - s) := by
    rw [h1s_conj]
    unfold heckeArchFactor
    rw [map_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold CFT.Hecke.gammaFactor
    have hGR_conj : ∀ k : ℕ, conj (Complex.Gammaℝ (s + (k : ℂ))) =
        Complex.Gammaℝ (conj s + (k : ℂ)) := by
      intro k
      rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
      have hpi_c : conj ((Real.pi : ℂ) ^ (-(s + (k : ℂ)) / 2)) =
          (Real.pi : ℂ) ^ (-(conj s + (k : ℂ)) / 2) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
          ← Complex.ofReal_log Real.pi_pos.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
        congr 2
        rw [map_div₀, map_neg, map_add, Complex.conj_natCast, Complex.conj_ofNat]
      rw [hpi_c]
      congr 2
      rw [map_div₀, map_add, Complex.conj_natCast, Complex.conj_ofNat]
    split
    · exact hGR_conj (ψ.parityBit w)
    · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, ← Complex.Gammaℝ_mul_Gammaℝ_add_one,
        map_mul, map_mul, Complex.conj_ofReal]
      have h0 := hGR_conj 0
      have h1 := hGR_conj 1
      simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
      rw [h0, h1]
  have hZ_lhs : Thesis.Z ψ.standard ψ s = heckeArchFactor ψ s * ψ.L ∅ s :=
    hZ_eq_L hs_re (fun _ => hs_1)
  have hZ_rhs : Thesis.Z ψ⁻¹.standard ψ⁻¹ (1 - s) =
      heckeArchFactor ψ (1 - s) * conj (ψ.L ∅ s) := by
    have h1 := (hSchwarz h1s_0 h1s_1).symm
    rw [show conj (1 - s) = s by rw [h1s_conj, starRingEnd_self_apply]] at h1
    rw [h1, hZ_lhs, map_mul, hconj_arch]
  have hQ_exp : (Q : ℂ) ^ ((1 / 2 : ℂ) - s) =
      Complex.exp (↑((-Real.log Q) * t) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hQ.ne'),
      ← Complex.ofReal_log hQ.le]
    congr 1
    dsimp [s]; push_cast; ring
  have hfe_t := hFE hs_0 hs_1
  rw [hZ_lhs, hZ_rhs, hQ_exp] at hfe_t
  -- Multiply by `∏ v ∈ S, ψ.eulerDen v s * conj (ψ.eulerDen v s)` and use `ψ.L_excision S s`
  have hexc : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s := ψ.L_excision S s
  have hprod_pos : (∏ v ∈ S, (1 - conj (heckeBadCoeff ψ v) *
      Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) =
      ∏ v ∈ S, ψ.eulerDen v s :=
    Finset.prod_congr rfl fun v _ => (eulerDen_criticalLine_eq_heckeBadCoeff ψ v t).1.symm
  have hprod_neg : (∏ v ∈ S, (1 - heckeBadCoeff ψ v *
      Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) =
      ∏ v ∈ S, conj (ψ.eulerDen v s) :=
    Finset.prod_congr rfl fun v _ => (eulerDen_criticalLine_eq_heckeBadCoeff ψ v t).2.symm
  rw [hprod_pos, hprod_neg, hexc, map_mul, map_prod]
  calc heckeArchFactor ψ s * (ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s) *
        ∏ x ∈ S, conj (ψ.eulerDen x s)
      = (heckeArchFactor ψ s * ψ.L ∅ s) *
          ((∏ v ∈ S, ψ.eulerDen v s) * ∏ x ∈ S, conj (ψ.eulerDen x s)) := by ring
    _ = (W * Complex.exp (↑(-Real.log Q * t) * Complex.I) *
          (heckeArchFactor ψ (1 - s) * conj (ψ.L ∅ s))) *
          ((∏ v ∈ S, ψ.eulerDen v s) * ∏ x ∈ S, conj (ψ.eulerDen x s)) := by rw [hfe_t]
    _ = W * Complex.exp (↑(-Real.log Q * t) * Complex.I) * heckeArchFactor ψ (1 - s) *
          (conj (ψ.L ∅ s) * ∏ x ∈ S, conj (ψ.eulerDen x s)) *
          ∏ v ∈ S, ψ.eulerDen v s := by ring

end HeckeCompletedFunctionalEquation

/-! ## Part II: Critical-Line Countable Isolation, Schwarz Reflection, and Bad-Place Inversion -/

section CriticalLineSchwarzAndBadPlaces

/-- Any subset of `ℝ` whose points are all isolated in the subset is countable (by injecting into
rational isolating intervals `ℚ × ℚ`). -/
theorem countable_of_locally_isolated_real {Z : Set ℝ}
    (hiso : ∀ t ∈ Z, ∀ᶠ t' in 𝓝[≠] t, t' ∉ Z) :
    Z.Countable := by
  have hex_rat : ∀ x : Z, ∃ p : ℚ × ℚ,
      (p.1 : ℝ) < x.val ∧ x.val < (p.2 : ℝ) ∧
      ∀ y : Z, (p.1 : ℝ) < y.val → y.val < (p.2 : ℝ) → y = x := by
    intro ⟨t, ht⟩
    have hnhds := eventually_nhdsWithin_iff.mp (hiso t ht)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨ε, hε, hball⟩ := hnhds
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self t hε)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    refine ⟨(q₁, q₂), hq₁_hi, hq₂_lo, fun ⟨t', ht'⟩ h1 h2 => Subtype.ext ?_⟩
    by_contra hne
    have hdist : dist t' t < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact hball hdist hne ht'
  classical
  choose f hf using hex_rat
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨hx1, hx2, _⟩ := hf x
    obtain ⟨_, _, hy_uniq⟩ := hf y
    rw [hxy] at hx1 hx2
    exact hy_uniq x hx1 hx2
  have : Countable Z := hinj.countable
  exact Set.to_countable Z

/-- If `F : ℂ → ℂ` is meromorphic on a preconnected open neighborhood `Ω` of the critical line
`Re(s) = 1/2` and has finite meromorphic order at some `s₀ ∈ Ω` (for example `AnalyticAt ℂ F s₀`
and `F s₀ ≠ 0`), then `F(1/2 + i t) ≠ 0` for Lebesgue-a.e. `t ∈ ℝ` (in fact outside a countable
set). -/
theorem ae_meromorphicOn_criticalLine_ne_zero
    {Ω : Set ℂ} (hΩ_conn : IsPreconnected Ω)
    (hline : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ∈ Ω)
    {F : ℂ → ℂ} (hF_mero : MeromorphicOn F Ω)
    {s₀ : ℂ} (hs₀ : s₀ ∈ Ω) (hord_ne_top : meromorphicOrderAt F s₀ ≠ ⊤) :
    ∀ᵐ (t : ℝ) ∂volume, F ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  let Z : Set ℝ := {t : ℝ | F ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0}
  have hZ_cnt : Z.Countable := by
    refine countable_of_locally_isolated_real fun t ht => ?_
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    have hs : s ∈ Ω := hline t
    have hne_top : meromorphicOrderAt F s ≠ ⊤ :=
      hF_mero.meromorphicOrderAt_ne_top_of_isPreconnected hΩ_conn hs₀ hs hord_ne_top
    have hev := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hF_mero s hs)).mp hne_top
    have hcont : Continuous (fun t' : ℝ => (1 / 2 : ℂ) + (t' : ℂ) * Complex.I) := by fun_prop
    have htend : Tendsto (fun t' : ℝ => (1 / 2 : ℂ) + (t' : ℂ) * Complex.I)
        (𝓝[≠] t) (𝓝[≠] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t' ht'
      change (1 / 2 : ℂ) + (t' : ℂ) * Complex.I ≠ s
      intro heq
      have him := congrArg Complex.im heq
      have him_eq : t' = t := by
        have h1 : ((1 / 2 : ℂ) + (t' : ℂ) * Complex.I).im = t' := by
          change (1 / 2 : ℂ).im + ((t' : ℂ) * Complex.I).im = t'
          rw [show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]
          simp
        have h2 : s.im = t := by
          change (1 / 2 : ℂ).im + ((t : ℂ) * Complex.I).im = t
          rw [show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]
          simp
        rw [h1, h2] at him
        exact him
      exact ht' him_eq
    exact htend.eventually hev
  rw [ae_iff]
  have hset : {a : ℝ | ¬ F ((1 / 2 : ℂ) + (a : ℂ) * Complex.I) ≠ 0} = Z := by
    ext a; simp [Z]
  rw [hset]
  exact hZ_cnt.measure_zero volume

/-- Unconditional discharge of `hae_nz` whenever `0 < f` and `q : Nat.Primes`:
`1 - u * exp(i f (log q) t) ≠ 0` for Lebesgue-a.e. `t ∈ ℝ` (for arbitrary `u ∈ ℂ`). -/
theorem ae_one_sub_unit_mul_cexp_ne_zero
    (q : Nat.Primes) {f : ℕ} (hf : 0 < f) (u : ℂ) :
    ∀ᵐ (t : ℝ) ∂volume,
      1 - u * Complex.exp (↑((f : ℝ) * Real.log (q.val : ℝ) * t) * Complex.I) ≠ 0 := by
  let ω : ℝ := (f : ℝ) * Real.log (q.val : ℝ)
  have hq1 : (1 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.mpr hf) (Real.log_pos hq1)
  let F : ℂ → ℂ := fun s => 1 - u * Complex.exp ((ω : ℂ) * (s - (1 / 2 : ℂ)))
  have hF_ana : AnalyticOnNhd ℂ F univ := fun s _ =>
    analyticAt_const.sub (analyticAt_const.mul
      ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp))
  -- Choose real `s₀ = 1/2 - R` with `R > 0` large enough that `‖u‖ * exp(-ω * R) < 1`
  let R : ℝ := (Real.log (‖u‖ + 2)) / ω
  have h1_lt : (1 : ℝ) < ‖u‖ + 2 := by linarith [norm_nonneg u]
  have hR_pos : 0 < R := div_pos (Real.log_pos h1_lt) hω_pos
  let s₀ : ℂ := (((1 / 2 : ℝ) - R : ℝ) : ℂ)
  have hFs₀ : F s₀ ≠ 0 := by
    intro h0
    have heq : u * Complex.exp ((ω : ℂ) * (s₀ - (1 / 2 : ℂ))) = 1 :=
      (sub_eq_zero.mp h0).symm
    have hnorm := congrArg Norm.norm heq
    rw [norm_mul, Complex.norm_exp, norm_one] at hnorm
    have hre : ((ω : ℂ) * (s₀ - (1 / 2 : ℂ))).re = -Real.log (‖u‖ + 2) := by
      dsimp [s₀, R]
      have : ((((1 / 2 : ℝ) - Real.log (‖u‖ + 2) / ω : ℝ) : ℂ) - (1 / 2 : ℂ)) =
          ((-(Real.log (‖u‖ + 2) / ω) : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp [hω_pos.ne']
    rw [hre, Real.exp_neg, Real.exp_log (by positivity)] at hnorm
    have hlt1 : ‖u‖ * (‖u‖ + 2)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity), one_mul]
      linarith
    linarith
  have hord : meromorphicOrderAt F s₀ ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hF_ana s₀ (mem_univ s₀)).meromorphicAt]
    exact eventually_nhdsWithin_of_eventually_nhds
      (((hF_ana s₀ (mem_univ s₀)).continuousAt.ne_iff_eventually_ne continuousAt_const).mp hFs₀)
  have hae := ae_meromorphicOn_criticalLine_ne_zero isPreconnected_univ
    (fun t => mem_univ _) hF_ana.meromorphicOn (mem_univ s₀) hord
  filter_upwards [hae] with t ht
  have hFt : F ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      1 - u * Complex.exp (↑((f : ℝ) * Real.log (q.val : ℝ) * t) * Complex.I) := by
    dsimp [F, ω]
    congr 3
    push_cast; ring
  rwa [← hFt]

/-- Schwarz reflection `s ↦ conj (f (conj s))` preserves `MeromorphicNFAt`. -/
theorem meromorphicNFAt_conj_conj {f : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicNFAt f (conj x)) :
    MeromorphicNFAt (fun z => conj (f (conj z))) x := by
  have hcont_conj : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  rcases hf with h0 | ⟨n, g, hg_ana, hg_ne, hfg⟩
  · left
    have hev : ∀ᶠ z in 𝓝 x, f (conj z) = 0 := hcont_conj.continuousAt.eventually h0
    filter_upwards [hev] with z hz
    change conj (f (conj z)) = 0
    rw [hz, map_zero]
  · right
    let g' : ℂ → ℂ := fun z => conj (g (conj z))
    have hg'_ana : AnalyticAt ℂ g' x := by
      obtain ⟨r, hr_pos, hr_ana⟩ := hg_ana.exists_ball_analyticOnNhd
      have hopen : IsOpen (Metric.ball x r) := Metric.isOpen_ball
      have hdiff : DifferentiableOn ℂ g' (Metric.ball x r) := by
        intro w hw
        have hcw : conj w ∈ Metric.ball (conj x) r := by
          rw [Metric.mem_ball, Complex.dist_eq, ← map_sub, RCLike.norm_conj]
          simpa [Metric.mem_ball, Complex.dist_eq] using hw
        have hd := ((hr_ana (conj w) hcw).differentiableAt).conj_conj
        rw [starRingEnd_self_apply] at hd
        exact (show DifferentiableAt ℂ g' w from hd).differentiableWithinAt
      exact (hdiff.analyticOnNhd hopen) x (Metric.mem_ball_self hr_pos)
    have hg'_ne : g' x ≠ 0 := by
      dsimp [g']
      intro h0
      exact hg_ne (by simpa using congrArg conj h0)
    refine ⟨n, g', hg'_ana, hg'_ne, ?_⟩
    have hev := hcont_conj.continuousAt.eventually hfg
    filter_upwards [hev] with z hz
    change conj (f (conj z)) = (z - x) ^ n * g' z
    change f (conj z) = (conj z - conj x) ^ n * g (conj z) at hz
    rw [hz, map_mul, map_zpow₀, map_sub, starRingEnd_self_apply, starRingEnd_self_apply]

/-- Uniqueness / Schwarz reflection for `MeromorphicNFOn` functions on a preconnected open
conjugation-invariant domain `Ω` that take real values along `(σ₁, ∞)`. -/
theorem meromorphicNFOn_conj_eq_of_real_on_ray
    {c σ₁ : ℝ} (hc_le : c ≤ σ₁)
    {U : ℂ → ℂ}
    (hU_mero : MeromorphicNFOn U {s : ℂ | c < s.re})
    (hU_real : ∀ x : ℝ, σ₁ < x → conj (U (x : ℂ)) = U (x : ℂ)) :
    (∀ s : ℂ, c < s.re → U (conj s) = conj (U s)) ∧
    (c < 1 / 2 → ∀ t : ℝ,
      U (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        conj (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
  let Ω := {s : ℂ | c < s.re}
  have hΩ_conn : IsPreconnected Ω :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear c).isPreconnected
  let U_conj : ℂ → ℂ := fun s => conj (U (conj s))
  have hUc_mero : MeromorphicNFOn U_conj Ω := fun s hs =>
    meromorphicNFAt_conj_conj (hU_mero (show conj s ∈ Ω by
      change c < s.re at hs; change c < (conj s).re; simpa using hs))
  let D : ℂ → ℂ := U - U_conj
  have hD_mero : MeromorphicOn D Ω := hU_mero.meromorphicOn.sub hUc_mero.meromorphicOn
  -- Show `meromorphicOrderAt D (σ₁ + 1) = ⊤` via real ray accumulation
  let x₀ : ℝ := σ₁ + 1
  have hx₀_Ω : (x₀ : ℂ) ∈ Ω := by
    change c < (x₀ : ℂ).re
    rw [Complex.ofReal_re]
    dsimp [x₀]; linarith
  have hord_x₀ : meromorphicOrderAt D (x₀ : ℂ) = ⊤ := by
    by_contra hne_top
    have hev_ne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (hD_mero (x₀ : ℂ) hx₀_Ω)).mp hne_top
    let seq : ℕ → ℂ := fun n => (((x₀ + 1 / ((n : ℝ) + 1) : ℝ)) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (x₀ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_ ?_
      · have hreal : Tendsto (fun n : ℕ => x₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 x₀) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hc : Tendsto (fun n : ℕ => (((x₀ + 1 / ((n : ℝ) + 1) : ℝ)) : ℂ))
            atTop (𝓝 (x₀ : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
        simpa [seq] using hc
      · refine Eventually.of_forall fun n => ?_
        change seq n ≠ (x₀ : ℂ)
        intro heq
        have hre := congrArg Complex.re heq
        have hre_val : (seq n).re = x₀ + 1 / ((n : ℝ) + 1) := by dsimp [seq]
        rw [hre_val, Complex.ofReal_re] at hre
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hfreq0 : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), D z = 0 :=
      htend.frequently (Filter.Frequently.of_forall fun n => by
        let x : ℝ := x₀ + 1 / ((n : ℝ) + 1)
        have hx_gt : σ₁ < x := by
          dsimp [x, x₀]; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        change U (x : ℂ) - conj (U (conj (x : ℂ))) = 0
        rw [Complex.conj_ofReal, hU_real x hx_gt, sub_self])
    exact hfreq0 (by simpa [not_not] using hev_ne)
  have hall_eq : ∀ s : ℂ, c < s.re → U (conj s) = conj (U s) := by
    intro s hs
    have hcs_Ω : conj s ∈ Ω := by change c < (conj s).re; simpa using hs
    have hord_cs : meromorphicOrderAt D (conj s) = ⊤ :=
      hD_mero.meromorphicOrderAt_eq_top_of_isPreconnected hΩ_conn hx₀_Ω hcs_Ω hord_x₀
    have hev_zero : D =ᶠ[𝓝[≠] (conj s)] 0 := meromorphicOrderAt_eq_top_iff.mp hord_cs
    have hev_eq : U =ᶠ[𝓝[≠] (conj s)] U_conj := by
      filter_upwards [hev_zero] with z hz
      exact sub_eq_zero.mp hz
    have hnhds_eq : U =ᶠ[𝓝 (conj s)] U_conj :=
      (MeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        (hU_mero hcs_Ω) (hUc_mero hcs_Ω)).mp hev_eq
    have hpt := hnhds_eq.eq_of_nhds
    dsimp [U_conj] at hpt
    rw [starRingEnd_self_apply] at hpt
    exact hpt
  refine ⟨hall_eq, fun hc_half t => ?_⟩
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : c < s.re := by
    have : s.re = 1 / 2 := by dsimp [s]; simp
    linarith
  have h1s : 1 - s = conj s := by
    dsimp [s]; apply Complex.ext
    · simp; ring
    · simp
  rw [h1s]
  exact hall_eq s hs_re

/-- Exact algebraic inversion identity for bad-place critical-line linear Euler factors:
when `u ≠ 0` and `z ≠ 0`, the reciprocal critical-line factor `(1 - u z) / (1 - conj u · z⁻¹)`
rewrites as `(u / conj u) · z^2 · (1 - conj w · z⁻¹) / (1 - w z)` with `w = (conj u)⁻¹` and
`‖u / conj u‖ = 1`. -/
theorem badPlace_reciprocal_linear_factor_eq
    {u z : ℂ} (hu : u ≠ 0) (hz : z ≠ 0) :
    let w : ℂ := (conj u)⁻¹
    ‖u / conj u‖ = 1 ∧
      (1 - u * z) / (1 - conj u * z⁻¹) =
        (u / conj u) * z ^ 2 * ((1 - conj w * z⁻¹) / (1 - w * z)) := by
  intro w
  have hcu : conj u ≠ 0 := by
    intro h0; exact hu (by simpa using congrArg conj h0)
  have hnorm : ‖u / conj u‖ = 1 := by
    rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr hu)]
  refine ⟨hnorm, ?_⟩
  have hcw : conj w = u⁻¹ := by
    dsimp [w]; rw [map_inv₀, starRingEnd_self_apply]
  rw [hcw]
  dsimp [w]
  by_cases hden : 1 - conj u * z⁻¹ = 0
  · have hden2 : 1 - (conj u)⁻¹ * z = 0 := by
      have h1 : conj u * z⁻¹ = 1 := (sub_eq_zero.mp hden).symm
      have h2 : z = conj u := by
        calc z = 1 * z := (one_mul z).symm
          _ = (conj u * z⁻¹) * z := by rw [← h1]
          _ = conj u := by rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
      rw [h2, inv_mul_cancel₀ hcu, sub_self]
    rw [hden, hden2, div_zero, div_zero, mul_zero]
  · have hden2 : 1 - (conj u)⁻¹ * z ≠ 0 := by
      intro h0
      apply hden
      have h1 : (conj u)⁻¹ * z = 1 := (sub_eq_zero.mp h0).symm
      have h2 : z = conj u := by
        calc z = conj u * ((conj u)⁻¹ * z) := by
              rw [← mul_assoc, mul_inv_cancel₀ hcu, one_mul]
          _ = conj u := by rw [h1, mul_one]
      rw [h2, mul_inv_cancel₀ hcu, sub_self]
    rw [div_eq_iff hden]
    have hpoly : (1 - u * z) * (1 - (conj u)⁻¹ * z) =
        (u / conj u) * z ^ 2 * (1 - u⁻¹ * z⁻¹) * (1 - conj u * z⁻¹) := by
      field_simp [hu, hcu, hz]
      ring
    calc 1 - u * z
        = ((1 - u * z) * (1 - (conj u)⁻¹ * z)) / (1 - (conj u)⁻¹ * z) := by
          rw [mul_div_cancel_right₀ _ hden2]
      _ = ((u / conj u) * z ^ 2 * (1 - u⁻¹ * z⁻¹) * (1 - conj u * z⁻¹)) /
            (1 - (conj u)⁻¹ * z) := by rw [hpoly]
      _ = (u / conj u) * z ^ 2 * ((1 - u⁻¹ * z⁻¹) / (1 - (conj u)⁻¹ * z)) *
            (1 - conj u * z⁻¹) := by ring

end CriticalLineSchwarzAndBadPlaces



/-! ## Part III: General Complex-Shift Archimedean `Gammaℝ` Stirling Ratio and Unconditional Mackey Archimedean & Critical-Line Functional Equation -/

section ArchimedeanComplexShiftAndMackeyFE

/-- Complex conjugation as an involutive multiplicative homomorphism on `ℂˣ`. -/
def conjUnits : ℂˣ →* ℂˣ :=
  Units.map (starRingEnd ℂ).toMonoidHom

@[simp] lemma conjUnits_val (z : ℂˣ) : ((conjUnits z : ℂˣ) : ℂ) = conj (z : ℂ) := rfl

@[simp] lemma conjUnits_conjUnits (z : ℂˣ) : conjUnits (conjUnits z) = z := by
  apply Units.ext
  simp [conjUnits]

private lemma c_log_div_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.log (u / v) = Complex.log u - Complex.log v := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hv0 : v ≠ 0 := by intro h; rw [h] at hv; simp at hv
  have hau : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hu)
  have hav : |v.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hv)
  have hv_npi : v.arg ≠ Real.pi := by linarith [(abs_lt.mp hav).2, Real.pi_pos]
  have harg_inv : (v⁻¹).arg = -v.arg := by
    rw [Complex.arg_inv, ite_eq_right hv_npi]
  rw [div_eq_mul_inv, Complex.log_mul hu0 (inv_ne_zero hv0)]
  · rw [Complex.log_inv v hv_npi, sub_eq_add_neg]
  · rw [harg_inv, Set.mem_Ioc]
    have h1 := abs_lt.mp hau
    have h2 := abs_lt.mp hav
    constructor <;> linarith

/-- Vertical complex Stirling ratio theorem for `Complex.Gamma`:
For any fixed `σ > 0` and any complex shift `a ∈ ℂ`,
`lim_{τ → +∞} Γ(σ + i τ + a) / (Γ(σ + i τ) * (σ + i τ)^a) = 1`. -/
theorem tendsto_gamma_shift_div_cpow_vertical
    {σ : ℝ} (hσ : 0 < σ) (a : ℂ) :
    Tendsto
      (fun τ : ℝ =>
        let w : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
        Complex.Gamma (w + a) / (Complex.Gamma w * w ^ a))
      atTop (𝓝 (1 : ℂ)) := by
  let τ₀ : ℝ := 2 * (‖a‖ + 2)
  have hτ₀_pos : 4 ≤ τ₀ := by dsimp [τ₀]; linarith [norm_nonneg a]
  let w : ℝ → ℂ := fun τ => (σ : ℂ) + (τ : ℂ) * Complex.I
  let g : ℕ → ℝ → ℂ := fun k τ =>
    a * Complex.log (1 + (w τ + (k : ℂ))⁻¹) -
      Complex.log (1 + a * (w τ + (k : ℂ))⁻¹)
  let B : ℕ → ℝ := fun k => (‖a‖ + ‖a‖ ^ 2) / ((σ + (k : ℝ)) ^ 2 + 1)
  have hB_sum : Summable B := by
    have hpow2 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
      exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr
        (fun k => by norm_cast)
    have hbase : Summable (fun k : ℕ => ((k : ℝ) ^ 2 + 1)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (hpow2.add (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable)
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ↓reduceIte, add_zero]
        exact inv_anti₀ (by positivity) (by linarith)
    have hcomp : Summable (fun k : ℕ => (‖a‖ + ‖a‖ ^ 2) * ((k : ℝ) ^ 2 + 1)⁻¹) :=
      hbase.mul_left _
    refine Summable.of_nonneg_of_le (fun k => by dsimp [B]; positivity) (fun k => ?_) hcomp
    dsimp [B]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hnorm_wk : ∀ (k : ℕ) {τ : ℝ}, τ₀ ≤ τ →
      max τ (Real.sqrt ((σ + (k : ℝ)) ^ 2 + 1)) ≤ ‖w τ + (k : ℂ)‖ := by
    intro k τ hτ
    have hw_eq : w τ + (k : ℂ) = ((σ + (k : ℝ) : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by
      dsimp [w]; push_cast; ring
    have hsq : ‖w τ + (k : ℂ)‖ ^ 2 = (σ + (k : ℝ)) ^ 2 + τ ^ 2 := by
      rw [hw_eq, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have h1 : τ ≤ ‖w τ + (k : ℂ)‖ := by
      have hτ_nn : 0 ≤ τ := by linarith
      nlinarith [norm_nonneg (w τ + (k : ℂ)), sq_nonneg (σ + (k : ℝ))]
    have h2 : Real.sqrt ((σ + (k : ℝ)) ^ 2 + 1) ≤ ‖w τ + (k : ℂ)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [hsq]
      have : 1 ≤ τ ^ 2 := by nlinarith
      linarith
    exact max_le h1 h2
  have hg_bound : ∀ (k : ℕ) {τ : ℝ}, τ₀ ≤ τ → ‖g k τ‖ ≤ B k := by
    intro k τ hτ
    let z : ℂ := (w τ + (k : ℂ))⁻¹
    have hwk_ge : max τ (Real.sqrt ((σ + (k : ℝ)) ^ 2 + 1)) ≤ ‖w τ + (k : ℂ)‖ :=
      hnorm_wk k hτ
    have hwk_τ : τ ≤ ‖w τ + (k : ℂ)‖ := le_trans (le_max_left _ _) hwk_ge
    have hwk_pos : 0 < ‖w τ + (k : ℂ)‖ := by linarith
    have hz_le_half : ‖z‖ ≤ 1 / 2 := by
      dsimp [z]; rw [norm_inv]
      rw [inv_le_iff_one_le_mul₀ hwk_pos]
      linarith
    have haz_le_half : ‖a * z‖ ≤ 1 / 2 := by
      dsimp [z]; rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      rw [div_le_iff₀ hwk_pos]
      have : 2 * ‖a‖ ≤ τ₀ := by dsimp [τ₀]; linarith
      linarith
    have hz_lt1 : ‖z‖ < 1 := by linarith
    have haz_lt1 : ‖a * z‖ < 1 := by linarith
    have heq_g : g k τ =
        a * (Complex.log (1 + z) - z) - (Complex.log (1 + a * z) - a * z) := by
      dsimp [g, z]; ring
    rw [heq_g]
    have hb1 := Complex.norm_log_one_add_sub_self_le hz_lt1
    have hb2 := Complex.norm_log_one_add_sub_self_le haz_lt1
    have hinv1 : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hinv2 : (1 - ‖a * z‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hb1' : ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
      calc ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb1
        _ ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖z‖ ^ 2 := by ring
    have hb2' : ‖Complex.log (1 + a * z) - a * z‖ ≤ ‖a‖ ^ 2 * ‖z‖ ^ 2 := by
      calc ‖Complex.log (1 + a * z) - a * z‖ ≤ ‖a * z‖ ^ 2 * (1 - ‖a * z‖)⁻¹ / 2 := hb2
        _ ≤ ‖a * z‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖a‖ ^ 2 * ‖z‖ ^ 2 := by rw [norm_mul]; ring
    have hz_sq : ‖z‖ ^ 2 ≤ ((σ + (k : ℝ)) ^ 2 + 1)⁻¹ := by
      dsimp [z]; rw [norm_inv, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      have h2 : Real.sqrt ((σ + (k : ℝ)) ^ 2 + 1) ≤ ‖w τ + (k : ℂ)‖ :=
        le_trans (le_max_right _ _) hwk_ge
      have hsq2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h2
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hsq2
    calc ‖a * (Complex.log (1 + z) - z) - (Complex.log (1 + a * z) - a * z)‖
        ≤ ‖a * (Complex.log (1 + z) - z)‖ + ‖Complex.log (1 + a * z) - a * z‖ :=
          norm_sub_le _ _
      _ ≤ ‖a‖ * ‖z‖ ^ 2 + ‖a‖ ^ 2 * ‖z‖ ^ 2 := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hb1' (norm_nonneg a)) hb2'
      _ = (‖a‖ + ‖a‖ ^ 2) * ‖z‖ ^ 2 := by ring
      _ ≤ (‖a‖ + ‖a‖ ^ 2) * ((σ + (k : ℝ)) ^ 2 + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hz_sq (by positivity)
      _ = B k := by dsimp [B]; rw [div_eq_mul_inv]
  have hc_log1 : ContinuousAt Complex.log (1 : ℂ) :=
    (Complex.differentiableAt_log (by simp [Complex.mem_slitPlane_iff])).continuousAt
  have hpoint : ∀ {τ : ℝ}, τ₀ ≤ τ →
      Complex.Gamma (w τ + a) / (Complex.Gamma (w τ) * w τ ^ a) =
        Complex.exp (∑' k : ℕ, g k τ) := by
    intro τ hτ
    have hw_re : 0 < (w τ).re := by dsimp [w]; simp [hσ]
    have hw_ne : w τ ≠ 0 := by intro h0; rw [h0] at hw_re; simp at hw_re
    have hwa_ne : w τ ^ a ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hw_ne)
    have hGw_ne : Complex.Gamma (w τ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_re
    have hseq_lhs : Tendsto
        (fun n : ℕ => (w τ + a).GammaSeq n / ((w τ).GammaSeq n * w τ ^ a))
        atTop (𝓝 (Complex.Gamma (w τ + a) / (Complex.Gamma (w τ) * w τ ^ a))) :=
      (Complex.GammaSeq_tendsto_Gamma (w τ + a)).div
        ((Complex.GammaSeq_tendsto_Gamma (w τ)).mul tendsto_const_nhds)
        (mul_ne_zero hGw_ne hwa_ne)
    have hg_sum_τ : Summable (fun k : ℕ => g k τ) :=
      Summable.of_norm_bounded hB_sum (fun k => hg_bound k hτ)
    have hseq_rhs : Tendsto
        (fun n : ℕ =>
          (((n : ℂ) ^ a / (w τ + (n : ℂ) + 1) ^ a) *
            Complex.exp (∑ k ∈ Finset.range (n + 1), g k τ)))
        atTop (𝓝 (Complex.exp (∑' k : ℕ, g k τ))) := by
      have hexp_lim : Tendsto
          (fun n : ℕ => Complex.exp (∑ k ∈ Finset.range (n + 1), g k τ))
          atTop (𝓝 (Complex.exp (∑' k : ℕ, g k τ))) :=
        (Complex.continuous_exp.tendsto _).comp
          (hg_sum_τ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      have hrat_lim : Tendsto
          (fun n : ℕ => (n : ℂ) ^ a / (w τ + (n : ℂ) + 1) ^ a)
          atTop (𝓝 (1 : ℂ)) := by
        have hlog_diff : ∀ᶠ n : ℕ in atTop,
            (n : ℂ) ^ a / (w τ + (n : ℂ) + 1) ^ a =
              Complex.exp (-a * Complex.log (1 + (w τ + 1) / (n : ℂ))) := by
          filter_upwards [eventually_gt_atTop 0] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hn_cne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          have hn_re : 0 < ((n : ℂ)).re := by simpa using hn_pos
          have hwn_re : 0 < (w τ + (n : ℂ) + 1).re := by
            have : (w τ + (n : ℂ) + 1).re = σ + (n : ℝ) + 1 := by dsimp [w]; simp
            rw [this]; positivity
          have hwn_ne : w τ + (n : ℂ) + 1 ≠ 0 := by
            intro h0; rw [h0] at hwn_re; simp at hwn_re
          rw [Complex.cpow_def_of_ne_zero hn_cne, Complex.cpow_def_of_ne_zero hwn_ne,
            ← Complex.exp_sub]
          congr 1
          have hdiv_eq : (w τ + (n : ℂ) + 1) / (n : ℂ) = 1 + (w τ + 1) / (n : ℂ) := by
            field_simp [hn_cne]; ring
          have hlog_eq := c_log_div_of_re_pos hwn_re hn_re
          rw [hdiv_eq] at hlog_eq
          rw [hlog_eq]; ring
        refine Tendsto.congr' (hlog_diff.mono fun _ h => h.symm) ?_
        have hdiv0 : Tendsto (fun n : ℕ => (w τ + 1) / (n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          have hinv : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 (0 : ℂ)) := by
            have hr : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
              tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
            have hc : Tendsto (Complex.ofReal ∘ fun n : ℕ => ((n : ℝ))⁻¹)
                atTop (𝓝 ((0 : ℝ) : ℂ)) :=
              (Complex.continuous_ofReal.tendsto 0).comp hr
            exact (hc.congr fun n => by simp).trans (by simp)
          simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
        have h1 : Tendsto (fun n : ℕ => (1 : ℂ) + (w τ + 1) / (n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
          simpa using tendsto_const_nhds.add hdiv0
        have hlog0 : Tendsto (fun n : ℕ => Complex.log (1 + (w τ + 1) / (n : ℂ)))
            atTop (𝓝 (0 : ℂ)) := by
          have hc : Tendsto (Complex.log ∘ fun n : ℕ => (1 : ℂ) + (w τ + 1) / (n : ℂ))
              atTop (𝓝 (Complex.log 1)) := hc_log1.tendsto.comp h1
          rwa [Complex.log_one] at hc
        have hmul0 : Tendsto (fun n : ℕ => -a * Complex.log (1 + (w τ + 1) / (n : ℂ)))
            atTop (𝓝 (0 : ℂ)) := by
          simpa using (tendsto_const_nhds (x := -a)).mul hlog0
        have hexp1 : Tendsto (Complex.exp ∘ fun n : ℕ => -a * Complex.log (1 + (w τ + 1) / (n : ℂ)))
            atTop (𝓝 (Complex.exp 0)) := (Complex.continuous_exp.tendsto 0).comp hmul0
        rwa [Complex.exp_zero] at hexp1
      simpa using hrat_lim.mul hexp_lim
    have hseq_eq : ∀ᶠ n : ℕ in atTop,
        (w τ + a).GammaSeq n / ((w τ).GammaSeq n * w τ ^ a) =
          ((n : ℂ) ^ a / (w τ + (n : ℂ) + 1) ^ a) *
            Complex.exp (∑ k ∈ Finset.range (n + 1), g k τ) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_cne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hfact_ne : ((n.factorial : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have htele : ∑ k ∈ Finset.range (n + 1), Complex.log (1 + (w τ + (k : ℂ))⁻¹) =
          Complex.log (w τ + (n : ℂ) + 1) - Complex.log (w τ) := by
        have hterm : ∀ k : ℕ,
            Complex.log (1 + (w τ + (k : ℂ))⁻¹) =
              Complex.log (w τ + ((k + 1 : ℕ) : ℂ)) - Complex.log (w τ + (k : ℂ)) := by
          intro k
          have hre_k : 0 < (w τ + (k : ℂ)).re := by
            have : (w τ + (k : ℂ)).re = σ + (k : ℝ) := by dsimp [w]; simp
            rw [this]; positivity
          have hre_k1 : 0 < (w τ + ((k + 1 : ℕ) : ℂ)).re := by
            have : (w τ + ((k + 1 : ℕ) : ℂ)).re = σ + (k : ℝ) + 1 := by
              dsimp [w]; simp; ring
            rw [this]; positivity
          have hk_ne : w τ + (k : ℂ) ≠ 0 := by intro h0; rw [h0] at hre_k; simp at hre_k
          have h1 : 1 + (w τ + (k : ℂ))⁻¹ =
              (w τ + ((k + 1 : ℕ) : ℂ)) / (w τ + (k : ℂ)) := by
            push_cast; field_simp [hk_ne]; ring
          rw [h1, c_log_div_of_re_pos hre_k1 hre_k]
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun k => Complex.log (w τ + (k : ℂ)))]
        push_cast; simp [add_assoc]
      have hexp_g : Complex.exp (∑ k ∈ Finset.range (n + 1), g k τ) =
          ((w τ + (n : ℂ) + 1) ^ a / w τ ^ a) *
            ∏ k ∈ Finset.range (n + 1), (1 + a * (w τ + (k : ℂ))⁻¹)⁻¹ := by
        dsimp [g]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htele, Complex.exp_sub]
        have hnum : Complex.exp (a * (Complex.log (w τ + (n : ℂ) + 1) - Complex.log (w τ))) =
            (w τ + (n : ℂ) + 1) ^ a / w τ ^ a := by
          have hwn_re : 0 < (w τ + (n : ℂ) + 1).re := by
            have : (w τ + (n : ℂ) + 1).re = σ + (n : ℝ) + 1 := by dsimp [w]; simp
            rw [this]; positivity
          have hwn_ne : w τ + (n : ℂ) + 1 ≠ 0 := by
            intro h0; rw [h0] at hwn_re; simp at hwn_re
          rw [mul_sub, Complex.exp_sub, mul_comm a (Complex.log (w τ + (n : ℂ) + 1)),
            mul_comm a (Complex.log (w τ)),
            ← Complex.cpow_def_of_ne_zero hwn_ne, ← Complex.cpow_def_of_ne_zero hw_ne]
        have hden : Complex.exp (∑ k ∈ Finset.range (n + 1),
              Complex.log (1 + a * (w τ + (k : ℂ))⁻¹)) =
            ∏ k ∈ Finset.range (n + 1), (1 + a * (w τ + (k : ℂ))⁻¹) := by
          rw [Complex.exp_sum]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hwk_ge := hnorm_wk k hτ
          have hwk_τ : τ ≤ ‖w τ + (k : ℂ)‖ := le_trans (le_max_left _ _) hwk_ge
          have hwk_pos : 0 < ‖w τ + (k : ℂ)‖ := by linarith
          have haz_lt1 : ‖a * (w τ + (k : ℂ))⁻¹‖ < 1 := by
            rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_iff₀ hwk_pos]
            have : 2 * ‖a‖ < τ₀ := by dsimp [τ₀]; linarith [norm_nonneg a]
            linarith
          have h1_ne : 1 + a * (w τ + (k : ℂ))⁻¹ ≠ 0 := by
            intro h0
            have : a * (w τ + (k : ℂ))⁻¹ = -1 := eq_neg_of_add_eq_zero_right h0
            have := congrArg Norm.norm this
            rw [norm_neg, norm_one] at this
            linarith
          exact Complex.exp_log h1_ne
        rw [hnum, hden, div_eq_mul_inv, Finset.prod_inv_distrib]
      rw [hexp_g]
      have hwn_re : 0 < (w τ + (n : ℂ) + 1).re := by
        have : (w τ + (n : ℂ) + 1).re = σ + (n : ℝ) + 1 := by dsimp [w]; simp
        rw [this]; positivity
      have hwn_ne : w τ + (n : ℂ) + 1 ≠ 0 := by
        intro h0; rw [h0] at hwn_re; simp at hwn_re
      have hwn_a_ne : (w τ + (n : ℂ) + 1) ^ a ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hwn_ne)
      have hcancel_wn : ((n : ℂ) ^ a / (w τ + (n : ℂ) + 1) ^ a) *
          (((w τ + (n : ℂ) + 1) ^ a / w τ ^ a) *
            ∏ k ∈ Finset.range (n + 1), (1 + a * (w τ + (k : ℂ))⁻¹)⁻¹) =
          ((n : ℂ) ^ a / w τ ^ a) *
            ∏ k ∈ Finset.range (n + 1), ((w τ + (k : ℂ)) / (w τ + a + (k : ℂ))) := by
        have hprod_eq :
            (∏ k ∈ Finset.range (n + 1), (1 + a * (w τ + (k : ℂ))⁻¹)⁻¹) =
              ∏ k ∈ Finset.range (n + 1), ((w τ + (k : ℂ)) / (w τ + a + (k : ℂ))) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          have hre_k : 0 < (w τ + (k : ℂ)).re := by
            have : (w τ + (k : ℂ)).re = σ + (k : ℝ) := by dsimp [w]; simp
            rw [this]; positivity
          have hk_ne : w τ + (k : ℂ) ≠ 0 := by intro h0; rw [h0] at hre_k; simp at hre_k
          have h1 : 1 + a * (w τ + (k : ℂ))⁻¹ =
              (w τ + a + (k : ℂ)) / (w τ + (k : ℂ)) := by
            field_simp [hk_ne]; ring
          rw [h1, inv_div]
        rw [hprod_eq]
        field_simp [hwn_a_ne, hwa_ne]
      rw [hcancel_wn]
      unfold Complex.GammaSeq
      have hna : (n : ℂ) ^ (w τ + a) = (n : ℂ) ^ (w τ) * (n : ℂ) ^ a :=
        Complex.cpow_add _ _ hn_cne
      have hnw_ne : (n : ℂ) ^ (w τ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn_cne)
      have hprod_wk_ne : (∏ j ∈ Finset.range (n + 1), (w τ + (j : ℂ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        have hre_j : 0 < (w τ + (j : ℂ)).re := by
          have : (w τ + (j : ℂ)).re = σ + (j : ℝ) := by dsimp [w]; simp
          rw [this]; positivity
        intro h0; rw [h0] at hre_j; simp at hre_j
      have hprod_wak_ne : (∏ j ∈ Finset.range (n + 1), (w τ + a + (j : ℂ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        have him_j : 0 < (w τ + a + (j : ℂ)).im := by
          have : (w τ + a + (j : ℂ)).im = τ + a.im := by dsimp [w]; simp
          rw [this]
          have : |a.im| ≤ ‖a‖ := Complex.abs_im_le_norm a
          have : -‖a‖ ≤ a.im := neg_le_of_abs_le this
          dsimp [τ₀] at hτ
          linarith
        intro h0; rw [h0] at him_j; simp at him_j
      rw [hna, Finset.prod_div_distrib]
      field_simp [hnw_ne, hfact_ne, hprod_wk_ne, hprod_wak_ne, hwa_ne]
    exact tendsto_nhds_unique (hseq_lhs.congr' hseq_eq) hseq_rhs
  have hg_tend0 : ∀ k : ℕ, Tendsto (fun τ : ℝ => g k τ) atTop (𝓝 (0 : ℂ)) := by
    intro k
    have hinv0 : Tendsto (fun τ : ℝ => (w τ + (k : ℂ))⁻¹) atTop (𝓝 (0 : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max τ₀ (1 / ε + 1), fun τ hτ => ?_⟩
      have hτ0 : τ₀ ≤ τ := le_of_max_le_left hτ
      have hτ1 : 1 / ε + 1 ≤ τ := le_of_max_le_right hτ
      have hwk_τ : τ ≤ ‖w τ + (k : ℂ)‖ := le_trans (le_max_left _ _) (hnorm_wk k hτ0)
      rw [dist_zero_right, norm_inv]
      have hτ_pos : 0 < τ := by linarith
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
      have : 1 < ε * (1 / ε + 1) := by
        rw [mul_add, mul_one_div_cancel hε.ne', mul_one]
        linarith
      nlinarith
    have hl1 : Tendsto (fun τ : ℝ => Complex.log (1 + (w τ + (k : ℂ))⁻¹))
        atTop (𝓝 (0 : ℂ)) := by
      have h1 : Tendsto (fun τ : ℝ => (1 : ℂ) + (w τ + (k : ℂ))⁻¹) atTop (𝓝 (1 : ℂ)) := by
        simpa using tendsto_const_nhds.add hinv0
      have hc : Tendsto (Complex.log ∘ fun τ : ℝ => (1 : ℂ) + (w τ + (k : ℂ))⁻¹)
          atTop (𝓝 (Complex.log 1)) := hc_log1.tendsto.comp h1
      rwa [Complex.log_one] at hc
    have hl2 : Tendsto (fun τ : ℝ => Complex.log (1 + a * (w τ + (k : ℂ))⁻¹))
        atTop (𝓝 (0 : ℂ)) := by
      have h2 : Tendsto (fun τ : ℝ => (1 : ℂ) + a * (w τ + (k : ℂ))⁻¹) atTop (𝓝 (1 : ℂ)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv0)
      have hc : Tendsto (Complex.log ∘ fun τ : ℝ => (1 : ℂ) + a * (w τ + (k : ℂ))⁻¹)
          atTop (𝓝 (Complex.log 1)) := hc_log1.tendsto.comp h2
      rwa [Complex.log_one] at hc
    simpa [g] using (tendsto_const_nhds.mul hl1).sub hl2
  have htsum0 : Tendsto (fun τ : ℝ => ∑' k : ℕ, g k τ) atTop (𝓝 (0 : ℂ)) := by
    have hdom := tendsto_tsum_of_dominated_convergence (f := fun τ k => g k τ)
      (g := fun _ : ℕ => (0 : ℂ)) hB_sum hg_tend0
      (by filter_upwards [eventually_ge_atTop τ₀] with τ hτ k; exact hg_bound k hτ)
    simpa using hdom
  have hexp_lim : Tendsto (fun τ : ℝ => Complex.exp (∑' k : ℕ, g k τ)) atTop (𝓝 (1 : ℂ)) := by
    have hc : Tendsto (Complex.exp ∘ fun τ : ℝ => ∑' k : ℕ, g k τ)
        atTop (𝓝 (Complex.exp 0)) := (Complex.continuous_exp.tendsto 0).comp htsum0
    rwa [Complex.exp_zero] at hc
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop τ₀] with τ hτ
  exact (hpoint hτ).symm

/-- **General Complex-Shift Archimedean `Gammaℝ` Critical-Line Ratio Asymptotic**:
For ANY finite multiset `ν_N : Multiset ℂ` of complex shifts whose sum is real
(`(ν_N.sum).im = 0`, which holds automatically whenever `ν_N` is self-conjugate or of the
Rankin–Selberg form `{μ_j + conj μ_k}`), along `s(t) = 1/2 + i t`, as `t → +∞`, the normalized
ratio against `(Gammaℝ (1 - s(t)) / Gammaℝ (s(t))) ^ ν_N.card` converges to the unit-modulus
constant `exp (-i (π / 2) * (ν_N.sum).re)`. -/
theorem tendsto_general_complex_shift_gammaR_ratio
    (ν_N : Multiset ℂ) (hν_im : (ν_N.sum).im = 0) :
    let c_arch : ℂ := Complex.exp (↑(-(Real.pi / 2 * (ν_N.sum).re)) * Complex.I)
    ‖c_arch‖ = 1 ∧
      Tendsto
        (fun t : ℝ =>
          let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
          (((ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod /
              (ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod) /
            (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ ν_N.card))
        atTop (𝓝 c_arch) := by
  intro c_arch
  refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
  let w : ℝ → ℂ := fun t => (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
  have hsingle : ∀ ν : ℂ,
      Tendsto
        (fun t : ℝ =>
          let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
          Complex.Gammaℝ (s + ν) /
            (Complex.Gammaℝ s * (Real.pi : ℂ) ^ (-ν / 2) * (w t) ^ (ν / 2)))
        atTop (𝓝 (1 : ℂ)) := by
    intro ν
    have hτ : Tendsto (fun t : ℝ => t / 2) atTop atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
    have hstirl := (tendsto_gamma_shift_div_cpow_vertical
      (by norm_num : (0 : ℝ) < 1 / 4) (ν / 2)).comp hτ
    refine hstirl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    let wt : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
    have hwt_eq : ((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I = wt := by
      dsimp [wt]; norm_num
    change Complex.Gamma ((((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) + ν / 2) /
        (Complex.Gamma (((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) *
          (((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) ^ (ν / 2)) =
      Complex.Gammaℝ (s + ν) / (Complex.Gammaℝ s * (Real.pi : ℂ) ^ (-ν / 2) * wt ^ (ν / 2))
    rw [hwt_eq]
    have hs_div : s / 2 = wt := by dsimp [s, wt]; push_cast; ring
    have hsν_div : (s + ν) / 2 = wt + ν / 2 := by dsimp [s, wt]; push_cast; ring
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi_add : (Real.pi : ℂ) ^ (-(s + ν) / 2) =
        (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-ν / 2) := by
      rw [show -(s + ν) / 2 = (-s / 2) + (-ν / 2) by ring,
        Complex.cpow_add _ _ hpi_ne]
    have hpi_s_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hpi_ne)
    have hpi_ν_ne : (Real.pi : ℂ) ^ (-ν / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hpi_ne)
    rw [Complex.Gammaℝ_def (s + ν), Complex.Gammaℝ_def s, hs_div, hsν_div, hpi_add]
    have hmul_cancel :
        ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-ν / 2) * Complex.Gamma (wt + ν / 2)) /
          (((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma wt) *
            (Real.pi : ℂ) ^ (-ν / 2) * wt ^ (ν / 2)) =
        (((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-ν / 2)) * Complex.Gamma (wt + ν / 2)) /
          (((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-ν / 2)) *
            (Complex.Gamma wt * wt ^ (ν / 2))) := by ring
    rw [hmul_cancel, mul_div_mul_left _ _ (mul_ne_zero hpi_s_ne hpi_ν_ne)]
  let R_prod : ℝ → ℂ := fun t =>
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    (ν_N.map (fun ν =>
      Complex.Gammaℝ (s + ν) /
        (Complex.Gammaℝ s * (Real.pi : ℂ) ^ (-ν / 2) * (w t) ^ (ν / 2)))).prod
  have hR_tend1 : Tendsto R_prod atTop (𝓝 (1 : ℂ)) := by
    have hgen : ∀ M : Multiset ℂ,
        Tendsto (fun t : ℝ =>
          let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
          (M.map (fun ν =>
            Complex.Gammaℝ (s + ν) /
              (Complex.Gammaℝ s * (Real.pi : ℂ) ^ (-ν / 2) * (w t) ^ (ν / 2)))).prod)
          atTop (𝓝 (1 : ℂ)) := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons ν M' ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        simpa using (hsingle ν).mul ih
    exact hgen ν_N
  let α : ℝ := (ν_N.sum).re
  have hsum_eq : ν_N.sum = (α : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using hν_im
  have harg_tend : Tendsto (fun t : ℝ => (w t).arg) atTop (𝓝 (Real.pi / 2)) := by
    have him_div : Tendsto (fun t : ℝ => (w t).im / ‖w t‖) atTop (𝓝 (1 : ℝ)) := by
      have heq : ∀ᶠ t : ℝ in atTop,
          (w t).im / ‖w t‖ = (Real.sqrt ((4 * t ^ 2)⁻¹ + 1))⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hw_im : (w t).im = t / 2 := by dsimp [w]; simp
        have hw_norm : ‖w t‖ = (t / 2) * Real.sqrt ((4 * t ^ 2)⁻¹ + 1) := by
          have hsq : ‖w t‖ ^ 2 = ((t / 2) * Real.sqrt ((4 * t ^ 2)⁻¹ + 1)) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have h1 : (w t).re = 1 / 4 := by dsimp [w]; simp
            rw [h1, hw_im, mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [ht.ne']; ring
          have hnn : 0 ≤ (t / 2) * Real.sqrt ((4 * t ^ 2)⁻¹ + 1) := by positivity
          nlinarith [norm_nonneg (w t)]
        rw [hw_im, hw_norm]
        field_simp [ht.ne']
      refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
      have h0 : Tendsto (fun t : ℝ => (4 * t ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        have hsq : Tendsto (fun t : ℝ => 4 * t ^ 2) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
            (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        exact tendsto_inv_atTop_zero.comp hsq
      have h1 : Tendsto (fun t : ℝ => (4 * t ^ 2)⁻¹ + 1) atTop (𝓝 (1 : ℝ)) := by
        simpa using h0.add tendsto_const_nhds
      have hsqrt : Tendsto (fun t : ℝ => Real.sqrt ((4 * t ^ 2)⁻¹ + 1)) atTop (𝓝 (1 : ℝ)) := by
        have hc : Tendsto (Real.sqrt ∘ fun t : ℝ => (4 * t ^ 2)⁻¹ + 1) atTop (𝓝 (Real.sqrt 1)) :=
          (Real.continuous_sqrt.tendsto 1).comp h1
        rwa [Real.sqrt_one] at hc
      simpa using hsqrt.inv₀ one_ne_zero
    have harg_eq : ∀ t : ℝ, (w t).arg = Real.arcsin ((w t).im / ‖w t‖) := fun t =>
      Complex.arg_of_re_nonneg (by dsimp [w]; norm_num)
    simp_rw [harg_eq]
    have hlim : Tendsto (Real.arcsin ∘ fun t : ℝ => (w t).im / ‖w t‖)
        atTop (𝓝 (Real.arcsin 1)) :=
      (Real.continuous_arcsin.tendsto 1).comp him_div
    rwa [Real.arcsin_one] at hlim
  have hphase_tend : Tendsto
      (fun t : ℝ => Complex.exp (↑(-(α * (w t).arg)) * Complex.I))
      atTop (𝓝 c_arch) := by
    have h1 : Tendsto (fun t : ℝ => -(α * (w t).arg)) atTop (𝓝 (-(Real.pi / 2 * α))) := by
      have hm := (tendsto_const_nhds (x := α).mul harg_tend).neg
      simpa [mul_comm] using hm
    have h2 : Tendsto (fun t : ℝ => (↑(-(α * (w t).arg)) : ℂ) * Complex.I)
        atTop (𝓝 ((↑(-(Real.pi / 2 * α)) : ℂ) * Complex.I)) := by
      have hc : Tendsto (fun t : ℝ => (↑(-(α * (w t).arg)) : ℂ))
          atTop (𝓝 (↑(-(Real.pi / 2 * α)) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp h1
      exact hc.mul tendsto_const_nhds
    exact (Complex.continuous_exp.tendsto _).comp h2
  have hcomb : Tendsto
      (fun t : ℝ =>
        Complex.exp (↑(-(α * (w t).arg)) * Complex.I) * (conj (R_prod t) / R_prod t))
      atTop (𝓝 c_arch) := by
    have hR_conj : Tendsto (fun t : ℝ => conj (R_prod t)) atTop (𝓝 (1 : ℂ)) := by
      have hc : Tendsto (conj ∘ R_prod) atTop (𝓝 (conj (1 : ℂ))) :=
        (Complex.continuous_conj.tendsto (1 : ℂ)).comp hR_tend1
      rwa [map_one] at hc
    simpa using hphase_tend.mul (hR_conj.div hR_tend1 one_ne_zero)
  have hmax_im : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ ν ∈ ν_N, |ν.im| < T₀ := by
    refine ⟨(ν_N.map (fun ν => ‖ν‖)).sum + 1, ?_, fun ν hν => ?_⟩
    · have hnn : 0 ≤ (ν_N.map (fun ν => ‖ν‖)).sum :=
        Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩; exact norm_nonneg u
      linarith
    · have hle : ‖ν‖ ≤ (ν_N.map (fun u => ‖u‖)).sum :=
        Multiset.single_le_sum (fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩; exact norm_nonneg u)
          _ (Multiset.mem_map_of_mem _ hν)
      linarith [Complex.abs_im_le_norm ν]
  rcases hmax_im with ⟨T₀, hT₀_pos, hT₀⟩
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop T₀] with t ht
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  change Complex.exp (↑(-(α * (w t).arg)) * Complex.I) *
      (conj (R_prod t) / R_prod t) =
    (((ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod /
        (ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod) /
      (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ ν_N.card)
  have ht_pos : 0 < t := lt_trans hT₀_pos ht
  have hw_re : 0 < (w t).re := by dsimp [w]; norm_num
  have hw_ne : w t ≠ 0 := by intro h0; rw [h0] at hw_re; simp at hw_re
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGammaR_conj : ∀ z : ℂ, Complex.Gammaℝ (conj z) = conj (Complex.Gammaℝ z) := by
    intro z
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
    congr 1
    · have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      rw [Complex.cpow_def_of_ne_zero hpi_ne, Complex.cpow_def_of_ne_zero hpi_ne,
        ← Complex.exp_conj, ← Complex.ofReal_log hpi_pos.le]
      congr 1
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      rw [map_div₀, map_neg, map_ofNat]
    · rw [← Complex.Gamma_conj]
      congr 1
      rw [map_div₀, map_ofNat]
  have h1s_eq : 1 - s = conj s := by
    dsimp [s]; apply Complex.ext <;> (simp; try ring)
  have hnum_conj :
      (ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod =
        conj ((ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod) := by
    have hmap : ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν)) =
        (ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).map conj := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun ν _ => ?_
      dsimp [Function.comp]
      rw [h1s_eq, ← map_add, hGammaR_conj]
    rw [hmap]
    induction (ν_N.map (fun ν => Complex.Gammaℝ (s + ν))) using Multiset.induction_on with
    | empty => simp
    | cons x M ih => simp [ih]
  have hGammaR_ne_of_im : ∀ z : ℂ, z.im ≠ 0 → Complex.Gammaℝ z ≠ 0 := by
    intro z hz
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hpi_ne)) (Complex.Gamma_ne_zero ?_)
    intro k hk
    have him := congrArg Complex.im hk
    simp at him
    exact hz him
  have hGs_ne : Complex.Gammaℝ s ≠ 0 := hGammaR_ne_of_im s (by dsimp [s]; simpa using ht_pos.ne')
  have hGν_ne : ∀ ν ∈ ν_N, Complex.Gammaℝ (s + ν) ≠ 0 := by
    intro ν hν
    refine hGammaR_ne_of_im (s + ν) ?_
    have : (s + ν).im = t + ν.im := by dsimp [s]; simp
    rw [this]
    have hlt := hT₀ ν hν
    have : -T₀ < ν.im := (abs_lt.mp hlt).1
    linarith
  have hprod_R :
      (ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod =
        (Complex.Gammaℝ s) ^ ν_N.card *
          (Real.pi : ℂ) ^ (-ν_N.sum / 2) *
          (w t) ^ (ν_N.sum / 2) *
          R_prod t := by
    dsimp [R_prod]
    have hhelper : ∀ M : Multiset ℂ,
        (M.map (fun ν => Complex.Gammaℝ (s + ν))).prod =
          (Complex.Gammaℝ s) ^ M.card *
            (Real.pi : ℂ) ^ (-M.sum / 2) *
            (w t) ^ (M.sum / 2) *
            (M.map (fun ν =>
              Complex.Gammaℝ (s + ν) /
                (Complex.Gammaℝ s * (Real.pi : ℂ) ^ (-ν / 2) * (w t) ^ (ν / 2)))).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons ν M' ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons,
          pow_succ]
        have hp1 : (Real.pi : ℂ) ^ (-(ν + M'.sum) / 2) =
            (Real.pi : ℂ) ^ (-ν / 2) * (Real.pi : ℂ) ^ (-M'.sum / 2) := by
          rw [show -(ν + M'.sum) / 2 = (-ν / 2) + (-M'.sum / 2) by ring,
            Complex.cpow_add _ _ hpi_ne]
        have hw1 : (w t) ^ ((ν + M'.sum) / 2) =
            (w t) ^ (ν / 2) * (w t) ^ (M'.sum / 2) := by
          rw [add_div, Complex.cpow_add _ _ hw_ne]
        have hp_ne : (Real.pi : ℂ) ^ (-ν / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hpi_ne)
        have hwt_ne : (w t) ^ (ν / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hw_ne)
        let P' : ℂ := (M'.map (fun ν =>
          Complex.Gammaℝ (s + ν) /
            (Complex.Gammaℝ s * (Real.pi : ℂ) ^ (-ν / 2) * (w t) ^ (ν / 2)))).prod
        change Complex.Gammaℝ (s + ν) * (M'.map (fun ν => Complex.Gammaℝ (s + ν))).prod =
          (Complex.Gammaℝ s) ^ M'.card * Complex.Gammaℝ s *
            (Real.pi : ℂ) ^ (-(ν + M'.sum) / 2) *
            (w t) ^ ((ν + M'.sum) / 2) *
            ((Complex.Gammaℝ (s + ν) /
              (Complex.Gammaℝ s * (Real.pi : ℂ) ^ (-ν / 2) * (w t) ^ (ν / 2))) * P')
        change (M'.map (fun ν => Complex.Gammaℝ (s + ν))).prod =
          (Complex.Gammaℝ s) ^ M'.card * (Real.pi : ℂ) ^ (-M'.sum / 2) *
            (w t) ^ (M'.sum / 2) * P' at ih
        rw [ih, hp1, hw1]
        field_simp [hGs_ne, hp_ne, hwt_ne]
    exact hhelper ν_N
  have hprod_Gν_ne : (ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod ≠ 0 := by
    intro h0
    rcases Multiset.prod_eq_zero_iff.mp h0 with hmem
    rcases Multiset.mem_map.mp hmem with ⟨ν, hν, h0'⟩
    exact hGν_ne ν hν h0'
  have hGs_pow_ne : (Complex.Gammaℝ s) ^ ν_N.card ≠ 0 := pow_ne_zero _ hGs_ne
  have hGs_conj_ne : conj (Complex.Gammaℝ s) ≠ 0 := by
    intro h0; exact hGs_ne (by simpa using congrArg conj h0)
  have hGs_conj_pow_ne : (conj (Complex.Gammaℝ s)) ^ ν_N.card ≠ 0 :=
    pow_ne_zero _ hGs_conj_ne
  rw [hsum_eq] at hprod_R
  have hpi_real : (Real.pi : ℂ) ^ (-(α : ℂ) / 2) = ((Real.pi ^ (-(α / 2)) : ℝ) : ℂ) := by
    have : -(α : ℂ) / 2 = ((-(α / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_cpow Real.pi_pos.le]
  have hpi_r_ne : ((Real.pi ^ (-(α / 2)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [hpi_real] at hprod_R
  have hw_pow_ne : (w t) ^ ((α : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hw_ne)
  have hR_ne : R_prod t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod_R
    exact hprod_Gν_ne hprod_R
  have hw_phase :
      conj ((w t) ^ ((α : ℂ) / 2)) / (w t) ^ ((α : ℂ) / 2) =
        Complex.exp (↑(-(α * (w t).arg)) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_conj, ← Complex.exp_sub]
    congr 1
    have hlog : Complex.log (w t) = ↑(Real.log ‖w t‖) + ↑((w t).arg) * Complex.I := rfl
    rw [hlog, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, map_add,
      Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have h1s_G : Complex.Gammaℝ (1 - s) = conj (Complex.Gammaℝ s) := by
    rw [h1s_eq, hGammaR_conj]
  rw [hnum_conj, h1s_G, div_pow, hprod_R]
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  have hw_conj_ne : conj ((w t) ^ ((α : ℂ) / 2)) ≠ 0 := by
    intro h0; exact hw_pow_ne (by simpa using congrArg conj h0)
  rw [← hw_phase]
  field_simp [hGs_pow_ne, hGs_conj_pow_ne, hpi_r_ne, hw_pow_ne, hw_conj_ne, hR_ne]

open scoped Classical in
/-- Shift-`1` count in the Deligne `Gammaℝ` decomposition of `heckeArchFactor ψ`. -/
def heckeShiftOneCount {K : Type*} [Field K] [NumberField K] (ψ : CFT.Hecke K) : ℕ :=
  ∑ w : InfinitePlace K, if w.IsReal then ψ.parityBit w else 1

private lemma gammaR_crit_add_nat_ne_zero (t : ℝ) (k : ℕ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    Complex.Gammaℝ (s + (k : ℂ)) ≠ 0 ∧ Complex.Gammaℝ (1 - s + (k : ℂ)) ≠ 0 := by
  intro s
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hne : ∀ z : ℂ, 0 < z.re → Complex.Gammaℝ z ≠ 0 := by
    intro z hz
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.Gamma_ne_zero_of_re_pos (by simp [hz]))
  refine ⟨hne _ ?_, hne _ ?_⟩
  · have : (s + (k : ℂ)).re = 1 / 2 + (k : ℝ) := by dsimp [s]; simp
    rw [this]; linarith
  · have : (1 - s + (k : ℂ)).re = 1 / 2 + (k : ℝ) := by dsimp [s]; simp; ring
    rw [this]; linarith

/-- Exact critical-line functional-equation ratio of `heckeArchFactor ψ`:
`heckeArchFactor ψ (1 - s) / heckeArchFactor ψ s =
  (Gammaℝ(1 - s) / Gammaℝ(s))^{[K : ℚ]} * (gammaRShiftFERatio 1 t)^(heckeShiftOneCount ψ)`. -/
theorem heckeArchFactor_criticalLine_ratio
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    heckeArchFactor ψ (1 - s) / heckeArchFactor ψ s =
      (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (Module.finrank ℚ K) *
        (gammaRShiftFERatio 1 t) ^ (heckeShiftOneCount ψ) := by
  classical
  intro s
  obtain ⟨hGs0, hG1s0⟩ := gammaR_crit_add_nat_ne_zero t 0
  simp only [Nat.cast_zero, add_zero] at hGs0 hG1s0
  have hbase_ne : Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s ≠ 0 := div_ne_zero hG1s0 hGs0
  have hshift1 : Complex.Gammaℝ (1 - s + 1) / Complex.Gammaℝ (s + 1) =
      (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) * gammaRShiftFERatio 1 t := by
    unfold gammaRShiftFERatio
    dsimp only
    simp only [Nat.cast_one]
    exact (mul_div_cancel₀ _ hbase_ne).symm
  unfold heckeArchFactor heckeShiftOneCount
  rw [← Finset.prod_div_distrib, ← InfinitePlace.sum_mult_eq (K := K),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold CFT.Hecke.gammaFactor
  split
  · next hw =>
    rw [InfinitePlace.mult_isReal ⟨w, hw⟩, pow_one]
    rcases ψ.parityBit_small w with h0 | h1
    · rw [h0, Nat.cast_zero, add_zero, add_zero, pow_zero, mul_one]
    · rw [h1, Nat.cast_one, pow_one, hshift1]
  · next hnot =>
    have hw : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hnot
    rw [InfinitePlace.mult_isComplex ⟨w, hw⟩, pow_one]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mul_div_mul_left _ _ hpi_ne, ← Complex.Gammaℝ_mul_Gammaℝ_add_one,
      ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_div_mul_comm, hshift1]
    ring

/-- Every self-Rankin–Selberg Satake parameter `S.tensor S.conj` is invariant under
`SatakeParameter.conj` (without any unit-modulus assumption on `S`). -/
theorem satake_tensor_conj_self_conj {n : ℕ} (S : SatakeParameter n) :
    (S.tensor S.conj).conj = S.tensor S.conj := by
  have hsprod_map_right : ∀ (M₁ M₂ : Multiset ℂˣ),
      M₁ ×ˢ M₂.map conjUnits = (M₁ ×ˢ M₂).map (fun p : ℂˣ × ℂˣ => (p.1, conjUnits p.2)) := by
    intro M₁ M₂
    induction M₁ using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [Multiset.cons_product, ih, Multiset.map_map]
  have hsprod_cons_right : ∀ (M₂ : Multiset ℂˣ) (a : ℂˣ) (s : Multiset ℂˣ),
      M₂ ×ˢ (a ::ₘ s) = M₂.map (fun b => (b, a)) + M₂ ×ˢ s := by
    intro M₂ a s
    induction M₂ using Multiset.induction_on with
    | empty => simp
    | cons b t ih =>
      simp only [Multiset.cons_product, Multiset.map_cons, ih, Multiset.cons_add]
      exact congrArg (Multiset.cons (b, a)) (by abel)
  have hsprod_swap : ∀ (M₁ M₂ : Multiset ℂˣ),
      (M₁ ×ˢ M₂).map Prod.swap = M₂ ×ˢ M₁ := by
    intro M₁ M₂
    induction M₁ using Multiset.induction_on with
    | empty =>
      induction M₂ using Multiset.induction_on with
      | empty => simp
      | cons b t _ => simp
    | cons a s ih =>
      simp [Multiset.cons_product, hsprod_cons_right, ih, Multiset.map_map]
  apply Subtype.ext
  change ((S.eigenvalues ×ˢ S.eigenvalues.map conjUnits).map
      (fun p : ℂˣ × ℂˣ => p.1 * p.2)).map conjUnits =
    (S.eigenvalues ×ˢ S.eigenvalues.map conjUnits).map (fun p : ℂˣ × ℂˣ => p.1 * p.2)
  rw [hsprod_map_right S.eigenvalues S.eigenvalues, Multiset.map_map, Multiset.map_map]
  have hfun : ((conjUnits ∘ fun p : ℂˣ × ℂˣ => p.1 * p.2) ∘
      fun p : ℂˣ × ℂˣ => (p.1, conjUnits p.2)) =
      ((fun p : ℂˣ × ℂˣ => p.1 * conjUnits p.2) ∘ Prod.swap) := by
    funext ⟨a, b⟩
    dsimp only [Function.comp_apply, Prod.swap]
    rw [map_mul, conjUnits_conjUnits, mul_comm]
  rw [hfun, ← Multiset.map_map, hsprod_swap S.eigenvalues S.eigenvalues]
  simp only [Multiset.map_map]
  rfl

/-- For every `SatakeParameter` `S` and real `x : ℝ`, `(S.tensor S.conj).eulerDen v (x : ℂ)` is
real (`conj ((S.tensor S.conj).eulerDen v (x : ℂ)) = (S.tensor S.conj).eulerDen v (x : ℂ)`). -/
theorem conj_eulerDen_tensor_conj_ofReal
    {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (S : SatakeParameter n) (v : FinPlace K) (x : ℝ) :
    conj ((S.tensor S.conj).eulerDen v (x : ℂ)) =
      (S.tensor S.conj).eulerDen v (x : ℂ) := by
  have hconj_eval : ∀ (M : Multiset ℂˣ) (z : ℂ),
      conj (((M.map fun γ : ℂˣ => (1 - Polynomial.C (γ : ℂ) * Polynomial.X : Polynomial ℂ)).prod).eval z) =
        (((M.map conjUnits).map fun γ : ℂˣ =>
          (1 - Polynomial.C (γ : ℂ) * Polynomial.X : Polynomial ℂ)).prod).eval (conj z) := by
    intro M z
    induction M using Multiset.induction_on with
    | empty => simp
    | cons γ s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
        map_mul, map_sub, map_one, ih, conjUnits_val]
  have hq_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have hz_real : conj ((v.asIdeal.absNorm : ℂ) ^ (-(x : ℂ))) =
      (v.asIdeal.absNorm : ℂ) ^ (-(x : ℂ)) := by
    rw [← Complex.ofReal_natCast (Ideal.absNorm v.asIdeal),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
      ← Complex.ofReal_log hq_pos.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      map_neg, Complex.conj_ofReal]
  have hself : (S.tensor S.conj).eigenvalues.map conjUnits = (S.tensor S.conj).eigenvalues :=
    congrArg Subtype.val (satake_tensor_conj_self_conj S)
  unfold SatakeParameter.eulerDen SatakeParameter.eulerPolynomial
  rw [hconj_eval, hself, hz_real]

/-- Any convergent complex `HasProd` of real-valued factors (`conj (f i) = f i`) has a real value
(`conj a = a`). -/
theorem conj_hasProd_real_eq {ι : Type*} {f : ι → ℂ} {a : ℂ}
    (hf : ∀ i, conj (f i) = f i) (hp : HasProd f a) :
    conj a = a := by
  have hp_conj : HasProd f (conj a) := by
    have h1 : Tendsto (fun s : Finset ι => conj (∏ i ∈ s, f i)) atTop (𝓝 (conj a)) :=
      Complex.continuous_conj.continuousAt.tendsto.comp hp
    refine h1.congr fun s => ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => hf i
  exact hp_conj.unique hp

/-- For any function `F : ℂ → ℂ` meromorphic on a set `Ω` containing the critical line
`Re(s) = 1/2`, `F` is analytic at `1/2 + i t` for Lebesgue-a.e. `t ∈ ℝ`. -/
theorem ae_analyticAt_of_meromorphicOn_criticalLine
    {Ω : Set ℂ} (hline : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ∈ Ω)
    {F : ℂ → ℂ} (hF_mero : MeromorphicOn F Ω) :
    ∀ᵐ (t : ℝ) ∂volume, AnalyticAt ℂ F ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  let P : Set ℝ := {t : ℝ | ¬ AnalyticAt ℂ F ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)}
  have hP_cnt : P.Countable := by
    refine countable_of_locally_isolated_real fun t _ => ?_
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    have hev := (hF_mero s (hline t)).eventually_analyticAt
    have hcont : Continuous (fun t' : ℝ => (1 / 2 : ℂ) + (t' : ℂ) * Complex.I) := by fun_prop
    have htend : Tendsto (fun t' : ℝ => (1 / 2 : ℂ) + (t' : ℂ) * Complex.I)
        (𝓝[≠] t) (𝓝[≠] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t' ht' heq
      have him := congrArg Complex.im heq
      have h1 : ((1 / 2 : ℂ) + (t' : ℂ) * Complex.I).im = t' := by
        change (1 / 2 : ℂ).im + ((t' : ℂ) * Complex.I).im = t'
        rw [show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]; simp
      have h2 : s.im = t := by
        change (1 / 2 : ℂ).im + ((t : ℂ) * Complex.I).im = t
        rw [show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]; simp
      rw [h1, h2] at him
      exact ht' him
    filter_upwards [htend.eventually hev] with t' ht' hnot
    exact hnot ht'
  rw [ae_iff]
  exact hP_cnt.measure_zero volume

/-- Any bad-place reciprocal factor `(1 - u z) / (1 - conj u · z⁻¹)` on the unit circle
(`z = exp(i ω t)`) rewrites uniformly—for BOTH `u = 0` and `u ≠ 0`—as
`c * exp(i b t) * ((1 - conj w · z⁻¹) / (1 - w z))` with `‖c‖ = 1` and `b : ℝ`. -/
theorem badPlace_reciprocal_linear_factor_uniform
    (u : ℂ) (ω : ℝ) :
    let c : ℂ := if u = 0 then 1 else u / conj u
    let b : ℝ := if u = 0 then 0 else 2 * ω
    let w : ℂ := if u = 0 then 0 else (conj u)⁻¹
    ‖c‖ = 1 ∧
      ∀ t : ℝ,
        let z : ℂ := Complex.exp (↑(ω * t) * Complex.I)
        (1 - u * z) / (1 - conj u * z⁻¹) =
          c * Complex.exp (↑(b * t) * Complex.I) *
            ((1 - conj w * z⁻¹) / (1 - w * z)) := by
  intro c b w
  by_cases hu : u = 0
  · subst hu
    simp [c, b, w]
  · simp only [c, b, w, ite_eq_right hu]
    have hnorm : ‖u / conj u‖ = 1 := by
      rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr hu)]
    refine ⟨hnorm, fun t => ?_⟩
    let z : ℂ := Complex.exp (↑(ω * t) * Complex.I)
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have hfac := (badPlace_reciprocal_linear_factor_eq hu hz).2
    change (1 - u * z) / (1 - conj u * z⁻¹) =
      u / conj u * Complex.exp (↑(2 * ω * t) * Complex.I) *
        ((1 - conj ((conj u)⁻¹) * z⁻¹) / (1 - (conj u)⁻¹ * z))
    rw [hfac]
    have hz2 : z ^ 2 = Complex.exp (↑(2 * ω * t) * Complex.I) := by
      dsimp [z]
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hz2]

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- **Automatic Unit-Modulus (Ramanujan) Bound from Base-Change Matching**:
If `B : SatakeParameter p` matches the base change of `T.targetSatake χ v hdegL hχ` above `v` along
`eMM' : M ≤ M'`, then every `β ∈ B.eigenvalues` satisfies `‖(β : ℂ)‖ = 1`. -/
theorem norm_eigenvalues_eq_one_of_baseChange_targetSatake
    (T : MetacyclicTower p d M K E L)
    {M' : IntermediateField ℚ ℂ} [NumberField M']
    (eMM' : M ≤ M') (eM'K : M' ≤ K)
    (χ : CFT.Hecke E) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (B : SatakeParameter p)
    (hbc : ∀ v' ∈ Artin.above eMM' v,
      B.baseChange (inc eMM') v' =
        (T.targetSatake χ v hdegL hχ).baseChange (inc eMM') v') :
    ∀ β ∈ B.eigenvalues, ‖(β : ℂ)‖ = 1 := by
  let := incAlg eMM'
  have hdegM' : ∑ v' ∈ Artin.above eMM' v, v'.relF (inc eMM') = Module.finrank M M' :=
    (above_relF_sum_of_tower_unramified eMM' (eM'K.trans T.eKL) v
      ((Subsingleton.elim (eMM'.trans (eM'K.trans T.eKL)) T.eML).symm ▸ hdegL)).2
  have hpos_M' : 0 < Module.finrank M M' := Module.finrank_pos
  have hne_empty : (Artin.above eMM' v).Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun hemp => ?_
    rw [hemp, Finset.sum_empty] at hdegM'
    exact hpos_M'.ne hdegM'
  obtain ⟨v', hv'⟩ := hne_empty
  intro β hβ
  let f : ℕ := v'.relF (inc eMM')
  have hf_pos : 0 < f := FinPlace.relF_pos (inc eMM') v'
  have hmem_B : β ^ f ∈ (B.baseChange (inc eMM') v').eigenvalues := by
    unfold SatakeParameter.baseChange SatakeParameter.pow SatakeParameter.eigenvalues
    exact Multiset.mem_map_of_mem (fun x : ℂˣ => x ^ f) hβ
  rw [hbc v' hv'] at hmem_B
  unfold SatakeParameter.baseChange SatakeParameter.pow SatakeParameter.eigenvalues at hmem_B
  obtain ⟨α, hα, hαf⟩ := Multiset.mem_map.mp hmem_B
  have hα_norm : ‖(α : ℂ)‖ = 1 :=
    T.norm_eigenvalues_targetSatake_eq_one χ v hdegL hχ hα
  have hpow_eq : ‖(β : ℂ)‖ ^ f = 1 ^ f := by
    rw [one_pow, ← norm_pow, ← Units.val_pow_eq_pow_val, ← hαf,
      Units.val_pow_eq_pow_val, norm_pow, hα_norm, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hf_pos.ne').mp hpow_eq

/-- Exact rational degree identity matching the total archimedean `Gammaℝ` count of
`T.mackeyDenominatorL` (`[E : ℚ] + |NonidOrbit| · [L : ℚ]`) with `p^2 · [M : ℚ]`. -/
theorem mackeyDenominator_degree_sum (T : MetacyclicTower p d M K E L) :
    letI := T.instFintypeNonidOrbit
    Module.finrank ℚ E + Fintype.card T.NonidOrbit * Module.finrank ℚ L =
      p ^ 2 * Module.finrank ℚ M := by
  let := T.instFintypeNonidOrbit
  let := incAlg T.eME
  let := incAlg T.eEL
  let := incAlg T.eMK
  let := incAlg T.eKL
  let := incAlg T.eML
  have : IsScalarTower M K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower M E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsGalois K L := T.galKL
  have : IsGalois E L := T.galEL
  have hQE : Module.finrank ℚ E = Module.finrank ℚ M * p := by
    rw [← Module.finrank_mul_finrank ℚ M E, T.finrank_ME]
  have hML : Module.finrank M L = d * p := by
    rw [← Module.finrank_mul_finrank M K L, T.finrank_MK, T.finrank_KL]
  have hQL : Module.finrank ℚ L = Module.finrank ℚ M * (d * p) := by
    rw [← Module.finrank_mul_finrank ℚ M L, hML]
  have hEL : Module.finrank E L = d := by
    have hmul : p * Module.finrank E L = p * d := by
      calc p * Module.finrank E L
          = Module.finrank M E * Module.finrank E L := by rw [T.finrank_ME]
        _ = Module.finrank M L := Module.finrank_mul_finrank M E L
        _ = d * p := hML
        _ = p * d := mul_comm d p
    exact Nat.mul_left_cancel T.hp_prime.pos hmul
  have hcard_EL : Fintype.card Gal(L/E) = d := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank E L, hEL]
  have hcard_KL : Fintype.card Gal(L/K) = p := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L, T.finrank_KL]
  let : Fintype T.NonidGalKL := T.instFintypeNonidGalKL
  have hcard_nonid : Fintype.card T.NonidGalKL + 1 = p := by
    classical
    let eOpt : Option T.NonidGalKL ≃ Gal(L/K) :=
      { toFun := fun o => match o with
          | none => 1
          | some x => x.1
        invFun := fun g => if hg : g = 1 then none else some ⟨g, hg⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some x =>
            dsimp only
            rw [dite_eq_right x.2]
            exact congrArg some (Subtype.ext rfl)
        right_inv := fun g => by
          by_cases hg : g = 1 <;> simp [hg] }
    have hc := Fintype.card_congr eOpt
    rw [Fintype.card_option, hcard_KL] at hc
    exact hc
  have horbit_mul : Fintype.card T.NonidOrbit * d + 1 = p := by
    have hprod := Fintype.card_congr T.orbitProdEquiv
    rw [Fintype.card_prod, hcard_EL] at hprod
    omega
  calc Module.finrank ℚ E + Fintype.card T.NonidOrbit * Module.finrank ℚ L
      = Module.finrank ℚ M * p + Fintype.card T.NonidOrbit * (Module.finrank ℚ M * (d * p)) := by
        rw [hQE, hQL]
    _ = (Fintype.card T.NonidOrbit * d + 1) * (p * Module.finrank ℚ M) := by ring
    _ = p * (p * Module.finrank ℚ M) := by rw [horbit_mul]
    _ = p ^ 2 * Module.finrank ℚ M := by ring

/-- Total shift-`1` count in the Deligne `Gammaℝ` decomposition of `T.mackeyDenominatorL`. -/
def mackeyShiftOneCount (T : MetacyclicTower p d M K E L) (χ : CFT.Hecke E) : ℕ :=
  letI := T.instFintypeNonidOrbit
  heckeShiftOneCount (1 : CFT.Hecke E) +
    ∑ o : T.NonidOrbit, heckeShiftOneCount (T.coboundaryHecke χ (T.orbitRep o))

/-- **Unconditional Critical-Line Functional Equation of `T.mackeyDenominatorL S_bad χ`**:
Proved directly from Tate's adelic Poisson summation (`Thesis.Test.Z_fe`) over arbitrary number
fields `M, K, E, L` (arbitrary archimedean signature and ramification). -/
theorem mackeyDenominatorL_criticalLine_fe
    (T : MetacyclicTower p d M K E L)
    (S_bad : Finset Nat.Primes) (χ : CFT.Hecke E) :
    ∃ (W_D : ℂ) (b_D : ℝ) (L_D : ℕ)
      (q_D : Fin L_D → Nat.Primes) (f_D : Fin L_D → ℕ) (u_D : Fin L_D → ℂ),
      ‖W_D‖ = 1 ∧
      (∀ k : Fin L_D, q_D k ∈ S_bad) ∧
      (∀ k : Fin L_D, 0 < f_D k) ∧
      (∀ k : Fin L_D, ‖u_D k‖ < 1) ∧
      ∀ t : ℝ,
        let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
        T.mackeyDenominatorL S_bad χ s *
          (∏ k : Fin L_D, (1 - u_D k *
            Complex.exp (↑((f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t) * Complex.I))) =
        W_D * Complex.exp (↑(b_D * t) * Complex.I) *
          (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (p ^ 2 * Module.finrank ℚ M) *
          (gammaRShiftFERatio 1 t) ^ (T.mackeyShiftOneCount χ) *
          conj (T.mackeyDenominatorL S_bad χ s) *
          (∏ k : Fin L_D, (1 - conj (u_D k) *
            Complex.exp (↑(-(f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t) * Complex.I))) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  let : Fintype T.NonidOrbit := T.instFintypeNonidOrbit
  let S_E := saturatedPlaces E S_bad
  let S_L := saturatedPlaces L S_bad
  obtain ⟨W_E, b_E, hW_E, hFE_E⟩ := hecke_L_criticalLine_fe (1 : CFT.Hecke E) S_E
  have hex_o : ∀ o : T.NonidOrbit, ∃ (W : ℂ) (b : ℝ), ‖W‖ = 1 ∧
      ∀ t : ℝ,
        let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
        heckeArchFactor (T.coboundaryHecke χ (T.orbitRep o)) s *
          (T.coboundaryHecke χ (T.orbitRep o)).L S_L s *
          (∏ v ∈ S_L, (1 - heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) v *
            Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) =
        W * Complex.exp (↑(b * t) * Complex.I) *
          heckeArchFactor (T.coboundaryHecke χ (T.orbitRep o)) (1 - s) *
          conj ((T.coboundaryHecke χ (T.orbitRep o)).L S_L s) *
          (∏ v ∈ S_L, (1 - conj (heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) v) *
            Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) :=
    fun o => hecke_L_criticalLine_fe (T.coboundaryHecke χ (T.orbitRep o)) S_L
  choose W_o b_o hW_o hFE_o using hex_o
  let Idx_D : Type := {v // v ∈ S_E} ⊕ (T.NonidOrbit × {w // w ∈ S_L})
  let eFin : Idx_D ≃ Fin (Fintype.card Idx_D) := Fintype.equivFin Idx_D
  let q_raw : Idx_D → Nat.Primes := Sum.elim (fun v => v.1.resPrime) (fun ow => ow.2.1.resPrime)
  let f_raw : Idx_D → ℕ := Sum.elim (fun v => v.1.f) (fun ow => ow.2.1.f)
  let u_raw : Idx_D → ℂ := Sum.elim
    (fun v => heckeBadCoeff (1 : CFT.Hecke E) v.1)
    (fun ow => heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep ow.1)) ow.2.1)
  refine ⟨W_E * ∏ o : T.NonidOrbit, W_o o,
    b_E + ∑ o : T.NonidOrbit, b_o o,
    Fintype.card Idx_D,
    fun k => q_raw (eFin.symm k),
    fun k => f_raw (eFin.symm k),
    fun k => u_raw (eFin.symm k),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, hW_E, one_mul, norm_prod]
    exact Finset.prod_eq_one fun o _ => hW_o o
  · intro k
    dsimp only
    rcases h : eFin.symm k with v | ⟨o, w⟩
    · exact (mem_saturatedPlaces (X := E)).mp v.2
    · exact (mem_saturatedPlaces (X := L)).mp w.2
  · intro k
    dsimp only
    rcases h : eFin.symm k with v | ⟨o, w⟩
    · exact v.1.f_pos
    · exact w.1.f_pos
  · intro k
    dsimp only
    rcases h : eFin.symm k with v | ⟨o, w⟩
    · exact norm_heckeBadCoeff_lt_one _ v.1
    · exact norm_heckeBadCoeff_lt_one _ w.1
  · intro t s
    have hs_re : 0 < s.re := by dsimp [s]; simp
    have hE_step :
        (1 : CFT.Hecke E).L S_E s *
          (∏ v ∈ S_E, (1 - heckeBadCoeff (1 : CFT.Hecke E) v *
            Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) =
        W_E * Complex.exp (↑(b_E * t) * Complex.I) *
          ((Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (Module.finrank ℚ E) *
            (gammaRShiftFERatio 1 t) ^ (heckeShiftOneCount (1 : CFT.Hecke E))) *
          conj ((1 : CFT.Hecke E).L S_E s) *
          (∏ v ∈ S_E, (1 - conj (heckeBadCoeff (1 : CFT.Hecke E) v) *
            Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) := by
      have hne := heckeArchFactor_ne_zero (1 : CFT.Hecke E) hs_re
      have h1 := hFE_E t
      dsimp only at h1
      rw [← heckeArchFactor_criticalLine_ratio (1 : CFT.Hecke E) t]
      apply mul_left_cancel₀ hne
      calc heckeArchFactor (1 : CFT.Hecke E) s *
            ((1 : CFT.Hecke E).L S_E s *
              ∏ v ∈ S_E, (1 - heckeBadCoeff (1 : CFT.Hecke E) v *
                Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I)))
          = heckeArchFactor (1 : CFT.Hecke E) s * (1 : CFT.Hecke E).L S_E s *
              ∏ v ∈ S_E, (1 - heckeBadCoeff (1 : CFT.Hecke E) v *
                Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I)) := by ring
        _ = W_E * Complex.exp (↑(b_E * t) * Complex.I) *
              heckeArchFactor (1 : CFT.Hecke E) (1 - s) * conj ((1 : CFT.Hecke E).L S_E s) *
              ∏ v ∈ S_E, (1 - conj (heckeBadCoeff (1 : CFT.Hecke E) v) *
                Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I)) := h1
        _ = heckeArchFactor (1 : CFT.Hecke E) s *
              (W_E * Complex.exp (↑(b_E * t) * Complex.I) *
                (heckeArchFactor (1 : CFT.Hecke E) (1 - s) /
                  heckeArchFactor (1 : CFT.Hecke E) s) *
                conj ((1 : CFT.Hecke E).L S_E s) *
                ∏ v ∈ S_E, (1 - conj (heckeBadCoeff (1 : CFT.Hecke E) v) *
                  Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) := by
              field_simp [hne]
    have ho_step : ∀ o : T.NonidOrbit,
        (T.coboundaryHecke χ (T.orbitRep o)).L S_L s *
          (∏ w ∈ S_L, (1 - heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w *
            Complex.exp (↑((w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))) =
        W_o o * Complex.exp (↑(b_o o * t) * Complex.I) *
          ((Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (Module.finrank ℚ L) *
            (gammaRShiftFERatio 1 t) ^ (heckeShiftOneCount (T.coboundaryHecke χ (T.orbitRep o)))) *
          conj ((T.coboundaryHecke χ (T.orbitRep o)).L S_L s) *
          (∏ w ∈ S_L, (1 - conj (heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w) *
            Complex.exp (↑(-(w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))) := by
      intro o
      let ψ := T.coboundaryHecke χ (T.orbitRep o)
      have hne := heckeArchFactor_ne_zero ψ hs_re
      have h1 := hFE_o o t
      dsimp only at h1
      rw [← heckeArchFactor_criticalLine_ratio ψ t]
      apply mul_left_cancel₀ hne
      calc heckeArchFactor ψ s *
            (ψ.L S_L s * ∏ w ∈ S_L, (1 - heckeBadCoeff ψ w *
              Complex.exp (↑((w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I)))
          = heckeArchFactor ψ s * ψ.L S_L s *
              ∏ w ∈ S_L, (1 - heckeBadCoeff ψ w *
                Complex.exp (↑((w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I)) := by ring
        _ = W_o o * Complex.exp (↑(b_o o * t) * Complex.I) *
              heckeArchFactor ψ (1 - s) * conj (ψ.L S_L s) *
              ∏ w ∈ S_L, (1 - conj (heckeBadCoeff ψ w) *
                Complex.exp (↑(-(w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I)) := h1
        _ = heckeArchFactor ψ s *
              (W_o o * Complex.exp (↑(b_o o * t) * Complex.I) *
                (heckeArchFactor ψ (1 - s) / heckeArchFactor ψ s) *
                conj (ψ.L S_L s) *
                ∏ w ∈ S_L, (1 - conj (heckeBadCoeff ψ w) *
                  Complex.exp (↑(-(w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))) := by
              field_simp [hne]
    have hbad_lhs :
        (∏ k : Fin (Fintype.card Idx_D), (1 - u_raw (eFin.symm k) *
          Complex.exp (↑((f_raw (eFin.symm k) : ℝ) *
            Real.log ((q_raw (eFin.symm k)).val : ℝ) * t) * Complex.I))) =
        (∏ v ∈ S_E, (1 - heckeBadCoeff (1 : CFT.Hecke E) v *
          Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) *
        (∏ o : T.NonidOrbit, ∏ w ∈ S_L,
          (1 - heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w *
            Complex.exp (↑((w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))) := by
      rw [eFin.symm.prod_comp (fun i : Idx_D => (1 - u_raw i *
        Complex.exp (↑((f_raw i : ℝ) * Real.log ((q_raw i).val : ℝ) * t) * Complex.I))),
        Fintype.prod_sum_type, Fintype.prod_prod_type]
      dsimp only [q_raw, f_raw, u_raw, Sum.elim_inl, Sum.elim_inr]
      congr 1
      · exact Finset.prod_coe_sort S_E (fun v : FinPlace E =>
          1 - heckeBadCoeff (1 : CFT.Hecke E) v *
            Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))
      · refine Finset.prod_congr rfl fun o _ => Finset.prod_coe_sort S_L (fun w : FinPlace L =>
          1 - heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w *
            Complex.exp (↑((w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))
    have hbad_rhs :
        (∏ k : Fin (Fintype.card Idx_D), (1 - conj (u_raw (eFin.symm k)) *
          Complex.exp (↑(-(f_raw (eFin.symm k) : ℝ) *
            Real.log ((q_raw (eFin.symm k)).val : ℝ) * t) * Complex.I))) =
        (∏ v ∈ S_E, (1 - conj (heckeBadCoeff (1 : CFT.Hecke E) v) *
          Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) *
        (∏ o : T.NonidOrbit, ∏ w ∈ S_L,
          (1 - conj (heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w) *
            Complex.exp (↑(-(w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))) := by
      rw [eFin.symm.prod_comp (fun i : Idx_D => (1 - conj (u_raw i) *
        Complex.exp (↑(-(f_raw i : ℝ) * Real.log ((q_raw i).val : ℝ) * t) * Complex.I))),
        Fintype.prod_sum_type, Fintype.prod_prod_type]
      dsimp only [q_raw, f_raw, u_raw, Sum.elim_inl, Sum.elim_inr]
      congr 1
      · exact Finset.prod_coe_sort S_E (fun v : FinPlace E =>
          1 - conj (heckeBadCoeff (1 : CFT.Hecke E) v) *
            Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))
      · refine Finset.prod_congr rfl fun o _ => Finset.prod_coe_sort S_L (fun w : FinPlace L =>
          1 - conj (heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w) *
            Complex.exp (↑(-(w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))
    rw [hbad_lhs, hbad_rhs]
    unfold mackeyDenominatorL mackeyShiftOneCount
    have hprod_o := Finset.prod_congr (s₁ := (Finset.univ : Finset T.NonidOrbit)) rfl
      (fun o _ => ho_step o)
    rw [Finset.prod_mul_distrib] at hprod_o
    have hlhs_combine :
        ((1 : CFT.Hecke E).L S_E s *
          ∏ o : T.NonidOrbit, (T.coboundaryHecke χ (T.orbitRep o)).L S_L s) *
          ((∏ v ∈ S_E, (1 - heckeBadCoeff (1 : CFT.Hecke E) v *
              Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) *
            ∏ o : T.NonidOrbit, ∏ w ∈ S_L,
              (1 - heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w *
                Complex.exp (↑((w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))) =
        ((1 : CFT.Hecke E).L S_E s *
          ∏ v ∈ S_E, (1 - heckeBadCoeff (1 : CFT.Hecke E) v *
            Complex.exp (↑((v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) *
        ((∏ o : T.NonidOrbit, (T.coboundaryHecke χ (T.orbitRep o)).L S_L s) *
          ∏ o : T.NonidOrbit, ∏ w ∈ S_L,
            (1 - heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w *
              Complex.exp (↑((w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))) := by
      ring
    rw [hlhs_combine, hE_step, hprod_o]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, ← Complex.exp_sum]
    have hexp_sum :
        Complex.exp (↑(b_E * t) * Complex.I) *
          Complex.exp (∑ x : T.NonidOrbit, ↑(b_o x * t) * Complex.I) =
        Complex.exp (↑((b_E + ∑ o : T.NonidOrbit, b_o o) * t) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [add_mul, Complex.ofReal_add, add_mul, Complex.ofReal_mul,
        Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul]
    have hdeg_eq := T.mackeyDenominator_degree_sum
    rw [mul_comm (Module.finrank ℚ L) (Fintype.card T.NonidOrbit),
      map_mul, map_prod, pow_add _ (heckeShiftOneCount (1 : CFT.Hecke E)),
      ← hdeg_eq, pow_add _ (Module.finrank ℚ E)]
    calc W_E * Complex.exp (↑(b_E * t) * Complex.I) *
          ((Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ Module.finrank ℚ E *
            gammaRShiftFERatio 1 t ^ heckeShiftOneCount (1 : CFT.Hecke E)) *
          conj ((1 : CFT.Hecke E).L S_E s) *
          (∏ v ∈ S_E, (1 - conj (heckeBadCoeff (1 : CFT.Hecke E) v) *
            Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) *
          ((((∏ x : T.NonidOrbit, W_o x) *
              Complex.exp (∑ x : T.NonidOrbit, ↑(b_o x * t) * Complex.I)) *
              ((Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^
                  (Fintype.card T.NonidOrbit * Module.finrank ℚ L) *
                gammaRShiftFERatio 1 t ^
                  ∑ i : T.NonidOrbit, heckeShiftOneCount (T.coboundaryHecke χ (T.orbitRep i))) *
              ∏ x : T.NonidOrbit, conj ((T.coboundaryHecke χ (T.orbitRep x)).L S_L s)) *
            ∏ x : T.NonidOrbit, ∏ w ∈ S_L,
              (1 - conj (heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep x)) w) *
                Complex.exp (↑(-(w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I)))
        = (W_E * ∏ o : T.NonidOrbit, W_o o) *
            (Complex.exp (↑(b_E * t) * Complex.I) *
              Complex.exp (∑ x : T.NonidOrbit, ↑(b_o x * t) * Complex.I)) *
            ((Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ Module.finrank ℚ E *
              (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^
                (Fintype.card T.NonidOrbit * Module.finrank ℚ L)) *
            (gammaRShiftFERatio 1 t ^ heckeShiftOneCount (1 : CFT.Hecke E) *
              gammaRShiftFERatio 1 t ^
                ∑ o : T.NonidOrbit, heckeShiftOneCount (T.coboundaryHecke χ (T.orbitRep o))) *
            (conj ((1 : CFT.Hecke E).L S_E s) *
              ∏ o : T.NonidOrbit, conj ((T.coboundaryHecke χ (T.orbitRep o)).L S_L s)) *
            ((∏ v ∈ S_E, (1 - conj (heckeBadCoeff (1 : CFT.Hecke E) v) *
                Complex.exp (↑(-(v.f : ℝ) * Real.log (v.resPrime.val : ℝ) * t) * Complex.I))) *
              ∏ o : T.NonidOrbit, ∏ w ∈ S_L,
                (1 - conj (heckeBadCoeff (T.coboundaryHecke χ (T.orbitRep o)) w) *
                  Complex.exp (↑(-(w.f : ℝ) * Real.log (w.resPrime.val : ℝ) * t) * Complex.I))) := by
          ring
      _ = _ := by rw [hexp_sum]

end MetacyclicTower

end ArchimedeanComplexShiftAndMackeyFE


/-! ## Part IV: Coboundary Order Characterizations (`m = 2, 3`) and Unconditional Entirety & Functional Equation of All `GL_p × GL_1` Hecke Twists -/

section CoboundaryOrderAndTwistedL

/-- **Exact Projection / Twist Formula for Unramified Hecke Automorphic Induction**:
`AI_{E/M}(χ) ⊗ ω = AI_{E/M}(χ · (ω ∘ N_{E/M}))` at the level of local `SatakeParameter`s at every
unramified base place `v : FinPlace M`. -/
theorem induceUnramifiedHecke_twistHecke
    {M E : IntermediateField ℚ ℂ} [NumberField M] [NumberField E]
    (e : M ≤ E) (χ : CFT.Hecke E) (ω : CFT.Hecke M) (v : FinPlace M)
    (hdeg : letI := incAlg e; ∑ u ∈ Artin.above e v, u.relF (inc e) = Module.finrank M E)
    (hχ : ∀ u ∈ Artin.above e v, χ.Unramified u)
    (hω : ω.Unramified v) :
    (SatakeParameter.induceUnramifiedHecke e χ v hdeg hχ).twistHecke ω v hω =
      SatakeParameter.induceUnramifiedHecke e (χ * ω.baseChange (inc e)) v hdeg
        (fun u hu => (hχ u hu).mul (hω.baseChange ((Artin.mem_above e v).mp hu))) := by
  apply SatakeParameter.eulerPolynomial_inj.mp
  unfold SatakeParameter.twistHecke
  rw [eulerPolynomial_twist, SatakeParameter.eulerPolynomial_induceUnramifiedHecke,
    SatakeParameter.eulerPolynomial_induceUnramifiedHecke, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun u hu => ?_
  have hcom : u.comap (inc e) = v := (Artin.mem_above e v).mp hu
  have heul : ((χ * ω.baseChange (inc e)).euler u : ℂ) =
      (χ.euler u : ℂ) * (ω.euler v : ℂ) ^ u.relF (inc e) := by
    rw [(hχ u hu).euler_mul (η := ω.baseChange (inc e)), hω.euler_baseChange hcom]
    push_cast
    rfl
  rw [heul]
  simp [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, mul_pow,
    Polynomial.C_pow, ← mul_assoc]

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- **Exact Characterization of Quadratic Relative Coboundary Order (`m = 2`)**:
`orderOf (T.coboundaryHecke χ σ₀) = 2` if and only if `(χ ∘ N_{L/E})^{σ₀} ≠ χ ∘ N_{L/E}` and
`((χ ∘ N_{L/E})^{σ₀} · (χ ∘ N_{L/E})⁻¹)^2 = 1`. -/
theorem orderOf_coboundaryHecke_eq_two_iff
    (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (σ₀ : letI := incAlg T.eKL; Gal(L/K)) :
    orderOf (T.coboundaryHecke χ σ₀) = 2 ↔
      (letI := incAlg T.eKL;
        (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL)) ∧
      (letI := incAlg T.eKL;
        let χL := χ.baseChange (inc T.eEL)
        ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1) := by
  let := incAlg T.eKL
  let ψ := T.coboundaryHecke χ σ₀
  change orderOf ψ = 2 ↔
    ((χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL)) ∧
      ψ ^ 2 = 1
  constructor
  · intro hord
    have hne1 : ψ ≠ 1 := by
      intro h1; rw [h1, orderOf_one] at hord; norm_num at hord
    refine ⟨fun heq => hne1 (mul_inv_eq_one.mpr heq), ?_⟩
    rw [← hord]
    exact pow_orderOf_eq_one ψ
  · rintro ⟨hnt, hsq⟩
    have hne1 : ψ ≠ 1 := fun h1 => hnt (mul_inv_eq_one.mp h1)
    have hdvd : orderOf ψ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact h2

/-- **Exact Characterization of Cubic Relative Coboundary Order (`m = 3`)**:
`orderOf (T.coboundaryHecke χ σ₀) = 3` if and only if `(χ ∘ N_{L/E})^{σ₀} ≠ χ ∘ N_{L/E}` and
`((χ ∘ N_{L/E})^{σ₀} · (χ ∘ N_{L/E})⁻¹)^3 = 1`. -/
theorem orderOf_coboundaryHecke_eq_three_iff
    (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (σ₀ : letI := incAlg T.eKL; Gal(L/K)) :
    orderOf (T.coboundaryHecke χ σ₀) = 3 ↔
      (letI := incAlg T.eKL;
        (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL)) ∧
      (letI := incAlg T.eKL;
        let χL := χ.baseChange (inc T.eEL)
        ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1) := by
  let := incAlg T.eKL
  let ψ := T.coboundaryHecke χ σ₀
  change orderOf ψ = 3 ↔
    ((χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL)) ∧
      ψ ^ 3 = 1
  constructor
  · intro hord
    have hne1 : ψ ≠ 1 := by
      intro h1; rw [h1, orderOf_one] at hord; norm_num at hord
    refine ⟨fun heq => hne1 (mul_inv_eq_one.mpr heq), ?_⟩
    rw [← hord]
    exact pow_orderOf_eq_one ψ
  · rintro ⟨hnt, hcub⟩
    have hne1 : ψ ≠ 1 := fun h1 => hnt (mul_inv_eq_one.mp h1)
    have hdvd : orderOf ψ ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hcub
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact h3

/-- Whenever `χ` has nontrivial `Gal(L/K)`-coboundary, `χ · (ω ∘ N_{E/M}) ≠ 1` holds for **every**
finite-order Hecke character `ω : CFT.Hecke M` (since `(ω ∘ N_{E/M}) ∘ N_{L/E} = ω ∘ N_{L/M}` is
`Gal(L/K)`-invariant whereas `χ ∘ N_{L/E}` is not). -/
theorem targetTwistHecke_ne_one
    (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E)
    {σ₀ : letI := incAlg T.eKL; Gal(L/K)}
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL))
    (ω : CFT.Hecke M) :
    χ * ω.baseChange (inc T.eME) ≠ 1 := by
  let := incAlg T.eKL
  intro h1
  have hbc : (CFT.Hecke.baseChangeHom (inc T.eEL)) (χ * ω.baseChange (inc T.eME)) = 1 := by
    rw [h1, map_one]
  rw [map_mul] at hbc
  change χ.baseChange (inc T.eEL) * (ω.baseChange (inc T.eME)).baseChange (inc T.eEL) = 1 at hbc
  have hcomp_ML : (inc T.eEL).comp (inc T.eME) = (inc T.eKL).comp (inc T.eMK) := rfl
  have hω_L : (ω.baseChange (inc T.eME)).baseChange (inc T.eEL) =
      (ω.baseChange (inc T.eMK)).baseChange (inc T.eKL) := by
    rw [← CFT.Hecke.baseChange_comp, hcomp_ML, CFT.Hecke.baseChange_comp]
  rw [hω_L] at hbc
  have hχ_eq : χ.baseChange (inc T.eEL) =
      ((ω.baseChange (inc T.eMK))⁻¹).baseChange (inc T.eKL) := by
    have hinv : ((ω.baseChange (inc T.eMK)).baseChange (inc T.eKL))⁻¹ =
        ((ω.baseChange (inc T.eMK))⁻¹).baseChange (inc T.eKL) :=
      (map_inv (CFT.Hecke.baseChangeHom (inc T.eKL)) _).symm
    rw [← hinv]
    exact eq_inv_of_mul_eq_one_left hbc
  have hfix : (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom =
      χ.baseChange (inc T.eEL) := by
    rw [hχ_eq, ← CFT.Hecke.baseChange_comp]
    have hσ_id : σ₀.toRingHom.comp (inc T.eKL) = inc T.eKL :=
      RingHom.ext fun x => σ₀.commutes x
    rw [hσ_id]
  exact hχ_nontriv hfix

/-- **Unconditional `GL_p × GL_1` Twisted Euler Product, Entirety on All of `ℂ`, and Global
Functional Equation for Every Finite-Order Hecke Twist `ω : CFT.Hecke M`**:
Whenever `B v hv = T.targetSatake χ v _ _` outside `S_bad` and `χ` has nontrivial `Gal(L/K)`
coboundary, for **every** finite-order Hecke character `ω : CFT.Hecke M` and every finite set of
rational primes `S_bad' ⊇ S_bad` outside which `ω` is unramified:
1. `ψ_ω := χ * ω.baseChange (inc T.eME) ≠ 1`,
2. On `{s : ℂ | 1 < s.re}`, the partial `GL_p × GL_1` Euler product of `(B v _) ⊗ ω` outside
   `S_bad'` converges (`HasProd`) to `ψ_ω.L (saturatedPlaces E S_bad') s`,
3. Both the partial `L`-function `ψ_ω.L (saturatedPlaces E S_bad')` and the completed `L`-function
   `Thesis.Z ψ_ω.standard ψ_ω` are **entire on all of `ℂ`** (`AnalyticOnNhd ℂ _ Set.univ`), and
4. `Thesis.Z ψ_ω.standard ψ_ω` satisfies the global completed functional equation
   `Z(ψ_ω.standard, ψ_ω, s) = W_ω * Q_ω^(1/2 - s) * Z(ψ_ω⁻¹.standard, ψ_ω⁻¹, 1 - s)` for **every**
   `s ∈ ℂ` (including `s = 0` and `s = 1`), with `‖W_ω‖ = 1` and `0 < Q_ω`! -/
theorem all_hecke_twists_hasProd_entire_and_fe
    (T : MetacyclicTower p d M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    {σ₀ : letI := incAlg T.eKL; Gal(L/K)}
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL))
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hB_eq : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv))
    (ω : CFT.Hecke M)
    (S_bad' : Finset Nat.Primes) (hS_sub : S_bad ⊆ S_bad')
    (hω_unram : ∀ (v : FinPlace M), v.resPrime ∉ S_bad' → ω.Unramified v) :
    letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
    let ψ_ω : CFT.Hecke E := χ * ω.baseChange (inc T.eME)
    ψ_ω ≠ 1 ∧
      (∀ {s : ℂ}, 1 < s.re →
        HasProd
          (fun v : FinPlace M =>
            if hv : v.resPrime ∈ S_bad' then 1
            else (((B v (fun hm => hv (hS_sub hm))).twistHecke ω v (hω_unram v hv)).eulerDen v s)⁻¹)
          (ψ_ω.L (saturatedPlaces E S_bad') s)) ∧
      AnalyticOnNhd ℂ (ψ_ω.L (saturatedPlaces E S_bad')) Set.univ ∧
      AnalyticOnNhd ℂ (Thesis.Z ψ_ω.standard ψ_ω) Set.univ ∧
      ∃ (W : ℂ) (Q : ℝ), ‖W‖ = 1 ∧ 0 < Q ∧
        ∀ s : ℂ,
          Thesis.Z ψ_ω.standard ψ_ω s =
            W * (Q : ℂ) ^ ((1 / 2 : ℂ) - s) * Thesis.Z ψ_ω⁻¹.standard ψ_ω⁻¹ (1 - s) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  intro ψ_ω
  have hψ_ne1 : ψ_ω ≠ 1 := T.targetTwistHecke_ne_one χ hχ_nontriv ω
  have hψ_inv_ne1 : ψ_ω⁻¹ ≠ 1 := inv_ne_one.mpr hψ_ne1
  have hL_entire : AnalyticOnNhd ℂ (ψ_ω.L (saturatedPlaces E S_bad')) Set.univ :=
    fun _ _ => ψ_ω.L_analyticAt _ (fun h1 => absurd h1 hψ_ne1)
  have hZ_entire : AnalyticOnNhd ℂ (Thesis.Z ψ_ω.standard ψ_ω) Set.univ :=
    fun s _ => ψ_ω.test_standard.Z_analytic ψ_ω s (fun h1 => absurd h1 hψ_ne1)
  have hZinv_entire : AnalyticOnNhd ℂ (Thesis.Z ψ_ω⁻¹.standard ψ_ω⁻¹) Set.univ :=
    fun s _ => ψ_ω⁻¹.test_standard.Z_analytic ψ_ω⁻¹ s (fun h1 => absurd h1 hψ_inv_ne1)
  refine ⟨hψ_ne1, ?_, hL_entire, hZ_entire, ?_⟩
  · intro s hs
    let S_M' := saturatedPlaces M S_bad'
    have hoverE : overPlaces (inc T.eME) S_M' = saturatedPlaces E S_bad' :=
      overPlaces_saturatedPlaces T.eME S_bad'
    have hisL : (((ψ_ω.galois.toArtin).ind T.eME)).IsComplexL S_M'
        (ψ_ω.L (saturatedPlaces E S_bad')) := by
      refine Artin.IsComplexL.ind _ T.eME ?_
      rw [hoverE]
      exact Artin.IsComplexL.char _ (CFT.Hecke.match_galois ψ_ω)
    have hp := hisL.hasProd hs
    have hfac : Artin.Euler.factors ((ψ_ω.galois.toArtin).ind T.eME) S_M' s =
        fun v : FinPlace M =>
          if hv : v.resPrime ∈ S_bad' then 1
          else (((B v (fun hm => hv (hS_sub hm))).twistHecke ω v (hω_unram v hv)).eulerDen v s)⁻¹ := by
      funext v
      unfold Artin.Euler.factors
      by_cases hv : v.resPrime ∈ S_bad'
      · have hvM : v ∈ S_M' := (mem_saturatedPlaces (X := M)).mpr hv
        simp [hv, hvM]
      · have hvM : v ∉ S_M' := fun hmem => hv ((mem_saturatedPlaces (X := M)).mp hmem)
        have hv0 : v.resPrime ∉ S_bad := fun hm => hv (hS_sub hm)
        rw [ite_eq_right hvM, dite_eq_right hv]
        congr 1
        have hψ_unram : ∀ u ∈ Artin.above T.eME v, ψ_ω.Unramified u :=
          fun u hu => (hχ v hv0 u hu).mul
            ((hω_unram v hv).baseChange ((Artin.mem_above T.eME v).mp hu))
        have hpoly := T.map_localPoly_ind_eq_targetSatake_eulerPolynomial ψ_ω v
          (hdegL v hv0) hψ_unram
        rw [Artin.eulerDen, ← Polynomial.eval_map, hpoly, ← SatakeParameter.eulerDen]
        rw [hB_eq v hv0]
        unfold targetSatake
        have hcast :
            ((SatakeParameter.induceUnramifiedHecke T.eME χ v
                (above_relF_sum_of_tower_unramified T.eME T.eEL v (hdegL v hv0)).2
                (hχ v hv0)).cast T.finrank_ME).twistHecke ω v (hω_unram v hv) =
              ((SatakeParameter.induceUnramifiedHecke T.eME χ v
                (above_relF_sum_of_tower_unramified T.eME T.eEL v (hdegL v hv0)).2
                (hχ v hv0)).twistHecke ω v (hω_unram v hv)).cast T.finrank_ME := rfl
        rw [hcast, SatakeParameter.eulerDen_cast, SatakeParameter.eulerDen_cast,
          induceUnramifiedHecke_twistHecke]
    rwa [hfac] at hp
  · obtain ⟨W, Q, hW, hQ, _, hFE, _⟩ := hecke_Z_standard_completed_fe ψ_ω
    refine ⟨W, Q, hW, hQ, ?_⟩
    let rhs : ℂ → ℂ := fun s =>
      W * (Q : ℂ) ^ ((1 / 2 : ℂ) - s) * Thesis.Z ψ_ω⁻¹.standard ψ_ω⁻¹ (1 - s)
    have hrhs_entire : AnalyticOnNhd ℂ rhs Set.univ := by
      intro s _
      have hQ_ana : AnalyticAt ℂ (fun z : ℂ => (Q : ℂ) ^ ((1 / 2 : ℂ) - z)) s := by
        have hfn : (fun z : ℂ => (Q : ℂ) ^ ((1 / 2 : ℂ) - z)) =
            fun z : ℂ => Complex.exp (((Real.log Q : ℝ) : ℂ) * ((1 / 2 : ℂ) - z)) := by
          funext z
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hQ.ne'),
            ← Complex.ofReal_log hQ.le]
        rw [hfn]
        exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).cexp
      exact (analyticAt_const.mul hQ_ana).mul
        ((hZinv_entire (1 - s) (Set.mem_univ _)).comp (analyticAt_const.sub analyticAt_id))
    have hfreq : ∃ᶠ s in 𝓝[≠] (2 : ℂ), Thesis.Z ψ_ω.standard ψ_ω s = rhs s := by
      apply Filter.Eventually.frequently
      have hgt1 : ∀ᶠ s : ℂ in 𝓝[≠] (2 : ℂ), 1 < s.re :=
        eventually_nhdsWithin_of_eventually_nhds
          (Complex.continuous_re.continuousAt (Ioi_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)))
      filter_upwards [hgt1] with s hs
      have hs0 : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs; linarith
      have hs1 : s ≠ 1 := by intro h1; rw [h1, Complex.one_re] at hs; linarith
      exact hFE hs0 hs1
    have heq := hZ_entire.eqOn_of_preconnected_of_frequently_eq hrhs_entire
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) hfreq
    exact fun s => heq (Set.mem_univ s)

end MetacyclicTower

end CoboundaryOrderAndTwistedL


/-! ## Part V: Self-Rankin–Selberg Twist Invariance, Automatic Quotient Rigidity Package, and Master Unpinned Completed-Self-Rankin–Selberg Descent Theorems across All Four Flagship Metacyclic Families -/

section MasterCompletedRankinSelbergDescent

/-- Self-Rankin–Selberg tensor product `(S.twist u).tensor (S.twist u).conj` is invariant under
scaling by any unit-modulus scalar `u : ℂˣ` (`‖(u : ℂ)‖ = 1`). -/
theorem twist_tensor_twist_conj_of_norm_eq_one
    {n : ℕ} {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) (S : SatakeParameter n) :
    (S.twist u).tensor (S.twist u).conj = S.tensor S.conj := by
  have hu_mul : u * conjUnits u = 1 := by
    apply Units.ext
    simp only [Units.val_mul, conjUnits_val, Units.val_one]
    rw [mul_comm, Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
  have hsprod_map_both : ∀ (f g : ℂˣ → ℂˣ) (M₁ M₂ : Multiset ℂˣ),
      (M₁.map f) ×ˢ (M₂.map g) = (M₁ ×ˢ M₂).map (fun p : ℂˣ × ℂˣ => (f p.1, g p.2)) := by
    intro f g M₁ M₂
    induction M₁ using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [Multiset.cons_product, ih, Multiset.map_map]
  apply Subtype.ext
  change (((S.eigenvalues.map (fun α => u * α)) ×ˢ
      ((S.eigenvalues.map (fun α => u * α)).map conjUnits)).map
        (fun p : ℂˣ × ℂˣ => p.1 * p.2)) =
    ((S.eigenvalues ×ˢ (S.eigenvalues.map conjUnits)).map (fun p : ℂˣ × ℂˣ => p.1 * p.2))
  have hconj_map :
      ((S.eigenvalues.map (fun α => u * α)).map conjUnits) =
        (S.eigenvalues.map conjUnits).map (fun β => conjUnits u * β) := by
    simp [Multiset.map_map]
  rw [hconj_map, hsprod_map_both _ _ S.eigenvalues (S.eigenvalues.map conjUnits), Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  dsimp only [Function.comp_apply]
  calc (u * p.1) * (conjUnits u * p.2)
      = (u * conjUnits u) * (p.1 * p.2) := mul_mul_mul_comm u p.1 (conjUnits u) p.2
    _ = p.1 * p.2 := by rw [hu_mul, one_mul]

/-- Twisting a `SatakeParameter` by any finite-order unramified Hecke character `η : CFT.Hecke K`
leaves its self-Rankin–Selberg tensor product `(S ⊗ η) ⊗ (S ⊗ η)^∨` identically unchanged. -/
theorem twistHecke_tensor_twistHecke_conj
    {K : Type*} [Field K] [NumberField K]
    (η : CFT.Hecke K) (v : FinPlace K) (hη : η.Unramified v)
    {n : ℕ} (S : SatakeParameter n) :
    ((S.twistHecke η v hη).tensor (S.twistHecke η v hη).conj) = S.tensor S.conj := by
  unfold SatakeParameter.twistHecke
  refine twist_tensor_twist_conj_of_norm_eq_one ?_ S
  change ‖(η.euler v : ℂ)‖ = 1
  rw [hη.euler_eq]
  exact CFT.Hecke.norm_coe_component _ _ _

/-- Completed self-Rankin–Selberg analytic package for an unramified local Satake family
`B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p` of a unitary cuspidal automorphic
representation `Π` of `GL_p(𝔸_M)` over a number field `M`:
- `N` (`= L^{S_bad}(s, Π × Π^∨)`) is meromorphic on `{s | 1/2 - η < s.re}` (`η > 0`), analytic on
  `{s | 1/2 < s.re ∧ s ≠ 1}` with a simple pole at `s = 1`, and equals the Euler product of
  `(((B v hv).tensor (B v hv).conj).eulerDen v s)⁻¹` on `{s | σ₁ < s.re}` (`1 ≤ σ₁`);
- On the critical line `s = 1/2 + i t`, `N` satisfies the classical completed Rankin–Selberg
  functional equation with **arbitrary** complex archimedean `Gammaℝ` shifts `ν_N : Multiset ℂ`
  of total degree `ν_N.card = p^2 * [M : ℚ]` and `(ν_N.sum).im = 0` (no Galois-type `{0, 1}`-parity
  or integrality assumption on `Π_∞`; `(ν_N.sum).im = 0` holds automatically for any self-conjugate
  shift multiset such as `{μ_j + conj μ_k}`), root number `W_N` (`‖W_N‖ = 1`), exponential drift
  `b_N`, and finite bad-place linear factors `(q_N, f_N, u_N)` with `q_N j ∈ S_bad` and `0 < f_N j`.

Discharged for any unitary cuspidal `Π` on `GL_p(𝔸_M)` by the classical Track 1 (`gln-automorphic`
Item 2) Rankin–Selberg theorems:
1. Meromorphic continuation & completed functional equation of `Λ(s, Π × Π^∨)` (Jacquet,
   Piatetski-Shapiro & Shalika, *Amer. J. Math.* **105** (1983), 367–464; since `(L_∞(s))⁻¹` and
   the finite bad-place JPSS inverse-polynomial generators `P_v(q_v^{-s})` of
   `RankinSelberg.existsUnique_equalRank_LFactor` are entire on `ℂ`, dividing `Λ` by them preserves
   analyticity on `ℂ \ {0, 1}`);
2. Simple pole at `s = 1` for unitary cuspidal self-convolutions (Jacquet & Shalika, *Amer. J.
   Math.* **103** (1981), §4; Moeglin & Waldspurger, *Ann. Sci. Éc. Norm. Sup.* **22** (1989),
   605–674). -/
structure CompletedSelfRSData
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p) where
  η : ℝ
  hη : 0 < η
  σ₁ : ℝ
  hσ₁ : 1 ≤ σ₁
  N : ℂ → ℂ
  hN_mero : MeromorphicOn N {s : ℂ | 1 / 2 - η < s.re}
  hN_ana : ∀ {s : ℂ}, 1 / 2 < s.re → s ≠ 1 → AnalyticAt ℂ N s
  hN_pole1 : meromorphicOrderAt N 1 = ((-1 : ℤ) : WithTop ℤ)
  hN_euler : ∀ {s : ℂ}, σ₁ < s.re →
    HasProd
      (fun v : FinPlace M =>
        if hv : v.resPrime ∈ S_bad then 1
        else (((B v hv).tensor (B v hv).conj).eulerDen v s)⁻¹)
      (N s)
  W_N : ℂ
  hW_N : ‖W_N‖ = 1
  b_N : ℝ
  ν_N : Multiset ℂ
  hν_card : ν_N.card = p ^ 2 * Module.finrank ℚ M
  hν_im : (ν_N.sum).im = 0
  J_N : ℕ
  q_N : Fin J_N → Nat.Primes
  hq_N : ∀ j : Fin J_N, q_N j ∈ S_bad
  f_N : Fin J_N → ℕ
  hf_N : ∀ j : Fin J_N, 0 < f_N j
  u_N : Fin J_N → ℂ
  hN_fe : ∀ᵐ (t : ℝ) ∂volume,
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    (ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod *
      N s *
      (∏ j : Fin J_N, (1 - u_N j *
        Complex.exp (↑((f_N j : ℝ) * Real.log ((q_N j).val : ℝ) * t) * Complex.I))) =
    W_N * Complex.exp (↑(b_N * t) * Complex.I) *
      (ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod *
      N (1 - s) *
      (∏ j : Fin J_N, (1 - conj (u_N j) *
        Complex.exp (↑(-(f_N j : ℝ) * Real.log ((q_N j).val : ℝ) * t) * Complex.I)))

/-- Central-character twist invariance of `CompletedSelfRSData`: twisting `B` by any finite-order
Hecke character `η : CFT.Hecke M` unramified outside `S_bad` preserves `CompletedSelfRSData` with
the exact same self-Rankin–Selberg `L`-function `N`. -/
def CompletedSelfRSData.twistHecke
    {M : Type*} [Field M] [NumberField M]
    {S_bad : Finset Nat.Primes} {p : ℕ}
    {B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p}
    (rs : CompletedSelfRSData S_bad B)
    (η_char : CFT.Hecke M)
    (hη_unram : ∀ (v : FinPlace M), v.resPrime ∉ S_bad → η_char.Unramified v) :
    CompletedSelfRSData S_bad
      (fun v hv => (B v hv).twistHecke η_char v (hη_unram v hv)) :=
  { η := rs.η
    hη := rs.hη
    σ₁ := rs.σ₁
    hσ₁ := rs.hσ₁
    N := rs.N
    hN_mero := rs.hN_mero
    hN_ana := rs.hN_ana
    hN_pole1 := rs.hN_pole1
    hN_euler := fun {s} hs => by
      have hp := rs.hN_euler hs
      refine hp.congr fun F => Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : v.resPrime ∈ S_bad
      · simp [hv]
      · simp only [dite_eq_right hv]
        rw [twistHecke_tensor_twistHecke_conj]
    W_N := rs.W_N
    hW_N := rs.hW_N
    b_N := rs.b_N
    ν_N := rs.ν_N
    hν_card := rs.hν_card
    hν_im := rs.hν_im
    J_N := rs.J_N
    q_N := rs.q_N
    hq_N := rs.hq_N
    f_N := rs.f_N
    hf_N := rs.hf_N
    u_N := rs.u_N
    hN_fe := rs.hN_fe }

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- For every Galois subextension `M ≤ M' ≤ K` inside `T : MetacyclicTower p d M K E L`,
`Nat.card (Abelianization Gal(M'/M))` automatically divides `p - 1` (since
`|Abelianization Gal(M'/M)| ∣ |Gal(M'/M)| = [M' : M] ∣ [K : M] = d ∣ (p - 1)`). -/
theorem card_abelianization_dvd_pred_prime
    (T : MetacyclicTower p d M K E L)
    {M' : IntermediateField ℚ ℂ} [NumberField M']
    (eMM' : M ≤ M') (eM'K : M' ≤ K)
    [letI := incAlg eMM'; IsGalois M M'] :
    letI := incAlg eMM'
    Nat.card (Abelianization Gal(M'/M)) ∣ (p - 1) := by
  let := T.instFintypeNonidOrbit
  let := incAlg eMM'
  let := incAlg eM'K
  let := incAlg T.eMK
  let := incAlg T.eME
  let := incAlg T.eEL
  let := incAlg T.eKL
  let := incAlg T.eML
  have : IsScalarTower M M' K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower M K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower M E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsGalois K L := T.galKL
  have : IsGalois E L := T.galEL
  -- Step 1: `Nat.card (Abelianization Gal(M'/M)) ∣ Nat.card Gal(M'/M)`
  have hdvd1 : Nat.card (Abelianization Gal(M'/M)) ∣ Nat.card Gal(M'/M) := by
    have hlag := Subgroup.card_mul_index (commutator Gal(M'/M))
    change Nat.card (commutator Gal(M'/M)) * Nat.card (Abelianization Gal(M'/M)) =
      Nat.card Gal(M'/M) at hlag
    exact ⟨Nat.card (commutator Gal(M'/M)), by rw [mul_comm, hlag]⟩
  -- Step 2: `Nat.card Gal(M'/M) = [M' : M] ∣ [K : M] = d`
  have hdvd2 : Nat.card Gal(M'/M) ∣ d := by
    rw [IsGalois.card_aut_eq_finrank M M']
    exact ⟨Module.finrank M' K, (Module.finrank_mul_finrank M M' K).trans T.finrank_MK |>.symm⟩
  -- Step 3: `d ∣ (p - 1)` via `Fintype.card T.NonidOrbit * d + 1 = p`
  have hdvd3 : d ∣ (p - 1) := by
    have hML : Module.finrank M L = d * p := by
      rw [← Module.finrank_mul_finrank M K L, T.finrank_MK, T.finrank_KL]
    have hEL : Module.finrank E L = d := by
      have hmul : p * Module.finrank E L = p * d := by
        calc p * Module.finrank E L
            = Module.finrank M E * Module.finrank E L := by rw [T.finrank_ME]
          _ = Module.finrank M L := Module.finrank_mul_finrank M E L
          _ = d * p := hML
          _ = p * d := mul_comm d p
      exact Nat.mul_left_cancel T.hp_prime.pos hmul
    have hcard_EL : Fintype.card Gal(L/E) = d := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank E L, hEL]
    have hcard_KL : Fintype.card Gal(L/K) = p := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L, T.finrank_KL]
    let : Fintype T.NonidGalKL := T.instFintypeNonidGalKL
    have hcard_nonid : Fintype.card T.NonidGalKL + 1 = p := by
      classical
      let eOpt : Option T.NonidGalKL ≃ Gal(L/K) :=
        { toFun := fun o => match o with
            | none => 1
            | some x => x.1
          invFun := fun g => if hg : g = 1 then none else some ⟨g, hg⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some x =>
              dsimp only
              rw [dite_eq_right x.2]
              exact congrArg some (Subtype.ext rfl)
          right_inv := fun g => by
            by_cases hg : g = 1 <;> simp [hg] }
      have hc := Fintype.card_congr eOpt
      rw [Fintype.card_option, hcard_KL] at hc
      exact hc
    have hprod := Fintype.card_congr T.orbitProdEquiv
    rw [Fintype.card_prod, hcard_EL, mul_comm] at hprod
    exact ⟨Fintype.card T.NonidOrbit, by omega⟩
  exact dvd_trans hdvd1 (dvd_trans hdvd2 hdvd3)

private lemma norm_lt_one_one_sub_cexp_ne_zero {u : ℂ} (hu : ‖u‖ < 1) (θ : ℝ) :
    1 - u * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  have heq : u * Complex.exp ((θ : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm := congrArg Norm.norm heq
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hnorm
  linarith

/-- **Automatic Analytic Rigidity Package Assembly from `CompletedSelfRSData`**:
Given `rs : CompletedSelfRSData S_bad B` and base-change matching `hbc` along `eMM' : M ≤ M'`
(`M' ≤ K`), automatically constructs `U = toMeromorphicNFOn (rs.N / T.mackeyDenominatorL S_bad χ) Ω`,
combined bad-place factors `(q_bad, f_bad, u_bad)` with unconditional `hae_nz`, and archimedean
phase limit `(E_arch, c₀, b₀)` with `‖c₀‖ = 1` and `Tendsto E_arch atTop (𝓝 c₀)` satisfying
`hFE_arch` a.e. on the critical line. -/
theorem completedSelfRS_rigidity_package
    (T : MetacyclicTower p d M K E L)
    {M' : IntermediateField ℚ ℂ} [NumberField M']
    (eMM' : M ≤ M') (eM'K : M' ≤ K)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    {σ₀ : letI := incAlg T.eKL; Gal(L/K)}
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL))
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v' ∈ Artin.above eMM' v,
        (B v hv).baseChange (inc eMM') v' =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMM') v')
    (rs : CompletedSelfRSData S_bad B) :
    ∃ (U : ℂ → ℂ) (L_bad : ℕ) (q_bad : Fin L_bad → Nat.Primes)
      (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
      (E_arch : ℝ → ℂ) (c₀ : ℂ) (b₀ : ℝ),
      MeromorphicNFOn U {s : ℂ | 1 / 2 - rs.η < s.re} ∧
      AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, rs.σ₁ < s.re →
        U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
          (saturatedGoodPrimeLogCoeff S_bad
            (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
            Complex.exp (-(primePowLog pk : ℂ) * s))) ∧
      (∀ l : Fin L_bad, q_bad l ∈ S_bad) ∧
      (∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
        ∀ᵐ (t : ℝ) ∂volume,
          1 - u_bad l *
            Complex.exp (↑((f_bad l : ℝ) * Real.log ((q_bad l).val : ℝ) * t) * Complex.I) ≠ 0) ∧
      ‖c₀‖ = 1 ∧
      Tendsto E_arch atTop (𝓝 c₀) ∧
      (∀ᵐ (t : ℝ) ∂volume,
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          conj (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∏ l : Fin L_bad,
            (1 - conj (u_bad l) *
                Complex.exp (↑(-(f_bad l : ℝ) * Real.log ((q_bad l).val : ℝ) * t) * Complex.I)) /
              (1 - u_bad l *
                Complex.exp (↑((f_bad l : ℝ) * Real.log ((q_bad l).val : ℝ) * t) * Complex.I))) =
          E_arch t * Complex.exp (↑(b₀ * t) * Complex.I)) := by
  let Ω : Set ℂ := {s : ℂ | 1 / 2 - rs.η < s.re}
  let D : ℂ → ℂ := T.mackeyDenominatorL S_bad χ
  let U : ℂ → ℂ := toMeromorphicNFOn (fun s => rs.N s / D s) Ω
  have hB_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ β ∈ (B v hv).eigenvalues, ‖(β : ℂ)‖ ≤ 1 :=
    fun v hv β hβ =>
      (T.norm_eigenvalues_eq_one_of_baseChange_targetSatake eMM' eM'K χ v
        (hdegL v hv) (hχ v hv) (B v hv) (hbc v hv) β hβ).le
  obtain ⟨hU_mero, hU_ana, hU_eval, hU_exp⟩ :=
    T.mackeyQuotient_mero_ana_and_exp_eq S_bad χ hdegL hχ hχ_nontriv B hB_unit
      rs.hη rs.hσ₁ rs.N rs.hN_mero rs.hN_ana rs.hN_pole1 rs.hN_euler
  obtain ⟨hD_mero_all, _, hD_half, _⟩ :=
    T.mackeyDenominatorL_properties_and_hasProd S_bad χ hdegL hχ hχ_nontriv
  obtain ⟨W_D, b_D, L_D, q_D, f_D, u_D, hW_D, hq_D, hf_D, hu_D_lt, hD_fe⟩ :=
    T.mackeyDenominatorL_criticalLine_fe S_bad χ
  -- Combined bad-place list on `Fin (rs.J_N + L_D)`
  let L_bad : ℕ := rs.J_N + L_D
  let q_bad : Fin L_bad → Nat.Primes := Fin.addCases rs.q_N q_D
  let f_bad : Fin L_bad → ℕ := Fin.addCases rs.f_N f_D
  let w_N : Fin rs.J_N → ℂ := fun j => if rs.u_N j = 0 then 0 else (conj (rs.u_N j))⁻¹
  let c_N : Fin rs.J_N → ℂ := fun j => if rs.u_N j = 0 then 1 else rs.u_N j / conj (rs.u_N j)
  let β_N : Fin rs.J_N → ℝ := fun j =>
    if rs.u_N j = 0 then 0 else 2 * ((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ))
  let u_bad : Fin L_bad → ℂ := Fin.addCases w_N u_D
  have hq_bad : ∀ l : Fin L_bad, q_bad l ∈ S_bad := by
    intro l
    refine Fin.addCases (fun j => ?_) (fun k => ?_) l
    · simpa [q_bad] using rs.hq_N j
    · simpa [q_bad] using hq_D k
  have hf_bad : ∀ l : Fin L_bad, 0 < f_bad l := by
    intro l
    refine Fin.addCases (fun j => ?_) (fun k => ?_) l
    · simpa [f_bad] using rs.hf_N j
    · simpa [f_bad] using hf_D k
  have hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log ((q_bad l).val : ℝ) * t) * Complex.I) ≠ 0 :=
    fun l _ => ae_one_sub_unit_mul_cexp_ne_zero (q_bad l) (hf_bad l) (u_bad l)
  -- Archimedean limit `(E_arch, c₀, b₀)` for arbitrary complex shifts `rs.ν_N`
  have hc_N_norm : ∀ j : Fin rs.J_N, ‖c_N j‖ = 1 := fun j =>
    (badPlace_reciprocal_linear_factor_uniform (rs.u_N j)
      ((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ))).1
  let c_pref : ℂ := (rs.W_N / W_D) / (∏ j : Fin rs.J_N, c_N j)
  have hc_pref_norm : ‖c_pref‖ = 1 := by
    dsimp [c_pref]
    rw [norm_div, norm_div, rs.hW_N, hW_D, div_one, norm_prod,
      Finset.prod_eq_one (fun j _ => hc_N_norm j), div_one]
  let c_arch_N : ℂ := Complex.exp (↑(-(Real.pi / 2 * (rs.ν_N.sum).re)) * Complex.I)
  obtain ⟨hc_arch_N_norm, hlim_arch_N⟩ :=
    tendsto_general_complex_shift_gammaR_ratio rs.ν_N rs.hν_im
  let E_arch : ℝ → ℂ := fun t =>
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    c_pref *
      ((((rs.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod /
          (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod) /
        (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (p ^ 2 * Module.finrank ℚ M)) /
      (gammaRShiftFERatio 1 t) ^ (T.mackeyShiftOneCount χ))
  let c₀ : ℂ := c_pref * (c_arch_N / (-Complex.I) ^ (T.mackeyShiftOneCount χ))
  let b₀ : ℝ := rs.b_N - b_D - ∑ j : Fin rs.J_N, β_N j
  have hc₀_norm : ‖c₀‖ = 1 := by
    dsimp [c₀]
    rw [norm_mul, hc_pref_norm, one_mul, norm_div, hc_arch_N_norm,
      norm_pow, norm_neg, Complex.norm_I, one_pow, div_one]
  have hE_arch : Tendsto E_arch atTop (𝓝 c₀) := by
    dsimp [E_arch, c₀]
    have hI_pow_ne : (-Complex.I) ^ (T.mackeyShiftOneCount χ) ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    have hlim1 : Tendsto (fun t => (gammaRShiftFERatio 1 t) ^ (T.mackeyShiftOneCount χ))
        atTop (𝓝 ((-Complex.I) ^ (T.mackeyShiftOneCount χ))) :=
      (show Tendsto (gammaRShiftFERatio 1) atTop (𝓝 (-Complex.I)) by
        simpa using tendsto_gammaRShiftFERatio 1).pow (T.mackeyShiftOneCount χ)
    have hlim_N' : Tendsto
        (fun t : ℝ =>
          let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
          (((rs.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod /
              (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod) /
            (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (p ^ 2 * Module.finrank ℚ M)))
        atTop (𝓝 c_arch_N) := by
      simpa only [← rs.hν_card] using hlim_arch_N
    exact tendsto_const_nhds.mul (hlim_N'.div hlim1 hI_pow_ne)
  refine ⟨U, L_bad, q_bad, f_bad, u_bad, E_arch, c₀, b₀,
    hU_mero, hU_ana, hU_exp, hq_bad, hae_nz, hc₀_norm, hE_arch, ?_⟩
  -- Critical-line a.e. assembly
  have hΩ_conn : IsPreconnected Ω :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (1 / 2 - rs.η)).isPreconnected
  have hline : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ∈ Ω := by
    intro t; change 1 / 2 - rs.η < ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re
    simp [rs.hη]
  -- 1. Automatic Schwarz reflection for `N_nf := toMeromorphicNFOn rs.N Ω`
  let N_nf : ℂ → ℂ := toMeromorphicNFOn rs.N Ω
  have hN_nf_mero : MeromorphicNFOn N_nf Ω := meromorphicNFOn_toMeromorphicNFOn rs.N Ω
  have hN_nf_real : ∀ x : ℝ, rs.σ₁ < x → conj (N_nf (x : ℂ)) = N_nf (x : ℂ) := by
    intro x hx
    have hx_gt1 : 1 < (x : ℂ).re := by rw [Complex.ofReal_re]; linarith [rs.hσ₁]
    have hx_Ω : (x : ℂ) ∈ Ω := by
      change 1 / 2 - rs.η < (x : ℂ).re; rw [Complex.ofReal_re]; linarith [rs.hη, rs.hσ₁]
    have hx_ne1 : (x : ℂ) ≠ 1 := by
      intro h1; rw [h1, Complex.one_re] at hx_gt1; exact lt_irrefl 1 hx_gt1
    have hx_ana : AnalyticAt ℂ rs.N (x : ℂ) := rs.hN_ana (by linarith) hx_ne1
    have hnf_eq : N_nf (x : ℂ) = rs.N (x : ℂ) := by
      dsimp [N_nf]
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt rs.hN_mero hx_Ω,
        toMeromorphicNFAt_eq_self.mpr hx_ana.meromorphicNFAt]
    rw [hnf_eq]
    refine conj_hasProd_real_eq (fun v => ?_) (rs.hN_euler (by rw [Complex.ofReal_re]; exact hx))
    by_cases hv : v.resPrime ∈ S_bad
    · simp [hv]
    · simp only [dite_eq_right hv, map_inv₀]
      rw [conj_eulerDen_tensor_conj_ofReal]
  have hN_nf_crit_conj : ∀ t : ℝ,
      N_nf (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        conj (N_nf ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    (meromorphicNFOn_conj_eq_of_real_on_ray (by linarith [rs.hη, rs.hσ₁] : 1 / 2 - rs.η ≤ rs.σ₁)
      hN_nf_mero hN_nf_real).2 (by linarith [rs.hη])
  -- 2. `rs.N` is analytic at both `s(t)` and `1 - s(t)` for a.e. `t ∈ ℝ`
  have hae_N_ana : ∀ᵐ (t : ℝ) ∂volume,
      AnalyticAt ℂ rs.N ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    ae_analyticAt_of_meromorphicOn_criticalLine hline rs.hN_mero
  have hae_N_ana_neg : ∀ᵐ (t : ℝ) ∂volume,
      AnalyticAt ℂ rs.N (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    let P : Set ℝ := {t : ℝ | ¬ AnalyticAt ℂ rs.N ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)}
    have hP_cnt : P.Countable := by
      refine countable_of_locally_isolated_real fun t _ => ?_
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      have hev := (rs.hN_mero s (hline t)).eventually_analyticAt
      have hcont : Continuous (fun t' : ℝ => (1 / 2 : ℂ) + (t' : ℂ) * Complex.I) := by fun_prop
      have htend : Tendsto (fun t' : ℝ => (1 / 2 : ℂ) + (t' : ℂ) * Complex.I)
          (𝓝[≠] t) (𝓝[≠] s) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t' ht' heq
        have him := congrArg Complex.im heq
        have h1 : ((1 / 2 : ℂ) + (t' : ℂ) * Complex.I).im = t' := by
          change (1 / 2 : ℂ).im + ((t' : ℂ) * Complex.I).im = t'
          rw [show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]; simp
        have h2 : s.im = t := by
          change (1 / 2 : ℂ).im + ((t : ℂ) * Complex.I).im = t
          rw [show (1 / 2 : ℂ).im = 0 by norm_num, zero_add]; simp
        rw [h1, h2] at him
        exact ht' him
      filter_upwards [htend.eventually hev] with t' ht' hnot
      exact hnot ht'
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ AnalyticAt ℂ rs.N (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))} ⊆
        Neg.neg '' P := by
      intro t ht
      refine ⟨-t, ?_, neg_neg t⟩
      intro hana
      apply ht
      have heq_s : 1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
          (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rwa [heq_s]
    exact measure_mono_null hsub ((hP_cnt.image Neg.neg).measure_zero volume)
  -- 3. `D` is analytic at `s(t)` for every `t ∈ ℝ`, and both `rs.N` and `D` are a.e. nonzero
  have hD_ana_crit : ∀ t : ℝ, AnalyticAt ℂ D ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
    let : Fintype T.NonidOrbit := T.instFintypeNonidOrbit
    intro t
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    have hs_ne1 : s ≠ 1 := by
      intro h1; have := congrArg Complex.re h1; dsimp [s] at this; simp at this
    have hE_a : AnalyticAt ℂ ((1 : CFT.Hecke E).L (saturatedPlaces E S_bad)) s :=
      (1 : CFT.Hecke E).L_analyticAt _ (fun _ => hs_ne1)
    have hprod_a : AnalyticAt ℂ
        (fun z => ∏ o : T.NonidOrbit,
          (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad) z) s := by
      have hfn : (fun z => ∏ o : T.NonidOrbit,
          (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad) z) =
        ∏ o : T.NonidOrbit, (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad) := by
        ext z; simp
      rw [hfn]
      exact Finset.prod_induction _ (fun f => AnalyticAt ℂ f s)
        (fun _ _ hf hg => hf.mul hg) analyticAt_const
        (fun o _ => (T.coboundaryHecke χ (T.orbitRep o)).L_analyticAt _ (fun _ => hs_ne1))
    exact hE_a.mul hprod_a
  let s₀ : ℂ := ((rs.σ₁ + 1 : ℝ) : ℂ)
  have hs₀_re_σ₁ : rs.σ₁ < s₀.re := by dsimp [s₀]; simp
  have hs₀_gt_half : 1 / 2 < s₀.re := by linarith [rs.hσ₁]
  have hs₀_Ω : s₀ ∈ Ω := by change 1 / 2 - rs.η < s₀.re; linarith [rs.hη]
  have hs₀_ne1 : s₀ ≠ 1 := by
    intro h1; have := congrArg Complex.re h1; rw [Complex.one_re] at this; linarith [rs.hσ₁]
  have hDs₀_ne : D s₀ ≠ 0 := (hD_half hs₀_gt_half hs₀_ne1).2
  have hNs₀_ne : rs.N s₀ ≠ 0 := by
    have hUs₀_ne : U s₀ ≠ 0 := by
      change toMeromorphicNFOn (fun s => rs.N s / T.mackeyDenominatorL S_bad χ s)
        {s : ℂ | 1 / 2 - rs.η < s.re} s₀ ≠ 0
      rw [hU_exp s₀ hs₀_re_σ₁]; exact Complex.exp_ne_zero _
    have hUs₀_eq : U s₀ = rs.N s₀ / D s₀ := hU_eval s₀ hs₀_gt_half hs₀_ne1
    rw [hUs₀_eq] at hUs₀_ne
    exact (div_ne_zero_iff.mp hUs₀_ne).1
  have hae_D_ne : ∀ᵐ (t : ℝ) ∂volume, D ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    have hD_ord : meromorphicOrderAt D s₀ ≠ ⊤ := by
      rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hD_mero_all s₀)]
      exact eventually_nhdsWithin_of_eventually_nhds
        (((hD_half hs₀_gt_half hs₀_ne1).1.continuousAt.ne_iff_eventually_ne
          continuousAt_const).mp hDs₀_ne)
    exact ae_meromorphicOn_criticalLine_ne_zero hΩ_conn hline
      (fun z _ => hD_mero_all z) hs₀_Ω hD_ord
  have hae_N_ne : ∀ᵐ (t : ℝ) ∂volume, rs.N ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    have hN_ord : meromorphicOrderAt rs.N s₀ ≠ ⊤ := by
      rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (rs.hN_mero s₀ hs₀_Ω)]
      exact eventually_nhdsWithin_of_eventually_nhds
        (((rs.hN_ana hs₀_gt_half hs₀_ne1).continuousAt.ne_iff_eventually_ne
          continuousAt_const).mp hNs₀_ne)
    exact ae_meromorphicOn_criticalLine_ne_zero hΩ_conn hline rs.hN_mero hs₀_Ω hN_ord
  have hae_j_ne : ∀ᵐ (t : ℝ) ∂volume, ∀ j : Fin rs.J_N,
      1 - rs.u_N j *
        Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I) ≠ 0 :=
    eventually_all.mpr fun j =>
      ae_one_sub_unit_mul_cexp_ne_zero (rs.q_N j) (rs.hf_N j) (rs.u_N j)
  have hae_w_ne : ∀ᵐ (t : ℝ) ∂volume, ∀ j : Fin rs.J_N,
      1 - w_N j *
        Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I) ≠ 0 :=
    eventually_all.mpr fun j =>
      ae_one_sub_unit_mul_cexp_ne_zero (rs.q_N j) (rs.hf_N j) (w_N j)
  have hae_arch_ne : ∀ᵐ (t : ℝ) ∂volume,
      (rs.ν_N.map (fun ν : ℂ =>
        Complex.Gammaℝ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + ν))).prod ≠ 0 := by
    classical
    let S_im : Finset ℝ := rs.ν_N.toFinset.image (fun ν : ℂ => -ν.im)
    have hnull : volume (S_im : Set ℝ) = 0 := S_im.finite_toSet.countable.measure_zero volume
    have hev : ∀ᵐ (t : ℝ) ∂volume, t ∉ (S_im : Set ℝ) := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [hev] with t ht
    intro h0
    rcases Multiset.prod_eq_zero_iff.mp h0 with hmem
    rcases Multiset.mem_map.mp hmem with ⟨ν, hν, hG0⟩
    have ht_ne : t + ν.im ≠ 0 := by
      intro heq
      apply ht
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨ν, Multiset.mem_toFinset.mpr hν, by linarith⟩
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hG_ne : Complex.Gammaℝ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + ν) ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hpi_ne)) (Complex.Gamma_ne_zero ?_)
      intro k hk
      have him := congrArg Complex.im hk
      simp at him
      exact ht_ne him
    exact hG_ne hG0
  -- 4. Pointwise algebraic combination on the full-measure intersection
  filter_upwards [rs.hN_fe, hae_N_ana, hae_N_ana_neg, hae_D_ne, hae_N_ne, hae_j_ne, hae_w_ne,
      hae_arch_ne]
    with t hN_fe_t hN_ana_t hN_ana_neg_t hD_ne_t hN_ne_t hj_ne_t hw_ne_t harch_ne_t
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  change (U s / conj (U s)) *
      (∏ l : Fin (rs.J_N + L_D),
        (1 - conj (u_bad l) *
            Complex.exp (↑(-(f_bad l : ℝ) * Real.log ((q_bad l).val : ℝ) * t) * Complex.I)) /
          (1 - u_bad l *
            Complex.exp (↑((f_bad l : ℝ) * Real.log ((q_bad l).val : ℝ) * t) * Complex.I))) =
    E_arch t * Complex.exp (↑(b₀ * t) * Complex.I)
  -- Evaluate `U s = rs.N s / D s` and `rs.N (1 - s) = conj (rs.N s)`
  have hND_ana : AnalyticAt ℂ (fun z => rs.N z / D z) s :=
    hN_ana_t.div (hD_ana_crit t) hD_ne_t
  have hND_mero : MeromorphicOn (fun z => rs.N z / D z) Ω :=
    rs.hN_mero.div (fun z _ => hD_mero_all z)
  have hUs_eq : U s = rs.N s / D s := by
    dsimp [U]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hND_mero (hline t),
      toMeromorphicNFAt_eq_self.mpr hND_ana.meromorphicNFAt]
  have h1s_Ω : 1 - s ∈ Ω := by
    have heq_s : 1 - s = (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by dsimp [s]; push_cast; ring
    rw [heq_s]; exact hline (-t)
  have hN_conj_t : rs.N (1 - s) = conj (rs.N s) := by
    have h1 : N_nf s = rs.N s := by
      dsimp [N_nf]
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt rs.hN_mero (hline t),
        toMeromorphicNFAt_eq_self.mpr hN_ana_t.meromorphicNFAt]
    have h2 : N_nf (1 - s) = rs.N (1 - s) := by
      dsimp [N_nf]
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt rs.hN_mero h1s_Ω,
        toMeromorphicNFAt_eq_self.mpr hN_ana_neg_t.meromorphicNFAt]
    have h3 := hN_nf_crit_conj t
    change N_nf (1 - s) = conj (N_nf s) at h3
    rwa [h1, h2] at h3
  dsimp only at hN_fe_t harch_ne_t
  change (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod * rs.N s * _ =
    _ * (rs.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod * rs.N (1 - s) * _ at hN_fe_t
  rw [hN_conj_t] at hN_fe_t
  -- Nonvanishing of all factors
  change rs.N s ≠ 0 at hN_ne_t
  change D s ≠ 0 at hD_ne_t
  have hcN_ne_t : conj (rs.N s) ≠ 0 := fun h0 => by
    apply hN_ne_t
    have hc := congrArg conj h0
    rw [starRingEnd_self_apply, map_zero] at hc
    exact hc
  have hcD_ne_t : conj (D s) ≠ 0 := fun h0 => by
    apply hD_ne_t
    have hc := congrArg conj h0
    rw [starRingEnd_self_apply, map_zero] at hc
    exact hc
  obtain ⟨hGs0, hG1s0⟩ := gammaR_crit_add_nat_ne_zero t 0
  simp only [Nat.cast_zero, add_zero] at hGs0 hG1s0
  change Complex.Gammaℝ s ≠ 0 at hGs0
  change Complex.Gammaℝ (1 - s) ≠ 0 at hG1s0
  obtain ⟨hGs1, hG1s1⟩ := gammaR_crit_add_nat_ne_zero t 1
  simp only [Nat.cast_one] at hGs1 hG1s1
  change Complex.Gammaℝ (s + 1) ≠ 0 at hGs1
  change Complex.Gammaℝ (1 - s + 1) ≠ 0 at hG1s1
  have hGR_pow_ne :
      (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (p ^ 2 * Module.finrank ℚ M) ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hG1s0 hGs0)
  have hshift1_ne : gammaRShiftFERatio 1 t ≠ 0 := by
    unfold gammaRShiftFERatio
    dsimp only
    simp only [Nat.cast_one]
    exact div_ne_zero (div_ne_zero hG1s1 hGs1) (div_ne_zero hG1s0 hGs0)
  have hWD_ne : W_D ≠ 0 := fun h0 => by rw [h0, norm_zero] at hW_D; norm_num at hW_D
  have hc_N_ne : ∀ j : Fin rs.J_N, c_N j ≠ 0 := fun j h0 => by
    have hn := hc_N_norm j; rw [h0, norm_zero] at hn; norm_num at hn
  -- Nonvanishing of bad-place products for `N` and `D`
  have hconj_exp_neg : ∀ (ω : ℝ) (u : ℂ),
      conj (1 - u * Complex.exp (↑(ω * t) * Complex.I)) =
        1 - conj u * Complex.exp (↑(-ω * t) * Complex.I) := by
    intro ω u
    rw [map_sub, map_one, map_mul, ← Complex.exp_conj]
    apply congrArg (fun z => 1 - conj u * Complex.exp z)
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hN_lhs_prod_ne :
      (∏ j : Fin rs.J_N, (1 - rs.u_N j *
        Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hj_ne_t j
  have hN_rhs_prod_ne :
      (∏ j : Fin rs.J_N, (1 - conj (rs.u_N j) *
        Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h1 := hconj_exp_neg ((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ)) (rs.u_N j)
    rw [show -((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ)) =
      -(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) by ring] at h1
    rw [← h1]
    intro h0; exact hj_ne_t j (by simpa using congrArg conj h0)
  have hD_lhs_prod_ne :
      (∏ k : Fin L_D, (1 - u_D k *
        Complex.exp (↑((f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t) * Complex.I))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ =>
      norm_lt_one_one_sub_cexp_ne_zero (hu_D_lt k)
        ((f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t)
  have hD_rhs_prod_ne :
      (∏ k : Fin L_D, (1 - conj (u_D k) *
        Complex.exp (↑(-(f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t) * Complex.I))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    have hcn : ‖conj (u_D k)‖ < 1 := by rw [RCLike.norm_conj]; exact hu_D_lt k
    exact norm_lt_one_one_sub_cexp_ne_zero hcn
      (-(f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t)
  -- Split `∏ l : Fin (rs.J_N + L_D)` into `Fin rs.J_N` and `Fin L_D`
  rw [Fin.prod_univ_add]
  have hsplit_N :
      (∏ j : Fin rs.J_N,
        (1 - conj (u_bad (Fin.castAdd L_D j)) *
            Complex.exp (↑(-(f_bad (Fin.castAdd L_D j) : ℝ) *
              Real.log ((q_bad (Fin.castAdd L_D j)).val : ℝ) * t) * Complex.I)) /
          (1 - u_bad (Fin.castAdd L_D j) *
            Complex.exp (↑((f_bad (Fin.castAdd L_D j) : ℝ) *
              Real.log ((q_bad (Fin.castAdd L_D j)).val : ℝ) * t) * Complex.I))) =
      ((∏ j : Fin rs.J_N, (1 - rs.u_N j *
          Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) /
        (∏ j : Fin rs.J_N, (1 - conj (rs.u_N j) *
          Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I)))) /
      ((∏ j : Fin rs.J_N, c_N j) *
        Complex.exp (↑((∑ j : Fin rs.J_N, β_N j) * t) * Complex.I)) := by
    have hterm : ∀ j : Fin rs.J_N,
        (1 - rs.u_N j *
            Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I)) /
          (1 - conj (rs.u_N j) *
            Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I)) =
        c_N j * Complex.exp (↑(β_N j * t) * Complex.I) *
          ((1 - conj (w_N j) *
              Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I)) /
            (1 - w_N j *
              Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) := by
      intro j
      have hrec := (badPlace_reciprocal_linear_factor_uniform (rs.u_N j)
        ((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ))).2 t
      have hz_inv : (Complex.exp (↑(((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ)) * t) * Complex.I))⁻¹ =
          Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I) := by
        rw [← Complex.exp_neg]; congr 1; push_cast; ring
      dsimp only at hrec
      rwa [hz_inv] at hrec
    have hprod_j := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin rs.J_N))) rfl
      (fun j _ => hterm j)
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Complex.exp_sum] at hprod_j
    have hexp_j : Complex.exp (∑ x : Fin rs.J_N, ↑(β_N x * t) * Complex.I) =
        Complex.exp (↑((∑ j : Fin rs.J_N, β_N j) * t) * Complex.I) := by
      congr 1
      rw [Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul]
    rw [hexp_j] at hprod_j
    have hcast_eq :
        (∏ j : Fin rs.J_N,
          (1 - conj (u_bad (Fin.castAdd L_D j)) *
              Complex.exp (↑(-(f_bad (Fin.castAdd L_D j) : ℝ) *
                Real.log ((q_bad (Fin.castAdd L_D j)).val : ℝ) * t) * Complex.I)) /
            (1 - u_bad (Fin.castAdd L_D j) *
              Complex.exp (↑((f_bad (Fin.castAdd L_D j) : ℝ) *
                Real.log ((q_bad (Fin.castAdd L_D j)).val : ℝ) * t) * Complex.I))) =
        (∏ j : Fin rs.J_N,
          (1 - conj (w_N j) *
              Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I)) /
            (1 - w_N j *
              Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [u_bad, f_bad, q_bad]
    rw [hcast_eq]
    have hpref_ne : (∏ j : Fin rs.J_N, c_N j) *
        Complex.exp (↑((∑ j : Fin rs.J_N, β_N j) * t) * Complex.I) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hc_N_ne j) (Complex.exp_ne_zero _)
    exact (eq_div_iff hpref_ne).mpr (by rw [mul_comm]; exact hprod_j.symm)
  have hsplit_D :
      (∏ k : Fin L_D,
        (1 - conj (u_bad (Fin.natAdd rs.J_N k)) *
            Complex.exp (↑(-(f_bad (Fin.natAdd rs.J_N k) : ℝ) *
              Real.log ((q_bad (Fin.natAdd rs.J_N k)).val : ℝ) * t) * Complex.I)) /
          (1 - u_bad (Fin.natAdd rs.J_N k) *
            Complex.exp (↑((f_bad (Fin.natAdd rs.J_N k) : ℝ) *
              Real.log ((q_bad (Fin.natAdd rs.J_N k)).val : ℝ) * t) * Complex.I))) =
      (∏ k : Fin L_D, (1 - conj (u_D k) *
          Complex.exp (↑(-(f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t) * Complex.I))) /
        (∏ k : Fin L_D, (1 - u_D k *
          Complex.exp (↑((f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t) * Complex.I))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [u_bad, f_bad, q_bad]
  rw [hUs_eq, map_div₀, hsplit_N, hsplit_D]
  have hD_fe_t := hD_fe t
  dsimp only at hD_fe_t
  change D s * _ = _ * ((Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (p ^ 2 * Module.finrank ℚ M)) *
    _ * conj (D s) * _ at hD_fe_t
  have hN_ratio :
      (rs.N s / conj (rs.N s)) *
        ((∏ j : Fin rs.J_N, (1 - rs.u_N j *
            Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) /
          (∏ j : Fin rs.J_N, (1 - conj (rs.u_N j) *
            Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I)))) =
      rs.W_N * Complex.exp (↑(rs.b_N * t) * Complex.I) *
        ((rs.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod /
          (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod) := by
    rw [div_mul_div_comm]
    have hmul_eq : rs.N s *
        (∏ j : Fin rs.J_N, (1 - rs.u_N j *
          Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) =
        (rs.W_N * Complex.exp (↑(rs.b_N * t) * Complex.I) *
          ((rs.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod /
            (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod)) *
        (conj (rs.N s) *
          (∏ j : Fin rs.J_N, (1 - conj (rs.u_N j) *
            Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I)))) := by
      apply mul_left_cancel₀ harch_ne_t
      calc (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod *
            (rs.N s * (∏ j : Fin rs.J_N, (1 - rs.u_N j *
              Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))))
          = (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod * rs.N s *
              (∏ j : Fin rs.J_N, (1 - rs.u_N j *
                Complex.exp (↑((rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) := by
            ring
        _ = rs.W_N * Complex.exp (↑(rs.b_N * t) * Complex.I) *
              (rs.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod * conj (rs.N s) *
              (∏ j : Fin rs.J_N, (1 - conj (rs.u_N j) *
                Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))) :=
            hN_fe_t
        _ = (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod *
              ((rs.W_N * Complex.exp (↑(rs.b_N * t) * Complex.I) *
                ((rs.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + conj ν))).prod /
                  (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod)) *
              (conj (rs.N s) *
                (∏ j : Fin rs.J_N, (1 - conj (rs.u_N j) *
                  Complex.exp (↑(-(rs.f_N j : ℝ) * Real.log ((rs.q_N j).val : ℝ) * t) * Complex.I))))) := by
            have hG : (rs.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod ≠ 0 := harch_ne_t
            exact (fun (G W A C P : ℂ) (h : G ≠ 0) =>
              show W * A * C * P = G * ((W * (A / G)) * (C * P)) by field_simp [h])
              _ _ _ _ _ hG
    rw [hmul_eq, mul_div_cancel_right₀ _ (mul_ne_zero hcN_ne_t hN_rhs_prod_ne)]
  have hD_ratio :
      (D s / conj (D s)) *
        ((∏ k : Fin L_D, (1 - u_D k *
            Complex.exp (↑((f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t) * Complex.I))) /
          (∏ k : Fin L_D, (1 - conj (u_D k) *
            Complex.exp (↑(-(f_D k : ℝ) * Real.log ((q_D k).val : ℝ) * t) * Complex.I)))) =
      W_D * Complex.exp (↑(b_D * t) * Complex.I) *
        (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ (p ^ 2 * Module.finrank ℚ M) *
        (gammaRShiftFERatio 1 t) ^ (T.mackeyShiftOneCount χ) := by
    rw [div_mul_div_comm, hD_fe_t, mul_assoc _ (conj (D s)) _,
      mul_div_cancel_right₀ _ (mul_ne_zero hcD_ne_t hD_rhs_prod_ne)]
  have halg_gen : ∀ (n d cn cd aN bN aD bD cP : ℂ),
      d ≠ 0 → cd ≠ 0 → cn ≠ 0 → bN ≠ 0 → aD ≠ 0 → bD ≠ 0 → cP ≠ 0 →
      ((n / d) / (cn / cd)) * (((aN / bN) / cP) * (bD / aD)) =
        (((n / cn) * (aN / bN)) / ((d / cd) * (aD / bD))) / cP := by
    intros n d cn cd aN bN aD bD cP hd hcd hcn hbN haD hbD hcP
    field_simp [hd, hcd, hcn, hbN, haD, hbD, hcP]
  have hprod_c_ne : (∏ j : Fin rs.J_N, c_N j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hc_N_ne j
  have hpref_ne : (∏ j : Fin rs.J_N, c_N j) *
      Complex.exp (↑((∑ j : Fin rs.J_N, β_N j) * t) * Complex.I) ≠ 0 :=
    mul_ne_zero hprod_c_ne (Complex.exp_ne_zero _)
  rw [halg_gen (rs.N s) (D s) (conj (rs.N s)) (conj (D s)) _ _ _ _ _
    hD_ne_t hcD_ne_t hcN_ne_t hN_rhs_prod_ne hD_lhs_prod_ne hD_rhs_prod_ne hpref_ne,
    hN_ratio, hD_ratio]
  dsimp [E_arch, c_pref, b₀]
  have hexp_diff :
      Complex.exp (↑((rs.b_N - b_D - ∑ j : Fin rs.J_N, β_N j) * t) * Complex.I) =
        Complex.exp (↑(rs.b_N * t) * Complex.I) /
          Complex.exp (↑(b_D * t) * Complex.I) /
          Complex.exp (↑((∑ j : Fin rs.J_N, β_N j) * t) * Complex.I) := by
    rw [← Complex.exp_sub, ← Complex.exp_sub]
    congr 1; push_cast; ring
  rw [hexp_diff]
  have hshift_D_ne : (gammaRShiftFERatio 1 t) ^ (T.mackeyShiftOneCount χ) ≠ 0 :=
    pow_ne_zero _ hshift1_ne
  have hfin_alg : ∀ (WN eN GN WD eD GR sD P eB : ℂ),
      WD ≠ 0 → GR ≠ 0 → sD ≠ 0 → P ≠ 0 → eD ≠ 0 → eB ≠ 0 →
      ((WN * eN * GN) / (WD * eD * GR * sD)) / (P * eB) =
        (((WN / WD) / P) * ((GN / GR) / sD)) * ((eN / eD) / eB) := by
    intros WN eN GN WD eD GR sD P eB hWD hGR hsD hP heD heB
    field_simp [hWD, hGR, hsD, hP, heD, heB]
  exact hfin_alg rs.W_N _ _ W_D _ _ _ _ _
    hWD_ne hGR_pow_ne hshift_D_ne hprod_c_ne
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)


/-- **Master Unpinned Completed-Self-Rankin–Selberg Descent — Family 1A
(`G = D_{2p}`, all odd primes `p ≥ 5`, `orderOf coboundary = 2`)**:
From raw base-change matching `hbc` over `K`, raw central character `ω_B`, and
`rs : CompletedSelfRSData S_bad B`, uniquely pins the central-character twist
`η : heckeBaseChangeKer T.eMK` and proves `(B v hv) ⊗ η = T.targetSatake χ v _ _` at every
`v.resPrime ∉ S_bad`. -/
theorem master_descent_dihedral_quadratic
    (T : MetacyclicTower p 2 M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hord2 : orderOf (T.coboundaryHecke χ σ₀) = 2)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (ω_B : CFT.Hecke M)
    (hω_B : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ω_B.Unramified v ∧ (ω_B.euler v : ℂ) = (satakeDet (B v hv) : ℂ))
    (rs : CompletedSelfRSData S_bad B) :
    ∃! η : heckeBaseChangeKer T.eMK,
      ω_B * η.1 ^ p = T.targetCentralChar χ ∧
        ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
          ∃ hη_v : η.1.Unramified v,
            (B v hv).twistHecke η.1 v hη_v = T.targetSatake χ v (hdegL v hv) (hχ v hv) := by
  have : letI := incAlg T.eMK; IsGalois M K := T.galMK
  obtain ⟨hχ_nontriv, hrel2⟩ := (T.orderOf_coboundaryHecke_eq_two_iff χ σ₀).mp hord2
  have hdvd_ab := T.card_abelianization_dvd_pred_prime T.eMK (le_refl K)
  obtain ⟨_, η, ⟨hη_pin, hη_v_prop⟩, hη_uniq⟩ :=
    T.existsUnique_centralChar_twist_pin T.eMK (le_refl K) hdvd_ab S_bad χ hdegL hχ B hbc ω_B hω_B
  have hη_unram : ∀ (v : FinPlace M), v.resPrime ∉ S_bad → η.1.Unramified v :=
    fun v hv => (hη_v_prop v hv).choose
  let B_pin : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p :=
    fun v hv => (B v hv).twistHecke η.1 v (hη_unram v hv)
  have hbc_pin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B_pin v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K :=
    fun v hv => (hη_v_prop v hv).choose_spec.1
  have hdet_pin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B_pin v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)) :=
    fun v hv => (hη_v_prop v hv).choose_spec.2
  let rs_pin : CompletedSelfRSData S_bad B_pin := rs.twistHecke η.1 hη_unram
  obtain ⟨U, L_bad, q_bad, f_bad, u_bad, E_arch, c₀, b₀,
      hU_mero, hU_ana, hU_exp, hq_bad, hae_nz, hc₀, hE_arch, hFE_arch⟩ :=
    T.completedSelfRS_rigidity_package T.eMK (le_refl K) S_bad χ hdegL hχ hχ_nontriv
      B_pin hbc_pin rs_pin
  have hsat_eq := (T.global_descent_satake_eq_dihedral_quadratic S_bad χ hdegL hχ
    σ₀ hσ₀_ne hχ_nontriv hrel2 B_pin hbc_pin hdet_pin
    rs_pin.hη rs_pin.hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz
    E_arch c₀ hc₀ hE_arch b₀ hFE_arch).1
  refine ⟨η, ⟨hη_pin, fun v hv => ⟨hη_unram v hv, hsat_eq v hv⟩⟩, ?_⟩
  intro η' hη'
  refine hη_uniq η' ⟨hη'.1, fun v hv => ?_⟩
  obtain ⟨hη'_v, heq'⟩ := hη'.2 v hv
  exact ⟨hη'_v, fun v_K _ => by rw [heq'], by rw [heq']⟩

/-- **Master Unpinned Completed-Self-Rankin–Selberg Descent — Family 1B
(`G = D_{2p}`, all odd primes `p ≥ 5`, `orderOf coboundary = 3`)**. -/
theorem master_descent_dihedral_cubic
    (T : MetacyclicTower p 2 M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hord3 : orderOf (T.coboundaryHecke χ σ₀) = 3)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (ω_B : CFT.Hecke M)
    (hω_B : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ω_B.Unramified v ∧ (ω_B.euler v : ℂ) = (satakeDet (B v hv) : ℂ))
    (rs : CompletedSelfRSData S_bad B) :
    ∃! η : heckeBaseChangeKer T.eMK,
      ω_B * η.1 ^ p = T.targetCentralChar χ ∧
        ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
          ∃ hη_v : η.1.Unramified v,
            (B v hv).twistHecke η.1 v hη_v = T.targetSatake χ v (hdegL v hv) (hχ v hv) := by
  have : letI := incAlg T.eMK; IsGalois M K := T.galMK
  obtain ⟨hχ_nontriv, hrel3⟩ := (T.orderOf_coboundaryHecke_eq_three_iff χ σ₀).mp hord3
  have hdvd_ab := T.card_abelianization_dvd_pred_prime T.eMK (le_refl K)
  obtain ⟨_, η, ⟨hη_pin, hη_v_prop⟩, hη_uniq⟩ :=
    T.existsUnique_centralChar_twist_pin T.eMK (le_refl K) hdvd_ab S_bad χ hdegL hχ B hbc ω_B hω_B
  have hη_unram : ∀ (v : FinPlace M), v.resPrime ∉ S_bad → η.1.Unramified v :=
    fun v hv => (hη_v_prop v hv).choose
  let B_pin : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p :=
    fun v hv => (B v hv).twistHecke η.1 v (hη_unram v hv)
  have hbc_pin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B_pin v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K :=
    fun v hv => (hη_v_prop v hv).choose_spec.1
  have hdet_pin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B_pin v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)) :=
    fun v hv => (hη_v_prop v hv).choose_spec.2
  let rs_pin : CompletedSelfRSData S_bad B_pin := rs.twistHecke η.1 hη_unram
  obtain ⟨U, L_bad, q_bad, f_bad, u_bad, E_arch, c₀, b₀,
      hU_mero, hU_ana, hU_exp, hq_bad, hae_nz, hc₀, hE_arch, hFE_arch⟩ :=
    T.completedSelfRS_rigidity_package T.eMK (le_refl K) S_bad χ hdegL hχ hχ_nontriv
      B_pin hbc_pin rs_pin
  have hsat_eq := (T.global_descent_satake_eq_dihedral_cubic S_bad χ hdegL hχ
    σ₀ hσ₀_ne hχ_nontriv hrel3 B_pin hbc_pin hdet_pin
    rs_pin.hη rs_pin.hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz
    E_arch c₀ hc₀ hE_arch b₀ hFE_arch).1
  refine ⟨η, ⟨hη_pin, fun v hv => ⟨hη_unram v hv, hsat_eq v hv⟩⟩, ?_⟩
  intro η' hη'
  refine hη_uniq η' ⟨hη'.1, fun v hv => ?_⟩
  obtain ⟨hη'_v, heq'⟩ := hη'.2 v hv
  exact ⟨hη'_v, fun v_K _ => by rw [heq'], by rw [heq']⟩

/-- **Master Unpinned Completed-Self-Rankin–Selberg Descent — Family 2
(`G = C_p ⋊ C_3`, all primes `p ≡ 1 (mod 3)`, `orderOf coboundary = 2`)**. -/
theorem master_descent_metacyclic_cubic_quadratic
    (T : MetacyclicTower p 3 M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hord2 : orderOf (T.coboundaryHecke χ σ₀) = 2)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (ω_B : CFT.Hecke M)
    (hω_B : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ω_B.Unramified v ∧ (ω_B.euler v : ℂ) = (satakeDet (B v hv) : ℂ))
    (rs : CompletedSelfRSData S_bad B) :
    ∃! η : heckeBaseChangeKer T.eMK,
      ω_B * η.1 ^ p = T.targetCentralChar χ ∧
        ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
          ∃ hη_v : η.1.Unramified v,
            (B v hv).twistHecke η.1 v hη_v = T.targetSatake χ v (hdegL v hv) (hχ v hv) := by
  have : letI := incAlg T.eMK; IsGalois M K := T.galMK
  obtain ⟨hχ_nontriv, hrel2⟩ := (T.orderOf_coboundaryHecke_eq_two_iff χ σ₀).mp hord2
  have hdvd_ab := T.card_abelianization_dvd_pred_prime T.eMK (le_refl K)
  obtain ⟨_, η, ⟨hη_pin, hη_v_prop⟩, hη_uniq⟩ :=
    T.existsUnique_centralChar_twist_pin T.eMK (le_refl K) hdvd_ab S_bad χ hdegL hχ B hbc ω_B hω_B
  have hη_unram : ∀ (v : FinPlace M), v.resPrime ∉ S_bad → η.1.Unramified v :=
    fun v hv => (hη_v_prop v hv).choose
  let B_pin : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p :=
    fun v hv => (B v hv).twistHecke η.1 v (hη_unram v hv)
  have hbc_pin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B_pin v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K :=
    fun v hv => (hη_v_prop v hv).choose_spec.1
  have hdet_pin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B_pin v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)) :=
    fun v hv => (hη_v_prop v hv).choose_spec.2
  let rs_pin : CompletedSelfRSData S_bad B_pin := rs.twistHecke η.1 hη_unram
  obtain ⟨U, L_bad, q_bad, f_bad, u_bad, E_arch, c₀, b₀,
      hU_mero, hU_ana, hU_exp, hq_bad, hae_nz, hc₀, hE_arch, hFE_arch⟩ :=
    T.completedSelfRS_rigidity_package T.eMK (le_refl K) S_bad χ hdegL hχ hχ_nontriv
      B_pin hbc_pin rs_pin
  have hsat_eq := (T.global_descent_satake_eq_metacyclic_cubic_quadratic S_bad χ hdegL hχ
    σ₀ hσ₀_ne hχ_nontriv hrel2 B_pin hbc_pin hdet_pin
    rs_pin.hη rs_pin.hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz
    E_arch c₀ hc₀ hE_arch b₀ hFE_arch).1
  refine ⟨η, ⟨hη_pin, fun v hv => ⟨hη_unram v hv, hsat_eq v hv⟩⟩, ?_⟩
  intro η' hη'
  refine hη_uniq η' ⟨hη'.1, fun v hv => ?_⟩
  obtain ⟨hη'_v, heq'⟩ := hη'.2 v hv
  exact ⟨hη'_v, fun v_K _ => by rw [heq'], by rw [heq']⟩

private lemma satake_baseChange_trans
    {X Y Z : IntermediateField ℚ ℂ} [NumberField X] [NumberField Y] [NumberField Z]
    (eXY : X ≤ Y) (eYZ : Y ≤ Z)
    {vY : FinPlace Y} {vZ : FinPlace Z} (hvZ : vZ ∈ Artin.above eYZ vY)
    {n : ℕ} (S : SatakeParameter n) :
    (S.baseChange (inc eXY) vY).baseChange (inc eYZ) vZ =
      S.baseChange (inc (eXY.trans eYZ)) vZ := by
  have hcom : vZ.comap (inc eYZ) = vY := (Artin.mem_above eYZ vY).mp hvZ
  have hrelF : vZ.relF (inc (eXY.trans eYZ)) =
      vY.relF (inc eXY) * vZ.relF (inc eYZ) := by
    have hcomp : (inc eYZ).comp (inc eXY) = inc (eXY.trans eYZ) := rfl
    rw [← hcomp, FinPlace.relF_comp, hcom]
  apply Subtype.ext
  unfold SatakeParameter.baseChange SatakeParameter.pow SatakeParameter.eigenvalues
  dsimp only
  rw [Multiset.map_map, hrelF]
  exact Multiset.map_congr rfl fun α _ => (pow_mul α _ _).symm

/-- **Master Two-Step Full-Tower Unpinned Completed-Self-Rankin–Selberg Descent — Family 3A
(`p = 5, d = 4, G = F_{20} = C_5 ⋊ C_4, orderOf coboundary = 2`, `K → K_0 → M`)**:
1. Takes an unpinned Step-1 candidate `(B₀, ω₀, rs₁)` on `K_0` matching `AI_{E/M}(χ)` over `K`,
   uniquely pins it by `η₁ : heckeBaseChangeKer eK₀K` to `B₀_pin`, proves `B₀_pin` matches the
   intermediate non-normal target on `K_0`, and proves `B₀_pin` is `Gal(K_0 / M)`-invariant;
2. Feeds `(B₀_pin, hgal_inv)` directly into the Step-2 cyclic descent callback `hStep2_lift` to
   obtain an unpinned candidate `(B, ω_B, rs₂)` on `M`, uniquely pins it by
   `η₂ : heckeBaseChangeKer eMK₀`, and proves `(B v hv) ⊗ η₂ = T.targetSatake χ v _ _` at every
   `v.resPrime ∉ S_bad`! -/
theorem master_full_tower_frobenius20_quadratic
    (T : MetacyclicTower 5 4 M K E L)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (eMK₀ : M ≤ K₀) (eK₀K : K₀ ≤ K)
    [letI := incAlg eMK₀; IsGalois M K₀]
    (hfinrank_MK₀ : letI := incAlg eMK₀; Module.finrank M K₀ = 2)
    (hfinrank_K₀K : letI := incAlg eK₀K; Module.finrank K₀ K = 2)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hord2 : orderOf (T.coboundaryHecke χ σ₀) = 2)
    (B₀ : ∀ v₀ : FinPlace K₀, v₀.resPrime ∉ S_bad → SatakeParameter 5)
    (hbc₁ : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above eK₀K v₀,
        let v := v₀.comap (inc eMK₀)
        have hv : v.resPrime ∉ S_bad := by
          rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]
        (B₀ v₀ hv₀).baseChange (inc eK₀K) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (ω₀ : CFT.Hecke K₀)
    (hω₀ : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ω₀.Unramified v₀ ∧ (ω₀.euler v₀ : ℂ) = (satakeDet (B₀ v₀ hv₀) : ℂ))
    (rs₁ : CompletedSelfRSData S_bad B₀)
    (hStep2_lift :
      ∀ (B₀_pin : ∀ v₀ : FinPlace K₀, v₀.resPrime ∉ S_bad → SatakeParameter 5),
        (∀ (τ : letI := incAlg eMK₀; Gal(K₀/M)) (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
          (letI := incAlg eMK₀; B₀_pin (τ • v₀) (by rwa [FinPlace.resPrime_smul])) =
            B₀_pin v₀ hv₀) →
        ∃ (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5)
          (ω_B : CFT.Hecke M) (_ : CompletedSelfRSData S_bad B),
          (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad)
            (v₀ : FinPlace K₀) (hv₀ : v₀ ∈ Artin.above eMK₀ v),
            (B v hv).baseChange (inc eMK₀) v₀ =
              B₀_pin v₀ (by
                have hcom : v₀.comap (inc eMK₀) = v := (Artin.mem_above eMK₀ v).mp hv₀
                rwa [← FinPlace.resPrime_comap (inc eMK₀) v₀, hcom])) ∧
          (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
            ω_B.Unramified v ∧ (ω_B.euler v : ℂ) = (satakeDet (B v hv) : ℂ))) :
    ∃ (B_final : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5),
      ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
        B_final v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv) ∧
        ((T.targetCentralChar χ).euler v : ℂ) = (satakeDet (B_final v hv) : ℂ) := by
  let : NumberField ↥(E ⊔ K₀) := numberField_sup_of_le T.eEL (eK₀K.trans T.eKL)
  let T₀_raw := T.restrictSubfield eMK₀ eK₀K
  let T₀ : MetacyclicTower 5 2 K₀ K (E ⊔ K₀) L :=
    { eMK := T₀_raw.eMK
      eKL := T₀_raw.eKL
      eME := T₀_raw.eME
      eEL := T₀_raw.eEL
      eML := T₀_raw.eML
      hp_prime := T₀_raw.hp_prime
      hp_odd := T₀_raw.hp_odd
      hd_pos := by norm_num
      hp_ndvd := by norm_num
      galML := T₀_raw.galML
      galMK := T₀_raw.galMK
      finrank_ME := T₀_raw.finrank_ME
      finrank_KL := T₀_raw.finrank_KL
      finrank_MK := hfinrank_K₀K
      coreFree := T₀_raw.coreFree }
  let χ₀ := χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₀))
  have hχ₀_EL : χ₀.baseChange (inc T₀.eEL) = χ.baseChange (inc T.eEL) := by
    dsimp [χ₀]; rw [← CFT.Hecke.baseChange_comp]; rfl
  have hcob_eq : T₀.coboundaryHecke χ₀ σ₀ = T.coboundaryHecke χ σ₀ := by
    unfold coboundaryHecke; dsimp only; rw [hχ₀_EL]
  have hord2_0 : orderOf (T₀.coboundaryHecke χ₀ σ₀) = 2 := by rwa [hcob_eq]
  have hdegL₀ : ∀ (v₀ : FinPlace K₀), v₀.resPrime ∉ S_bad →
      (letI := incAlg T₀.eML
        ∑ w ∈ Artin.above T₀.eML v₀, w.relF (inc T₀.eML) = Module.finrank K₀ L) := fun v₀ hv₀ =>
    above_unramified_relF_sum_subextension eMK₀ (eK₀K.trans T.eKL) (v₀.comap (inc eMK₀))
      ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML) ▸
        hdegL (v₀.comap (inc eMK₀)) (by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]))
      ((Artin.mem_above eMK₀ _).mpr rfl)
  have hχ₀ : ∀ (v₀ : FinPlace K₀), v₀.resPrime ∉ S_bad →
      ∀ u' ∈ Artin.above T₀.eME v₀, χ₀.Unramified u' :=
    T.unramified_baseChange_compositum eMK₀ eK₀K S_bad χ hχ
  have hbc₁' : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T₀.eMK v₀,
        (B₀ v₀ hv₀).baseChange (inc T₀.eMK) v_K =
          (T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀)).baseChange (inc T₀.eMK) v_K := by
    intro v₀ hv₀ v_K hv_K
    let v := v₀.comap (inc eMK₀)
    have hv : v.resPrime ∉ S_bad := by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]
    have hv₀_ab : v₀ ∈ Artin.above eMK₀ v := (Artin.mem_above eMK₀ v).mpr rfl
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₀ := (above_relF_sum_of_tower_unramified (le_sup_right : K₀ ≤ E ⊔ K₀)
      (sup_le T.eEL (eK₀K.trans T.eKL)) v₀ (hdegL₀ v₀ hv₀)).2
    have hcomp_sat :
        (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ =
          T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀) :=
      T.baseChange_induceUnramifiedHecke_compositum eMK₀ eK₀K v (hdegL v hv) hdegE_v hv₀_ab
        χ (hχ v hv) hdegE₀ (hχ₀ v₀ hv₀)
    rw [hbc₁ v₀ hv₀ v_K hv_K, ← hcomp_sat, satake_baseChange_trans eMK₀ eK₀K hv_K]
  -- Step 1 master descent on `K₀`
  obtain ⟨η₁, ⟨_, hη₁_sat⟩, _⟩ :=
    T₀.master_descent_dihedral_quadratic S_bad χ₀ hdegL₀ hχ₀ σ₀ hσ₀_ne hord2_0
      B₀ hbc₁' ω₀ hω₀ rs₁
  let B₀_pin : ∀ v₀ : FinPlace K₀, v₀.resPrime ∉ S_bad → SatakeParameter 5 :=
    fun v₀ hv₀ => (B₀ v₀ hv₀).twistHecke η₁.1 v₀ (hη₁_sat v₀ hv₀).choose
  have hStep1 : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      B₀_pin v₀ hv₀ = T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀) :=
    fun v₀ hv₀ => (hη₁_sat v₀ hv₀).choose_spec
  have hgal_inv :
      ∀ (τ : letI := incAlg eMK₀; Gal(K₀/M)) (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
        (letI := incAlg eMK₀; B₀_pin (τ • v₀) (by rwa [FinPlace.resPrime_smul])) =
          B₀_pin v₀ hv₀ :=
    fun τ v₀ hv₀ =>
      T.intermediate_step_galois_invariance_satake eMK₀ eK₀K S_bad χ hdegL hχ hχ₀ B₀_pin hStep1
        τ v₀ hv₀
  -- Step 2 cyclic descent callback + central-character pinning + `F_{20}` quadratic descent
  obtain ⟨B, ω_B, rs₂, hbc₂, hω_B⟩ := hStep2_lift B₀_pin hgal_inv
  have hbc₂' : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₀ ∈ Artin.above eMK₀ v,
        (B v hv).baseChange (inc eMK₀) v₀ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ := by
    intro v hv v₀ hv₀
    have hcom : v₀.comap (inc eMK₀) = v := (Artin.mem_above eMK₀ v).mp hv₀
    have hv₀_nb : v₀.resPrime ∉ S_bad := by
      rwa [← FinPlace.resPrime_comap (inc eMK₀) v₀, hcom]
    rw [hbc₂ v hv v₀ hv₀, hStep1 v₀ hv₀_nb]
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₀ := (above_relF_sum_of_tower_unramified (le_sup_right : K₀ ≤ E ⊔ K₀)
      (sup_le T.eEL (eK₀K.trans T.eKL)) v₀ (hdegL₀ v₀ hv₀_nb)).2
    exact (T.baseChange_induceUnramifiedHecke_compositum eMK₀ eK₀K v (hdegL v hv) hdegE_v hv₀
      χ (hχ v hv) hdegE₀ (hχ₀ v₀ hv₀_nb)).symm
  obtain ⟨hχ_nontriv, hrel2⟩ := (T.orderOf_coboundaryHecke_eq_two_iff χ σ₀).mp hord2
  have hdvd_ab₂ := T.card_abelianization_dvd_pred_prime eMK₀ eK₀K
  obtain ⟨_, η₂, ⟨_, hη₂_prop⟩, _⟩ :=
    T.existsUnique_centralChar_twist_pin eMK₀ eK₀K hdvd_ab₂ S_bad χ hdegL hχ B hbc₂' ω_B hω_B
  have hη₂_unram : ∀ (v : FinPlace M), v.resPrime ∉ S_bad → η₂.1.Unramified v :=
    fun v hv => (hη₂_prop v hv).choose
  let B_final : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5 :=
    fun v hv => (B v hv).twistHecke η₂.1 v (hη₂_unram v hv)
  have hbc_fin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₀ ∈ Artin.above eMK₀ v,
        (B_final v hv).baseChange (inc eMK₀) v₀ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ :=
    fun v hv => (hη₂_prop v hv).choose_spec.1
  have hdet_fin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B_final v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)) :=
    fun v hv => (hη₂_prop v hv).choose_spec.2
  let rs₂_pin : CompletedSelfRSData S_bad B_final := rs₂.twistHecke η₂.1 hη₂_unram
  obtain ⟨U₂, L_bad₂, q_bad₂, f_bad₂, u_bad₂, E_arch₂, c₀₂, b₀₂,
      hU₂_mero, hU₂_ana, hU₂_exp, hq_bad₂, hae_nz₂, hc₀₂, hE_arch₂, hFE_arch₂⟩ :=
    T.completedSelfRS_rigidity_package eMK₀ eK₀K S_bad χ hdegL hχ hχ_nontriv
      B_final hbc_fin rs₂_pin
  have hStep2 := (T.global_descent_satake_eq_frobenius20_quadratic eMK₀ eK₀K hfinrank_MK₀
    S_bad χ hdegL hχ σ₀ hσ₀_ne hχ_nontriv hrel2 B_final hbc_fin hdet_fin
    rs₂_pin.hη rs₂_pin.hσ₁ U₂ hU₂_mero hU₂_ana hU₂_exp q_bad₂ hq_bad₂ f_bad₂ u_bad₂ hae_nz₂
    E_arch₂ c₀₂ hc₀₂ hE_arch₂ b₀₂ hFE_arch₂).1
  refine ⟨B_final, fun v hv => ⟨hStep2 v hv, ?_⟩⟩
  rw [hStep2 v hv]
  exact (T.targetCentralChar_unramified_and_euler_eq_satakeDet χ v (hdegL v hv) (hχ v hv)).2

/-- **Master Two-Step Full-Tower Unpinned Completed-Self-Rankin–Selberg Descent — Family 3B
(`p = 5, d = 4, G = F_{20} = C_5 ⋊ C_4, orderOf coboundary = 3`, `K → K_0 → M`)**. -/
theorem master_full_tower_frobenius20_cubic
    (T : MetacyclicTower 5 4 M K E L)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (eMK₀ : M ≤ K₀) (eK₀K : K₀ ≤ K)
    [letI := incAlg eMK₀; IsGalois M K₀]
    (hfinrank_MK₀ : letI := incAlg eMK₀; Module.finrank M K₀ = 2)
    (hfinrank_K₀K : letI := incAlg eK₀K; Module.finrank K₀ K = 2)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hord3 : orderOf (T.coboundaryHecke χ σ₀) = 3)
    (B₀ : ∀ v₀ : FinPlace K₀, v₀.resPrime ∉ S_bad → SatakeParameter 5)
    (hbc₁ : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above eK₀K v₀,
        let v := v₀.comap (inc eMK₀)
        have hv : v.resPrime ∉ S_bad := by
          rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]
        (B₀ v₀ hv₀).baseChange (inc eK₀K) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (ω₀ : CFT.Hecke K₀)
    (hω₀ : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ω₀.Unramified v₀ ∧ (ω₀.euler v₀ : ℂ) = (satakeDet (B₀ v₀ hv₀) : ℂ))
    (rs₁ : CompletedSelfRSData S_bad B₀)
    (hStep2_lift :
      ∀ (B₀_pin : ∀ v₀ : FinPlace K₀, v₀.resPrime ∉ S_bad → SatakeParameter 5),
        (∀ (τ : letI := incAlg eMK₀; Gal(K₀/M)) (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
          (letI := incAlg eMK₀; B₀_pin (τ • v₀) (by rwa [FinPlace.resPrime_smul])) =
            B₀_pin v₀ hv₀) →
        ∃ (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5)
          (ω_B : CFT.Hecke M) (_ : CompletedSelfRSData S_bad B),
          (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad)
            (v₀ : FinPlace K₀) (hv₀ : v₀ ∈ Artin.above eMK₀ v),
            (B v hv).baseChange (inc eMK₀) v₀ =
              B₀_pin v₀ (by
                have hcom : v₀.comap (inc eMK₀) = v := (Artin.mem_above eMK₀ v).mp hv₀
                rwa [← FinPlace.resPrime_comap (inc eMK₀) v₀, hcom])) ∧
          (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
            ω_B.Unramified v ∧ (ω_B.euler v : ℂ) = (satakeDet (B v hv) : ℂ))) :
    ∃ (B_final : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5),
      ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
        B_final v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv) ∧
        ((T.targetCentralChar χ).euler v : ℂ) = (satakeDet (B_final v hv) : ℂ) := by
  let : NumberField ↥(E ⊔ K₀) := numberField_sup_of_le T.eEL (eK₀K.trans T.eKL)
  let T₀_raw := T.restrictSubfield eMK₀ eK₀K
  let T₀ : MetacyclicTower 5 2 K₀ K (E ⊔ K₀) L :=
    { eMK := T₀_raw.eMK
      eKL := T₀_raw.eKL
      eME := T₀_raw.eME
      eEL := T₀_raw.eEL
      eML := T₀_raw.eML
      hp_prime := T₀_raw.hp_prime
      hp_odd := T₀_raw.hp_odd
      hd_pos := by norm_num
      hp_ndvd := by norm_num
      galML := T₀_raw.galML
      galMK := T₀_raw.galMK
      finrank_ME := T₀_raw.finrank_ME
      finrank_KL := T₀_raw.finrank_KL
      finrank_MK := hfinrank_K₀K
      coreFree := T₀_raw.coreFree }
  let χ₀ := χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₀))
  have hχ₀_EL : χ₀.baseChange (inc T₀.eEL) = χ.baseChange (inc T.eEL) := by
    dsimp [χ₀]; rw [← CFT.Hecke.baseChange_comp]; rfl
  have hcob_eq : T₀.coboundaryHecke χ₀ σ₀ = T.coboundaryHecke χ σ₀ := by
    unfold coboundaryHecke; dsimp only; rw [hχ₀_EL]
  have hord3_0 : orderOf (T₀.coboundaryHecke χ₀ σ₀) = 3 := by rwa [hcob_eq]
  have hdegL₀ : ∀ (v₀ : FinPlace K₀), v₀.resPrime ∉ S_bad →
      (letI := incAlg T₀.eML
        ∑ w ∈ Artin.above T₀.eML v₀, w.relF (inc T₀.eML) = Module.finrank K₀ L) := fun v₀ hv₀ =>
    above_unramified_relF_sum_subextension eMK₀ (eK₀K.trans T.eKL) (v₀.comap (inc eMK₀))
      ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML) ▸
        hdegL (v₀.comap (inc eMK₀)) (by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]))
      ((Artin.mem_above eMK₀ _).mpr rfl)
  have hχ₀ : ∀ (v₀ : FinPlace K₀), v₀.resPrime ∉ S_bad →
      ∀ u' ∈ Artin.above T₀.eME v₀, χ₀.Unramified u' :=
    T.unramified_baseChange_compositum eMK₀ eK₀K S_bad χ hχ
  have hbc₁' : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T₀.eMK v₀,
        (B₀ v₀ hv₀).baseChange (inc T₀.eMK) v_K =
          (T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀)).baseChange (inc T₀.eMK) v_K := by
    intro v₀ hv₀ v_K hv_K
    let v := v₀.comap (inc eMK₀)
    have hv : v.resPrime ∉ S_bad := by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]
    have hv₀_ab : v₀ ∈ Artin.above eMK₀ v := (Artin.mem_above eMK₀ v).mpr rfl
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₀ := (above_relF_sum_of_tower_unramified (le_sup_right : K₀ ≤ E ⊔ K₀)
      (sup_le T.eEL (eK₀K.trans T.eKL)) v₀ (hdegL₀ v₀ hv₀)).2
    have hcomp_sat :
        (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ =
          T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀) :=
      T.baseChange_induceUnramifiedHecke_compositum eMK₀ eK₀K v (hdegL v hv) hdegE_v hv₀_ab
        χ (hχ v hv) hdegE₀ (hχ₀ v₀ hv₀)
    rw [hbc₁ v₀ hv₀ v_K hv_K, ← hcomp_sat, satake_baseChange_trans eMK₀ eK₀K hv_K]
  obtain ⟨η₁, ⟨_, hη₁_sat⟩, _⟩ :=
    T₀.master_descent_dihedral_cubic S_bad χ₀ hdegL₀ hχ₀ σ₀ hσ₀_ne hord3_0
      B₀ hbc₁' ω₀ hω₀ rs₁
  let B₀_pin : ∀ v₀ : FinPlace K₀, v₀.resPrime ∉ S_bad → SatakeParameter 5 :=
    fun v₀ hv₀ => (B₀ v₀ hv₀).twistHecke η₁.1 v₀ (hη₁_sat v₀ hv₀).choose
  have hStep1 : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      B₀_pin v₀ hv₀ = T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀) :=
    fun v₀ hv₀ => (hη₁_sat v₀ hv₀).choose_spec
  have hgal_inv :
      ∀ (τ : letI := incAlg eMK₀; Gal(K₀/M)) (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
        (letI := incAlg eMK₀; B₀_pin (τ • v₀) (by rwa [FinPlace.resPrime_smul])) =
          B₀_pin v₀ hv₀ :=
    fun τ v₀ hv₀ =>
      T.intermediate_step_galois_invariance_satake eMK₀ eK₀K S_bad χ hdegL hχ hχ₀ B₀_pin hStep1
        τ v₀ hv₀
  obtain ⟨B, ω_B, rs₂, hbc₂, hω_B⟩ := hStep2_lift B₀_pin hgal_inv
  have hbc₂' : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₀ ∈ Artin.above eMK₀ v,
        (B v hv).baseChange (inc eMK₀) v₀ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ := by
    intro v hv v₀ hv₀
    have hcom : v₀.comap (inc eMK₀) = v := (Artin.mem_above eMK₀ v).mp hv₀
    have hv₀_nb : v₀.resPrime ∉ S_bad := by
      rwa [← FinPlace.resPrime_comap (inc eMK₀) v₀, hcom]
    rw [hbc₂ v hv v₀ hv₀, hStep1 v₀ hv₀_nb]
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₀ := (above_relF_sum_of_tower_unramified (le_sup_right : K₀ ≤ E ⊔ K₀)
      (sup_le T.eEL (eK₀K.trans T.eKL)) v₀ (hdegL₀ v₀ hv₀_nb)).2
    exact (T.baseChange_induceUnramifiedHecke_compositum eMK₀ eK₀K v (hdegL v hv) hdegE_v hv₀
      χ (hχ v hv) hdegE₀ (hχ₀ v₀ hv₀_nb)).symm
  obtain ⟨hχ_nontriv, hrel3⟩ := (T.orderOf_coboundaryHecke_eq_three_iff χ σ₀).mp hord3
  have hdvd_ab₂ := T.card_abelianization_dvd_pred_prime eMK₀ eK₀K
  obtain ⟨_, η₂, ⟨_, hη₂_prop⟩, _⟩ :=
    T.existsUnique_centralChar_twist_pin eMK₀ eK₀K hdvd_ab₂ S_bad χ hdegL hχ B hbc₂' ω_B hω_B
  have hη₂_unram : ∀ (v : FinPlace M), v.resPrime ∉ S_bad → η₂.1.Unramified v :=
    fun v hv => (hη₂_prop v hv).choose
  let B_final : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5 :=
    fun v hv => (B v hv).twistHecke η₂.1 v (hη₂_unram v hv)
  have hbc_fin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₀ ∈ Artin.above eMK₀ v,
        (B_final v hv).baseChange (inc eMK₀) v₀ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ :=
    fun v hv => (hη₂_prop v hv).choose_spec.1
  have hdet_fin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B_final v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)) :=
    fun v hv => (hη₂_prop v hv).choose_spec.2
  let rs₂_pin : CompletedSelfRSData S_bad B_final := rs₂.twistHecke η₂.1 hη₂_unram
  obtain ⟨U₂, L_bad₂, q_bad₂, f_bad₂, u_bad₂, E_arch₂, c₀₂, b₀₂,
      hU₂_mero, hU₂_ana, hU₂_exp, hq_bad₂, hae_nz₂, hc₀₂, hE_arch₂, hFE_arch₂⟩ :=
    T.completedSelfRS_rigidity_package eMK₀ eK₀K S_bad χ hdegL hχ hχ_nontriv
      B_final hbc_fin rs₂_pin
  have hStep2 := (T.global_descent_satake_eq_frobenius20_cubic eMK₀ eK₀K hfinrank_MK₀
    S_bad χ hdegL hχ σ₀ hσ₀_ne hχ_nontriv hrel3 B_final hbc_fin hdet_fin
    rs₂_pin.hη rs₂_pin.hσ₁ U₂ hU₂_mero hU₂_ana hU₂_exp q_bad₂ hq_bad₂ f_bad₂ u_bad₂ hae_nz₂
    E_arch₂ c₀₂ hc₀₂ hE_arch₂ b₀₂ hFE_arch₂).1
  refine ⟨B_final, fun v hv => ⟨hStep2 v hv, ?_⟩⟩
  rw [hStep2 v hv]
  exact (T.targetCentralChar_unramified_and_euler_eq_satakeDet χ v (hdegL v hv) (hχ v hv)).2

/-- **Master Two-Step Full-Tower Unpinned Completed-Self-Rankin–Selberg Descent — Family 4
(`p = 7, d = 6, G = AGL_1(𝔽_7) = C_7 ⋊ C_6, orderOf coboundary = 2`,
`K → K_1 = K^{C_3} → M`)**. -/
theorem master_full_tower_agl1Seven_quadratic
    (T : MetacyclicTower 7 6 M K E L)
    {K₁ : IntermediateField ℚ ℂ} [NumberField K₁]
    (eMK₁ : M ≤ K₁) (eK₁K : K₁ ≤ K)
    [letI := incAlg eMK₁; IsGalois M K₁]
    (hfinrank_MK₁ : letI := incAlg eMK₁; Module.finrank M K₁ = 2)
    (hfinrank_K₁K : letI := incAlg eK₁K; Module.finrank K₁ K = 3)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hord2 : orderOf (T.coboundaryHecke χ σ₀) = 2)
    (B₁ : ∀ v₁ : FinPlace K₁, v₁.resPrime ∉ S_bad → SatakeParameter 7)
    (hbc₁ : ∀ (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above eK₁K v₁,
        let v := v₁.comap (inc eMK₁)
        have hv : v.resPrime ∉ S_bad := by
          rwa [FinPlace.resPrime_comap (inc eMK₁) v₁]
        (B₁ v₁ hv₁).baseChange (inc eK₁K) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (ω₁ : CFT.Hecke K₁)
    (hω₁ : ∀ (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
      ω₁.Unramified v₁ ∧ (ω₁.euler v₁ : ℂ) = (satakeDet (B₁ v₁ hv₁) : ℂ))
    (rs₁ : CompletedSelfRSData S_bad B₁)
    (hStep2_lift :
      ∀ (B₁_pin : ∀ v₁ : FinPlace K₁, v₁.resPrime ∉ S_bad → SatakeParameter 7),
        (∀ (τ : letI := incAlg eMK₁; Gal(K₁/M)) (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
          (letI := incAlg eMK₁; B₁_pin (τ • v₁) (by rwa [FinPlace.resPrime_smul])) =
            B₁_pin v₁ hv₁) →
        ∃ (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 7)
          (ω_B : CFT.Hecke M) (_ : CompletedSelfRSData S_bad B),
          (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad)
            (v₁ : FinPlace K₁) (hv₁ : v₁ ∈ Artin.above eMK₁ v),
            (B v hv).baseChange (inc eMK₁) v₁ =
              B₁_pin v₁ (by
                have hcom : v₁.comap (inc eMK₁) = v := (Artin.mem_above eMK₁ v).mp hv₁
                rwa [← FinPlace.resPrime_comap (inc eMK₁) v₁, hcom])) ∧
          (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
            ω_B.Unramified v ∧ (ω_B.euler v : ℂ) = (satakeDet (B v hv) : ℂ))) :
    ∃ (B_final : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 7),
      ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
        B_final v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv) ∧
        ((T.targetCentralChar χ).euler v : ℂ) = (satakeDet (B_final v hv) : ℂ) := by
  let : NumberField ↥(E ⊔ K₁) := numberField_sup_of_le T.eEL (eK₁K.trans T.eKL)
  let T₁_raw := T.restrictSubfield eMK₁ eK₁K
  let T₁ : MetacyclicTower 7 3 K₁ K (E ⊔ K₁) L :=
    { eMK := T₁_raw.eMK
      eKL := T₁_raw.eKL
      eME := T₁_raw.eME
      eEL := T₁_raw.eEL
      eML := T₁_raw.eML
      hp_prime := T₁_raw.hp_prime
      hp_odd := T₁_raw.hp_odd
      hd_pos := by norm_num
      hp_ndvd := by norm_num
      galML := T₁_raw.galML
      galMK := T₁_raw.galMK
      finrank_ME := T₁_raw.finrank_ME
      finrank_KL := T₁_raw.finrank_KL
      finrank_MK := hfinrank_K₁K
      coreFree := T₁_raw.coreFree }
  let χ₁ := χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₁))
  have hχ₁_EL : χ₁.baseChange (inc T₁.eEL) = χ.baseChange (inc T.eEL) := by
    dsimp [χ₁]; rw [← CFT.Hecke.baseChange_comp]; rfl
  have hcob_eq : T₁.coboundaryHecke χ₁ σ₀ = T.coboundaryHecke χ σ₀ := by
    unfold coboundaryHecke; dsimp only; rw [hχ₁_EL]
  have hord2_1 : orderOf (T₁.coboundaryHecke χ₁ σ₀) = 2 := by rwa [hcob_eq]
  have hdegL₁ : ∀ (v₁ : FinPlace K₁), v₁.resPrime ∉ S_bad →
      (letI := incAlg T₁.eML
        ∑ w ∈ Artin.above T₁.eML v₁, w.relF (inc T₁.eML) = Module.finrank K₁ L) := fun v₁ hv₁ =>
    above_unramified_relF_sum_subextension eMK₁ (eK₁K.trans T.eKL) (v₁.comap (inc eMK₁))
      ((Subsingleton.elim (eMK₁.trans (eK₁K.trans T.eKL)) T.eML) ▸
        hdegL (v₁.comap (inc eMK₁)) (by rwa [FinPlace.resPrime_comap (inc eMK₁) v₁]))
      ((Artin.mem_above eMK₁ _).mpr rfl)
  have hχ₁ : ∀ (v₁ : FinPlace K₁), v₁.resPrime ∉ S_bad →
      ∀ u' ∈ Artin.above T₁.eME v₁, χ₁.Unramified u' :=
    T.unramified_baseChange_compositum eMK₁ eK₁K S_bad χ hχ
  have hbc₁' : ∀ (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T₁.eMK v₁,
        (B₁ v₁ hv₁).baseChange (inc T₁.eMK) v_K =
          (T₁.targetSatake χ₁ v₁ (hdegL₁ v₁ hv₁) (hχ₁ v₁ hv₁)).baseChange (inc T₁.eMK) v_K := by
    intro v₁ hv₁ v_K hv_K
    let v := v₁.comap (inc eMK₁)
    have hv : v.resPrime ∉ S_bad := by rwa [FinPlace.resPrime_comap (inc eMK₁) v₁]
    have hv₁_ab : v₁ ∈ Artin.above eMK₁ v := (Artin.mem_above eMK₁ v).mpr rfl
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₁ := (above_relF_sum_of_tower_unramified (le_sup_right : K₁ ≤ E ⊔ K₁)
      (sup_le T.eEL (eK₁K.trans T.eKL)) v₁ (hdegL₁ v₁ hv₁)).2
    have hcomp_sat :
        (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₁) v₁ =
          T₁.targetSatake χ₁ v₁ (hdegL₁ v₁ hv₁) (hχ₁ v₁ hv₁) :=
      T.baseChange_induceUnramifiedHecke_compositum eMK₁ eK₁K v (hdegL v hv) hdegE_v hv₁_ab
        χ (hχ v hv) hdegE₁ (hχ₁ v₁ hv₁)
    rw [hbc₁ v₁ hv₁ v_K hv_K, ← hcomp_sat, satake_baseChange_trans eMK₁ eK₁K hv_K]
  obtain ⟨η₁, ⟨_, hη₁_sat⟩, _⟩ :=
    T₁.master_descent_metacyclic_cubic_quadratic S_bad χ₁ hdegL₁ hχ₁ σ₀ hσ₀_ne hord2_1
      B₁ hbc₁' ω₁ hω₁ rs₁
  let B₁_pin : ∀ v₁ : FinPlace K₁, v₁.resPrime ∉ S_bad → SatakeParameter 7 :=
    fun v₁ hv₁ => (B₁ v₁ hv₁).twistHecke η₁.1 v₁ (hη₁_sat v₁ hv₁).choose
  have hStep1 : ∀ (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
      B₁_pin v₁ hv₁ = T₁.targetSatake χ₁ v₁ (hdegL₁ v₁ hv₁) (hχ₁ v₁ hv₁) :=
    fun v₁ hv₁ => (hη₁_sat v₁ hv₁).choose_spec
  have hgal_inv :
      ∀ (τ : letI := incAlg eMK₁; Gal(K₁/M)) (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
        (letI := incAlg eMK₁; B₁_pin (τ • v₁) (by rwa [FinPlace.resPrime_smul])) =
          B₁_pin v₁ hv₁ :=
    fun τ v₁ hv₁ =>
      T.intermediate_step_galois_invariance_satake eMK₁ eK₁K S_bad χ hdegL hχ hχ₁ B₁_pin hStep1
        τ v₁ hv₁
  obtain ⟨B, ω_B, rs₂, hbc₂, hω_B⟩ := hStep2_lift B₁_pin hgal_inv
  have hbc₂' : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₁ ∈ Artin.above eMK₁ v,
        (B v hv).baseChange (inc eMK₁) v₁ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₁) v₁ := by
    intro v hv v₁ hv₁
    have hcom : v₁.comap (inc eMK₁) = v := (Artin.mem_above eMK₁ v).mp hv₁
    have hv₁_nb : v₁.resPrime ∉ S_bad := by
      rwa [← FinPlace.resPrime_comap (inc eMK₁) v₁, hcom]
    rw [hbc₂ v hv v₁ hv₁, hStep1 v₁ hv₁_nb]
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₁ := (above_relF_sum_of_tower_unramified (le_sup_right : K₁ ≤ E ⊔ K₁)
      (sup_le T.eEL (eK₁K.trans T.eKL)) v₁ (hdegL₁ v₁ hv₁_nb)).2
    exact (T.baseChange_induceUnramifiedHecke_compositum eMK₁ eK₁K v (hdegL v hv) hdegE_v hv₁
      χ (hχ v hv) hdegE₁ (hχ₁ v₁ hv₁_nb)).symm
  obtain ⟨hχ_nontriv, hrel2⟩ := (T.orderOf_coboundaryHecke_eq_two_iff χ σ₀).mp hord2
  have hdvd_ab₂ := T.card_abelianization_dvd_pred_prime eMK₁ eK₁K
  obtain ⟨_, η₂, ⟨_, hη₂_prop⟩, _⟩ :=
    T.existsUnique_centralChar_twist_pin eMK₁ eK₁K hdvd_ab₂ S_bad χ hdegL hχ B hbc₂' ω_B hω_B
  have hη₂_unram : ∀ (v : FinPlace M), v.resPrime ∉ S_bad → η₂.1.Unramified v :=
    fun v hv => (hη₂_prop v hv).choose
  let B_final : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 7 :=
    fun v hv => (B v hv).twistHecke η₂.1 v (hη₂_unram v hv)
  have hbc_fin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₁ ∈ Artin.above eMK₁ v,
        (B_final v hv).baseChange (inc eMK₁) v₁ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₁) v₁ :=
    fun v hv => (hη₂_prop v hv).choose_spec.1
  have hdet_fin : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B_final v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)) :=
    fun v hv => (hη₂_prop v hv).choose_spec.2
  let rs₂_pin : CompletedSelfRSData S_bad B_final := rs₂.twistHecke η₂.1 hη₂_unram
  obtain ⟨U₂, L_bad₂, q_bad₂, f_bad₂, u_bad₂, E_arch₂, c₀₂, b₀₂,
      hU₂_mero, hU₂_ana, hU₂_exp, hq_bad₂, hae_nz₂, hc₀₂, hE_arch₂, hFE_arch₂⟩ :=
    T.completedSelfRS_rigidity_package eMK₁ eK₁K S_bad χ hdegL hχ hχ_nontriv
      B_final hbc_fin rs₂_pin
  have hStep2 := (T.global_descent_satake_eq_agl1Seven_quadratic eMK₁ eK₁K hfinrank_MK₁
    hfinrank_K₁K S_bad χ hdegL hχ σ₀ hσ₀_ne hχ_nontriv hrel2 B_final hbc_fin hdet_fin
    rs₂_pin.hη rs₂_pin.hσ₁ U₂ hU₂_mero hU₂_ana hU₂_exp q_bad₂ hq_bad₂ f_bad₂ u_bad₂ hae_nz₂
    E_arch₂ c₀₂ hc₀₂ hE_arch₂ b₀₂ hFE_arch₂).1
  refine ⟨B_final, fun v hv => ⟨hStep2 v hv, ?_⟩⟩
  rw [hStep2 v hv]
  exact (T.targetCentralChar_unramified_and_euler_eq_satakeDet χ v (hdegL v hv) (hχ v hv)).2

end MetacyclicTower

end MasterCompletedRankinSelbergDescent

end TruthMines.NonNormalPrimeAutomorphicInduction

end
