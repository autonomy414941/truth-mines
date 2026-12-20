/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TruthMines.SquarefreeSmallConductorConverse.EulerProductReduction

/-!
# CuspForm Packaging and Newform Degeneracy Trace Vanishing

This module completes two geometric and algebraic bridges for squarefree levels `N ≥ 1`:

1. `mkAtkinLehnerCuspForm`: packages `fourierCuspSeries A` into a genuine Mathlib
   `CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k` whenever
   `fourierCuspSeries A` transforms according to `atkinLehnerSignHom` under `atkinLehnerGroup N hN`.
   Vanishing at **every** cusp of `Γ₀(N)` follows without extra cusp-width hypotheses by combining
   cusp transitivity `exists_atkinLehnerGroup_smul_infty_eq` with exponential decay at `∞`
   (`fourierCuspSeries_isZeroAtImInfty`).
2. `newform_trace_eq_zero`: for any prime `p ∣ N` at even weight `k = 2 * m_k ≥ 2`, if `F` has
   Atkin–Lehner `w_p^{(N)}`-eigenvalue `η(p) ∈ {±1}` and Fourier coefficients satisfying the
   ramified newform relation `A_{p * m} = (-η(p) * p^(m_k - 1)) * A_m`, then the degeneracy trace
   `CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` vanishes identically (`= 0`), placing `F`
   in the Atkin–Lehner newspace `S_k^{new}(Γ₀(N))`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Real Finset Filter UpperHalfPlane ModularForm Matrix Matrix.SpecialLinearGroup
  CongruenceSubgroup
open scoped ModularForm MatrixGroups Topology

namespace TruthMines.SquarefreeSmallConductorConverse

/-- Any two arithmetic subgroups of `GL(2, ℝ)` have finite relative index in one another. -/
lemma isFiniteRelIndex_of_isArithmetic
    (𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsArithmetic] [ℋ.IsArithmetic] :
    𝒢.IsFiniteRelIndex ℋ :=
  (Subgroup.IsArithmetic.is_commensurable (𝒢 := 𝒢).trans
    (Subgroup.IsArithmetic.is_commensurable (𝒢 := ℋ)).symm).1

/-- Packages `fourierCuspSeries A` into a genuine `CuspForm ((Gamma0 N).map (mapGL ℝ)) k` from
equivariance under `atkinLehnerGroup N hN`. -/
def mkAtkinLehnerCuspForm
    (N : ℕ) (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    (k : ℤ) {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    (η : ℕ → ℂ) (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    (hslash : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      fourierCuspSeries A ∣[k] g =
        ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun := fourierCuspSeries A
  slash_action_eq' g hg := by
    have hg_AL : g ∈ atkinLehnerGroup N hN := gamma0_le_atkinLehnerGroup N hN hg
    have hcd : cosetDivisor ⟨g, hg_AL⟩ = 1 :=
      cosetDivisor_eq_of_mem ⟨g, hg_AL⟩ ((isAtkinLehnerCoset_one_iff N g).mpr hg)
    have hsign : ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg_AL⟩ : ℂˣ) : ℂ) = 1 := by
      change extendSign η (cosetDivisor ⟨g, hg_AL⟩) = 1
      rw [hcd, extendSign_one]
    rw [hslash g hg_AL, hsign, one_smul]
  holo' := fourierCuspSeries_mdifferentiable hA
  zero_at_cusps' {c} hc := by
    have hc_SL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 N).map (mapGL ℝ))).mp hc
    obtain ⟨γ₀, rfl⟩ := isCusp_SL2Z_iff'.mp hc_SL
    obtain ⟨g, hg_mem, hg_cusp⟩ := exists_atkinLehnerGroup_smul_infty_eq N hN hsf γ₀
    rw [OnePoint.isZeroAt_iff hg_cusp, hslash g hg_mem]
    set μ : ℂ := ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg_mem⟩ : ℂˣ) : ℂ)
    have hzero : IsZeroAtImInfty (fourierCuspSeries A) := fourierCuspSeries_isZeroAtImInfty hA
    unfold IsZeroAtImInfty ZeroAtFilter at hzero ⊢
    have hsmul : μ • fourierCuspSeries A = fun x => μ * fourierCuspSeries A x := rfl
    rw [hsmul]
    simpa using hzero.const_mul μ

@[simp]
lemma mkAtkinLehnerCuspForm_coe
    (N : ℕ) (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    (k : ℤ) {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    (η : ℕ → ℂ) (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    (hslash : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      fourierCuspSeries A ∣[k] g =
        ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A) :
    (mkAtkinLehnerCuspForm N hN hsf k hA η hη hslash : ℍ → ℂ) = fourierCuspSeries A :=
  rfl

lemma mkAtkinLehnerCuspForm_slash_canonical
    (N : ℕ) (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    (k : ℤ) {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    (η : ℕ → ℂ) (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    (hslash : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      fourierCuspSeries A ∣[k] g =
        ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A)
    (d : ℕ) (hd : d ∣ N) :
    (mkAtkinLehnerCuspForm N hN hsf k hA η hη hslash : ℍ → ℂ) ∣[k]
      canonicalAtkinLehner N hN hsf d hd =
      extendSign η d • (mkAtkinLehnerCuspForm N hN hsf k hA η hη hslash : ℍ → ℂ) := by
  rw [mkAtkinLehnerCuspForm_coe]
  have hmem := canonicalAtkinLehner_mem_group N hN hsf d hd
  rw [hslash _ hmem]
  have hcd : cosetDivisor ⟨canonicalAtkinLehner N hN hsf d hd, hmem⟩ = d :=
    cosetDivisor_eq_of_mem _ (canonicalAtkinLehner_mem_coset N hN hsf d hd)
  congr 1
  change extendSign η (cosetDivisor ⟨canonicalAtkinLehner N hN hsf d hd, hmem⟩) = extendSign η d
  rw [hcd]

section NewformDegeneracyTrace

/-- Upper-triangular `U_p` scaling matrix `!![1/√p, j/√p; 0, √p]` of determinant `1` in `GL(2, ℝ)`. -/
def upperScaleGL (p : ℕ) (hp : 0 < p) (j : ℕ) : GL (Fin 2) ℝ where
  val := !![1 / Real.sqrt (p : ℝ), (j : ℝ) / Real.sqrt (p : ℝ); 0, Real.sqrt (p : ℝ)]
  inv := !![Real.sqrt (p : ℝ), -(j : ℝ) / Real.sqrt (p : ℝ); 0, 1 / Real.sqrt (p : ℝ)]
  val_inv := by
    have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
    ext i l
    fin_cases i <;> fin_cases l
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hs_ne]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hs_ne]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hs_ne]
  inv_val := by
    have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
    ext i l
    fin_cases i <;> fin_cases l
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hs_ne]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hs_ne]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hs_ne]

lemma upperScaleGL_det (p : ℕ) (hp : 0 < p) (j : ℕ) :
    (upperScaleGL p hp j).det.val = 1 := by
  have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change (!![1 / Real.sqrt (p : ℝ), (j : ℝ) / Real.sqrt (p : ℝ);
    0, Real.sqrt (p : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
  rw [Matrix.det_fin_two]
  dsimp
  field_simp [hs_ne]
  ring

/-- Averaging `fourierCuspSeries A` over `upperScaleGL p hp.pos j` (`j = 0, ..., p - 1`) at even
weight `k = 2 * m_k` extracts the `U_p`-shifted series `p^(1 - m_k) ∑_{m ≥ 1} A_{p * m} e^{2π i m τ}`. -/
lemma sum_fourierCuspSeries_slash_upperScaleGL
    {A : ℕ → ℂ} (hA : HasPolyGrowth A) {p : ℕ} (hp : p.Prime) (m_k : ℕ)
    {c_p : ℂ} (hAp : ∀ m : ℕ, A (p * m) = c_p * A m) :
    (∑ j : Fin p, fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) =
      (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p) • fourierCuspSeries A := by
  ext τ
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := hs_pos.ne'
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsC_ne : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  have hzpow_sqrt : ((Real.sqrt (p : ℝ) : ℂ)) ^ (-((2 * m_k : ℕ) : ℤ)) = ((p : ℂ) ^ m_k)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
    congr 1
    rw [pow_mul]
    have hsq : ((Real.sqrt (p : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by
      have hR : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      exact_mod_cast hR
    rw [hsq]
  -- Evaluate each slash term on `τ`
  have hslash_j : ∀ j : Fin p,
      (fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) τ =
        ((p : ℂ) ^ m_k)⁻¹ *
          ∑' n : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) *
            fourierCuspTerm A n ((τ : ℂ) / (p : ℂ)) := by
    intro j
    rw [slash_apply_of_det_eq_one (upperScaleGL_det p hp.pos j.val)]
    have hdet_pos : 0 < (upperScaleGL p hp.pos j.val).det.val := by
      rw [upperScaleGL_det]; exact zero_lt_one
    have hdenom : denom (upperScaleGL p hp.pos j.val) τ = (Real.sqrt (p : ℝ) : ℂ) := by
      dsimp [denom, upperScaleGL]
      simp
    have hsmul : ((upperScaleGL p hp.pos j.val • τ : ℍ) : ℂ) =
        (τ : ℂ) / (p : ℂ) + (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
      rw [coe_smul_of_det_pos hdet_pos, hdenom]
      dsimp [num, upperScaleGL]
      have hsq : ((Real.sqrt (p : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by
        have hR : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
        exact_mod_cast hR
      push_cast
      field_simp [hsC_ne, hpC_ne]
      rw [hsq]
      ring
    rw [hdenom, hzpow_sqrt, mul_comm _ (((p : ℂ) ^ m_k)⁻¹)]
    congr 1
    dsimp [fourierCuspSeries, fourierCuspTerm]
    congr 1
    ext n
    rw [hsmul]
    have hex : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        ((τ : ℂ) / (p : ℂ) + (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((τ : ℂ) / (p : ℂ)) := by ring
    rw [hex, Complex.exp_add]
    ring
  simp_rw [hslash_j, ← Finset.mul_sum]
  -- Swap finite sum over `Fin p` with `tsum` over `n : ℕ`
  have him_div : 0 < ((τ : ℂ) / (p : ℂ)).im := by
    have hdiv : (τ : ℂ) / (p : ℂ) = (τ : ℂ) * (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [div_eq_mul_inv]
    rw [hdiv]
    simpa [Complex.mul_im] using mul_pos τ.im_pos (inv_pos.mpr (by exact_mod_cast hp.pos))
  have hsummable_j : ∀ j : Fin p,
      Summable (fun n : ℕ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) *
          fourierCuspTerm A n ((τ : ℂ) / (p : ℂ))) := by
    intro j
    have hbase := fourierCuspTerm_summable hA him_div
    refine Summable.of_norm_bounded hbase.norm (fun n => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, one_mul]
  rw [← Summable.tsum_finsetSum (fun j _ => hsummable_j j)]
  have hinner : ∀ n : ℕ,
      (∑ j : Fin p,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) *
          fourierCuspTerm A n ((τ : ℂ) / (p : ℂ))) =
      if p ∣ n then (p : ℂ) * fourierCuspTerm A n ((τ : ℂ) / (p : ℂ)) else 0 := by
    intro n
    rw [← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j : ℝ) / (p : ℝ) : ℝ) : ℂ))) p,
      geom_sum_exp_div hp.pos n]
    by_cases hpn : p ∣ n <;> simp [hpn]
  simp_rw [hinner]
  -- Reindex `n = p * m`
  have hp_inj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
  have htsum_reidx :
      (∑' n : ℕ, if p ∣ n then (p : ℂ) * fourierCuspTerm A n ((τ : ℂ) / (p : ℂ)) else 0) =
      ∑' m : ℕ, ((p : ℂ) * c_p) * fourierCuspTerm A m (τ : ℂ) := by
    rw [← Function.Injective.tsum_eq hp_inj (fun n hn => by
      rw [Function.mem_support] at hn
      by_contra hnr
      have hnot : ¬(p ∣ n) := fun ⟨m, hm⟩ => hnr ⟨m, hm.symm⟩
      exact hn (by simp [hnot]))]
    congr 1
    ext m
    simp only [dvd_mul_right, ↓reduceIte, fourierCuspTerm, hAp m]
    have hexp_eq :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((p * m : ℕ) : ℂ) * ((τ : ℂ) / (p : ℂ))) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ : ℂ)) := by
      congr 1
      push_cast
      have hcancel : (p : ℂ) * (m : ℂ) * ((τ : ℂ) / (p : ℂ)) = (m : ℂ) * (τ : ℂ) := by
        field_simp [hpC_ne]
      calc 2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) * (m : ℂ)) * ((τ : ℂ) / (p : ℂ))
        _ = 2 * (Real.pi : ℂ) * Complex.I * (((p : ℂ) * (m : ℂ)) * ((τ : ℂ) / (p : ℂ))) := by ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (τ : ℂ)) := by rw [hcancel]
        _ = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ : ℂ) := by ring
    rw [hexp_eq]
    ring
  rw [htsum_reidx, tsum_mul_left]
  dsimp [fourierCuspSeries]
  ring

/-- **Newform Degeneracy Trace Vanishing**: for any squarefree level `N ≥ 1`, even weight
`k = 2 * m_k ≥ 2`, prime divisor `p ∣ N`, and `F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)`
with Fourier series `fourierCuspSeries A`, Atkin–Lehner `w_p^{(N)}`-eigenvalue `η(p) ∈ {±1}`, and
ramified newform recurrence `A_{p * m} = (-η(p) * p^(m_k - 1)) * A_m`, the degeneracy trace
`CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` vanishes identically (`= 0`). -/
theorem newform_trace_eq_zero
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    {η : ℕ → ℂ} (hη_p : η p = 1 ∨ η p = -1)
    (hAp : ∀ m : ℕ, A (p * m) = (-η p * (p : ℂ) ^ (m_k - 1)) * A m)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hF_coe : (F : ℍ → ℂ) = fourierCuspSeries A)
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η p • (F : ℍ → ℂ)) :
    letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0 := by
  let _hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  let M : ℕ := N / p
  have hM_mul : p * M = N := Nat.mul_div_cancel' hpN
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hp_not_M : ¬(p ∣ M) := by
    intro hdiv
    have hsq : p * p ∣ N := by rw [← hM_mul]; exact mul_dvd_mul_left p hdiv
    exact hp.not_isUnit (hsf p hsq)
  have hcop_pM : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hp_not_M
  let α_z : ℤ := Nat.gcdA p M
  let β_z : ℤ := -Nat.gcdB p M
  have hbez_z : (p : ℤ) * α_z - (M : ℤ) * β_z = 1 := by
    have hb := Nat.gcd_eq_gcd_ab p M
    rw [hcop_pM.gcd_eq_one, Nat.cast_one] at hb
    dsimp [α_z, β_z]; linarith
  -- Explicit `SL(2, ℤ)` matrices `γ_mat j` and their explicit inverses `γ_mat_inv j`
  let γ_mat : Fin p → SL(2, ℤ) := fun j =>
    ⟨!![α_z, α_z * (j.val : ℤ) + β_z; (M : ℤ), (M : ℤ) * (j.val : ℤ) + (p : ℤ)], by
      rw [Matrix.det_fin_two]; dsimp; linear_combination hbez_z⟩
  let γ_mat_inv : Fin p → SL(2, ℤ) := fun j =>
    ⟨!![(M : ℤ) * (j.val : ℤ) + (p : ℤ), -(α_z * (j.val : ℤ) + β_z); -(M : ℤ), α_z], by
      rw [Matrix.det_fin_two]; dsimp; linear_combination hbez_z⟩
  have hγ_mul_inv : ∀ j : Fin p, γ_mat j * γ_mat_inv j = 1 := by
    intro j
    apply Subtype.ext
    change (γ_mat j).1 * (γ_mat_inv j).1 = (1 : Matrix (Fin 2) (Fin 2) ℤ)
    ext i l
    fin_cases i <;> fin_cases l
    · dsimp [γ_mat, γ_mat_inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hbez_z
    · dsimp [γ_mat, γ_mat_inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · dsimp [γ_mat, γ_mat_inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · dsimp [γ_mat, γ_mat_inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hbez_z
  have hγ_inv_eq : ∀ j : Fin p, (γ_mat j)⁻¹ = γ_mat_inv j := by
    intro j
    apply mul_left_cancel (a := γ_mat j)
    rw [mul_inv_cancel, hγ_mul_inv j]
  have hγ_inv_inv : ∀ j : Fin p, (γ_mat_inv j)⁻¹ = γ_mat j := by
    intro j
    rw [← hγ_inv_eq j, inv_inv]
  have hγ_inv_mem_M : ∀ j : Fin p, γ_mat_inv j ∈ Gamma0 M := by
    intro j
    rw [Gamma0_mem]
    dsimp [γ_mat_inv]
    simp
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)
  let ℋ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 M).map (mapGL ℝ)
  -- Explicit coset representatives `rep : Option (Fin p) → ℋ` (`none ↦ 1`, `some j ↦ mapGL ℝ (γ_mat_inv j)`)
  let rep_SL : Option (Fin p) → SL(2, ℤ) := fun o =>
    match o with
    | none => 1
    | some j => γ_mat_inv j
  let rep_SL_inv : Option (Fin p) → SL(2, ℤ) := fun o =>
    match o with
    | none => 1
    | some j => γ_mat j
  have hrep_SL_inv_eq : ∀ o : Option (Fin p), (rep_SL o)⁻¹ = rep_SL_inv o := by
    intro o
    cases o with
    | none => exact inv_one
    | some j => exact hγ_inv_inv j
  have hrep_SL_mem : ∀ o : Option (Fin p), rep_SL o ∈ Gamma0 M := by
    intro o
    cases o with
    | none => exact Subgroup.one_mem _
    | some j => exact hγ_inv_mem_M j
  let rep : Option (Fin p) → ℋ := fun o =>
    ⟨mapGL ℝ (rep_SL o), ⟨rep_SL o, hrep_SL_mem o, rfl⟩⟩
  let qMap : Option (Fin p) → ℋ ⧸ 𝒢.subgroupOf ℋ := fun o => QuotientGroup.mk (rep o)
  -- Membership criterion in `𝒢.subgroupOf ℋ` via divisibility of lower-left entry by `N`
  have hmem_sub_iff : ∀ x y : Option (Fin p),
      qMap x = qMap y ↔ (N : ℤ) ∣ ((rep_SL_inv x * rep_SL y : SL(2, ℤ)).1 1 0) := by
    intro x y
    rw [← hrep_SL_inv_eq x]
    change QuotientGroup.mk (rep x) = QuotientGroup.mk (rep y) ↔ _
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change (mapGL ℝ (rep_SL x))⁻¹ * mapGL ℝ (rep_SL y) ∈ (Gamma0 N).map (mapGL ℝ) ↔ _
    rw [← map_inv, ← map_mul]
    constructor
    · rintro ⟨δ, hδ, heq⟩
      have hδ_eq : δ = (rep_SL x)⁻¹ * rep_SL y := mapGL_injective heq
      have hδ' : δ ∈ Gamma0 N := hδ
      rw [hδ_eq, Gamma0_mem] at hδ'
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hδ'
    · intro hdvd
      refine ⟨(rep_SL x)⁻¹ * rep_SL y, ?_, rfl⟩
      show (rep_SL x)⁻¹ * rep_SL y ∈ Gamma0 N
      rw [Gamma0_mem]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
  -- Injectivity of `qMap`
  have hqMap_inj : Function.Injective qMap := by
    intro o₁ o₂ heq
    have hdvd := (hmem_sub_iff o₁ o₂).mp heq
    have hMZ_ne : (M : ℤ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hNZ_eq : (N : ℤ) = (p : ℤ) * (M : ℤ) := by exact_mod_cast hM_mul.symm
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some j =>
        exfalso
        have h10 : ((rep_SL_inv none * rep_SL (some j) : SL(2, ℤ)).1 1 0) = -(M : ℤ) := by
          change ((1 * γ_mat_inv j : SL(2, ℤ)).1 1 0) = -(M : ℤ)
          rw [one_mul]; rfl
        rw [h10, hNZ_eq] at hdvd
        rcases hdvd with ⟨t, ht⟩
        have hp_neg1 : (p : ℤ) ∣ -1 := ⟨t, mul_left_cancel₀ hMZ_ne (by linear_combination ht)⟩
        exact hp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp hp_neg1))
    | some j₁ =>
      cases o₂ with
      | none =>
        exfalso
        have h10 : ((rep_SL_inv (some j₁) * rep_SL none : SL(2, ℤ)).1 1 0) = (M : ℤ) := by
          change ((γ_mat j₁ * 1 : SL(2, ℤ)).1 1 0) = (M : ℤ)
          rw [mul_one]; rfl
        rw [h10, hNZ_eq] at hdvd
        rcases hdvd with ⟨t, ht⟩
        have hp_one : (p : ℤ) ∣ 1 := ⟨t, mul_left_cancel₀ hMZ_ne (by linear_combination ht)⟩
        exact hp.not_dvd_one (Int.ofNat_dvd.mp hp_one)
      | some j₂ =>
        congr 1
        have h10 : ((rep_SL_inv (some j₁) * rep_SL (some j₂) : SL(2, ℤ)).1 1 0) =
            (M : ℤ) * ((M : ℤ) * ((j₂.val : ℤ) - (j₁.val : ℤ))) := by
          change ((γ_mat j₁).1 * (γ_mat_inv j₂).1) 1 0 = _
          dsimp [γ_mat, γ_mat_inv]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
          ring
        rw [h10, hNZ_eq] at hdvd
        rcases hdvd with ⟨t, ht⟩
        have hp_Mdiff : (p : ℤ) ∣ (M : ℤ) * ((j₂.val : ℤ) - (j₁.val : ℤ)) :=
          ⟨t, mul_left_cancel₀ hMZ_ne (by linear_combination ht)⟩
        have hcopZ : IsCoprime (p : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_pM
        have hp_diff : (p : ℤ) ∣ ((j₂.val : ℤ) - (j₁.val : ℤ)) :=
          hcopZ.dvd_of_dvd_mul_left hp_Mdiff
        have hj_lt1 : j₁.val < p := j₁.isLt
        have hj_lt2 : j₂.val < p := j₂.isLt
        rcases hp_diff with ⟨s, hs⟩
        have hs0 : s = 0 := by
          by_contra hs_ne
          have : s ≥ 1 ∨ s ≤ -1 := by omega
          rcases this with hs1 | hsm1
          · have : (p : ℤ) ≤ (p : ℤ) * s := le_mul_of_one_le_right (Nat.cast_nonneg p) hs1
            omega
          · have : (p : ℤ) * s ≤ -(p : ℤ) := by
              have : (p : ℤ) * (-s) ≥ (p : ℤ) :=
                le_mul_of_one_le_right (Nat.cast_nonneg p) (by omega)
              linarith
            omega
        rw [hs0, mul_zero] at hs
        exact Fin.ext (by omega)
  -- Surjectivity of `qMap`
  have hqMap_surj : Function.Surjective qMap := by
    intro q
    refine QuotientGroup.induction_on q (fun h => ?_)
    rcases h with ⟨g_GL, hg_M⟩
    rcases hg_M with ⟨g, hg_G0M, rfl⟩
    have hdvd_M : (M : ℤ) ∣ g.1 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (Gamma0_mem.mp hg_G0M)
    rcases hdvd_M with ⟨c₁, hc₁⟩
    have hNZ_eq : (N : ℤ) = (p : ℤ) * (M : ℤ) := by exact_mod_cast hM_mul.symm
    by_cases hpc₁ : (p : ℤ) ∣ c₁
    · refine ⟨none, ?_⟩
      change QuotientGroup.mk (rep none) = _
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change (mapGL ℝ (1 : SL(2, ℤ)))⁻¹ * mapGL ℝ g ∈ (Gamma0 N).map (mapGL ℝ)
      rw [map_one, inv_one, one_mul]
      refine ⟨g, ?_, rfl⟩
      show g ∈ Gamma0 N
      rw [Gamma0_mem]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      rw [hc₁, hNZ_eq]
      rcases hpc₁ with ⟨t, rfl⟩
      exact ⟨t, by ring⟩
    · have : Fact p.Prime := ⟨hp⟩
      have hM_zp : ((M : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        exact hp_not_M (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
      have hc₁_zp : (c₁ : ZMod p) ≠ 0 :=
        fun h0 => hpc₁ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
      have hprod_ne : ((M : ℤ) : ZMod p) * (c₁ : ZMod p) ≠ 0 := mul_ne_zero hM_zp hc₁_zp
      let z_j : ZMod p := -((g.1 0 0 : ℤ) : ZMod p) * (((M : ℤ) : ZMod p) * (c₁ : ZMod p))⁻¹
      let j : Fin p := ⟨z_j.val, z_j.val_lt⟩
      refine ⟨some j, ?_⟩
      change QuotientGroup.mk (rep (some j)) = _
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change (mapGL ℝ (γ_mat_inv j))⁻¹ * mapGL ℝ g ∈ (Gamma0 N).map (mapGL ℝ)
      rw [← map_inv, hγ_inv_inv j, ← map_mul]
      refine ⟨γ_mat j * g, ?_, rfl⟩
      show γ_mat j * g ∈ Gamma0 N
      rw [Gamma0_mem]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      have h10 : ((γ_mat j * g : SL(2, ℤ)).1 1 0) =
          (M : ℤ) * (g.1 0 0 + (p : ℤ) * c₁ + (M : ℤ) * c₁ * (j.val : ℤ)) := by
        have hmul10 : ((γ_mat j * g : SL(2, ℤ)).1 1 0) =
            (M : ℤ) * g.1 0 0 + ((M : ℤ) * (j.val : ℤ) + (p : ℤ)) * g.1 1 0 := by
          change ((γ_mat j).1 * g.1) 1 0 = _
          dsimp [γ_mat]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hmul10, hc₁]
        ring
      rw [h10, hNZ_eq]
      have hp_factor : (p : ℤ) ∣ (g.1 0 0 + (p : ℤ) * c₁ + (M : ℤ) * c₁ * (j.val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        push_cast
        have hj_cast : (j.val : ZMod p) = z_j := ZMod.natCast_zmod_val z_j
        rw [ZMod.natCast_self p, zero_mul, add_zero, hj_cast]
        have hM_cast : (M : ZMod p) = ((M : ℤ) : ZMod p) := by push_cast; rfl
        rw [hM_cast]
        dsimp [z_j]
        have hinv_cancel : (((M : ℤ) : ZMod p) * (c₁ : ZMod p)) *
            (((M : ℤ) : ZMod p) * (c₁ : ZMod p))⁻¹ = 1 :=
          mul_inv_cancel₀ hprod_ne
        calc ((g.1 0 0 : ℤ) : ZMod p) +
              ((M : ℤ) : ZMod p) * (c₁ : ZMod p) *
                (-((g.1 0 0 : ℤ) : ZMod p) * (((M : ℤ) : ZMod p) * (c₁ : ZMod p))⁻¹)
          _ = ((g.1 0 0 : ℤ) : ZMod p) -
                ((g.1 0 0 : ℤ) : ZMod p) *
                  ((((M : ℤ) : ZMod p) * (c₁ : ZMod p)) *
                    (((M : ℤ) : ZMod p) * (c₁ : ZMod p))⁻¹) := by ring
          _ = 0 := by rw [hinv_cancel, mul_one, sub_self]
      rcases hp_factor with ⟨t, ht⟩
      exact ⟨t, by linear_combination (M : ℤ) * ht⟩
  let eCoset : Option (Fin p) ≃ (ℋ ⧸ 𝒢.subgroupOf ℋ) :=
    Equiv.ofBijective qMap ⟨hqMap_inj, hqMap_surj⟩
  -- Matrix factorization `canonicalAtkinLehner N hN hsf p hpN * upperScaleGL p hp.pos j = mapGL ℝ (γ_mat j)`
  have hmat_fac : ∀ j : Fin p,
      canonicalAtkinLehner N hN hsf p hpN * upperScaleGL p hp.pos j.val = mapGL ℝ (γ_mat j) := by
    intro j
    have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos)
    have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg p)
    apply Units.ext
    ext i l
    have hmap_entry : ((mapGL ℝ (γ_mat j) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i l =
        ((γ_mat j).1 i l : ℝ) := rfl
    rw [hmap_entry]
    fin_cases i <;> fin_cases l
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        canonicalAtkinLehner, mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01]
      dsimp [upperScaleGL, γ_mat, α_z]
      field_simp [hs_ne]; ring
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, canonicalAtkinLehner, mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01]
      dsimp [upperScaleGL, γ_mat, α_z, β_z, M]
      push_cast
      field_simp [hs_ne]
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, canonicalAtkinLehner, mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11]
      dsimp [upperScaleGL, γ_mat]
      push_cast
      dsimp [M]
      field_simp [hs_ne]; ring
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Fin.mk_one, canonicalAtkinLehner, mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11]
      dsimp [upperScaleGL, γ_mat]
      push_cast
      dsimp [M]
      have h1 : (1 : ℝ) * Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := by
        rw [one_mul, hsq]
      rw [h1]
      field_simp [hs_ne]
  -- Evaluate `CuspForm.trace ℋ F` via `eCoset`
  ext τ
  let _ : Fintype (ℋ ⧸ 𝒢.subgroupOf ℋ) := Fintype.ofFinite _
  rw [CuspForm.coe_trace, FunLike.coe_zero, Pi.zero_apply]
  change (∑ q : ℋ ⧸ 𝒢.subgroupOf ℋ, SlashInvariantForm.quotientFunc F q) τ = 0
  rw [← Equiv.sum_comp eCoset, Fintype.sum_option, Pi.add_apply, Finset.sum_apply]
  have hnone : SlashInvariantForm.quotientFunc F (eCoset none) = (F : ℍ → ℂ) := by
    change SlashInvariantForm.quotientFunc F (QuotientGroup.mk (rep none)) = _
    rw [SlashInvariantForm.quotientFunc_mk]
    change (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] (mapGL ℝ (1 : SL(2, ℤ)))⁻¹ = _
    rw [map_one, inv_one, SlashAction.slash_one]
  have hsome : ∀ j : Fin p,
      SlashInvariantForm.quotientFunc F (eCoset (some j)) =
        η p • (fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) := by
    intro j
    change SlashInvariantForm.quotientFunc F (QuotientGroup.mk (rep (some j))) = _
    rw [SlashInvariantForm.quotientFunc_mk]
    change (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] (mapGL ℝ (γ_mat_inv j))⁻¹ = _
    rw [← map_inv, hγ_inv_inv j, ← hmat_fac j, SlashAction.slash_mul, hAL_p, hF_coe]
    have hdet_pos : 0 < (upperScaleGL p hp.pos j.val).det.val := by
      rw [upperScaleGL_det]; exact zero_lt_one
    exact smul_slash_of_det_pos hdet_pos (η p) (fourierCuspSeries A)
  rw [hnone, hF_coe]
  have hsum_some :
      (∑ j : Fin p, SlashInvariantForm.quotientFunc F (eCoset (some j)) τ) =
      (η p • ∑ j : Fin p, fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) τ := by
    rw [Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [hsome j, Pi.smul_apply])
  rw [hsum_some, sum_fourierCuspSeries_slash_upperScaleGL hA hp m_k hAp]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpmk_ne : (p : ℂ) ^ m_k ≠ 0 := pow_ne_zero m_k hpC_ne
  have hη_sq : η p * η p = 1 := by
    rcases hη_p with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hp_pow_mk : (p : ℂ) * (p : ℂ) ^ (m_k - 1) = (p : ℂ) ^ m_k := by
    have hsub : (m_k - 1) + 1 = m_k := Nat.sub_add_cancel hm_k
    rw [mul_comm, ← pow_succ, hsub]
  have hcoeff_zero :
      1 + η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * (-η p * (p : ℂ) ^ (m_k - 1))) = 0 := by
    calc 1 + η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * (-η p * (p : ℂ) ^ (m_k - 1)))
      _ = 1 - (η p * η p) * (((p : ℂ) ^ m_k)⁻¹ * ((p : ℂ) * (p : ℂ) ^ (m_k - 1))) := by ring
      _ = 1 - 1 * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) ^ m_k) := by rw [hη_sq, hp_pow_mk]
      _ = 0 := by rw [one_mul, inv_mul_cancel₀ hpmk_ne, sub_self]
  calc fourierCuspSeries A τ +
        η p * ((((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * (-η p * (p : ℂ) ^ (m_k - 1))) *
          fourierCuspSeries A τ)
    _ = (1 + η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * (-η p * (p : ℂ) ^ (m_k - 1)))) *
          fourierCuspSeries A τ := by ring
    _ = 0 := by rw [hcoeff_zero, zero_mul]

end NewformDegeneracyTrace

end TruthMines.SquarefreeSmallConductorConverse
