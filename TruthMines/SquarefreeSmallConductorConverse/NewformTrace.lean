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
open scoped ModularForm MatrixGroups Topology Pointwise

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

/-- General `U_p`-averaging identity: averaging `fourierCuspSeries A` over `upperScaleGL p hp.pos j`
(`j = 0, ..., p - 1`) at even weight `k = 2 * m_k` extracts the `U_p`-shifted Fourier series
`p^(1 - m_k) ∑_{m ≥ 1} A_{p * m} e^{2π i m τ}`. -/
lemma sum_fourierCuspSeries_slash_upperScaleGL_general
    {A : ℕ → ℂ} (hA : HasPolyGrowth A) {p : ℕ} (hp : p.Prime) (m_k : ℕ) :
    (∑ j : Fin p, fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) =
      (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ)) • fourierCuspSeries (fun m => A (p * m)) := by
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
  have hp_inj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
  have htsum_reidx :
      (∑' n : ℕ, if p ∣ n then (p : ℂ) * fourierCuspTerm A n ((τ : ℂ) / (p : ℂ)) else 0) =
      ∑' m : ℕ, (p : ℂ) * fourierCuspTerm (fun m => A (p * m)) m (τ : ℂ) := by
    rw [← Function.Injective.tsum_eq hp_inj (fun n hn => by
      rw [Function.mem_support] at hn
      by_contra hnr
      have hnot : ¬(p ∣ n) := fun ⟨m, hm⟩ => hnr ⟨m, hm.symm⟩
      exact hn (by simp [hnot]))]
    congr 1
    ext m
    simp only [dvd_mul_right, ↓reduceIte, fourierCuspTerm]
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
  rw [htsum_reidx, tsum_mul_left]
  dsimp [fourierCuspSeries]
  ring

/-- Explicit `SL(2, ℤ)` right-coset representatives for `Γ₀(p * M) \ Γ₀(M)` when `p` is prime and
`¬(p ∣ M)`, parameterized by `j : Fin p`. -/
def gamma0PrimeMulCosetMat (p M : ℕ) (hp : p.Prime) (hp_not_M : ¬(p ∣ M)) (j : Fin p) : SL(2, ℤ) :=
  have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hp_not_M
  let α_z : ℤ := Nat.gcdA p M
  let β_z : ℤ := -Nat.gcdB p M
  ⟨!![α_z, α_z * (j.val : ℤ) + β_z; (M : ℤ), (M : ℤ) * (j.val : ℤ) + (p : ℤ)], by
    have hb := Nat.gcd_eq_gcd_ab p M
    rw [hcop.gcd_eq_one, Nat.cast_one] at hb
    rw [Matrix.det_fin_two]; dsimp [α_z, β_z]; linear_combination -hb⟩

/-- General coset decomposition of `CuspForm.trace` from `Γ₀(N)` (`N = p * M`, `p ∤ M`) to `Γ₀(M)`
into `1 + p` explicit `SL(2, ℤ)` translates `G + ∑_{j : Fin p} (G ∣[k] γ_mat j)`. -/
lemma gamma0_trace_of_prime_mul_level
    {N M p : ℕ} [NeZero N] [NeZero M] (hM_pos : 0 < M)
    (hp : p.Prime) (hM_mul : p * M = N) (hp_not_M : ¬(p ∣ M))
    {k : ℤ} (G : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 M).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    (CuspForm.trace ((Gamma0 M).map (mapGL ℝ)) G : ℍ → ℂ) =
      (G : ℍ → ℂ) + ∑ j : Fin p,
        ((G : ℍ → ℂ) ∣[k] mapGL ℝ (gamma0PrimeMulCosetMat p M hp hp_not_M j)) := by
  let _hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 M).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  have hcop_pM : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hp_not_M
  let α_z : ℤ := Nat.gcdA p M
  let β_z : ℤ := -Nat.gcdB p M
  have hbez_z : (p : ℤ) * α_z - (M : ℤ) * β_z = 1 := by
    have hb := Nat.gcd_eq_gcd_ab p M
    rw [hcop_pM.gcd_eq_one, Nat.cast_one] at hb
    dsimp [α_z, β_z]; linarith
  let γ_mat : Fin p → SL(2, ℤ) := gamma0PrimeMulCosetMat p M hp hp_not_M
  let γ_mat_inv : Fin p → SL(2, ℤ) := fun j =>
    ⟨!![(M : ℤ) * (j.val : ℤ) + (p : ℤ), -(α_z * (j.val : ℤ) + β_z); -(M : ℤ), α_z], by
      rw [Matrix.det_fin_two]; dsimp; linear_combination hbez_z⟩
  have hγ_mul_inv : ∀ j : Fin p, γ_mat j * γ_mat_inv j = 1 := by
    intro j
    apply Subtype.ext
    change (γ_mat j).1 * (γ_mat_inv j).1 = (1 : Matrix (Fin 2) (Fin 2) ℤ)
    ext i l
    fin_cases i <;> fin_cases l
    · dsimp [γ_mat, gamma0PrimeMulCosetMat, γ_mat_inv, α_z, β_z]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hbez_z
    · dsimp [γ_mat, gamma0PrimeMulCosetMat, γ_mat_inv, α_z, β_z]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · dsimp [γ_mat, gamma0PrimeMulCosetMat, γ_mat_inv, α_z, β_z]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · dsimp [γ_mat, gamma0PrimeMulCosetMat, γ_mat_inv, α_z, β_z]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hbez_z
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
          dsimp [γ_mat, gamma0PrimeMulCosetMat, γ_mat_inv, α_z, β_z]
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
          dsimp [γ_mat, gamma0PrimeMulCosetMat, α_z, β_z]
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
  ext τ
  let _ : Fintype (ℋ ⧸ 𝒢.subgroupOf ℋ) := Fintype.ofFinite _
  rw [CuspForm.coe_trace]
  change (∑ q : ℋ ⧸ 𝒢.subgroupOf ℋ, SlashInvariantForm.quotientFunc G q) τ = _
  rw [← Equiv.sum_comp eCoset, Fintype.sum_option, Pi.add_apply, Finset.sum_apply]
  have hnone : SlashInvariantForm.quotientFunc G (eCoset none) = (G : ℍ → ℂ) := by
    change SlashInvariantForm.quotientFunc G (QuotientGroup.mk (rep none)) = _
    rw [SlashInvariantForm.quotientFunc_mk]
    change (G : ℍ → ℂ) ∣[k] (mapGL ℝ (1 : SL(2, ℤ)))⁻¹ = _
    rw [map_one, inv_one, SlashAction.slash_one]
  have hsome : ∀ j : Fin p,
      SlashInvariantForm.quotientFunc G (eCoset (some j)) =
        (G : ℍ → ℂ) ∣[k] mapGL ℝ (γ_mat j) := by
    intro j
    change SlashInvariantForm.quotientFunc G (QuotientGroup.mk (rep (some j))) = _
    rw [SlashInvariantForm.quotientFunc_mk]
    change (G : ℍ → ℂ) ∣[k] (mapGL ℝ (γ_mat_inv j))⁻¹ = _
    rw [← map_inv, hγ_inv_inv j]
  rw [hnone]
  simp only [Pi.add_apply, Finset.sum_apply, hsome, γ_mat]

/-- **Atkin–Lehner Degeneracy Trace vs. `U_p` Identity ([Atkin–Lehner 1970, Lemma 17])**:
for any squarefree level `N ≥ 1`, even weight `k = 2 * m_k`, prime divisor `p ∣ N`, and
`F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` with Fourier series `fourierCuspSeries A` and
Atkin–Lehner `w_p^{(N)}`-eigenvalue `η(p)` (without assuming `F` is a `U_p`-eigenform), the
degeneracy trace to `Γ₀(N / p)` equals `F + η(p) * p^(1 - m_k) • fourierCuspSeries (A (p * ·))`. -/
theorem newform_trace_eq_add_up
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    {η : ℕ → ℂ}
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hF_coe : (F : ℍ → ℂ) = fourierCuspSeries A)
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η p • (F : ℍ → ℂ)) :
    letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    (CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F : ℍ → ℂ) =
      (F : ℍ → ℂ) + (η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ))) •
        fourierCuspSeries (fun m => A (p * m)) := by
  let _hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  let M : ℕ := N / p
  have hM_mul : p * M = N := Nat.mul_div_cancel' hpN
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hp_not_M : ¬(p ∣ M) := by
    intro hdiv
    have hsq : p * p ∣ N := by rw [← hM_mul]; exact mul_dvd_mul_left p hdiv
    exact hp.not_isUnit (hsf p hsq)
  have hmat_fac : ∀ j : Fin p,
      canonicalAtkinLehner N hN hsf p hpN * upperScaleGL p hp.pos j.val =
        mapGL ℝ (gamma0PrimeMulCosetMat p M hp hp_not_M j) := by
    intro j
    have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos)
    have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg p)
    apply Units.ext
    ext i l
    have hmap_entry :
        ((mapGL ℝ (gamma0PrimeMulCosetMat p M hp hp_not_M j) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) i l =
        ((gamma0PrimeMulCosetMat p M hp hp_not_M j).1 i l : ℝ) := rfl
    rw [hmap_entry]
    fin_cases i <;> fin_cases l
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        canonicalAtkinLehner, mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01]
      dsimp [upperScaleGL, gamma0PrimeMulCosetMat]
      field_simp [hs_ne]; ring
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, canonicalAtkinLehner, mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01]
      dsimp [upperScaleGL, gamma0PrimeMulCosetMat, M]
      push_cast
      field_simp [hs_ne]
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, canonicalAtkinLehner, mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11]
      dsimp [upperScaleGL, gamma0PrimeMulCosetMat]
      push_cast
      dsimp [M]
      field_simp [hs_ne]; ring
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Fin.mk_one, canonicalAtkinLehner, mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11]
      dsimp [upperScaleGL, gamma0PrimeMulCosetMat]
      push_cast
      dsimp [M]
      have h1 : (1 : ℝ) * Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := by
        rw [one_mul, hsq]
      rw [h1]
      field_simp [hs_ne]
  rw [gamma0_trace_of_prime_mul_level hM_pos hp hM_mul hp_not_M F]
  have hsum :
      (∑ j : Fin p, (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)]
        mapGL ℝ (gamma0PrimeMulCosetMat p M hp hp_not_M j)) =
      η p • ∑ j : Fin p, fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hmat_fac j, SlashAction.slash_mul, hAL_p, hF_coe]
    have hdet_pos : 0 < (upperScaleGL p hp.pos j.val).det.val := by
      rw [upperScaleGL_det]; exact zero_lt_one
    exact smul_slash_of_det_pos hdet_pos (η p) (fourierCuspSeries A)
  rw [hsum, sum_fourierCuspSeries_slash_upperScaleGL_general hA hp m_k, smul_smul]

/-- **Degeneracy Trace Scalar Identity at a Ramified Prime `p ∣ N`**: for any squarefree level
`N ≥ 1`, even weight `k = 2 * m_k`, prime divisor `p ∣ N`, and
`F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` with Fourier series `fourierCuspSeries A`,
Atkin–Lehner `w_p^{(N)}`-eigenvalue `η(p)`, and `U_p`-eigenform relation `A_{p * m} = c_p * A_m`,
the degeneracy trace `CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` evaluates to the scalar
multiple `(1 + η(p) * p^(1 - m_k) * c_p) • F`. -/
theorem newform_trace_eq_smul
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    {η : ℕ → ℂ} {c_p : ℂ}
    (hAp : ∀ m : ℕ, A (p * m) = c_p * A m)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hF_coe : (F : ℍ → ℂ) = fourierCuspSeries A)
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η p • (F : ℍ → ℂ)) :
    letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    (CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F : ℍ → ℂ) =
      (1 + η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p)) • (F : ℍ → ℂ) := by
  let _hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  rw [newform_trace_eq_add_up hN hsf hp hpN hA F hF_coe hAL_p]
  have hup : fourierCuspSeries (fun m => A (p * m)) = c_p • fourierCuspSeries A := by
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul, fourierCuspSeries, fourierCuspTerm, hAp]
    simpa [mul_assoc] using (tsum_mul_left (a := c_p)
      (f := fun n : ℕ => A n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (τ : ℂ))))
  rw [hup, hF_coe, smul_smul]
  ext τ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Action of `(upperScaleGL p hp.pos 0)⁻¹ = diag(√p, 1/√p)` (`z ↦ p z`) on `fourierCuspSeries A`
at even weight `2 * m_k`, producing `p^(m_k) • fourierCuspSeries (fun m => if p ∣ m then A (m / p) else 0)`. -/
lemma fourierCuspSeries_slash_upperScaleGL_zero_inv
    {A : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (m_k : ℕ) :
    fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] (upperScaleGL p hp.pos 0)⁻¹ =
      ((p : ℂ) ^ m_k) • fourierCuspSeries (fun m => if p ∣ m then A (m / p) else 0) := by
  ext τ
  rw [Pi.smul_apply, smul_eq_mul]
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := hs_pos.ne'
  have hsC_ne : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  have hsq : ((Real.sqrt (p : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by
    have hR : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    exact_mod_cast hR
  have hdet_inv : ((upperScaleGL p hp.pos 0)⁻¹).det.val = 1 := by
    rw [map_inv, Units.val_inv_eq_inv_val, upperScaleGL_det, inv_one]
  have hdet_pos : 0 < ((upperScaleGL p hp.pos 0)⁻¹).det.val := by
    rw [hdet_inv]; exact zero_lt_one
  rw [slash_apply_of_det_eq_one hdet_inv]
  have hinv_10 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
    rfl
  have hinv_11 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      1 / Real.sqrt (p : ℝ) := rfl
  have hinv_00 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      Real.sqrt (p : ℝ) := rfl
  have hinv_01 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    change -(((0 : ℕ) : ℝ)) / Real.sqrt (p : ℝ) = 0; simp
  have hdenom : denom (upperScaleGL p hp.pos 0)⁻¹ τ = ((Real.sqrt (p : ℝ) : ℂ))⁻¹ := by
    simp [denom, hinv_10, hinv_11]
  have hzpow : (((Real.sqrt (p : ℝ) : ℂ))⁻¹) ^ (-((2 * m_k : ℕ) : ℤ)) = (p : ℂ) ^ m_k := by
    rw [_root_.inv_zpow, _root_.zpow_neg, inv_inv, zpow_natCast, pow_mul, hsq]
  have hsmul : (((upperScaleGL p hp.pos 0)⁻¹ • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
    rw [coe_smul_of_det_pos hdet_pos, hdenom]
    simp only [num, hinv_00, hinv_01, Complex.ofReal_zero, add_zero]
    field_simp [hsC_ne]
    rw [hsq]; ring
  rw [hdenom, hzpow, mul_comm _ ((p : ℂ) ^ m_k)]
  congr 1
  dsimp [fourierCuspSeries]
  let g : ℕ → ℂ := fun m =>
    fourierCuspTerm (fun k => if p ∣ k then A (k / p) else 0) m τ
  have hsupp : Function.support g ⊆ Set.range (fun n : ℕ => p * n) := by
    intro m hm
    rw [Function.mem_support] at hm
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · exfalso
      apply hm
      dsimp [g, fourierCuspTerm]
      simp [hpm]
  rw [← Function.Injective.tsum_eq (mul_right_injective₀ hp.ne_zero) hsupp]
  refine tsum_congr (fun n => ?_)
  have hdvd_pn : p ∣ p * n := dvd_mul_right p n
  dsimp [g, fourierCuspTerm]
  simp only [hdvd_pn, ↓reduceIte, Nat.mul_div_cancel_left n hp.pos, hsmul]
  push_cast
  congr 2
  ring

/-- Subgroup inclusion `Γ₀(p * M) ≤ g₀ Γ₀(M) g₀⁻¹` for `g₀ = (upperScaleGL p hp.pos 0)⁻¹` (`z ↦ p z`). -/
lemma gamma0_prime_mul_le_conj_upperScaleGL_zero_inv
    (M p : ℕ) (hp : p.Prime) :
    ((Gamma0 (p * M)).map (mapGL ℝ)) ≤
      ConjAct.toConjAct ((upperScaleGL p hp.pos 0)⁻¹)⁻¹ • ((Gamma0 M).map (mapGL ℝ)) := by
  rintro x ⟨σ, hσ, rfl⟩
  rw [inv_inv]
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul]
  have hdvd : ((p * M : ℕ) : ℤ) ∣ σ.1 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p * M)).mp (Gamma0_mem.mp hσ)
  have hp_dvd : (p : ℤ) ∣ σ.1 1 0 := dvd_trans ⟨(M : ℤ), by push_cast; ring⟩ hdvd
  rcases hp_dvd with ⟨c₁, hc₁⟩
  have hM_c₁ : (M : ℤ) ∣ c₁ := by
    rcases hdvd with ⟨t, ht⟩
    have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    refine ⟨t, mul_left_cancel₀ hpZ_ne ?_⟩
    calc (p : ℤ) * c₁ = σ.1 1 0 := hc₁.symm
      _ = ((p * M : ℕ) : ℤ) * t := ht
      _ = (p : ℤ) * ((M : ℤ) * t) := by push_cast; ring
  let σ' : SL(2, ℤ) :=
    ⟨!![σ.1 0 0, (p : ℤ) * σ.1 0 1; c₁, σ.1 1 1], by
      have hdet := σ.2
      rw [Matrix.det_fin_two] at hdet ⊢
      dsimp
      calc σ.1 0 0 * σ.1 1 1 - (p : ℤ) * σ.1 0 1 * c₁
        _ = σ.1 0 0 * σ.1 1 1 - σ.1 0 1 * ((p : ℤ) * c₁) := by ring
        _ = σ.1 0 0 * σ.1 1 1 - σ.1 0 1 * σ.1 1 0 := by rw [← hc₁]
        _ = 1 := hdet⟩
  have hσ'_mem : σ' ∈ Gamma0 M := by
    rw [Gamma0_mem]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hM_c₁
  refine ⟨σ', hσ'_mem, ?_⟩
  symm
  have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos)
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  apply Units.ext
  ext i l
  have hmap_lhs : ∀ (τ : SL(2, ℤ)) r s,
      ((mapGL ℝ τ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) r s = (τ.1 r s : ℝ) :=
    fun _ _ _ => rfl
  have hinv_00 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      Real.sqrt (p : ℝ) := rfl
  have hinv_01 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    change -(((0 : ℕ) : ℝ)) / Real.sqrt (p : ℝ) = 0; simp
  have hinv_10 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
    rfl
  have hinv_11 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      1 / Real.sqrt (p : ℝ) := rfl
  fin_cases i <;> fin_cases l <;>
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, inv_inv, hmap_lhs, hinv_00, hinv_01, hinv_10, hinv_11]
  · dsimp [σ', upperScaleGL]; field_simp [hs_ne]; ring
  · dsimp [σ', upperScaleGL]; push_cast; ring_nf; rw [hsq]; ring
  · dsimp [σ', upperScaleGL]
    have hc₁R : (σ.1 1 0 : ℝ) = (p : ℝ) * (c₁ : ℝ) := by exact_mod_cast hc₁
    rw [hc₁R]; field_simp [hs_ne]; ring_nf; rw [hsq]
  · dsimp [σ', upperScaleGL]; field_simp [hs_ne]; ring

/-- Unramified Hecke operator `T_p : S_{2 m_k}(Γ₀(M)) → S_{2 m_k}(Γ₀(M))` (normalized by
`p^(1 - m_k)`) for any prime `p ∤ M`, constructed from Mathlib's `CuspForm.translate`,
`CuspForm.restrict`, and `CuspForm.trace`. -/
def unramifiedHeckeCuspForm
    {M m_k : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime)
    (F : CuspForm ((Gamma0 M).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ)) :
    CuspForm ((Gamma0 M).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ) :=
  letI : NeZero (p * M) := ⟨Nat.mul_ne_zero hp.ne_zero (NeZero.ne M)⟩
  letI : ((Gamma0 (p * M)).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 M).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  CuspForm.trace ((Gamma0 M).map (mapGL ℝ))
    ((CuspForm.translate F (upperScaleGL p hp.pos 0)⁻¹).restrict
      (gamma0_prime_mul_le_conj_upperScaleGL_zero_inv M p hp))

/-- Explicit Fourier series identity for `unramifiedHeckeCuspForm hp F`: at even weight `2 * m_k`
and prime `p ∤ M`, its `m`-th Fourier coefficient is
`p^(1 - m_k) * A(p * m) + p^(m_k) * (if p ∣ m then A(m / p) else 0)`. -/
theorem unramifiedHeckeCuspForm_coe_eq
    {M m_k : ℕ} (hM_pos : 0 < M) [NeZero M]
    {p : ℕ} (hp : p.Prime) (hp_not_M : ¬(p ∣ M))
    {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    (F : CuspForm ((Gamma0 M).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hF_coe : (F : ℍ → ℂ) = fourierCuspSeries A) :
    (unramifiedHeckeCuspForm hp F : ℍ → ℂ) =
      (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ)) • fourierCuspSeries (fun m => A (p * m)) +
        ((p : ℂ) ^ m_k) • fourierCuspSeries (fun m => if p ∣ m then A (m / p) else 0) := by
  let _ : NeZero (p * M) := ⟨Nat.mul_ne_zero hp.ne_zero (NeZero.ne M)⟩
  let G : CuspForm ((Gamma0 (p * M)).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ) :=
    (CuspForm.translate F (upperScaleGL p hp.pos 0)⁻¹).restrict
      (gamma0_prime_mul_le_conj_upperScaleGL_zero_inv M p hp)
  have hG_coe : (G : ℍ → ℂ) = (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] (upperScaleGL p hp.pos 0)⁻¹ :=
    rfl
  let _hfin := isFiniteRelIndex_of_isArithmetic ((Gamma0 (p * M)).map (mapGL ℝ))
      ((Gamma0 M).map (mapGL ℝ))
  change (CuspForm.trace ((Gamma0 M).map (mapGL ℝ)) G : ℍ → ℂ) = _
  rw [gamma0_trace_of_prime_mul_level hM_pos hp rfl hp_not_M G]
  have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hp_not_M
  let α_z : ℤ := Nat.gcdA p M
  let β_z : ℤ := -Nat.gcdB p M
  have hbez_z : (p : ℤ) * α_z - (M : ℤ) * β_z = 1 := by
    have hb := Nat.gcd_eq_gcd_ab p M
    rw [hcop.gcd_eq_one, Nat.cast_one] at hb
    dsimp [α_z, β_z]; linarith
  let δ₀ : SL(2, ℤ) :=
    ⟨!![(p : ℤ) * α_z, β_z; (M : ℤ), 1], by
      rw [Matrix.det_fin_two]; dsimp; linear_combination hbez_z⟩
  have hδ₀_mem : mapGL ℝ δ₀ ∈ (Gamma0 M).map (mapGL ℝ) := by
    refine ⟨δ₀, ?_, rfl⟩
    show δ₀ ∈ Gamma0 M
    rw [Gamma0_mem]; dsimp [δ₀]; simp
  have hmat_fac : ∀ j : Fin p,
      (upperScaleGL p hp.pos 0)⁻¹ * mapGL ℝ (gamma0PrimeMulCosetMat p M hp hp_not_M j) =
        mapGL ℝ δ₀ * upperScaleGL p hp.pos j.val := by
    intro j
    have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos)
    have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    have hmap_entry : ∀ (τ : SL(2, ℤ)) r s,
        ((mapGL ℝ τ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) r s = (τ.1 r s : ℝ) :=
      fun _ _ _ => rfl
    have hinv_00 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        Real.sqrt (p : ℝ) := rfl
    have hinv_01 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
      change -(((0 : ℕ) : ℝ)) / Real.sqrt (p : ℝ) = 0; simp
    have hinv_10 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
      rfl
    have hinv_11 : (((upperScaleGL p hp.pos 0)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        1 / Real.sqrt (p : ℝ) := rfl
    apply Units.ext
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, hmap_entry, hinv_00, hinv_01, hinv_10, hinv_11]
    · dsimp [gamma0PrimeMulCosetMat, δ₀, upperScaleGL, α_z, β_z]
      push_cast; field_simp [hs_ne]; ring_nf; simp only [hsq]; ring
    · dsimp [gamma0PrimeMulCosetMat, δ₀, upperScaleGL, α_z, β_z]
      push_cast; field_simp [hs_ne]; ring_nf; simp only [hsq]; ring
    · dsimp [gamma0PrimeMulCosetMat, δ₀, upperScaleGL, α_z, β_z]
      ring
    · dsimp [gamma0PrimeMulCosetMat, δ₀, upperScaleGL, α_z, β_z]
      push_cast; field_simp [hs_ne]; ring_nf; simp only [hsq]
  have hsum :
      (∑ j : Fin p, (G : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)]
        mapGL ℝ (gamma0PrimeMulCosetMat p M hp hp_not_M j)) =
      ∑ j : Fin p, fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hG_coe, ← SlashAction.slash_mul, hmat_fac j, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq F (mapGL ℝ δ₀) hδ₀_mem, hF_coe]
  rw [hsum, hG_coe, hF_coe, fourierCuspSeries_slash_upperScaleGL_zero_inv hp m_k,
    sum_fourierCuspSeries_slash_upperScaleGL_general hA hp m_k, add_comm]

/-- **Newform Degeneracy Trace Vanishing (Sufficiency)**: when `c_p = -η(p) * p^(m_k - 1)` with
`η(p) ∈ {±1}`, the degeneracy trace `CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` vanishes
identically (`= 0`). -/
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
  ext τ
  have hsmul := congr_fun (newform_trace_eq_smul hN hsf hp hpN hA hAp F hF_coe hAL_p) τ
  rw [hsmul, Pi.smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply]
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
  rw [hcoeff_zero, zero_mul]

/-- **Ramified Atkin–Lehner Coefficient Necessity ([Atkin–Lehner 1970, Theorem 3(ii)])**:
for any non-zero cusp form `F ≠ 0` at squarefree level `N` and even weight `2 * m_k ≥ 2` satisfying
the `U_p`-eigenform law `A (p * m) = A p * A m`, the Atkin–Lehner involution equation
`F ∣[2 * m_k] w_p^{(N)} = η(p) • F` (`η(p) ∈ {±1}`), and vanishing prime degeneracy trace
`CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0`, the `p`-th Fourier coefficient is
necessarily `A p = -η(p) * p^(m_k - 1)`. -/
theorem ramified_coeff_of_newform_trace_eq_zero
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    {η : ℕ → ℂ} (hη_p : η p = 1 ∨ η p = -1)
    (hAp : ∀ m : ℕ, A (p * m) = A p * A m)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hF_ne : F ≠ 0)
    (hF_coe : (F : ℍ → ℂ) = fourierCuspSeries A)
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η p • (F : ℍ → ℂ))
    (htrace :
      letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
        isFiniteRelIndex_of_isArithmetic _ _
      CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0) :
    A p = -η p * (p : ℂ) ^ (m_k - 1) := by
  let _hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  have hcoe_ne : (F : ℍ → ℂ) ≠ 0 := fun h0 => hF_ne (DFunLike.coe_injective h0)
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℍ, (F : ℍ → ℂ) τ₀ ≠ 0 := Function.ne_iff.mp hcoe_ne
  have hsmul := congr_fun (newform_trace_eq_smul hN hsf hp hpN hA hAp F hF_coe hAL_p) τ₀
  rw [htrace, FunLike.coe_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hsmul
  have hscalar : 1 + η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * A p) = 0 :=
    (mul_eq_zero.mp hsmul.symm).resolve_right hτ₀
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hη_sq : η p * η p = 1 := by
    rcases hη_p with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hp_pow_mk : (p : ℂ) ^ m_k = (p : ℂ) * (p : ℂ) ^ (m_k - 1) := by
    have hsub : (m_k - 1) + 1 = m_k := Nat.sub_add_cancel hm_k
    rw [mul_comm, ← pow_succ, hsub]
  have hpmk_ne : (p : ℂ) ^ m_k ≠ 0 := pow_ne_zero m_k hpC_ne
  have hmul_eq : (η p * (p : ℂ) ^ m_k) * (1 + η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * A p)) = 0 := by
    rw [hscalar, mul_zero]
  have hsimp : (η p * (p : ℂ) ^ m_k) * (1 + η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * A p)) =
      η p * (p : ℂ) ^ m_k + (p : ℂ) * A p := by
    calc (η p * (p : ℂ) ^ m_k) * (1 + η p * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * A p))
      _ = η p * (p : ℂ) ^ m_k + (η p * η p) * ((p : ℂ) ^ m_k * ((p : ℂ) ^ m_k)⁻¹) * ((p : ℂ) * A p) := by ring
      _ = η p * (p : ℂ) ^ m_k + 1 * 1 * ((p : ℂ) * A p) := by
          rw [hη_sq, mul_inv_cancel₀ hpmk_ne]
      _ = η p * (p : ℂ) ^ m_k + (p : ℂ) * A p := by ring
  rw [hsimp, hp_pow_mk] at hmul_eq
  apply mul_left_cancel₀ hpC_ne
  linear_combination hmul_eq

end NewformDegeneracyTrace

end TruthMines.SquarefreeSmallConductorConverse
