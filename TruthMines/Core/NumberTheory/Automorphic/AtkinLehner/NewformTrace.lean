/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TruthMines.Core.NumberTheory.Automorphic.AtkinLehner.AtkinLehnerGroup
import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Even-Weight Hecke Operators, Degeneracy Trace, and Atkin–Lehner Newform Relations

Working directly on Mathlib's `CuspForm ((Gamma0 N).map (mapGL ℝ)) k` and its native
`qExpansion 1`, we prove the classical Atkin–Lehner degeneracy trace and Hecke operator
formulas for arbitrary even weights `k = 2 * m_k`:

## Main results

Following A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
Lemma 17 and Theorem 3(ii), and T. Miyake, *Modular Forms* (1989), §§4.5–4.6:

1. `mkAtkinLehnerCuspForm`: any holomorphic function `f : ℍ → ℂ` vanishing at `∞` and
   transforming via `atkinLehnerSignHom` under `atkinLehnerGroup N hN` (for squarefree `N`)
   vanishes at every cusp of `Γ₀(N)` and defines a native `CuspForm ((Gamma0 N).map (mapGL ℝ)) k`.
2. `gamma0_trace_of_prime_mul_level`: explicit `1 + p`-term coset decomposition of
   `CuspForm.trace ((Gamma0 M).map (mapGL ℝ))` from level `p * M` to level `M` for any prime
   `p ∤ M` and arbitrary weight `k : ℤ`.
3. `unramifiedHeckeCuspForm` and `qExpansion_unramifiedHeckeCuspForm_coeff`:
   for any prime `p ∤ M` and even weight `2 * m_k`, the unramified Hecke operator
   (normalized as `p^(1 - m_k) T_p` in the determinant-one slash convention) acts on native
   `qExpansion 1` coefficients by
   `a_n(p^(1 - m_k) T_p F) = p^(1 - m_k) a_{p n}(F) + p^{m_k} a_{n / p}(F)`.
4. `qExpansion_trace_eq_add_up` and `newform_trace_eq_smul` (Atkin–Lehner 1970, Lemma 17):
   at squarefree level `N`, prime `p ∣ N`, and even weight `2 * m_k`, if `F` has Atkin–Lehner
   `w_p^{(N)}`-eigenvalue `η`, then the `n`-th `q`-expansion coefficient of
   `CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` is `a_n(F) + η * p^(1 - m_k) * a_{p n}(F)`;
   for a `U_p`-eigenform with eigenvalue `c_p`, the trace equals `(1 + η * p^(1 - m_k) * c_p) • F`.
5. `newform_trace_eq_zero`, `ramified_coeff_of_newform_trace_eq_zero`, and
   `newform_trace_eq_zero_iff` (Atkin–Lehner 1970, Theorem 3(ii)):
   for a nonzero `U_p`-eigenform `F` of even weight `2 * m_k ≥ 2` and `w_p^{(N)}`-eigenvalue
   `η ∈ {±1}`, the degeneracy trace to `Γ₀(N / p)` vanishes if and only if the `U_p`-eigenvalue
   equals `-η * p^(m_k - 1)`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Real Finset Filter UpperHalfPlane ModularForm Matrix Matrix.SpecialLinearGroup
  CongruenceSubgroup
open scoped ModularForm MatrixGroups Topology Pointwise Manifold

namespace TruthMines.Core.NumberTheory.Automorphic.AtkinLehner

/-- Any two arithmetic subgroups of `GL(2, ℝ)` have finite relative index in one another. -/
lemma isFiniteRelIndex_of_isArithmetic
    (𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsArithmetic] [ℋ.IsArithmetic] :
    𝒢.IsFiniteRelIndex ℋ :=
  (Subgroup.IsArithmetic.is_commensurable (𝒢 := 𝒢).trans
    (Subgroup.IsArithmetic.is_commensurable (𝒢 := ℋ)).symm).1

/-- Packages any holomorphic function `f : ℍ → ℂ` vanishing at `∞` and transforming according to
`atkinLehnerSignHom` under `atkinLehnerGroup N hN` (for squarefree `N`) into a native Mathlib
`CuspForm ((Gamma0 N).map (mapGL ℝ)) k`. Vanishing at every cusp of `Γ₀(N)` follows from cusp
transitivity `exists_atkinLehnerGroup_smul_infty_eq`. -/
def mkAtkinLehnerCuspForm
    (N : ℕ) (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    (k : ℤ) (f : ℍ → ℂ)
    (hholo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : IsZeroAtImInfty f)
    (η : ℕ → ℂ) (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    (hslash : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      f ∣[k] g = ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg⟩ : ℂˣ) : ℂ) • f) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun := f
  slash_action_eq' g hg := by
    have hg_AL : g ∈ atkinLehnerGroup N hN := gamma0_le_atkinLehnerGroup N hN hg
    have hcd : cosetDivisor ⟨g, hg_AL⟩ = 1 :=
      cosetDivisor_eq_of_mem ⟨g, hg_AL⟩ ((isAtkinLehnerCoset_one_iff N g).mpr hg)
    have hsign : ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg_AL⟩ : ℂˣ) : ℂ) = 1 := by
      change extendSign η (cosetDivisor ⟨g, hg_AL⟩) = 1
      rw [hcd, extendSign_one]
    rw [hslash g hg_AL, hsign, one_smul]
  holo' := hholo
  zero_at_cusps' {c} hc := by
    have hc_SL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 N).map (mapGL ℝ))).mp hc
    obtain ⟨γ₀, rfl⟩ := isCusp_SL2Z_iff'.mp hc_SL
    obtain ⟨g, hg_mem, hg_cusp⟩ := exists_atkinLehnerGroup_smul_infty_eq N hN hsf γ₀
    rw [OnePoint.isZeroAt_iff hg_cusp, hslash g hg_mem]
    set μ : ℂ := ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg_mem⟩ : ℂˣ) : ℂ)
    unfold IsZeroAtImInfty ZeroAtFilter at hzero ⊢
    have hsmul : μ • f = fun x => μ * f x := rfl
    rw [hsmul]
    simpa using hzero.const_mul μ

@[simp]
lemma mkAtkinLehnerCuspForm_coe
    (N : ℕ) (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    (k : ℤ) (f : ℍ → ℂ)
    (hholo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : IsZeroAtImInfty f)
    (η : ℕ → ℂ) (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    (hslash : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      f ∣[k] g = ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg⟩ : ℂˣ) : ℂ) • f) :
    (mkAtkinLehnerCuspForm N hN hsf k f hholo hzero η hη hslash : ℍ → ℂ) = f :=
  rfl

lemma mkAtkinLehnerCuspForm_slash_canonical
    (N : ℕ) (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    (k : ℤ) (f : ℍ → ℂ)
    (hholo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : IsZeroAtImInfty f)
    (η : ℕ → ℂ) (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    (hslash : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      f ∣[k] g = ((atkinLehnerSignHom N hN hsf η hη ⟨g, hg⟩ : ℂˣ) : ℂ) • f)
    (d : ℕ) (hd : d ∣ N) :
    (mkAtkinLehnerCuspForm N hN hsf k f hholo hzero η hη hslash : ℍ → ℂ) ∣[k]
      canonicalAtkinLehner N hN hsf d hd =
      extendSign η d • (mkAtkinLehnerCuspForm N hN hsf k f hholo hzero η hη hslash : ℍ → ℂ) := by
  rw [mkAtkinLehnerCuspForm_coe]
  have hmem := canonicalAtkinLehner_mem_group N hN hsf d hd
  rw [hslash _ hmem]
  have hcd : cosetDivisor ⟨canonicalAtkinLehner N hN hsf d hd, hmem⟩ = d :=
    cosetDivisor_eq_of_mem _ (canonicalAtkinLehner_mem_coset N hN hsf d hd)
  congr 1
  change extendSign η (cosetDivisor ⟨canonicalAtkinLehner N hN hsf d hd, hmem⟩) = extendSign η d
  rw [hcd]

section NewformDegeneracyTrace

private lemma periodOne_mem_strictPeriods (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 N).map (mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  rw [strictPeriods_Gamma0]
  exact ⟨1, by simp⟩

private lemma slash_apply_of_det_eq_one {k : ℤ} {g : GL (Fin 2) ℝ} (hg : g.det.val = 1)
    (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] g) τ = f (g • τ) * denom g τ ^ (-k) := by
  rw [ModularForm.slash_apply]
  simp [σ, hg]

private lemma smul_slash_of_det_pos {k : ℤ} {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (c : ℂ) (f : ℍ → ℂ) :
    (c • f) ∣[k] g = c • (f ∣[k] g) := by
  rw [ModularForm.smul_slash]
  rw [Matrix.GeneralLinearGroup.val_det_apply] at hg
  simp [σ, hg]

private lemma geom_sum_exp_div {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∑ j ∈ Finset.range d,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((j : ℝ) / (d : ℝ) : ℝ) : ℂ))) =
      if d ∣ n then (d : ℂ) else 0 := by
  have hdC_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hdn : d ∣ n
  · simp only [hdn, ↓reduceIte]
    rcases hdn with ⟨m, rfl⟩
    have hterm : ∀ j ∈ Finset.range d,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d * m : ℕ) : ℂ) *
          (((j : ℝ) / (d : ℝ) : ℝ) : ℂ)) = 1 := by
      intro j _
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d * m : ℕ) : ℂ) *
          (((j : ℝ) / (d : ℝ) : ℝ) : ℂ) =
          ((m * j : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hdC_ne]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I (m * j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
  · simp only [hdn, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ))
    have hpow : ∀ j : ℕ,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j : ℝ) / (d : ℝ) : ℝ) : ℂ)) = ζ ^ j := by
      intro j
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hratC : (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * (Real.pi : ℂ) * Complex.I) * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ)
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
      have hratR : (n : ℝ) / (d : ℝ) = (k : ℝ) := by exact_mod_cast hratC
      have hmulR : (n : ℝ) = (k : ℝ) * (d : ℝ) := (div_eq_iff (by exact_mod_cast hd.ne')).mp hratR
      have hmulZ : (n : ℤ) = k * (d : ℤ) := by exact_mod_cast hmulR
      have hdvdZ : (d : ℤ) ∣ (n : ℤ) := ⟨k, by linarith⟩
      exact hdn (Int.ofNat_dvd.mp hdvdZ)
    rw [geom_sum_eq hζ_ne]
    have hζd : ζ ^ d = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ)) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hdC_ne]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I n
    rw [hζd, sub_self, zero_div]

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

/-- Native `qExpansion 1` `HasSum` for the `U_p` average
`∑_{j : Fin p} (F ∣[2 * m_k] upperScaleGL p hp.pos j.val)` at even weight `2 * m_k`. -/
private lemma hasSum_sum_slash_upperScaleGL
    {N m_k : ℕ} [NeZero N] {p : ℕ} (hp : p.Prime)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ)) (τ : ℍ) :
    HasSum
      (fun m : ℕ =>
        ((((p : ℂ) ^ m_k)⁻¹ * (p : ℂ)) * (qExpansion 1 F).coeff (p * m)) •
          Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (∑ j : Fin p, ((F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) τ) := by
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := hs_pos.ne'
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsC_ne : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  have hsq : ((Real.sqrt (p : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by
    have hR : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    exact_mod_cast hR
  have hzpow_sqrt : ((Real.sqrt (p : ℝ) : ℂ)) ^ (-((2 * m_k : ℕ) : ℤ)) = ((p : ℂ) ^ m_k)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
    congr 1
    rw [pow_mul, hsq]
  have hslash_j : ∀ j : Fin p,
      ((F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) τ =
        ((p : ℂ) ^ m_k)⁻¹ * F (upperScaleGL p hp.pos j.val • τ) := by
    intro j
    rw [slash_apply_of_det_eq_one (upperScaleGL_det p hp.pos j.val)]
    have hdenom : denom (upperScaleGL p hp.pos j.val) τ = (Real.sqrt (p : ℝ) : ℂ) := by
      dsimp [denom, upperScaleGL]
      simp
    rw [hdenom, hzpow_sqrt, mul_comm]
  have hsmul_j : ∀ j : Fin p,
      ((upperScaleGL p hp.pos j.val • τ : ℍ) : ℂ) =
        (τ : ℂ) / (p : ℂ) + (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
    intro j
    have hdet_pos : 0 < (upperScaleGL p hp.pos j.val).det.val := by
      rw [upperScaleGL_det]; exact zero_lt_one
    have hdenom : denom (upperScaleGL p hp.pos j.val) τ = (Real.sqrt (p : ℝ) : ℂ) := by
      dsimp [denom, upperScaleGL]; simp
    rw [coe_smul_of_det_pos hdet_pos, hdenom]
    dsimp [num, upperScaleGL]
    push_cast
    field_simp [hsC_ne, hpC_ne]
    rw [hsq]
    ring
  have hterm_j : ∀ j : Fin p,
      HasSum
        (fun n : ℕ =>
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) *
            ((qExpansion 1 F).coeff n * Function.Periodic.qParam 1 ((τ : ℂ) / (p : ℂ)) ^ n))
        (F (upperScaleGL p hp.pos j.val • τ)) := by
    intro j
    have hbase := ModularForm.hasSum_qExpansion F one_pos (periodOne_mem_strictPeriods N)
      (upperScaleGL p hp.pos j.val • τ)
    refine hbase.congr_fun fun n => ?_
    rw [hsmul_j j]
    have hq_add : Function.Periodic.qParam 1
        ((τ : ℂ) / (p : ℂ) + (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) ^ n =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) *
          Function.Periodic.qParam 1 ((τ : ℂ) / (p : ℂ)) ^ n := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [hq_add]
    ring
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (Fin p))) fun j _ => hterm_j j
  have hsum_filt :
      HasSum
        (fun n : ℕ =>
          if p ∣ n then
            (p : ℂ) * ((qExpansion 1 F).coeff n *
              Function.Periodic.qParam 1 ((τ : ℂ) / (p : ℂ)) ^ n)
          else 0)
        (∑ j : Fin p, F (upperScaleGL p hp.pos j.val • τ)) := by
    refine hsum_all.congr_fun fun n => ?_
    rw [← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j : ℝ) / (p : ℝ) : ℝ) : ℂ))) p,
      geom_sum_exp_div hp.pos n]
    by_cases hpn : p ∣ n <;> simp [hpn]
  have hp_inj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => p * m) →
      (if p ∣ n then
        (p : ℂ) * ((qExpansion 1 F).coeff n *
          Function.Periodic.qParam 1 ((τ : ℂ) / (p : ℂ)) ^ n)
      else 0) = 0 := by
    intro n hn
    have hnot : ¬(p ∣ n) := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [hnot]
  have hreidx := (hp_inj.hasSum_iff hsupp).mpr hsum_filt
  have hscaled := hreidx.mul_left (((p : ℂ) ^ m_k)⁻¹)
  simp_rw [hslash_j, ← Finset.mul_sum]
  refine hscaled.congr_fun fun m => ?_
  have hdvd : p ∣ p * m := dvd_mul_right p m
  have hq_pm : Function.Periodic.qParam 1 ((τ : ℂ) / (p : ℂ)) ^ (p * m) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hpC_ne]
  simp only [Function.comp_apply, hdvd, ↓reduceIte, hq_pm, smul_eq_mul]
  ring

/-- Native `qExpansion 1` `HasSum` for `F ∣[2 * m_k] (upperScaleGL p hp.pos 0)⁻¹` (`z ↦ p z`)
at even weight `2 * m_k`. -/
private lemma hasSum_slash_upperScaleGL_zero_inv
    {N m_k : ℕ} [NeZero N] {p : ℕ} (hp : p.Prime)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ)) (τ : ℍ) :
    HasSum
      (fun m : ℕ =>
        ((p : ℂ) ^ m_k * (if p ∣ m then (qExpansion 1 F).coeff (m / p) else 0)) •
          Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (((F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] (upperScaleGL p hp.pos 0)⁻¹) τ) := by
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
  have hslash :
      (((F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] (upperScaleGL p hp.pos 0)⁻¹) τ) =
        (p : ℂ) ^ m_k * F ((upperScaleGL p hp.pos 0)⁻¹ • τ) := by
    rw [slash_apply_of_det_eq_one hdet_inv, hdenom, hzpow, mul_comm]
  rw [hslash]
  have hp_inj : Function.Injective (fun n : ℕ => p * n) := mul_right_injective₀ hp.ne_zero
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ => p * n) →
      ((p : ℂ) ^ m_k * (if p ∣ m then (qExpansion 1 F).coeff (m / p) else 0)) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m = 0 := by
    intro m hm
    have hnot : ¬(p ∣ m) := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [hnot]
  apply (hp_inj.hasSum_iff hsupp).mp
  have hbase := (ModularForm.hasSum_qExpansion F one_pos (periodOne_mem_strictPeriods N)
    ((upperScaleGL p hp.pos 0)⁻¹ • τ)).mul_left ((p : ℂ) ^ m_k)
  refine hbase.congr_fun fun n => ?_
  have hdvd : p ∣ p * n := dvd_mul_right p n
  have hq_mul : Function.Periodic.qParam 1 (((upperScaleGL p hp.pos 0)⁻¹ • τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 (τ : ℂ) ^ (p * n) := by
    rw [hsmul]
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [Function.comp_apply, hdvd, ↓reduceIte, Nat.mul_div_cancel_left n hp.pos, smul_eq_mul, hq_mul]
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
theorem gamma0_trace_of_prime_mul_level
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

/-- Subgroup inclusion `Γ₀(p * M) ≤ g₀ Γ₀(M) g₀⁻¹` for `g₀ = (upperScaleGL p hp.pos 0)⁻¹`
(`z ↦ p z`). -/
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

/-- Unramified Hecke operator `p^(1 - m_k) T_p : S_{2 m_k}(Γ₀(M)) → S_{2 m_k}(Γ₀(M))`
(determinant-one slash normalization) for any prime `p ∤ M` and arbitrary even weight `2 * m_k`,
constructed from Mathlib's `CuspForm.translate`, `CuspForm.restrict`, and `CuspForm.trace`. -/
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

/-- **Unramified Hecke `q`-Expansion Formula ([Miyake 1989, §4.5])**:
at arbitrary even weight `2 * m_k` and prime `p ∤ M`, the `n`-th native `qExpansion 1` coefficient
of `unramifiedHeckeCuspForm hp F` equals
`p^(1 - m_k) * a_{p * n}(F) + p^{m_k} * (if p ∣ n then a_{n / p}(F) else 0)`. -/
theorem qExpansion_unramifiedHeckeCuspForm_coeff
    {M m_k : ℕ} (hM_pos : 0 < M) [NeZero M]
    {p : ℕ} (hp : p.Prime) (hp_not_M : ¬(p ∣ M))
    (F : CuspForm ((Gamma0 M).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ)) (n : ℕ) :
    (qExpansion 1 (unramifiedHeckeCuspForm hp F)).coeff n =
      (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ)) * (qExpansion 1 F).coeff (p * n) +
        (p : ℂ) ^ m_k * (if p ∣ n then (qExpansion 1 F).coeff (n / p) else 0) := by
  let _ : NeZero (p * M) := ⟨Nat.mul_ne_zero hp.ne_zero (NeZero.ne M)⟩
  let G : CuspForm ((Gamma0 (p * M)).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ) :=
    (CuspForm.translate F (upperScaleGL p hp.pos 0)⁻¹).restrict
      (gamma0_prime_mul_le_conj_upperScaleGL_zero_inv M p hp)
  have hG_coe : (G : ℍ → ℂ) = (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] (upperScaleGL p hp.pos 0)⁻¹ :=
    rfl
  let _hfin := isFiniteRelIndex_of_isArithmetic ((Gamma0 (p * M)).map (mapGL ℝ))
      ((Gamma0 M).map (mapGL ℝ))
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
      ∑ j : Fin p, (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG_coe, ← SlashAction.slash_mul, hmat_fac j, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq F (mapGL ℝ δ₀) hδ₀_mem]
  have hcoe : (unramifiedHeckeCuspForm hp F : ℍ → ℂ) =
      (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] (upperScaleGL p hp.pos 0)⁻¹ +
        ∑ j : Fin p, (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val := by
    change (CuspForm.trace ((Gamma0 M).map (mapGL ℝ)) G : ℍ → ℂ) = _
    rw [gamma0_trace_of_prime_mul_level hM_pos hp rfl hp_not_M G, hsum, hG_coe]
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos (periodOne_mem_strictPeriods M)
    (f := unramifiedHeckeCuspForm hp F)
    (c := fun m => (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ)) * (qExpansion 1 F).coeff (p * m) +
      (p : ℂ) ^ m_k * (if p ∣ m then (qExpansion 1 F).coeff (m / p) else 0)) ?_ n
  intro τ
  have hval : (unramifiedHeckeCuspForm hp F) τ =
      (((F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] (upperScaleGL p hp.pos 0)⁻¹) τ) +
        ∑ j : Fin p, ((F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) τ := by
    have := congr_fun hcoe τ
    simpa [Pi.add_apply, Finset.sum_apply] using this
  rw [hval, add_comm]
  have hadd := (hasSum_sum_slash_upperScaleGL hp F τ).add
    (hasSum_slash_upperScaleGL_zero_inv hp F τ)
  refine hadd.congr_fun fun m => ?_
  simp only [smul_eq_mul]
  ring

/-- **Atkin–Lehner Degeneracy Trace vs. `U_p` Identity ([Atkin–Lehner 1970, Lemma 17])**:
for any squarefree level `N ≥ 1`, even weight `k = 2 * m_k`, prime divisor `p ∣ N`, and
`F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` with Atkin–Lehner `w_p^{(N)}`-eigenvalue `η`
(without assuming `F` is a `U_p`-eigenform), the `n`-th native `qExpansion 1` coefficient of
`CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` equals
`a_n(F) + η * p^(1 - m_k) * a_{p * n}(F)`. -/
theorem qExpansion_trace_eq_add_up
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {η : ℂ}
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η • (F : ℍ → ℂ))
    (n : ℕ) :
    letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    (qExpansion 1 (CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F)).coeff n =
      (qExpansion 1 F).coeff n +
        (η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ))) * (qExpansion 1 F).coeff (p * n) := by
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
  have htrace_coe :
      (CuspForm.trace ((Gamma0 M).map (mapGL ℝ)) F : ℍ → ℂ) =
        (F : ℍ → ℂ) + η • ∑ j : Fin p,
          (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val := by
    rw [gamma0_trace_of_prime_mul_level hM_pos hp hM_mul hp_not_M F]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hmat_fac j, SlashAction.slash_mul, hAL_p]
    have hdet_pos : 0 < (upperScaleGL p hp.pos j.val).det.val := by
      rw [upperScaleGL_det]; exact zero_lt_one
    exact smul_slash_of_det_pos hdet_pos η (F : ℍ → ℂ)
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos (periodOne_mem_strictPeriods M)
    (f := CuspForm.trace ((Gamma0 M).map (mapGL ℝ)) F)
    (c := fun m => (qExpansion 1 F).coeff m +
      (η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ))) * (qExpansion 1 F).coeff (p * m)) ?_ n
  intro τ
  have hval : (CuspForm.trace ((Gamma0 M).map (mapGL ℝ)) F) τ =
      F τ + η * ∑ j : Fin p,
        ((F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] upperScaleGL p hp.pos j.val) τ := by
    have := congr_fun htrace_coe τ
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using this
  rw [hval]
  have h1 := ModularForm.hasSum_qExpansion F one_pos (periodOne_mem_strictPeriods N) τ
  have h2 := (hasSum_sum_slash_upperScaleGL hp F τ).mul_left η
  refine (h1.add h2).congr_fun fun m => ?_
  simp only [smul_eq_mul]
  ring

/-- **Degeneracy Trace Scalar Identity at a Ramified Prime `p ∣ N` ([Atkin–Lehner 1970, Lemma 17])**:
for any squarefree level `N ≥ 1`, even weight `k = 2 * m_k`, prime divisor `p ∣ N`, and
`F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` with Atkin–Lehner `w_p^{(N)}`-eigenvalue `η`
and `U_p`-eigenform relation `a_{p * m}(F) = c_p * a_m(F)`, the degeneracy trace
`CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` equals `(1 + η * p^(1 - m_k) * c_p) • F`. -/
theorem newform_trace_eq_smul
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {η c_p : ℂ}
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hAp : ∀ m : ℕ, (qExpansion 1 F).coeff (p * m) = c_p * (qExpansion 1 F).coeff m)
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η • (F : ℍ → ℂ)) :
    letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    (CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F : ℍ → ℂ) =
      (1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p)) • (F : ℍ → ℂ) := by
  let _hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  ext τ
  simp only [Pi.smul_apply, smul_eq_mul]
  have htrace := ModularForm.hasSum_qExpansion
    (CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F)
    one_pos (periodOne_mem_strictPeriods (N / p)) τ
  have hF := (ModularForm.hasSum_qExpansion F one_pos (periodOne_mem_strictPeriods N) τ).mul_left
    (1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p))
  have htrace' :
      HasSum
        (fun m : ℕ =>
          (1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p)) *
            ((qExpansion 1 F).coeff m • Function.Periodic.qParam 1 (τ : ℂ) ^ m))
        ((CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F) τ) := by
    refine htrace.congr_fun fun m => ?_
    rw [qExpansion_trace_eq_add_up hN hsf hp hpN F hAL_p m, hAp m]
    simp only [smul_eq_mul]
    ring
  exact htrace'.unique hF

/-- **Newform Degeneracy Trace Vanishing (Sufficiency, [Atkin–Lehner 1970, Theorem 3(ii)])**:
when `a_{p * m}(F) = (-η * p^(m_k - 1)) * a_m(F)` with `η ∈ {±1}` and `k = 2 * m_k ≥ 2`, the
degeneracy trace `CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` vanishes identically. -/
theorem newform_trace_eq_zero
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {η : ℂ} (hη : η = 1 ∨ η = -1)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hAp : ∀ m : ℕ, (qExpansion 1 F).coeff (p * m) =
      (-η * (p : ℂ) ^ (m_k - 1)) * (qExpansion 1 F).coeff m)
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η • (F : ℍ → ℂ)) :
    letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0 := by
  let _hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  ext τ
  have hsmul := congr_fun (newform_trace_eq_smul hN hsf hp hpN F hAp hAL_p) τ
  rw [hsmul, Pi.smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply]
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpmk_ne : (p : ℂ) ^ m_k ≠ 0 := pow_ne_zero m_k hpC_ne
  have hη_sq : η * η = 1 := by
    rcases hη with rfl | rfl <;> norm_num
  have hp_pow_mk : (p : ℂ) * (p : ℂ) ^ (m_k - 1) = (p : ℂ) ^ m_k := by
    have hsub : (m_k - 1) + 1 = m_k := Nat.sub_add_cancel hm_k
    rw [mul_comm, ← pow_succ, hsub]
  have hcoeff_zero :
      1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * (-η * (p : ℂ) ^ (m_k - 1))) = 0 := by
    calc 1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * (-η * (p : ℂ) ^ (m_k - 1)))
      _ = 1 - (η * η) * (((p : ℂ) ^ m_k)⁻¹ * ((p : ℂ) * (p : ℂ) ^ (m_k - 1))) := by ring
      _ = 1 - 1 * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) ^ m_k) := by rw [hη_sq, hp_pow_mk]
      _ = 0 := by rw [one_mul, inv_mul_cancel₀ hpmk_ne, sub_self]
  rw [hcoeff_zero, zero_mul]

/-- **Newform Degeneracy Trace Characterization ([Atkin–Lehner 1970, Theorem 3(ii)])**:
for any nonzero cusp form `F ≠ 0` at squarefree level `N` and even weight `2 * m_k ≥ 2` satisfying
the `U_p`-eigenform relation `a_{p * m}(F) = c_p * a_m(F)` and Atkin–Lehner involution equation
`F ∣[2 * m_k] w_p^{(N)} = η • F` (`η ∈ {±1}`), the degeneracy trace to `Γ₀(N / p)` vanishes if
and only if `c_p = -η * p^(m_k - 1)`. -/
theorem newform_trace_eq_zero_iff
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {η c_p : ℂ} (hη : η = 1 ∨ η = -1)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hF_ne : F ≠ 0)
    (hAp : ∀ m : ℕ, (qExpansion 1 F).coeff (p * m) = c_p * (qExpansion 1 F).coeff m)
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η • (F : ℍ → ℂ)) :
    (letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0) ↔
      c_p = -η * (p : ℂ) ^ (m_k - 1) := by
  let _hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  constructor
  · intro htrace
    have hcoe_ne : (F : ℍ → ℂ) ≠ 0 := fun h0 => hF_ne (DFunLike.coe_injective h0)
    obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℍ, (F : ℍ → ℂ) τ₀ ≠ 0 := Function.ne_iff.mp hcoe_ne
    have hsmul := congr_fun (newform_trace_eq_smul hN hsf hp hpN F hAp hAL_p) τ₀
    rw [htrace, FunLike.coe_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hsmul
    have hscalar : 1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p) = 0 :=
      (mul_eq_zero.mp hsmul.symm).resolve_right hτ₀
    have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hη_sq : η * η = 1 := by
      rcases hη with rfl | rfl <;> norm_num
    have hp_pow_mk : (p : ℂ) ^ m_k = (p : ℂ) * (p : ℂ) ^ (m_k - 1) := by
      have hsub : (m_k - 1) + 1 = m_k := Nat.sub_add_cancel hm_k
      rw [mul_comm, ← pow_succ, hsub]
    have hpmk_ne : (p : ℂ) ^ m_k ≠ 0 := pow_ne_zero m_k hpC_ne
    have hmul_eq : (η * (p : ℂ) ^ m_k) * (1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p)) = 0 := by
      rw [hscalar, mul_zero]
    have hsimp : (η * (p : ℂ) ^ m_k) * (1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p)) =
        η * (p : ℂ) ^ m_k + (p : ℂ) * c_p := by
      calc (η * (p : ℂ) ^ m_k) * (1 + η * (((p : ℂ) ^ m_k)⁻¹ * (p : ℂ) * c_p))
        _ = η * (p : ℂ) ^ m_k + (η * η) * ((p : ℂ) ^ m_k * ((p : ℂ) ^ m_k)⁻¹) * ((p : ℂ) * c_p) := by ring
        _ = η * (p : ℂ) ^ m_k + 1 * 1 * ((p : ℂ) * c_p) := by
            rw [hη_sq, mul_inv_cancel₀ hpmk_ne]
        _ = η * (p : ℂ) ^ m_k + (p : ℂ) * c_p := by ring
    rw [hsimp, hp_pow_mk] at hmul_eq
    apply mul_left_cancel₀ hpC_ne
    linear_combination hmul_eq
  · rintro rfl
    exact newform_trace_eq_zero hN hsf hm_k hp hpN hη F hAp hAL_p

/-- **Ramified Atkin–Lehner Coefficient Necessity ([Atkin–Lehner 1970, Theorem 3(ii)])**:
for any nonzero cusp form `F ≠ 0` at squarefree level `N` and even weight `2 * m_k ≥ 2` satisfying
`a_{p * m}(F) = a_p(F) * a_m(F)`, `F ∣[2 * m_k] w_p^{(N)} = η • F` (`η ∈ {±1}`), and vanishing
prime degeneracy trace `CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0`, the `p`-th
Fourier coefficient is necessarily `a_p(F) = -η * p^(m_k - 1)`. -/
theorem ramified_coeff_of_newform_trace_eq_zero
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) [NeZero (N / p)]
    {η : ℂ} (hη : η = 1 ∨ η = -1)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hF_ne : F ≠ 0)
    (hAp : ∀ m : ℕ, (qExpansion 1 F).coeff (p * m) =
      (qExpansion 1 F).coeff p * (qExpansion 1 F).coeff m)
    (hAL_p : (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf p hpN =
      η • (F : ℍ → ℂ))
    (htrace :
      letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
        isFiniteRelIndex_of_isArithmetic _ _
      CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0) :
    (qExpansion 1 F).coeff p = -η * (p : ℂ) ^ (m_k - 1) :=
  (newform_trace_eq_zero_iff hN hsf hm_k hp hpN hη F hF_ne hAp hAL_p).mp htrace

end NewformDegeneracyTrace

end TruthMines.Core.NumberTheory.Automorphic.AtkinLehner
