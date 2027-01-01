/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil.Representations

/-!
# Local Archimedean `L`-, `ε`-, and `γ`-Factors

This module defines Langlands's `λ`-constant `λ_{ℂ/ℝ}(ψ_{ℝ, a}) = (sgn a) i` and the
Tate–Langlands local `L`-, `ε`-, and `γ`-factors for continuous semisimple finite-dimensional
complex representations of `W_ℂ` and `W_ℝ`, built directly on Mathlib's `Complex.Gammaℝ` and
`Complex.Gammaℂ`.

It establishes the properties of local `L`-, `ε`-, and `γ`-factors (on both parameter
multisets and general continuous semisimple finite-dimensional representations) and
the uniqueness theorem following:

* A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case*,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), §3.
* J. Tate, *Number Theoretic Background*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §3.1–§3.4.
* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §5.3.

This is an independent MIT-licensed formalization following the cited
literature; the topic selection and scope were inspired by the archimedean
Weil group and local factor development in
`https://github.com/constantterm/gln` (commit `9924a353`).
-/

@[expose] public section

open scoped Topology

namespace TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil

/-! ### Langlands's `λ`-constant for `ℂ / ℝ` -/

/-- Langlands's `λ`-constant `λ_{ℂ/ℝ}(ψ_{ℝ, a}) = (sgn a) i` (Tate 1979, (3.4.3)). -/
noncomputable def langlandsLambda (a : ℝˣ) : ℂ :=
  signC (a : ℝ) * Complex.I

lemma langlandsLambda_sq (a : ℝˣ) : langlandsLambda a ^ 2 = -1 := by
  rw [langlandsLambda, mul_pow, signC_sq, Complex.I_sq, one_mul]

lemma norm_langlandsLambda (a : ℝˣ) : ‖langlandsLambda a‖ = 1 := by
  rw [langlandsLambda, norm_mul, Complex.norm_I, mul_one]
  by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]

lemma langlandsLambda_ne_zero (a : ℝˣ) : langlandsLambda a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_langlandsLambda]; exact one_ne_zero)

lemma langlandsLambda_mul_neg (a : ℝˣ) :
    langlandsLambda a * langlandsLambda (-a) = 1 := by
  have hs : signC (-(a : ℝ)) = -signC (a : ℝ) := by
    by_cases ha : (a : ℝ) < 0
    · have hna : ¬ (-(a : ℝ) < 0) := by linarith
      simp [signC, ha, hna]
    · have hpos : 0 < (a : ℝ) := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero.symm
      have hna : -(a : ℝ) < 0 := by linarith
      simp [signC, ha, hna]
  rw [langlandsLambda, langlandsLambda, Units.val_neg, hs]
  calc signC (a : ℝ) * Complex.I * (-signC (a : ℝ) * Complex.I)
      = -(signC (a : ℝ) ^ 2 * Complex.I ^ 2) := by ring
    _ = 1 := by rw [signC_sq, Complex.I_sq]; norm_num

/-! ### Local factors on irreducible representations -/

/-- Local `L`-factor of `χ_{n, t}` over `ℂ`: `Γ_ℂ(s + t + |n|/2)`. -/
noncomputable def LFactorIrredC (n : ℤ) (t s : ℂ) : ℂ :=
  Complex.Gammaℂ (s + t + (n.natAbs : ℂ) / 2)

/-- Local `ε`-factor of `χ_{n, t}` over `ℂ` with respect to `ψ_{ℂ, a}`:
`(a / |a|)^n |a|^{2(s + t - 1/2)} i^{|n|}`. -/
noncomputable def epsFactorIrredC (n : ℤ) (t s : ℂ) (a : ℂˣ) : ℂ :=
  (complexChar n (s + t - 1 / 2) a : ℂ) * Complex.I ^ n.natAbs

/-- Local `γ`-factor of `χ_{n, t}` over `ℂ` with respect to `ψ_{ℂ, a}`. -/
noncomputable def gammaFactorIrredC (n : ℤ) (t s : ℂ) (a : ℂˣ) : ℂ :=
  epsFactorIrredC n t s a * LFactorIrredC (-n) (-t) (1 - s) / LFactorIrredC n t s

/-- Local `L`-factor of `η̃_{δ, t}` over `ℝ`: `Γ_ℝ(s + t + δ)`. -/
noncomputable def LFactorIrredR1 (δ : ZMod 2) (t s : ℂ) : ℂ :=
  Complex.Gammaℝ (s + t + (δ.val : ℂ))

/-- Local `ε`-factor of `η̃_{δ, t}` over `ℝ` with respect to `ψ_{ℝ, a}`:
`(sgn a)^δ |a|^{s + t - 1/2} i^δ`. -/
noncomputable def epsFactorIrredR1 (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) : ℂ :=
  (realChar δ (s + t - 1 / 2) a : ℂ) * Complex.I ^ δ.val

/-- Local `γ`-factor of `η̃_{δ, t}` over `ℝ` with respect to `ψ_{ℝ, a}`. -/
noncomputable def gammaFactorIrredR1 (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) : ℂ :=
  epsFactorIrredR1 δ t s a * LFactorIrredR1 δ (-t) (1 - s) / LFactorIrredR1 δ t s

/-- Local `L`-factor of `I(n, t)` over `ℝ`: `Γ_ℂ(s + t + |n|/2)`. -/
noncomputable def LFactorIrredR2 (n : ℤ) (t s : ℂ) : ℂ :=
  Complex.Gammaℂ (s + t + (n.natAbs : ℂ) / 2)

/-- Local `ε`-factor of `I(n, t)` over `ℝ` with respect to `ψ_{ℝ, a}`:
`(sgn a)^{n+1} |a|^{2(s + t - 1/2)} i^{|n|+1}`. -/
noncomputable def epsFactorIrredR2 (n : ℤ) (t s : ℂ) (a : ℝˣ) : ℂ :=
  (realChar ((n : ZMod 2) + 1) (2 * (s + t - 1 / 2)) a : ℂ) * Complex.I ^ (n.natAbs + 1)

/-- Local `γ`-factor of `I(n, t)` over `ℝ` with respect to `ψ_{ℝ, a}`. -/
noncomputable def gammaFactorIrredR2 (n : ℤ) (t s : ℂ) (a : ℝˣ) : ℂ :=
  epsFactorIrredR2 n t s a * LFactorIrredR2 n (-t) (1 - s) / LFactorIrredR2 n t s

/-- Local `L`-factor of an indexed irreducible representation of `W_ℝ`. -/
noncomputable def LFactorIrredR : IrredParamR → ℂ → ℂ
  | Sum.inl (δ, t), s => LFactorIrredR1 δ t s
  | Sum.inr (n, t), s => LFactorIrredR2 (n : ℤ) t s

/-- Local `ε`-factor of an indexed irreducible representation of `W_ℝ`. -/
noncomputable def epsFactorIrredR : IrredParamR → ℂ → ℝˣ → ℂ
  | Sum.inl (δ, t), s, a => epsFactorIrredR1 δ t s a
  | Sum.inr (n, t), s, a => epsFactorIrredR2 (n : ℤ) t s a

/-- Dual parameter on `IrredParamC`: `χ_{n, t} ↦ χ_{-n, -t}`. -/
def dualParamC (p : IrredParamC) : IrredParamC := (-p.1, -p.2)

/-- Dual parameter on `IrredParamR`: `η̃_{δ, t} ↦ η̃_{δ, -t}`, `I(n, t) ↦ I(n, -t)`. -/
def dualParamR : IrredParamR → IrredParamR
  | Sum.inl (δ, t) => Sum.inl (δ, -t)
  | Sum.inr (n, t) => Sum.inr (n, -t)

/-- Norm-twist parameter on `IrredParamC`: `χ_{n, t} ↦ χ_{n, t + s₀}`. -/
def twistParamC (s₀ : ℂ) (p : IrredParamC) : IrredParamC := (p.1, p.2 + s₀)

/-- Norm-twist parameter on `IrredParamR`. -/
def twistParamR (s₀ : ℂ) : IrredParamR → IrredParamR
  | Sum.inl (δ, t) => Sum.inl (δ, t + s₀)
  | Sum.inr (n, t) => Sum.inr (n, t + s₀)

/-- Sign-twist parameter on `IrredParamR`. -/
def twistSgnParamR : IrredParamR → IrredParamR
  | Sum.inl (δ, t) => Sum.inl (δ + 1, t)
  | Sum.inr (n, t) => Sum.inr (n, t)

/-- Determinant character value on `a ∈ Fˣ` for an irreducible parameter. -/
noncomputable def detIrredC (p : IrredParamC) (a : ℂˣ) : ℂ :=
  (complexChar p.1 p.2 a : ℂ)

noncomputable def detIrredR : IrredParamR → ℝˣ → ℂ
  | Sum.inl (δ, t), a => (realChar δ t a : ℂ)
  | Sum.inr (n, t), a => (realChar ((n : ZMod 2) + 1) (2 * t) a : ℂ)

/-- Induction multiset `Ind_{W_ℂ}^{W_ℝ}(χ_{n, t})`. -/
def indParam (p : IrredParamC) : Multiset IrredParamR :=
  if h : p.1 = 0 then {Sum.inl (0, p.2), Sum.inl (1, p.2)}
  else {Sum.inr (⟨p.1.natAbs, Int.natAbs_pos.mpr h⟩, p.2)}

/-- Restriction multiset `Res_{W_ℂ}^{W_ℝ}(p)`. -/
def resParam : IrredParamR → Multiset IrredParamC
  | Sum.inl (_, t) => {(0, t)}
  | Sum.inr (n, t) => {((n : ℤ), t), (-(n : ℤ), t)}

/-! ### Helper identities on `ℤ` and `ZMod 2` signs -/

private lemma neg_one_zpow_natAbs (n : ℤ) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  rcases le_or_gt 0 n with h | h
  · conv_lhs => rw [← Int.natAbs_of_nonneg h]
    exact zpow_natCast (-1 : ℂ) n.natAbs
  · have hneg : n = -(n.natAbs : ℤ) := by omega
    rw [hneg, zpow_neg, zpow_natCast]
    rcases Nat.even_or_odd n.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul]; norm_num
    · rw [hk, pow_add, pow_mul, Int.natAbs_neg, Int.natAbs_natCast, pow_add, pow_mul]
      norm_num

private lemma signC_pow_int_eq_zmod2 (a : ℝˣ) (n : ℤ) :
    signC (a : ℝ) ^ n = signC (a : ℝ) ^ ((n : ZMod 2).val) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : ((k + k : ℤ) : ZMod 2) = 0 := by
      have : (k + k : ℤ) = 2 * k := by ring
      rw [this]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
    rw [hmod, ZMod.val_zero, pow_zero, show k + k = 2 * k by ring, zpow_mul]
    simp [signC_sq]
  · have hmod : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
      push_cast; simp [show (2 : ZMod 2) = 0 by decide]
    rw [hmod, ZMod.val_one, pow_one, zpow_add_one₀ (by
      by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]), zpow_mul]
    simp [signC_sq]

private lemma zmod2_val_cases (δ : ZMod 2) : δ = 0 ∨ δ = 1 := by
  fin_cases δ
  · left; rfl
  · right; rfl

private lemma realChar_neg_one_zmod2 (δ : ZMod 2) (t : ℂ) :
    (realChar δ t (-1) : ℂ) = (-1 : ℂ) ^ δ.val := by
  simp [realChar_coe, signC]

/-! ### Core identities on the three irreducible families (Tate 1979, §§3.2–3.4; Knapp 1994, §3) -/

-- Analyticity and nonvanishing
lemma differentiable_LFactorIrredC_inv (n : ℤ) (t : ℂ) :
    Differentiable ℂ (fun s => (LFactorIrredC n t s)⁻¹) := by
  unfold LFactorIrredC
  exact Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)

lemma differentiable_LFactorIrredR1_inv (δ : ZMod 2) (t : ℂ) :
    Differentiable ℂ (fun s => (LFactorIrredR1 δ t s)⁻¹) := by
  unfold LFactorIrredR1
  exact Complex.differentiable_Gammaℝ_inv.comp (by fun_prop)

lemma differentiable_LFactorIrredR2_inv (n : ℤ) (t : ℂ) :
    Differentiable ℂ (fun s => (LFactorIrredR2 n t s)⁻¹) := by
  unfold LFactorIrredR2
  exact Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)

lemma LFactorIrredC_ne_zero_of_re_pos (n : ℤ) (t s : ℂ)
    (h : 0 < (s + t + (n.natAbs : ℂ) / 2).re) : LFactorIrredC n t s ≠ 0 := by
  rw [LFactorIrredC, Complex.Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _)) (Complex.Gamma_ne_zero_of_re_pos h)

lemma LFactorIrredR1_ne_zero_of_re_pos (δ : ZMod 2) (t s : ℂ)
    (h : 0 < (s + t + (δ.val : ℂ)).re) : LFactorIrredR1 δ t s ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos h

lemma LFactorIrredR2_ne_zero_of_re_pos (n : ℤ) (t s : ℂ)
    (h : 0 < (s + t + (n.natAbs : ℂ) / 2).re) : LFactorIrredR2 n t s ≠ 0 :=
  LFactorIrredC_ne_zero_of_re_pos n t s h

lemma differentiable_epsFactorIrredC (n : ℤ) (t : ℂ) (a : ℂˣ) :
    Differentiable ℂ (fun s => epsFactorIrredC n t s a) := by
  have heq : (fun s => epsFactorIrredC n t s a) = fun s =>
      ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n *
        Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) * Complex.I ^ n.natAbs := by
    ext s; simp [epsFactorIrredC, complexChar_coe]
  rw [heq]; fun_prop

lemma differentiable_epsFactorIrredR1 (δ : ZMod 2) (t : ℂ) (a : ℝˣ) :
    Differentiable ℂ (fun s => epsFactorIrredR1 δ t s a) := by
  have heq : (fun s => epsFactorIrredR1 δ t s a) = fun s =>
      signC (a : ℝ) ^ δ.val *
        Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ δ.val := by
    ext s; simp [epsFactorIrredR1, realChar_coe]
  rw [heq]; fun_prop

lemma differentiable_epsFactorIrredR2 (n : ℤ) (t : ℂ) (a : ℝˣ) :
    Differentiable ℂ (fun s => epsFactorIrredR2 n t s a) := by
  have heq : (fun s => epsFactorIrredR2 n t s a) = fun s =>
      signC (a : ℝ) ^ ((n : ZMod 2) + 1).val *
        Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ (n.natAbs + 1) := by
    ext s; simp [epsFactorIrredR2, realChar_coe]
  rw [heq]; fun_prop

lemma epsFactorIrredC_ne_zero (n : ℤ) (t s : ℂ) (a : ℂˣ) : epsFactorIrredC n t s a ≠ 0 :=
  mul_ne_zero (complexChar n (s + t - 1 / 2) a).ne_zero (pow_ne_zero _ Complex.I_ne_zero)

lemma epsFactorIrredR1_ne_zero (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) : epsFactorIrredR1 δ t s a ≠ 0 :=
  mul_ne_zero (realChar δ (s + t - 1 / 2) a).ne_zero (pow_ne_zero _ Complex.I_ne_zero)

lemma epsFactorIrredR2_ne_zero (n : ℤ) (t s : ℂ) (a : ℝˣ) : epsFactorIrredR2 n t s a ≠ 0 :=
  mul_ne_zero (realChar ((n : ZMod 2) + 1) (2 * (s + t - 1 / 2)) a).ne_zero
    (pow_ne_zero _ Complex.I_ne_zero)

lemma norm_epsFactorIrredC_half (n : ℤ) {t : ℂ} (ht : t.re = 0) (a : ℂˣ) :
    ‖epsFactorIrredC n t (1 / 2) a‖ = 1 := by
  simp only [epsFactorIrredC, add_sub_cancel_left, complexChar_coe, norm_mul, norm_pow,
    norm_zpow, norm_div, Complex.norm_real, norm_norm, Complex.norm_I, one_pow, mul_one]
  rw [div_self (norm_ne_zero_iff.mpr a.ne_zero), one_zpow, one_mul, Complex.norm_exp]
  simp [ht]

lemma norm_epsFactorIrredR1_half (δ : ZMod 2) {t : ℂ} (ht : t.re = 0) (a : ℝˣ) :
    ‖epsFactorIrredR1 δ t (1 / 2) a‖ = 1 := by
  simp only [epsFactorIrredR1, add_sub_cancel_left, realChar_coe, norm_mul, norm_pow,
    Complex.norm_I, one_pow, mul_one, Complex.norm_exp]
  have hs : ‖signC (a : ℝ)‖ = 1 := by by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]
  simp [hs, ht]

lemma norm_epsFactorIrredR2_half (n : ℤ) {t : ℂ} (ht : t.re = 0) (a : ℝˣ) :
    ‖epsFactorIrredR2 n t (1 / 2) a‖ = 1 := by
  simp only [epsFactorIrredR2, add_sub_cancel_left, realChar_coe, norm_mul, norm_pow,
    Complex.norm_I, one_pow, mul_one, Complex.norm_exp]
  have hs : ‖signC (a : ℝ)‖ = 1 := by by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]
  simp [hs, ht]

-- Additive-character scaling (Tate 1979, §3.4.5)
lemma epsFactorIrredC_scale (n : ℤ) (t s : ℂ) (a : ℂˣ) :
    epsFactorIrredC n t s a =
      detIrredC (n, t) a * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (s - 1 / 2) *
        epsFactorIrredC n t s 1 := by
  simp only [epsFactorIrredC, detIrredC, map_one, Units.val_one, one_mul,
    complexChar_coe, Complex.normSq_eq_norm_sq]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr a.ne_zero)).ne'),
    ← Complex.ofReal_log (sq_nonneg _), Real.log_pow]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) =
      Complex.exp (2 * t * (Real.log ‖(a : ℂ)‖ : ℂ)) *
        Complex.exp (((((2 : ℕ) * Real.log ‖(a : ℂ)‖ : ℝ) : ℂ) * (s - 1 / 2))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

lemma epsFactorIrredR1_scale (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR1 δ t s a =
      detIrredR (Sum.inl (δ, t)) a * ((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) *
        epsFactorIrredR1 δ t s 1 := by
  simp only [epsFactorIrredR1, detIrredR, map_one, Units.val_one, one_mul, realChar_coe]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast abs_ne_zero.mpr a.ne_zero),
    ← Complex.ofReal_log (abs_nonneg _)]
  have hexp : Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) =
      Complex.exp (t * (Real.log |(a : ℝ)| : ℂ)) *
        Complex.exp ((Real.log |(a : ℝ)| : ℂ) * (s - 1 / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

lemma epsFactorIrredR2_scale (n : ℕ+) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR2 (n : ℤ) t s a =
      detIrredR (Sum.inr (n, t)) a *
        ((|(a : ℝ)| : ℝ) : ℂ) ^ (2 * (s - 1 / 2)) *
        epsFactorIrredR2 (n : ℤ) t s 1 := by
  simp only [epsFactorIrredR2, detIrredR, map_one, Units.val_one, one_mul, realChar_coe]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast abs_ne_zero.mpr a.ne_zero),
    ← Complex.ofReal_log (abs_nonneg _)]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) =
      Complex.exp (2 * t * (Real.log |(a : ℝ)| : ℂ)) *
        Complex.exp ((Real.log |(a : ℝ)| : ℂ) * (2 * (s - 1 / 2))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; simp only [Int.natAbs_natCast, Int.cast_natCast]; ring

-- Duality / involution identities (Tate 1979, §3.4.4)
lemma epsFactorIrredC_mul_dual_neg (n : ℤ) (t s : ℂ) (a : ℂˣ) :
    epsFactorIrredC n t s a * epsFactorIrredC (-n) (-t) (1 - s) (-a) = 1 := by
  simp only [epsFactorIrredC, complexChar_coe, Units.val_neg, norm_neg, Int.natAbs_neg]
  have hI : Complex.I ^ n.natAbs * Complex.I ^ n.natAbs = (-1 : ℂ) ^ n.natAbs := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  have hsign : ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * (-(a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n) =
      (-1 : ℂ) ^ n := by
    rw [neg_div, zpow_neg, show -((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) = (-1 : ℂ) * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) by ring,
      mul_zpow, mul_inv, ← mul_assoc,
      show ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * ((-1 : ℂ) ^ n)⁻¹ = ((-1 : ℂ) ^ n)⁻¹ * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n by ring]
    rw [show ((-1 : ℂ) ^ n)⁻¹ * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n)⁻¹ =
        ((-1 : ℂ) ^ n)⁻¹ * 1 by
          rw [mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ (div_ne_zero a.ne_zero
            (by exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero)))]]
    rw [mul_one]
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring, zpow_mul]; norm_num
    · rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
      Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ) +
      2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ) = 0 by ring, Complex.exp_zero]
  calc ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) * Complex.I ^ n.natAbs *
          ((-(a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) * Complex.I ^ n.natAbs)
      = (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * (-(a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n)) *
          (Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ))) *
          (Complex.I ^ n.natAbs * Complex.I ^ n.natAbs) := by ring
    _ = (-1 : ℂ) ^ n * 1 * (-1 : ℂ) ^ n.natAbs := by rw [hsign, hexp, hI]
    _ = (-1 : ℂ) ^ n.natAbs * (-1 : ℂ) ^ n.natAbs := by rw [mul_one, neg_one_zpow_natAbs]
    _ = 1 := by rw [← mul_pow]; norm_num

lemma epsFactorIrredR1_mul_dual_neg (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR1 δ t s a * epsFactorIrredR1 δ (-t) (1 - s) (-a) = 1 := by
  simp only [epsFactorIrredR1, realChar_coe, Units.val_neg, abs_neg]
  have hs : signC (-(a : ℝ)) = -signC (a : ℝ) := by
    by_cases ha : (a : ℝ) < 0
    · have hna : ¬ (-(a : ℝ) < 0) := by linarith
      simp [signC, ha, hna]
    · have hpos : 0 < (a : ℝ) := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero.symm
      have hna : -(a : ℝ) < 0 := by linarith
      simp [signC, ha, hna]
  have hexp : Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) = 1 := by
    rw [← Complex.exp_add, show (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) +
      (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ δ.val * Complex.I ^ δ.val = (-1 : ℂ) ^ δ.val := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  rw [hs]
  calc signC (a : ℝ) ^ δ.val * Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ δ.val *
          ((-signC (a : ℝ)) ^ δ.val * Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.I ^ δ.val)
      = (signC (a : ℝ) * (-signC (a : ℝ))) ^ δ.val *
          (Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) *
          (Complex.I ^ δ.val * Complex.I ^ δ.val) := by rw [mul_pow]; ring
    _ = (-1 : ℂ) ^ δ.val * 1 * (-1 : ℂ) ^ δ.val := by
        rw [show signC (a : ℝ) * (-signC (a : ℝ)) = -(signC (a : ℝ) ^ 2) by ring,
          signC_sq, hexp, hI]
    _ = 1 := by rw [mul_one, ← mul_pow]; norm_num

lemma epsFactorIrredR2_mul_dual_neg (n : ℤ) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR2 n t s a * epsFactorIrredR2 n (-t) (1 - s) (-a) = 1 := by
  simp only [epsFactorIrredR2, realChar_coe, Units.val_neg, abs_neg]
  have hs : signC (-(a : ℝ)) = -signC (a : ℝ) := by
    by_cases ha : (a : ℝ) < 0
    · have hna : ¬ (-(a : ℝ) < 0) := by linarith
      simp [signC, ha, hna]
    · have hpos : 0 < (a : ℝ) := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero.symm
      have hna : -(a : ℝ) < 0 := by linarith
      simp [signC, ha, hna]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) +
      2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ (n.natAbs + 1) * Complex.I ^ (n.natAbs + 1) = (-1 : ℂ) ^ (n.natAbs + 1) := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  have hpar : (-1 : ℂ) ^ ((n : ZMod 2) + 1).val = (-1 : ℂ) ^ (n.natAbs + 1) := by
    have := signC_pow_int_eq_zmod2 (-1) (n + 1)
    rw [show signC ((-1 : ℝˣ) : ℝ) = -1 by simp [signC]] at this
    rw [show (((n + 1 : ℤ) : ZMod 2)) = (n : ZMod 2) + 1 by push_cast; rfl] at this
    rw [← this, neg_one_zpow_natAbs]
    have hmod_eq : (n + 1).natAbs % 2 = (n.natAbs + 1) % 2 := by omega
    have hpow_mod : ∀ m : ℕ, (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      rw [pow_add, pow_mul]; norm_num
    rw [hpow_mod (n + 1).natAbs, hpow_mod (n.natAbs + 1), hmod_eq]
  rw [hs]
  calc signC (a : ℝ) ^ ((n : ZMod 2) + 1).val *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ (n.natAbs + 1) *
          ((-signC (a : ℝ)) ^ ((n : ZMod 2) + 1).val *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.I ^ (n.natAbs + 1))
      = (signC (a : ℝ) * (-signC (a : ℝ))) ^ ((n : ZMod 2) + 1).val *
          (Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) *
          (Complex.I ^ (n.natAbs + 1) * Complex.I ^ (n.natAbs + 1)) := by rw [mul_pow]; ring
    _ = (-1 : ℂ) ^ ((n : ZMod 2) + 1).val * 1 * (-1 : ℂ) ^ (n.natAbs + 1) := by
        rw [show signC (a : ℝ) * (-signC (a : ℝ)) = -(signC (a : ℝ) ^ 2) by ring,
          signC_sq, hexp, hI]
    _ = (-1 : ℂ) ^ (n.natAbs + 1) * (-1 : ℂ) ^ (n.natAbs + 1) := by rw [mul_one, hpar]
    _ = 1 := by rw [← mul_pow]; norm_num

-- Induction and restriction compatibility (Tate 1979, §§3.3–3.4)
lemma epsFactorIrredR2_eq_lambda_mul_epsFactorIrredC (n : ℤ) (t s : ℂ) (a : ℝˣ) :
    langlandsLambda a * epsFactorIrredC n t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
      epsFactorIrredR2 n t s a := by
  simp only [langlandsLambda, epsFactorIrredC, epsFactorIrredR2, complexChar_coe, realChar_coe,
    Units.coe_map, MonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real]
  have hdiv : (a : ℂ) / (‖(a : ℝ)‖ : ℂ) = signC (a : ℝ) := by
    rw [Real.norm_eq_abs, signC_eq_div_abs a.ne_zero]
  rw [hdiv, Real.norm_eq_abs, signC_pow_int_eq_zmod2 a n]
  have hval : signC (a : ℝ) * signC (a : ℝ) ^ (n : ZMod 2).val =
      signC (a : ℝ) ^ ((n : ZMod 2) + 1).val := by
    rcases zmod2_val_cases (n : ZMod 2) with h | h <;> rw [h]
    · simp [show (1 : ZMod 2).val = 1 by decide]
    · simp [show (1 + 1 : ZMod 2) = 0 by decide, show (1 : ZMod 2).val = 1 by decide, ← sq, signC_sq]
  calc signC (a : ℝ) * Complex.I *
          (signC (a : ℝ) ^ (n : ZMod 2).val *
            Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ n.natAbs)
      = (signC (a : ℝ) * signC (a : ℝ) ^ (n : ZMod 2).val) *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
          (Complex.I ^ n.natAbs * Complex.I) := by ring
    _ = signC (a : ℝ) ^ ((n : ZMod 2) + 1).val *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
          Complex.I ^ (n.natAbs + 1) := by rw [hval, ← pow_succ]

lemma epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR1 0 t s a * epsFactorIrredR1 1 t s a =
      langlandsLambda a * epsFactorIrredC 0 t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
  simp only [epsFactorIrredR1, langlandsLambda, epsFactorIrredC,
    realChar_coe, complexChar_coe, ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide,
    pow_zero, pow_one, one_mul, mul_one, Int.natAbs_zero, zpow_zero, Units.coe_map,
    MonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  have hexp : Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) =
      Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [show Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      (signC (a : ℝ) * Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I) =
      signC (a : ℝ) * Complex.I *
        (Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
          Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) by ring, hexp]

lemma LFactorIrredR1_pair_eq_LFactorIrredC (t s : ℂ) :
    LFactorIrredR1 0 t s * LFactorIrredR1 1 t s = LFactorIrredC 0 t s := by
  simp only [LFactorIrredR1, LFactorIrredC, ZMod.val_zero,
    show (1 : ZMod 2).val = 1 by decide, Nat.cast_zero, Nat.cast_one, add_zero,
    Int.natAbs_zero, zero_div]
  exact Complex.Gammaℝ_mul_Gammaℝ_add_one (s + t)

/-! ### Classical specializations (Knapp 1994, §3; Tate 1979, §3.2) -/

@[simp] lemma LFactorIrredR1_trivial (s : ℂ) :
    LFactorIrredR1 0 0 s = Complex.Gammaℝ s := by
  simp [LFactorIrredR1]

@[simp] lemma epsFactorIrredR1_trivial (s : ℂ) :
    epsFactorIrredR1 0 0 s 1 = 1 := by
  simp [epsFactorIrredR1]

@[simp] lemma LFactorIrredR1_sgn (s : ℂ) :
    LFactorIrredR1 1 0 s = Complex.Gammaℝ (s + 1) := by
  simp [LFactorIrredR1, show (1 : ZMod 2).val = 1 by decide]

@[simp] lemma epsFactorIrredR1_sgn (s : ℂ) :
    epsFactorIrredR1 1 0 s 1 = Complex.I := by
  simp [epsFactorIrredR1, show (1 : ZMod 2).val = 1 by decide]

lemma LFactorIrredR2_discrete_series {k : ℕ} (hk : 2 ≤ k) (s : ℂ) :
    LFactorIrredR2 ((k : ℤ) - 1) 0 s = Complex.Gammaℂ (s + ((k : ℂ) - 1) / 2) := by
  simp only [LFactorIrredR2, add_zero]
  have : (((k : ℤ) - 1).natAbs : ℂ) = (k : ℂ) - 1 := by
    rw [show ((k : ℤ) - 1).natAbs = k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [this]

lemma epsFactorIrredR2_discrete_series {k : ℕ} (hk : 2 ≤ k) (s : ℂ) :
    epsFactorIrredR2 ((k : ℤ) - 1) 0 s 1 = Complex.I ^ k := by
  simp only [epsFactorIrredR2, map_one, Units.val_one, one_mul]
  rw [show ((k : ℤ) - 1).natAbs + 1 = k by omega]

/-! ### Explicit pole locations and simple-pole residues (Tate 1979, §3.2) -/

/-- Zeros of `Γ_ℂ(s)⁻¹` are precisely the nonpositive integers `s = -k` (`k : ℕ`). -/
lemma Gammaℂ_eq_zero_iff (s : ℂ) :
    Complex.Gammaℂ s = 0 ↔ ∃ k : ℕ, s = -(k : ℂ) := by
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_eq_zero,
    Complex.Gammaℝ_eq_zero_iff, Complex.Gammaℝ_eq_zero_iff]
  constructor
  · rintro (⟨m, rfl⟩ | ⟨m, hm⟩)
    · exact ⟨2 * m, by push_cast; ring⟩
    · refine ⟨2 * m + 1, ?_⟩
      have : s = -(2 * (m : ℂ)) - 1 := eq_sub_of_add_eq hm
      rw [this]; push_cast; ring
  · rintro ⟨k, rfl⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; exact ⟨m, by push_cast; ring⟩
    · right; exact ⟨m, by push_cast; ring⟩

lemma LFactorIrredC_inv_eq_zero_iff (n : ℤ) (t s : ℂ) :
    (LFactorIrredC n t s)⁻¹ = 0 ↔ ∃ k : ℕ, s = -t - (n.natAbs : ℂ) / 2 - (k : ℂ) := by
  rw [inv_eq_zero, LFactorIrredC, Gammaℂ_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

lemma LFactorIrredR1_inv_eq_zero_iff (δ : ZMod 2) (t s : ℂ) :
    (LFactorIrredR1 δ t s)⁻¹ = 0 ↔ ∃ k : ℕ, s = -t - (δ.val : ℂ) - 2 * (k : ℂ) := by
  rw [inv_eq_zero, LFactorIrredR1, Complex.Gammaℝ_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

lemma LFactorIrredR2_inv_eq_zero_iff (n : ℤ) (t s : ℂ) :
    (LFactorIrredR2 n t s)⁻¹ = 0 ↔ ∃ k : ℕ, s = -t - (n.natAbs : ℂ) / 2 - (k : ℂ) :=
  LFactorIrredC_inv_eq_zero_iff n t s

/-- `Γ_ℝ` has a simple pole at every nonpositive even integer `-2k`. -/
lemma Gammaℝ_simple_pole (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun s : ℂ => (s + 2 * (k : ℂ)) * Complex.Gammaℝ s)
        (𝓝[≠] (-(2 * (k : ℂ)))) (𝓝 c) := by
  induction k with
  | zero =>
    refine ⟨2, two_ne_zero, ?_⟩
    simpa using Complex.Gammaℝ_residue_zero
  | succ k ih =>
    obtain ⟨c, hc, htend⟩ := ih
    refine ⟨-(2 * (Real.pi : ℂ) * c) / (2 * ((k : ℂ) + 1)), ?_, ?_⟩
    · refine div_ne_zero ?_ ?_
      · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
          (by exact_mod_cast Real.pi_ne_zero)) hc)
      · exact_mod_cast (by positivity : (0 : ℝ) < 2 * (k + 1)).ne'
    · have hshift : Filter.Tendsto (fun s : ℂ => s + 2)
          (𝓝[≠] (-(2 * ((k + 1 : ℕ) : ℂ)))) (𝓝[≠] (-(2 * (k : ℂ)))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hlim : -(2 * ((k + 1 : ℕ) : ℂ)) + 2 = -(2 * (k : ℂ)) := by push_cast; ring
          have hc : Continuous (fun s : ℂ => s + 2) := continuous_id.add continuous_const
          have hc' := (hc.tendsto (-(2 * ((k + 1 : ℕ) : ℂ)))).mono_left
            (nhdsWithin_le_nhds (s := ({-(2 * ((k + 1 : ℕ) : ℂ))}ᶜ : Set ℂ)))
          rwa [hlim] at hc'
        · filter_upwards [self_mem_nhdsWithin] with s hs
          change s + 2 ≠ -(2 * (k : ℂ))
          intro heq
          exact hs (show s = -(2 * ((k + 1 : ℕ) : ℂ)) by push_cast at heq ⊢; linear_combination heq)
      have hcomp := htend.comp hshift
      have hden : Filter.Tendsto (fun s : ℂ => s)
          (𝓝[≠] (-(2 * ((k + 1 : ℕ) : ℂ)))) (𝓝 (-(2 * ((k : ℂ) + 1)))) := by
        have h : Filter.Tendsto (fun s : ℂ => s)
            (𝓝[≠] (-(2 * ((k + 1 : ℕ) : ℂ)))) (𝓝 (-(2 * ((k + 1 : ℕ) : ℂ)))) :=
          Filter.Tendsto.mono_left Filter.tendsto_id
            (nhdsWithin_le_nhds (s := ({-(2 * ((k + 1 : ℕ) : ℂ))}ᶜ : Set ℂ)))
        exact h.mono_right (le_of_eq (congrArg 𝓝 (by push_cast; ring)))
      have hne_lim : (-(2 * ((k : ℂ) + 1))) ≠ 0 := by
        have : (0 : ℝ) < 2 * (k + 1) := by positivity
        exact neg_ne_zero.mpr (by exact_mod_cast this.ne')
      have hquot := (hcomp.const_mul (2 * (Real.pi : ℂ))).div hden hne_lim
      have hlim_eq : 2 * (Real.pi : ℂ) * c / -(2 * ((k : ℂ) + 1)) =
          -(2 * (Real.pi : ℂ) * c) / (2 * ((k : ℂ) + 1)) := by rw [div_neg, neg_div]
      rw [hlim_eq] at hquot
      refine hquot.congr' ?_
      have hmem : ∀ᶠ s : ℂ in 𝓝[≠] (-(2 * ((k + 1 : ℕ) : ℂ))), s ≠ 0 := by
        have hne' : (-(2 * ((k + 1 : ℕ) : ℂ))) ≠ 0 := by
          rwa [show -(2 * ((k + 1 : ℕ) : ℂ)) = -(2 * ((k : ℂ) + 1)) by push_cast; ring]
        exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hne')
      filter_upwards [hmem] with s hs
      have hg := Complex.Gammaℝ_add_two hs
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      change 2 * (Real.pi : ℂ) * ((s + 2 + 2 * (k : ℂ)) * Complex.Gammaℝ (s + 2)) / s =
        (s + 2 * ((k + 1 : ℕ) : ℂ)) * Complex.Gammaℝ s
      rw [hg, show s + 2 + 2 * (k : ℂ) = s + 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring]
      field_simp [hs, hpi_ne]

/-- `Γ_ℂ` has a simple pole at every nonpositive integer `-k`. -/
lemma Gammaℂ_simple_pole (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun s : ℂ => (s + (k : ℂ)) * Complex.Gammaℂ s)
        (𝓝[≠] (-(k : ℂ))) (𝓝 c) := by
  induction k with
  | zero =>
    refine ⟨2, two_ne_zero, ?_⟩
    have h1 : Filter.Tendsto (fun s : ℂ => Complex.Gammaℝ (s + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hcont : ContinuousAt Complex.Gammaℝ (1 : ℂ) := by
        have hpos : Complex.Gammaℝ 1 ≠ 0 := by rw [Complex.Gammaℝ_one]; exact one_ne_zero
        have hd : DifferentiableAt ℂ (fun s => (Complex.Gammaℝ s)⁻¹) 1 :=
          Complex.differentiable_Gammaℝ_inv 1
        have hinv : ContinuousAt (fun s => ((Complex.Gammaℝ s)⁻¹)⁻¹) 1 :=
          (hd.inv (inv_ne_zero hpos)).continuousAt
        exact hinv.congr (Filter.Eventually.of_forall fun s => inv_inv (Complex.Gammaℝ s))
      have hlim : Filter.Tendsto (fun s : ℂ => s + 1) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have hc : Continuous (fun s : ℂ => s + 1) := continuous_id.add continuous_const
        simpa using (hc.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ : Set ℂ)))
      have hcomp := hcont.tendsto.comp hlim
      rwa [Complex.Gammaℝ_one] at hcomp
    have hmul := Complex.Gammaℝ_residue_zero.mul h1
    rw [mul_one] at hmul
    simp only [Nat.cast_zero, neg_zero, add_zero]
    refine hmul.congr fun s => ?_
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    ring
  | succ k ih =>
    obtain ⟨c, hc, htend⟩ := ih
    refine ⟨-(2 * (Real.pi : ℂ) * c) / ((k : ℂ) + 1), ?_, ?_⟩
    · refine div_ne_zero ?_ ?_
      · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
          (by exact_mod_cast Real.pi_ne_zero)) hc)
      · exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne'
    · have hshift : Filter.Tendsto (fun s : ℂ => s + 1)
          (𝓝[≠] (-((k + 1 : ℕ) : ℂ))) (𝓝[≠] (-(k : ℂ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hlim : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
          have hc : Continuous (fun s : ℂ => s + 1) := continuous_id.add continuous_const
          simpa [hlim] using (hc.tendsto (-((k + 1 : ℕ) : ℂ))).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          change s + 1 ≠ -(k : ℂ)
          intro heq
          exact hs (show s = -((k + 1 : ℕ) : ℂ) by push_cast at heq ⊢; linear_combination heq)
      have hcomp := htend.comp hshift
      have hden : Filter.Tendsto (fun s : ℂ => s)
          (𝓝[≠] (-((k + 1 : ℕ) : ℂ))) (𝓝 (-((k : ℂ) + 1))) := by
        have h : Filter.Tendsto (fun s : ℂ => s)
            (𝓝[≠] (-((k + 1 : ℕ) : ℂ))) (𝓝 (-((k + 1 : ℕ) : ℂ))) :=
          Filter.Tendsto.mono_left Filter.tendsto_id
            (nhdsWithin_le_nhds (s := ({-((k + 1 : ℕ) : ℂ)}ᶜ : Set ℂ)))
        exact h.mono_right (le_of_eq (congrArg 𝓝 (by push_cast; ring)))
      have hne_lim : (-((k : ℂ) + 1)) ≠ 0 :=
        neg_ne_zero.mpr (by exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne')
      have hquot := (hcomp.const_mul (2 * (Real.pi : ℂ))).div hden hne_lim
      have hlim_eq : 2 * (Real.pi : ℂ) * c / -((k : ℂ) + 1) =
          -(2 * (Real.pi : ℂ) * c) / ((k : ℂ) + 1) := by rw [div_neg, neg_div]
      rw [hlim_eq] at hquot
      refine hquot.congr' ?_
      have hmem : ∀ᶠ s : ℂ in 𝓝[≠] (-((k + 1 : ℕ) : ℂ)), s ≠ 0 := by
        have hne' : (-((k + 1 : ℕ) : ℂ)) ≠ 0 := by
          rwa [show -((k + 1 : ℕ) : ℂ) = -((k : ℂ) + 1) by push_cast; ring]
        exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hne')
      filter_upwards [hmem] with s hs
      have hg := Complex.Gammaℂ_add_one hs
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      change 2 * (Real.pi : ℂ) * ((s + 1 + (k : ℂ)) * Complex.Gammaℂ (s + 1)) / s =
        (s + ((k + 1 : ℕ) : ℂ)) * Complex.Gammaℂ s
      rw [hg, show s + 1 + (k : ℂ) = s + ((k + 1 : ℕ) : ℂ) by push_cast; ring]
      field_simp [hs, hpi_ne]

lemma LFactorIrredC_simple_pole (n : ℤ) (t : ℂ) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto
        (fun s : ℂ => (s - (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) * LFactorIrredC n t s)
        (𝓝[≠] (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) (𝓝 c) := by
  obtain ⟨c, hc, htend⟩ := Gammaℂ_simple_pole k
  refine ⟨c, hc, ?_⟩
  have hshift : Filter.Tendsto (fun s : ℂ => s + t + (n.natAbs : ℂ) / 2)
      (𝓝[≠] (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) (𝓝[≠] (-(k : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hlim : (-t - (n.natAbs : ℂ) / 2 - (k : ℂ)) + t + (n.natAbs : ℂ) / 2 = -(k : ℂ) := by ring
      have hc : Continuous (fun s : ℂ => s + t + (n.natAbs : ℂ) / 2) :=
        (continuous_id.add continuous_const).add continuous_const
      have hc' := (hc.tendsto (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))).mono_left
        (nhdsWithin_le_nhds (s := ({-t - (n.natAbs : ℂ) / 2 - (k : ℂ)}ᶜ : Set ℂ)))
      rwa [hlim] at hc'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s + t + (n.natAbs : ℂ) / 2 ≠ -(k : ℂ)
      intro heq
      exact hs (show s = -t - (n.natAbs : ℂ) / 2 - (k : ℂ) by linear_combination heq)
  refine (htend.comp hshift).congr fun s => ?_
  simp only [Function.comp_apply, LFactorIrredC]
  congr 1; ring

lemma LFactorIrredR1_simple_pole (δ : ZMod 2) (t : ℂ) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto
        (fun s : ℂ => (s - (-t - (δ.val : ℂ) - 2 * (k : ℂ))) * LFactorIrredR1 δ t s)
        (𝓝[≠] (-t - (δ.val : ℂ) - 2 * (k : ℂ))) (𝓝 c) := by
  obtain ⟨c, hc, htend⟩ := Gammaℝ_simple_pole k
  refine ⟨c, hc, ?_⟩
  have hshift : Filter.Tendsto (fun s : ℂ => s + t + (δ.val : ℂ))
      (𝓝[≠] (-t - (δ.val : ℂ) - 2 * (k : ℂ))) (𝓝[≠] (-(2 * (k : ℂ)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hlim : (-t - (δ.val : ℂ) - 2 * (k : ℂ)) + t + (δ.val : ℂ) = -(2 * (k : ℂ)) := by ring
      have hc : Continuous (fun s : ℂ => s + t + (δ.val : ℂ)) :=
        (continuous_id.add continuous_const).add continuous_const
      have hc' := (hc.tendsto (-t - (δ.val : ℂ) - 2 * (k : ℂ))).mono_left
        (nhdsWithin_le_nhds (s := ({-t - (δ.val : ℂ) - 2 * (k : ℂ)}ᶜ : Set ℂ)))
      rwa [hlim] at hc'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s + t + (δ.val : ℂ) ≠ -(2 * (k : ℂ))
      intro heq
      exact hs (show s = -t - (δ.val : ℂ) - 2 * (k : ℂ) by linear_combination heq)
  refine (htend.comp hshift).congr fun s => ?_
  simp only [Function.comp_apply, LFactorIrredR1]
  congr 1; ring

lemma LFactorIrredR2_simple_pole (n : ℤ) (t : ℂ) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto
        (fun s : ℂ => (s - (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) * LFactorIrredR2 n t s)
        (𝓝[≠] (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) (𝓝 c) :=
  LFactorIrredC_simple_pole n t k

/-! ### Multiset extensions of local factors -/

/-- Local `L`-factor on a multiset of complex irreducible parameters. -/
noncomputable def LFactorMultisetC (m : Multiset IrredParamC) (s : ℂ) : ℂ :=
  (m.map fun p => LFactorIrredC p.1 p.2 s).prod

/-- Local `ε`-factor on a multiset of complex irreducible parameters. -/
noncomputable def epsFactorMultisetC (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) : ℂ :=
  (m.map fun p => epsFactorIrredC p.1 p.2 s a).prod

/-- Local `γ`-factor on a multiset of complex irreducible parameters.

Note: this is defined by pointwise division of totalized Gamma values, which can differ
from the meromorphic continuation at removable singularities (for example, for `(0, 0)`
and `(0, 1)` with `a = 1` at `s = 0`, the pointwise value is `0` whereas the continued
quotient has limit `-1`). Involution identities assume nonvanishing of the `L`-factors. -/
noncomputable def gammaFactorMultisetC (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) : ℂ :=
  epsFactorMultisetC m s a * LFactorMultisetC (m.map dualParamC) (1 - s) / LFactorMultisetC m s

/-- Determinant character value on a multiset of complex irreducible parameters. -/
noncomputable def detMultisetC (m : Multiset IrredParamC) (a : ℂˣ) : ℂ :=
  (m.map fun p => detIrredC p a).prod

/-- Local `L`-factor on a multiset of real irreducible parameters. -/
noncomputable def LFactorMultisetR (m : Multiset IrredParamR) (s : ℂ) : ℂ :=
  (m.map fun p => LFactorIrredR p s).prod

/-- Local `ε`-factor on a multiset of real irreducible parameters. -/
noncomputable def epsFactorMultisetR (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) : ℂ :=
  (m.map fun p => epsFactorIrredR p s a).prod

/-- Local `γ`-factor on a multiset of real irreducible parameters.

Note: this is defined by pointwise division of totalized Gamma values, which can differ
from the meromorphic continuation at removable singularities. Involution identities assume
nonvanishing of the `L`-factors. -/
noncomputable def gammaFactorMultisetR (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) : ℂ :=
  epsFactorMultisetR m s a * LFactorMultisetR (m.map dualParamR) (1 - s) / LFactorMultisetR m s

/-- Determinant character value on a multiset of real irreducible parameters. -/
noncomputable def detMultisetR (m : Multiset IrredParamR) (a : ℝˣ) : ℂ :=
  (m.map fun p => detIrredR p a).prod

/-- Induction of a multiset of `W_ℂ`-parameters to `W_ℝ`. -/
def indMultiset (m : Multiset IrredParamC) : Multiset IrredParamR :=
  m.bind indParam

/-- Restriction of a multiset of `W_ℝ`-parameters to `W_ℂ`. -/
def resMultiset (m : Multiset IrredParamR) : Multiset IrredParamC :=
  m.bind resParam

/-- Parameter `t` of an irreducible `W_ℝ`-representation. -/
def IrredParamR.paramT : IrredParamR → ℂ
  | Sum.inl (_, t) => t
  | Sum.inr (_, t) => t

@[simp] lemma LFactorMultisetC_zero (s : ℂ) : LFactorMultisetC 0 s = 1 := rfl
@[simp] lemma LFactorMultisetC_cons (p : IrredParamC) (m : Multiset IrredParamC) (s : ℂ) :
    LFactorMultisetC (p ::ₘ m) s = LFactorIrredC p.1 p.2 s * LFactorMultisetC m s := by
  simp [LFactorMultisetC]
@[simp] lemma LFactorMultisetC_singleton (p : IrredParamC) (s : ℂ) :
    LFactorMultisetC {p} s = LFactorIrredC p.1 p.2 s := by
  simp [LFactorMultisetC]
@[simp] lemma LFactorMultisetC_add (m₁ m₂ : Multiset IrredParamC) (s : ℂ) :
    LFactorMultisetC (m₁ + m₂) s = LFactorMultisetC m₁ s * LFactorMultisetC m₂ s := by
  simp [LFactorMultisetC]

@[simp] lemma epsFactorMultisetC_zero (s : ℂ) (a : ℂˣ) : epsFactorMultisetC 0 s a = 1 := rfl
@[simp] lemma epsFactorMultisetC_cons (p : IrredParamC) (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC (p ::ₘ m) s a = epsFactorIrredC p.1 p.2 s a * epsFactorMultisetC m s a := by
  simp [epsFactorMultisetC]
@[simp] lemma epsFactorMultisetC_singleton (p : IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC {p} s a = epsFactorIrredC p.1 p.2 s a := by
  simp [epsFactorMultisetC]
@[simp] lemma epsFactorMultisetC_add (m₁ m₂ : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC (m₁ + m₂) s a = epsFactorMultisetC m₁ s a * epsFactorMultisetC m₂ s a := by
  simp [epsFactorMultisetC]

@[simp] lemma gammaFactorMultisetC_zero (s : ℂ) (a : ℂˣ) : gammaFactorMultisetC 0 s a = 1 := by
  simp [gammaFactorMultisetC]
@[simp] lemma gammaFactorMultisetC_add (m₁ m₂ : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    gammaFactorMultisetC (m₁ + m₂) s a =
      gammaFactorMultisetC m₁ s a * gammaFactorMultisetC m₂ s a := by
  simp only [gammaFactorMultisetC, Multiset.map_add, epsFactorMultisetC_add, LFactorMultisetC_add]
  ring

@[simp] lemma LFactorMultisetR_zero (s : ℂ) : LFactorMultisetR 0 s = 1 := rfl
@[simp] lemma LFactorMultisetR_cons (p : IrredParamR) (m : Multiset IrredParamR) (s : ℂ) :
    LFactorMultisetR (p ::ₘ m) s = LFactorIrredR p s * LFactorMultisetR m s := by
  simp [LFactorMultisetR]
@[simp] lemma LFactorMultisetR_singleton (p : IrredParamR) (s : ℂ) :
    LFactorMultisetR {p} s = LFactorIrredR p s := by
  simp [LFactorMultisetR]
@[simp] lemma LFactorMultisetR_add (m₁ m₂ : Multiset IrredParamR) (s : ℂ) :
    LFactorMultisetR (m₁ + m₂) s = LFactorMultisetR m₁ s * LFactorMultisetR m₂ s := by
  simp [LFactorMultisetR]

@[simp] lemma epsFactorMultisetR_zero (s : ℂ) (a : ℝˣ) : epsFactorMultisetR 0 s a = 1 := rfl
@[simp] lemma epsFactorMultisetR_cons (p : IrredParamR) (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (p ::ₘ m) s a = epsFactorIrredR p s a * epsFactorMultisetR m s a := by
  simp [epsFactorMultisetR]
@[simp] lemma epsFactorMultisetR_singleton (p : IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR {p} s a = epsFactorIrredR p s a := by
  simp [epsFactorMultisetR]
@[simp] lemma epsFactorMultisetR_add (m₁ m₂ : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (m₁ + m₂) s a = epsFactorMultisetR m₁ s a * epsFactorMultisetR m₂ s a := by
  simp [epsFactorMultisetR]

@[simp] lemma gammaFactorMultisetR_zero (s : ℂ) (a : ℝˣ) : gammaFactorMultisetR 0 s a = 1 := by
  simp [gammaFactorMultisetR]
@[simp] lemma gammaFactorMultisetR_add (m₁ m₂ : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    gammaFactorMultisetR (m₁ + m₂) s a =
      gammaFactorMultisetR m₁ s a * gammaFactorMultisetR m₂ s a := by
  simp only [gammaFactorMultisetR, Multiset.map_add, epsFactorMultisetR_add, LFactorMultisetR_add]
  ring

@[simp] lemma detMultisetC_zero (a : ℂˣ) : detMultisetC 0 a = 1 := rfl
@[simp] lemma detMultisetC_cons (p : IrredParamC) (m : Multiset IrredParamC) (a : ℂˣ) :
    detMultisetC (p ::ₘ m) a = detIrredC p a * detMultisetC m a := by
  simp [detMultisetC]
@[simp] lemma detMultisetR_zero (a : ℝˣ) : detMultisetR 0 a = 1 := rfl
@[simp] lemma detMultisetR_cons (p : IrredParamR) (m : Multiset IrredParamR) (a : ℝˣ) :
    detMultisetR (p ::ₘ m) a = detIrredR p a * detMultisetR m a := by
  simp [detMultisetR]

-- Same-`a` duality on irreducible families
lemma epsFactorIrredC_mul_dual (n : ℤ) (t s : ℂ) (a : ℂˣ) :
    epsFactorIrredC n t s a * epsFactorIrredC (-n) (-t) (1 - s) a = detIrredC (n, t) (-1) := by
  simp only [epsFactorIrredC, detIrredC, complexChar_coe, Units.val_neg, Units.val_one,
    norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, Int.natAbs_neg]
  have hcancel : ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n) = 1 := by
    rw [← zpow_add₀ (div_ne_zero a.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero)),
      add_neg_cancel, zpow_zero]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
      Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ) +
      2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ n.natAbs * Complex.I ^ n.natAbs = (-1 : ℂ) ^ n.natAbs := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  calc ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) * Complex.I ^ n.natAbs *
          (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
            Complex.I ^ n.natAbs)
      = (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n)) *
          (Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ))) *
          (Complex.I ^ n.natAbs * Complex.I ^ n.natAbs) := by ring
    _ = (-1 : ℂ) ^ n.natAbs := by rw [hcancel, hexp, hI, one_mul, one_mul]
    _ = (-1 : ℂ) ^ n := (neg_one_zpow_natAbs n).symm
    _ = (-1 / ((1 : ℝ) : ℂ)) ^ n := by simp

lemma epsFactorIrredR1_mul_dual (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR1 δ t s a * epsFactorIrredR1 δ (-t) (1 - s) a =
      detIrredR (Sum.inl (δ, t)) (-1) := by
  simp only [epsFactorIrredR1, detIrredR, realChar_coe, Units.val_neg, Units.val_one,
    abs_neg, abs_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hs : signC (a : ℝ) ^ δ.val * signC (a : ℝ) ^ δ.val = 1 := by
    rw [← mul_pow, ← sq, signC_sq, one_pow]
  have hexp : Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) = 1 := by
    rw [← Complex.exp_add, show (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) +
      (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ δ.val * Complex.I ^ δ.val = (-1 : ℂ) ^ δ.val := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  have hsneg : signC (-1 : ℝ) = -1 := by simp [signC]
  calc signC (a : ℝ) ^ δ.val * Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ δ.val *
          (signC (a : ℝ) ^ δ.val * Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.I ^ δ.val)
      = (signC (a : ℝ) ^ δ.val * signC (a : ℝ) ^ δ.val) *
          (Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) *
          (Complex.I ^ δ.val * Complex.I ^ δ.val) := by ring
    _ = (-1 : ℂ) ^ δ.val := by rw [hs, hexp, hI, one_mul, one_mul]
    _ = signC (-1 : ℝ) ^ δ.val := by rw [hsneg]

lemma epsFactorIrredR2_mul_dual (n : ℕ+) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR2 (n : ℤ) t s a * epsFactorIrredR2 (n : ℤ) (-t) (1 - s) a =
      detIrredR (Sum.inr (n, t)) (-1) := by
  simp only [epsFactorIrredR2, detIrredR, realChar_coe, Units.val_neg, Units.val_one,
    abs_neg, abs_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Int.natAbs_natCast]
  have hs : signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val *
      signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val = 1 := by
    rw [← mul_pow, ← sq, signC_sq, one_pow]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) +
      2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ ((n : ℕ) + 1) * Complex.I ^ ((n : ℕ) + 1) = (-1 : ℂ) ^ ((n : ℕ) + 1) := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  have hpar : (-1 : ℂ) ^ ((n : ℕ) + 1) = signC (-1 : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val := by
    have := signC_pow_int_eq_zmod2 (-1) ((n : ℤ) + 1)
    rw [show signC ((-1 : ℝˣ) : ℝ) = -1 by simp [signC]] at this
    rw [show (((n : ℤ) + 1 : ℤ) : ZMod 2) = ((n : ℤ) : ZMod 2) + 1 by push_cast; rfl] at this
    rw [show signC (-1 : ℝ) = -1 by simp [signC], ← this,
      show (n : ℤ) + 1 = (((n : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  calc signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ ((n : ℕ) + 1) *
          (signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.I ^ ((n : ℕ) + 1))
      = (signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val *
            signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val) *
          (Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) *
          (Complex.I ^ ((n : ℕ) + 1) * Complex.I ^ ((n : ℕ) + 1)) := by ring
    _ = signC (-1 : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val := by rw [hs, hexp, hI, one_mul, one_mul, hpar]

-- Analyticity, nonvanishing, and root-number modulus on multisets (Tate 1979, §§3.2–3.4)
theorem differentiable_LFactorMultisetC_inv (m : Multiset IrredParamC) :
    Differentiable ℂ (fun s => (LFactorMultisetC m s)⁻¹) := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiable_const]
  | cons p m ih =>
    have heq : (fun s => (LFactorMultisetC (p ::ₘ m) s)⁻¹) =
        fun s => (LFactorIrredC p.1 p.2 s)⁻¹ * (LFactorMultisetC m s)⁻¹ := by
      ext s; simp only [LFactorMultisetC_cons, mul_inv]
    rw [heq]; exact (differentiable_LFactorIrredC_inv p.1 p.2).mul ih

theorem differentiable_LFactorMultisetR_inv (m : Multiset IrredParamR) :
    Differentiable ℂ (fun s => (LFactorMultisetR m s)⁻¹) := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiable_const]
  | cons p m ih =>
    have heq : (fun s => (LFactorMultisetR (p ::ₘ m) s)⁻¹) =
        fun s => (LFactorIrredR p s)⁻¹ * (LFactorMultisetR m s)⁻¹ := by
      ext s; simp only [LFactorMultisetR_cons, mul_inv]
    rw [heq]
    refine Differentiable.mul ?_ ih
    cases p with
    | inl dt => exact differentiable_LFactorIrredR1_inv dt.1 dt.2
    | inr nt => exact differentiable_LFactorIrredR2_inv (nt.1 : ℤ) nt.2

theorem LFactorMultisetC_ne_zero_of_re_pos (m : Multiset IrredParamC) (s : ℂ)
    (h : ∀ p ∈ m, 0 < (s + p.2).re) : LFactorMultisetC m s ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [LFactorMultisetC_cons]
    refine mul_ne_zero (LFactorIrredC_ne_zero_of_re_pos p.1 p.2 s ?_)
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))
    have hp := h p (Multiset.mem_cons_self _ _)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] at hp ⊢
    linarith [Nat.cast_nonneg (α := ℝ) p.1.natAbs]

theorem LFactorMultisetR_ne_zero_of_re_pos (m : Multiset IrredParamR) (s : ℂ)
    (h : ∀ p ∈ m, 0 < (s + p.paramT).re) : LFactorMultisetR m s ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [LFactorMultisetR_cons]
    refine mul_ne_zero ?_ (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))
    have hp := h p (Multiset.mem_cons_self _ _)
    cases p with
    | inl dt =>
      simp only [LFactorIrredR]
      refine LFactorIrredR1_ne_zero_of_re_pos dt.1 dt.2 s ?_
      simp only [IrredParamR.paramT, Complex.add_re, Complex.natCast_re] at hp ⊢
      linarith [Nat.cast_nonneg (α := ℝ) dt.1.val]
    | inr nt =>
      simp only [LFactorIrredR]
      refine LFactorIrredR2_ne_zero_of_re_pos (nt.1 : ℤ) nt.2 s ?_
      simp only [IrredParamR.paramT, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] at hp ⊢
      linarith [Nat.cast_nonneg (α := ℝ) ((nt.1 : ℤ).natAbs)]

theorem differentiable_epsFactorMultisetC (m : Multiset IrredParamC) (a : ℂˣ) :
    Differentiable ℂ (fun s => epsFactorMultisetC m s a) := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiable_const]
  | cons p m ih =>
    have heq : (fun s => epsFactorMultisetC (p ::ₘ m) s a) =
        fun s => epsFactorIrredC p.1 p.2 s a * epsFactorMultisetC m s a :=
      funext fun s => epsFactorMultisetC_cons p m s a
    rw [heq]; exact (differentiable_epsFactorIrredC p.1 p.2 a).mul ih

theorem differentiable_epsFactorMultisetR (m : Multiset IrredParamR) (a : ℝˣ) :
    Differentiable ℂ (fun s => epsFactorMultisetR m s a) := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiable_const]
  | cons p m ih =>
    have hhead : Differentiable ℂ (fun s => epsFactorIrredR p s a) := by
      cases p with
      | inl dt => exact differentiable_epsFactorIrredR1 dt.1 dt.2 a
      | inr nt => exact differentiable_epsFactorIrredR2 (nt.1 : ℤ) nt.2 a
    have heq : (fun s => epsFactorMultisetR (p ::ₘ m) s a) =
        fun s => epsFactorIrredR p s a * epsFactorMultisetR m s a :=
      funext fun s => epsFactorMultisetR_cons p m s a
    rw [heq]; exact hhead.mul ih

theorem epsFactorMultisetC_ne_zero (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC m s a ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetC_cons]; exact mul_ne_zero (epsFactorIrredC_ne_zero p.1 p.2 s a) ih

theorem epsFactorMultisetR_ne_zero (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR m s a ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetR_cons]; refine mul_ne_zero ?_ ih
    cases p with
    | inl dt => exact epsFactorIrredR1_ne_zero dt.1 dt.2 s a
    | inr nt => exact epsFactorIrredR2_ne_zero (nt.1 : ℤ) nt.2 s a

theorem norm_epsFactorMultisetC_half (m : Multiset IrredParamC)
    (hu : ∀ p ∈ m, p.2.re = 0) (a : ℂˣ) : ‖epsFactorMultisetC m (1 / 2) a‖ = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetC_cons, norm_mul,
      norm_epsFactorIrredC_half p.1 (hu p (Multiset.mem_cons_self _ _)) a,
      ih fun q hq => hu q (Multiset.mem_cons_of_mem hq), mul_one]

theorem norm_epsFactorMultisetR_half (m : Multiset IrredParamR)
    (hu : ∀ p ∈ m, p.paramT.re = 0) (a : ℝˣ) : ‖epsFactorMultisetR m (1 / 2) a‖ = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetR_cons, norm_mul,
      ih fun q hq => hu q (Multiset.mem_cons_of_mem hq), mul_one]
    have hp := hu p (Multiset.mem_cons_self _ _)
    cases p with
    | inl dt => exact norm_epsFactorIrredR1_half dt.1 hp a
    | inr nt => exact norm_epsFactorIrredR2_half (nt.1 : ℤ) hp a

-- Norm-twist shift (Tate 1979, §3.4.3)
theorem LFactorMultisetC_twist (m : Multiset IrredParamC) (s s₀ : ℂ) :
    LFactorMultisetC (m.map (twistParamC s₀)) s = LFactorMultisetC m (s + s₀) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, LFactorMultisetC_cons, ih, twistParamC, LFactorIrredC]
    congr 2; ring

theorem epsFactorMultisetC_twist (m : Multiset IrredParamC) (s s₀ : ℂ) (a : ℂˣ) :
    epsFactorMultisetC (m.map (twistParamC s₀)) s a = epsFactorMultisetC m (s + s₀) a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetC_cons, ih, twistParamC, epsFactorIrredC]
    congr 3; ring

theorem LFactorMultisetR_twist (m : Multiset IrredParamR) (s s₀ : ℂ) :
    LFactorMultisetR (m.map (twistParamR s₀)) s = LFactorMultisetR m (s + s₀) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, LFactorMultisetR_cons, ih]
    congr 1; cases p <;> simp [twistParamR, LFactorIrredR, LFactorIrredR1, LFactorIrredR2] <;> ring_nf

theorem epsFactorMultisetR_twist (m : Multiset IrredParamR) (s s₀ : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (m.map (twistParamR s₀)) s a = epsFactorMultisetR m (s + s₀) a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetR_cons, ih]
    congr 1
    cases p with
    | inl dt =>
      simp only [twistParamR, epsFactorIrredR, epsFactorIrredR1]
      congr 3; ring
    | inr nt =>
      simp only [twistParamR, epsFactorIrredR, epsFactorIrredR2]
      congr 3; ring

-- Additive-character scaling (Tate 1979, §3.4.5)
theorem epsFactorMultisetC_scale (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC m s a =
      detMultisetC m a * (((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (s - 1 / 2)) ^ m.card *
        epsFactorMultisetC m s 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetC_cons, detMultisetC_cons, epsFactorMultisetC_cons,
      Multiset.card_cons, pow_succ, epsFactorIrredC_scale p.1 p.2 s a, ih]
    ring

theorem epsFactorMultisetR_scale (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR m s a =
      detMultisetR m a *
        (((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2)) ^ (m.map IrredParamR.weight).sum *
        epsFactorMultisetR m s 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetR_cons, detMultisetR_cons, epsFactorMultisetR_cons,
      Multiset.map_cons, Multiset.sum_cons, pow_add, ih]
    cases p with
    | inl dt =>
      simp only [epsFactorIrredR, IrredParamR.weight, pow_one, epsFactorIrredR1_scale dt.1 dt.2 s a]
      ring
    | inr nt =>
      have hsq : ((|(a : ℝ)| : ℝ) : ℂ) ^ (2 * (s - 1 / 2)) =
          (((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2)) ^ 2 := by
        rw [sq, ← Complex.cpow_add _ _ (by exact_mod_cast abs_ne_zero.mpr a.ne_zero)]
        congr 1; ring
      simp only [epsFactorIrredR, IrredParamR.weight, epsFactorIrredR2_scale nt.1 nt.2 s a, hsq]
      ring

-- Duality identities (Tate 1979, §3.4.4)
theorem epsFactorMultisetC_mul_dual_neg (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC m s a * epsFactorMultisetC (m.map dualParamC) (1 - s) (-a) = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetC_cons, dualParamC]
    calc epsFactorIrredC p.1 p.2 s a * epsFactorMultisetC m s a *
            (epsFactorIrredC (-p.1) (-p.2) (1 - s) (-a) * epsFactorMultisetC (m.map dualParamC) (1 - s) (-a))
        = (epsFactorIrredC p.1 p.2 s a * epsFactorIrredC (-p.1) (-p.2) (1 - s) (-a)) *
            (epsFactorMultisetC m s a * epsFactorMultisetC (m.map dualParamC) (1 - s) (-a)) := by ring
      _ = 1 := by rw [epsFactorIrredC_mul_dual_neg, ih, one_mul]

theorem epsFactorMultisetC_mul_dual (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC m s a * epsFactorMultisetC (m.map dualParamC) (1 - s) a =
      detMultisetC m (-1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetC_cons, detMultisetC_cons, dualParamC]
    calc epsFactorIrredC p.1 p.2 s a * epsFactorMultisetC m s a *
            (epsFactorIrredC (-p.1) (-p.2) (1 - s) a * epsFactorMultisetC (m.map dualParamC) (1 - s) a)
        = (epsFactorIrredC p.1 p.2 s a * epsFactorIrredC (-p.1) (-p.2) (1 - s) a) *
            (epsFactorMultisetC m s a * epsFactorMultisetC (m.map dualParamC) (1 - s) a) := by ring
      _ = detIrredC p (-1) * detMultisetC m (-1) := by rw [epsFactorIrredC_mul_dual, ih]

theorem epsFactorMultisetR_mul_dual_neg (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR m s a * epsFactorMultisetR (m.map dualParamR) (1 - s) (-a) = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetR_cons]
    have hhead : epsFactorIrredR p s a * epsFactorIrredR (dualParamR p) (1 - s) (-a) = 1 := by
      cases p with
      | inl dt => exact epsFactorIrredR1_mul_dual_neg dt.1 dt.2 s a
      | inr nt => exact epsFactorIrredR2_mul_dual_neg (nt.1 : ℤ) nt.2 s a
    calc epsFactorIrredR p s a * epsFactorMultisetR m s a *
            (epsFactorIrredR (dualParamR p) (1 - s) (-a) * epsFactorMultisetR (m.map dualParamR) (1 - s) (-a))
        = (epsFactorIrredR p s a * epsFactorIrredR (dualParamR p) (1 - s) (-a)) *
            (epsFactorMultisetR m s a * epsFactorMultisetR (m.map dualParamR) (1 - s) (-a)) := by ring
      _ = 1 := by rw [hhead, ih, one_mul]

theorem epsFactorMultisetR_mul_dual (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR m s a * epsFactorMultisetR (m.map dualParamR) (1 - s) a =
      detMultisetR m (-1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetR_cons, detMultisetR_cons]
    have hhead : epsFactorIrredR p s a * epsFactorIrredR (dualParamR p) (1 - s) a =
        detIrredR p (-1) := by
      cases p with
      | inl dt => exact epsFactorIrredR1_mul_dual dt.1 dt.2 s a
      | inr nt => exact epsFactorIrredR2_mul_dual nt.1 nt.2 s a
    calc epsFactorIrredR p s a * epsFactorMultisetR m s a *
            (epsFactorIrredR (dualParamR p) (1 - s) a * epsFactorMultisetR (m.map dualParamR) (1 - s) a)
        = (epsFactorIrredR p s a * epsFactorIrredR (dualParamR p) (1 - s) a) *
            (epsFactorMultisetR m s a * epsFactorMultisetR (m.map dualParamR) (1 - s) a) := by ring
      _ = detIrredR p (-1) * detMultisetR m (-1) := by rw [hhead, ih]

theorem gammaFactorMultisetC_mul_dual_neg (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ)
    (h1 : LFactorMultisetC m s ≠ 0) (h2 : LFactorMultisetC (m.map dualParamC) (1 - s) ≠ 0) :
    gammaFactorMultisetC m s a * gammaFactorMultisetC (m.map dualParamC) (1 - s) (-a) = 1 := by
  have hd : (m.map dualParamC).map dualParamC = m := by
    simp [Multiset.map_map, Function.comp_def, dualParamC]
  rw [gammaFactorMultisetC, gammaFactorMultisetC, hd, show 1 - (1 - s) = s by ring]
  have he := epsFactorMultisetC_mul_dual_neg m s a
  field_simp [h1, h2]
  exact he

theorem gammaFactorMultisetR_mul_dual_neg (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ)
    (h1 : LFactorMultisetR m s ≠ 0) (h2 : LFactorMultisetR (m.map dualParamR) (1 - s) ≠ 0) :
    gammaFactorMultisetR m s a * gammaFactorMultisetR (m.map dualParamR) (1 - s) (-a) = 1 := by
  have hd : (m.map dualParamR).map dualParamR = m := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id m]
    congr 1; funext p; cases p <;> simp [dualParamR]
  rw [gammaFactorMultisetR, gammaFactorMultisetR, hd, show 1 - (1 - s) = s by ring]
  have he := epsFactorMultisetR_mul_dual_neg m s a
  field_simp [h1, h2]
  exact he

-- Induction and restriction compatibility on multisets (Tate 1979, §§3.3–3.4)
theorem LFactorMultisetR_indMultiset (m : Multiset IrredParamC) (s : ℂ) :
    LFactorMultisetR (indMultiset m) s = LFactorMultisetC m s := by
  induction m using Multiset.induction_on with
  | empty => simp [indMultiset]
  | cons p m ih =>
    have hcons : indMultiset (p ::ₘ m) = indParam p + indMultiset m := by simp [indMultiset]
    rw [hcons, LFactorMultisetR_add, LFactorMultisetC_cons, ih]
    congr 1
    by_cases h0 : p.1 = 0
    · rw [indParam, dite_eq_left h0, Multiset.insert_eq_cons, LFactorMultisetR_cons,
        LFactorMultisetR_singleton]
      simp only [LFactorIrredR, h0]
      exact LFactorIrredR1_pair_eq_LFactorIrredC p.2 s
    · rw [indParam, dite_eq_right h0, LFactorMultisetR_singleton]
      simp [LFactorIrredR, LFactorIrredR2, LFactorIrredC]

theorem epsFactorMultisetR_indMultiset (m : Multiset IrredParamC) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (indMultiset m) s a =
      langlandsLambda a ^ m.card *
        epsFactorMultisetC m s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
  induction m using Multiset.induction_on with
  | empty => simp [indMultiset]
  | cons p m ih =>
    have hcons : indMultiset (p ::ₘ m) = indParam p + indMultiset m := by simp [indMultiset]
    rw [hcons, epsFactorMultisetR_add, epsFactorMultisetC_cons, Multiset.card_cons, pow_succ', ih]
    have hhead : epsFactorMultisetR (indParam p) s a =
        langlandsLambda a * epsFactorIrredC p.1 p.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
      by_cases h0 : p.1 = 0
      · rw [indParam, dite_eq_left h0, Multiset.insert_eq_cons, epsFactorMultisetR_cons,
          epsFactorMultisetR_singleton]
        simp only [epsFactorIrredR, h0]
        exact epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC p.2 s a
      · rw [indParam, dite_eq_right h0, epsFactorMultisetR_singleton]
        simp only [epsFactorIrredR]
        change epsFactorIrredR2 (p.1.natAbs : ℤ) p.2 s a = _
        rw [← epsFactorIrredR2_eq_lambda_mul_epsFactorIrredC (p.1.natAbs : ℤ) p.2 s a]
        have hpar : (((p.1.natAbs : ℤ) : ZMod 2) + 1) = ((p.1 : ZMod 2) + 1) := by
          congr 1
          rcases Int.even_or_odd p.1 with ⟨k, hk⟩ | ⟨k, hk⟩
          · have h1 : (p.1 : ZMod 2) = 0 := by
              rw [hk, show k + k = 2 * k by ring]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
            have h2 : ((p.1.natAbs : ℤ) : ZMod 2) = 0 := by
              have hev : Even p.1.natAbs := ⟨k.natAbs, by omega⟩
              obtain ⟨j, hj⟩ := hev
              rw [hj, show j + j = 2 * j by omega]
              push_cast; simp [show (2 : ZMod 2) = 0 by decide]
            rw [h1, h2]
          · have h1 : (p.1 : ZMod 2) = 1 := by
              rw [hk]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
            have h2 : ((p.1.natAbs : ℤ) : ZMod 2) = 1 := by
              have hod : Odd p.1.natAbs := ⟨p.1.natAbs / 2, by omega⟩
              obtain ⟨j, hj⟩ := hod; rw [hj]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
            rw [h1, h2]
        rw [show epsFactorIrredC (p.1.natAbs : ℤ) p.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
            epsFactorIrredC p.1 p.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) by
          simp only [epsFactorIrredC, complexChar_coe, Int.natAbs_natCast, Units.coe_map,
            MonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
          rw [← signC_eq_div_abs a.ne_zero]
          have hs : signC (a : ℝ) ^ (p.1.natAbs : ℤ) = signC (a : ℝ) ^ p.1 := by
            rw [signC_pow_int_eq_zmod2, signC_pow_int_eq_zmod2]
            have hp0 := congrArg (fun x : ZMod 2 => x - 1) hpar
            simp only [add_sub_cancel_right] at hp0
            rw [hp0]
          rw [hs]]
    rw [hhead]; ring

theorem epsFactorMultisetR_indMultiset_degree_zero (m₁ m₂ : Multiset IrredParamC)
    (hcard : m₁.card = m₂.card) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (indMultiset m₁) s a / epsFactorMultisetR (indMultiset m₂) s a =
      epsFactorMultisetC m₁ s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) /
        epsFactorMultisetC m₂ s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
  rw [epsFactorMultisetR_indMultiset, epsFactorMultisetR_indMultiset, hcard]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (langlandsLambda_ne_zero a))

theorem LFactorMultisetC_resMultiset (m : Multiset IrredParamR) (s : ℂ) :
    LFactorMultisetC (resMultiset m) s =
      LFactorMultisetR m s * LFactorMultisetR (m.map twistSgnParamR) s := by
  induction m using Multiset.induction_on with
  | empty => simp [resMultiset]
  | cons p m ih =>
    have hcons : resMultiset (p ::ₘ m) = resParam p + resMultiset m := by simp [resMultiset]
    rw [hcons, LFactorMultisetC_add, Multiset.map_cons, LFactorMultisetR_cons,
      LFactorMultisetR_cons, ih]
    have hhead : LFactorMultisetC (resParam p) s =
        LFactorIrredR p s * LFactorIrredR (twistSgnParamR p) s := by
      cases p with
      | inl dt =>
        rcases dt with ⟨δ, t⟩
        simp only [resParam, twistSgnParamR, LFactorMultisetC_singleton, LFactorIrredR]
        rcases zmod2_val_cases δ with rfl | rfl
        · simpa [zero_add] using (LFactorIrredR1_pair_eq_LFactorIrredC t s).symm
        · rw [show (1 + 1 : ZMod 2) = 0 by decide, mul_comm]
          exact (LFactorIrredR1_pair_eq_LFactorIrredC t s).symm
      | inr nt =>
        rcases nt with ⟨n, t⟩
        simp [resParam, twistSgnParamR, Multiset.insert_eq_cons, LFactorMultisetC_cons,
          LFactorMultisetC_singleton, LFactorIrredR, LFactorIrredR2, LFactorIrredC, Int.natAbs_neg]
    rw [hhead]; ring

theorem epsFactorMultisetC_resMultiset (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetC (resMultiset m) s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
      (langlandsLambda a)⁻¹ ^ (m.map IrredParamR.weight).sum *
        epsFactorMultisetR m s a * epsFactorMultisetR (m.map twistSgnParamR) s a := by
  induction m using Multiset.induction_on with
  | empty => simp [resMultiset]
  | cons p m ih =>
    have hcons : resMultiset (p ::ₘ m) = resParam p + resMultiset m := by simp [resMultiset]
    rw [hcons, epsFactorMultisetC_add, Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, pow_add, epsFactorMultisetR_cons, epsFactorMultisetR_cons, ih]
    have hhead : epsFactorMultisetC (resParam p) s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
        (langlandsLambda a)⁻¹ ^ p.weight *
          epsFactorIrredR p s a * epsFactorIrredR (twistSgnParamR p) s a := by
      have hlam := langlandsLambda_ne_zero a
      cases p with
      | inl dt =>
        rcases dt with ⟨δ, t⟩
        simp only [resParam, twistSgnParamR, IrredParamR.weight, pow_one,
          epsFactorMultisetC_singleton, epsFactorIrredR]
        have hpair : epsFactorIrredR1 δ t s a * epsFactorIrredR1 (δ + 1) t s a =
            langlandsLambda a * epsFactorIrredC 0 t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
          rcases zmod2_val_cases δ with rfl | rfl
          · simpa [zero_add] using epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC t s a
          · rw [show (1 + 1 : ZMod 2) = 0 by decide, mul_comm]
            exact epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC t s a
        rw [mul_assoc, hpair, inv_mul_cancel_left₀ hlam]
      | inr nt =>
        rcases nt with ⟨n, t⟩
        simp only [resParam, twistSgnParamR, IrredParamR.weight, Multiset.insert_eq_cons,
          epsFactorMultisetC_cons, epsFactorMultisetC_singleton, epsFactorIrredR]
        rw [← epsFactorIrredR2_eq_lambda_mul_epsFactorIrredC (n : ℤ) t s a]
        have hneg : epsFactorIrredC (-(n : ℤ)) t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
            epsFactorIrredC (n : ℤ) t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
          simp only [epsFactorIrredC, complexChar_coe, Int.natAbs_neg, Units.coe_map,
            MonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
          have hdiv : ((a : ℝ) : ℂ) / ((|(a : ℝ)| : ℝ) : ℂ) = signC (a : ℝ) :=
            (signC_eq_div_abs a.ne_zero).symm
          rw [hdiv]
          have hs : signC (a : ℝ) ^ (-(n : ℤ)) = signC (a : ℝ) ^ (n : ℤ) := by
            rw [zpow_neg, show (signC (a : ℝ) ^ (n : ℤ))⁻¹ = signC (a : ℝ) ^ (n : ℤ) by
              have hsq : signC (a : ℝ) ^ (n : ℤ) * signC (a : ℝ) ^ (n : ℤ) = 1 := by
                rw [← zpow_add₀ (by by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]),
                  show (n : ℤ) + n = 2 * n by ring, zpow_mul]; simp [signC_sq]
              exact inv_eq_of_mul_eq_one_left hsq]
          rw [hs]
        rw [hneg]
        field_simp [hlam]
    rw [hhead]; ring

/-! ### Representation-level local factors and functorial bridge (Tate 1979, §§3.2–3.4; Deligne 1979, §5.3) -/

/-- Sign twist of a `W_ℝ`-representation by `sgn ∘ rec_ℝ`. -/
noncomputable def sgnTwistR {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ RealWeil V) : Representation ℂ RealWeil V where
  toFun w := signC (recR w : ℝ) • ρ w
  map_one' := by simp [signC]
  map_mul' a b := by
    apply LinearMap.ext; intro v
    change signC (recR (a * b) : ℝ) • ρ (a * b) v =
      signC (recR a : ℝ) • ρ a (signC (recR b : ℝ) • ρ b v)
    rw [map_mul, map_mul, Units.val_mul, signC_mul (recR a).ne_zero (recR b).ne_zero,
      map_smul, smul_smul, Module.End.mul_apply]

noncomputable def sgnTwistR_repR1_equiv (δ : ZMod 2) (t : ℂ) :
    Representation.Equiv (sgnTwistR (repR1 δ t)) (repR1 (δ + 1) t) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun w => by
    apply LinearMap.ext; intro c
    change signC (recR w : ℝ) * ((realChar δ t (recR w) : ℂ) * c) =
      (realChar (δ + 1) t (recR w) : ℂ) * c
    rw [← mul_assoc]; congr 1
    rw [realChar_coe, realChar_coe]
    have hs : signC (recR w : ℝ) ^ (δ + 1).val =
        signC (recR w : ℝ) * signC (recR w : ℝ) ^ δ.val := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) δ with rfl | rfl
      · simp [show (0 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
      · simp [show (1 + 1 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
        simpa [sq] using (signC_sq (recR w : ℝ)).symm
    rw [hs]; ring

noncomputable def sgnTwistR_repR2_equiv (n : ℤ) (t : ℂ) :
    Representation.Equiv (sgnTwistR (repR2 n t)) (repR2 n t) :=
  Representation.Equiv.mk
    { toFun := fun v => ![v 0, -v 1]
      map_add' := fun u v => by
        funext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c v => by funext i; fin_cases i <;> simp
      invFun := fun v => ![v 0, -v 1]
      left_inv := fun v => by funext i; fin_cases i <;> simp
      right_inv := fun v => by funext i; fin_cases i <;> simp }
    (fun w => by
      apply LinearMap.ext; intro v; funext i
      rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · have hs : signC (recR (complexToRealWeil z) : ℝ) = 1 := by
          rw [recR_complexToRealWeil]
          rw [signC, ite_eq_right (not_lt.mpr (Complex.normSq_pos.mpr z.ne_zero).le)]
        fin_cases i
        · change signC (recR (complexToRealWeil z) : ℝ) * (repR2 n t (complexToRealWeil z) v 0) =
            repR2 n t (complexToRealWeil z) ![v 0, -v 1] 0
          rw [hs, one_mul]; simp [repR2_complexToRealWeil]
        · change -(signC (recR (complexToRealWeil z) : ℝ) * (repR2 n t (complexToRealWeil z) v 1)) =
            repR2 n t (complexToRealWeil z) ![v 0, -v 1] 1
          rw [hs, one_mul]; simp [repR2_complexToRealWeil]
      · have hs : signC (recR (weilJ * complexToRealWeil z) : ℝ) = -1 := by
          rw [recR_weilJ_mul]
          rw [signC, ite_eq_left (neg_lt_zero.mpr (Complex.normSq_pos.mpr z.ne_zero))]
        fin_cases i
        · change signC (recR (weilJ * complexToRealWeil z) : ℝ) *
            (repR2 n t (weilJ * complexToRealWeil z) v 0) = _
          rw [hs]; simp [repR2, repR2Map_weilJ_mul]
        · change -(signC (recR (weilJ * complexToRealWeil z) : ℝ) *
            (repR2 n t (weilJ * complexToRealWeil z) v 1)) = _
          rw [hs]; simp [repR2, repR2Map_weilJ_mul])

/-- Unique multiset of irreducible parameters attached to a continuous finite-dimensional
semisimple representation of `W_ℂ` (Knapp 1994, §2). -/
noncomputable def paramOfRepC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) : Multiset IrredParamC :=
  Classical.choose (existsUnique_multiset_complex ρ hcont hss)

/-- Unique multiset of irreducible parameters attached to a continuous finite-dimensional
semisimple representation of `W_ℝ` (Knapp 1994, §§3–4). -/
noncomputable def paramOfRepR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) : Multiset IrredParamR :=
  Classical.choose (existsUnique_multiset_real ρ hcont hss)

lemma paramOfRepC_eq_of_equiv_repOfMultisetC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    {ρ : Representation ℂ ComplexWeil V} (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) {m : Multiset IrredParamC}
    (e : ρ.Equiv (repOfMultisetC m).2) :
    paramOfRepC ρ hcont hss = m :=
  ((Classical.choose_spec (existsUnique_multiset_complex ρ hcont hss)).2 m ⟨e⟩).symm

lemma paramOfRepR_eq_of_equiv_repOfMultisetR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    {ρ : Representation ℂ RealWeil V} (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) {m : Multiset IrredParamR}
    (e : ρ.Equiv (repOfMultisetR m).2) :
    paramOfRepR ρ hcont hss = m :=
  ((Classical.choose_spec (existsUnique_multiset_real ρ hcont hss)).2 m ⟨e⟩).symm

lemma paramOfRepC_equiv_repOfMultisetC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    Nonempty (ρ.Equiv (repOfMultisetC (paramOfRepC ρ hcont hss)).2) :=
  (Classical.choose_spec (existsUnique_multiset_complex ρ hcont hss)).1

lemma paramOfRepR_equiv_repOfMultisetR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    Nonempty (ρ.Equiv (repOfMultisetR (paramOfRepR ρ hcont hss)).2) :=
  (Classical.choose_spec (existsUnique_multiset_real ρ hcont hss)).1

lemma paramOfRepC_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ ComplexWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ ComplexWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) :
    paramOfRepC ρ₁ h₁ hs₁ = paramOfRepC ρ₂ h₂ hs₂ := by
  obtain ⟨e₁⟩ := paramOfRepC_equiv_repOfMultisetC ρ₁ h₁ hs₁
  exact (paramOfRepC_eq_of_equiv_repOfMultisetC h₂ hs₂ (e.symm.trans e₁)).symm

lemma paramOfRepR_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ RealWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ RealWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) :
    paramOfRepR ρ₁ h₁ hs₁ = paramOfRepR ρ₂ h₂ hs₂ := by
  obtain ⟨e₁⟩ := paramOfRepR_equiv_repOfMultisetR ρ₁ h₁ hs₁
  exact (paramOfRepR_eq_of_equiv_repOfMultisetR h₂ hs₂ (e.symm.trans e₁)).symm

/-! #### Internal functoriality helpers for `Representation.prod`, `dual`, `ind`, `repList` -/

private noncomputable def prodEquivCongr {G V₁ V₂ W₁ W₂ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {ρ₁ : Representation ℂ G V₁} {σ₁ : Representation ℂ G W₁}
    {ρ₂ : Representation ℂ G V₂} {σ₂ : Representation ℂ G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    (ρ₁.prod ρ₂).Equiv (σ₁.prod σ₂) :=
  Representation.Equiv.mk (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) fun g => by
    apply LinearMap.ext; rintro ⟨v₁, v₂⟩
    exact Prod.ext (congrArg (fun L => L v₁) (e₁.isIntertwining' g))
      (congrArg (fun L => L v₂) (e₂.isIntertwining' g))

private noncomputable def prodAssocEquiv {G V₁ V₂ V₃ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    (ρ₃ : Representation ℂ G V₃) :
    ((ρ₁.prod ρ₂).prod ρ₃).Equiv (ρ₁.prod (ρ₂.prod ρ₃)) :=
  Representation.Equiv.mk (LinearEquiv.prodAssoc ℂ V₁ V₂ V₃) fun _ => by
    apply LinearMap.ext; rintro ⟨⟨_, _⟩, _⟩; rfl

private noncomputable def prodTrivialZeroLeft {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    ((Representation.trivial ℂ G (Fin 0 → ℂ)).prod ρ).Equiv ρ :=
  Representation.Equiv.mk
    { toFun := fun p => p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => (0, v)
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
    (fun _ => by apply LinearMap.ext; rintro ⟨_, _⟩; rfl)

private noncomputable def repConsC_equiv_prod (n : ℤ) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ ComplexWeil (Fin d → ℂ)) :
    (repConsC n t ρ).Equiv ((repC n t).prod ρ) :=
  Representation.Equiv.mk
    { toFun := fun v => (v ⟨0, by omega⟩, fun j => v ⟨j.val + 1, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p i => if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      left_inv := fun v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun p => Prod.ext
        (by simp)
        (funext fun j => by simp) }
    (fun z => by
      apply LinearMap.ext; intro v
      exact Prod.ext rfl (funext fun j => by simp [repConsC]))

private noncomputable def repConsR1_equiv_prod (δ : ZMod 2) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ)) :
    (repConsR1 δ t ρ).Equiv ((repR1 δ t).prod ρ) :=
  Representation.Equiv.mk
    { toFun := fun v => (v ⟨0, by omega⟩, fun j => v ⟨j.val + 1, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p i => if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      left_inv := fun v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun p => Prod.ext
        (by simp)
        (funext fun j => by simp) }
    (fun w => by
      apply LinearMap.ext; intro v
      exact Prod.ext rfl (funext fun j => by simp [repConsR1]))

private noncomputable def repConsR2_equiv_prod (n : ℕ+) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ)) :
    (repConsR2 n t ρ).Equiv ((repR2 (n : ℤ) t).prod ρ) :=
  Representation.Equiv.mk
    { toFun := fun v => (![v ⟨0, by omega⟩, v ⟨1, by omega⟩], fun j => v ⟨j.val + 2, by omega⟩)
      map_add' := fun u v => Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl
      map_smul' := fun c v => Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl
      invFun := fun p i =>
        if h : i.val < 2 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 2, by omega⟩
      left_inv := fun v => by
        funext i; by_cases h : i.val < 2
        · simp only [h, ↓reduceDIte]
          have h01 : i.val = 0 ∨ i.val = 1 := by omega
          rcases h01 with h0 | h1
          · change (![v ⟨0, by omega⟩, v ⟨1, by omega⟩] : Fin 2 → ℂ) ⟨i.val, h⟩ = v i
            rw [show (⟨i.val, h⟩ : Fin 2) = 0 from Fin.ext h0, Matrix.cons_val_zero]
            exact congrArg v (Fin.ext h0.symm)
          · change (![v ⟨0, by omega⟩, v ⟨1, by omega⟩] : Fin 2 → ℂ) ⟨i.val, h⟩ = v i
            rw [show (⟨i.val, h⟩ : Fin 2) = 1 from Fin.ext h1, Matrix.cons_val_one]
            exact congrArg v (Fin.ext h1.symm)
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun p => Prod.ext
        (funext fun k => by fin_cases k <;> simp)
        (funext fun j => by simp [show ¬(j.val + 2 < 2) by omega]) }
    (fun w => by
      apply LinearMap.ext; intro v
      exact Prod.ext
        (funext fun k => by fin_cases k <;> simp [repConsR2])
        (funext fun j => by simp [repConsR2]))

private noncomputable def repListC_append_equiv (l₁ l₂ : List IrredParamC) :
    (repListC (l₁ ++ l₂)).2.Equiv ((repListC l₁).2.prod (repListC l₂).2) :=
  match l₁ with
  | [] => (prodTrivialZeroLeft (repListC l₂).2).symm
  | (n, t) :: rest =>
    (repConsC_equiv_prod n t (repListC (rest ++ l₂)).2).trans <|
      (prodEquivCongr (Representation.Equiv.refl _) (repListC_append_equiv rest l₂)).trans <|
        (prodAssocEquiv (repC n t) (repListC rest).2 (repListC l₂).2).symm.trans <|
          prodEquivCongr (repConsC_equiv_prod n t (repListC rest).2).symm (Representation.Equiv.refl _)

private noncomputable def repListR_append_equiv (l₁ l₂ : List IrredParamR) :
    (repListR (l₁ ++ l₂)).2.Equiv ((repListR l₁).2.prod (repListR l₂).2) :=
  match l₁ with
  | [] => (prodTrivialZeroLeft (repListR l₂).2).symm
  | Sum.inl (δ, t) :: rest =>
    (repConsR1_equiv_prod δ t (repListR (rest ++ l₂)).2).trans <|
      (prodEquivCongr (Representation.Equiv.refl _) (repListR_append_equiv rest l₂)).trans <|
        (prodAssocEquiv (repR1 δ t) (repListR rest).2 (repListR l₂).2).symm.trans <|
          prodEquivCongr (repConsR1_equiv_prod δ t (repListR rest).2).symm (Representation.Equiv.refl _)
  | Sum.inr (n, t) :: rest =>
    (repConsR2_equiv_prod n t (repListR (rest ++ l₂)).2).trans <|
      (prodEquivCongr (Representation.Equiv.refl _) (repListR_append_equiv rest l₂)).trans <|
        (prodAssocEquiv (repR2 (n : ℤ) t) (repListR rest).2 (repListR l₂).2).symm.trans <|
          prodEquivCongr (repConsR2_equiv_prod n t (repListR rest).2).symm (Representation.Equiv.refl _)

private noncomputable def repOfMultisetC_add_equiv (m₁ m₂ : Multiset IrredParamC) :
    ((repOfMultisetC m₁).2.prod (repOfMultisetC m₂).2).Equiv (repOfMultisetC (m₁ + m₂)).2 :=
  have hperm : (m₁.toList ++ m₂.toList).Perm (m₁ + m₂).toList := by
    rw [← Multiset.coe_eq_coe]
    rw [show Multiset.ofList (m₁.toList ++ m₂.toList) =
      Multiset.ofList m₁.toList + Multiset.ofList m₂.toList from rfl]
    simp only [Multiset.coe_toList]
  (repListC_append_equiv m₁.toList m₂.toList).symm.trans
    (Classical.choice (repListC_perm_equiv hperm))

private noncomputable def repOfMultisetR_add_equiv (m₁ m₂ : Multiset IrredParamR) :
    ((repOfMultisetR m₁).2.prod (repOfMultisetR m₂).2).Equiv (repOfMultisetR (m₁ + m₂)).2 :=
  have hperm : (m₁.toList ++ m₂.toList).Perm (m₁ + m₂).toList := by
    rw [← Multiset.coe_eq_coe]
    rw [show Multiset.ofList (m₁.toList ++ m₂.toList) =
      Multiset.ofList m₁.toList + Multiset.ofList m₂.toList from rfl]
    simp only [Multiset.coe_toList]
  (repListR_append_equiv m₁.toList m₂.toList).symm.trans
    (Classical.choice (repListR_perm_equiv hperm))

private noncomputable def dualEquivCongr {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    ρ.dual.Equiv σ.dual :=
  Representation.Equiv.mk
    { toFun := fun f => f.comp e.toLinearEquiv.symm.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => g.comp e.toLinearEquiv.toLinearMap
      left_inv := fun f => by
        apply LinearMap.ext; intro v
        exact congrArg f (e.toLinearEquiv.symm_apply_apply v)
      right_inv := fun g => by
        apply LinearMap.ext; intro w
        exact congrArg g (e.toLinearEquiv.apply_symm_apply w) }
    (fun g => by
      apply LinearMap.ext; intro f; apply LinearMap.ext; intro w
      change f (ρ g⁻¹ (e.toLinearEquiv.symm w)) = f (e.toLinearEquiv.symm (σ g⁻¹ w))
      congr 1
      have h := congrArg (fun L => L (e.toLinearEquiv.symm w)) (e.isIntertwining' g⁻¹)
      change e.toLinearEquiv (ρ g⁻¹ (e.toLinearEquiv.symm w)) =
        σ g⁻¹ (e.toLinearEquiv (e.toLinearEquiv.symm w)) at h
      rw [e.toLinearEquiv.apply_symm_apply] at h
      apply e.toLinearEquiv.injective
      rw [e.toLinearEquiv.apply_symm_apply]
      exact h)

private noncomputable def dualProdEquiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ G V) (ρ₂ : Representation ℂ G W) :
    (ρ₁.prod ρ₂).dual.Equiv (ρ₁.dual.prod ρ₂.dual) :=
  Representation.Equiv.mk
    { toFun := fun f => (f.comp (LinearMap.inl ℂ V W), f.comp (LinearMap.inr ℂ V W))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => p.1.coprod p.2
      left_inv := fun f => by
        apply LinearMap.ext; rintro ⟨v, w⟩
        change f (v, 0) + f (0, w) = f (v, w)
        rw [← map_add]; congr 1; simp
      right_inv := fun p => Prod.ext
        (by apply LinearMap.ext; intro v; simp)
        (by apply LinearMap.ext; intro w; simp) }
    (fun g => by
      apply LinearMap.ext; intro f
      exact Prod.ext
        (by apply LinearMap.ext; intro v
            change f (ρ₁ g⁻¹ v, ρ₂ g⁻¹ 0) = f (ρ₁ g⁻¹ v, 0)
            rw [map_zero])
        (by apply LinearMap.ext; intro w
            change f (ρ₁ g⁻¹ 0, ρ₂ g⁻¹ w) = f (0, ρ₂ g⁻¹ w)
            rw [map_zero]))

private noncomputable def dualTrivialZeroEquiv {G : Type*} [Group G] :
    (Representation.trivial ℂ G (Fin 0 → ℂ)).dual.Equiv
      (Representation.trivial ℂ G (Fin 0 → ℂ)) :=
  Representation.Equiv.mk
    { toFun := fun _ => 0
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun _ _ => by simp
      invFun := fun _ => 0
      left_inv := fun f => by
        apply LinearMap.ext; intro v
        change (0 : ℂ) = f v
        rw [Subsingleton.elim v 0, map_zero]
      right_inv := fun v => Subsingleton.elim _ _ }
    (fun _ => by apply LinearMap.ext; intro _; exact Subsingleton.elim _ _)

private noncomputable def repListC_dual_equiv (l : List IrredParamC) :
    (repListC l).2.dual.Equiv (repListC (l.map dualParamC)).2 :=
  match l with
  | [] => dualTrivialZeroEquiv
  | (n, t) :: rest =>
    (dualEquivCongr (repConsC_equiv_prod n t (repListC rest).2)).trans <|
      (dualProdEquiv (repC n t) (repListC rest).2).trans <|
        (prodEquivCongr (dual_repC_equiv n t) (repListC_dual_equiv rest)).trans
          (repConsC_equiv_prod (-n) (-t) (repListC (rest.map dualParamC)).2).symm

private noncomputable def repListR_dual_equiv (l : List IrredParamR) :
    (repListR l).2.dual.Equiv (repListR (l.map dualParamR)).2 :=
  match l with
  | [] => dualTrivialZeroEquiv
  | Sum.inl (δ, t) :: rest =>
    (dualEquivCongr (repConsR1_equiv_prod δ t (repListR rest).2)).trans <|
      (dualProdEquiv (repR1 δ t) (repListR rest).2).trans <|
        (prodEquivCongr (dual_repR1_equiv δ t) (repListR_dual_equiv rest)).trans
          (repConsR1_equiv_prod δ (-t) (repListR (rest.map dualParamR)).2).symm
  | Sum.inr (n, t) :: rest =>
    (dualEquivCongr (repConsR2_equiv_prod n t (repListR rest).2)).trans <|
      (dualProdEquiv (repR2 (n : ℤ) t) (repListR rest).2).trans <|
        (prodEquivCongr (dual_repR2_equiv (n : ℤ) t) (repListR_dual_equiv rest)).trans
          (repConsR2_equiv_prod n (-t) (repListR (rest.map dualParamR)).2).symm

private noncomputable def normTwistC_equivCongr {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : ℂ) {ρ : Representation ℂ ComplexWeil V} {σ : Representation ℂ ComplexWeil W}
    (e : ρ.Equiv σ) : (normTwistC s ρ).Equiv (normTwistC s σ) :=
  Representation.Equiv.mk e.toLinearEquiv fun z => by
    apply LinearMap.ext; intro v
    change e.toLinearEquiv (Complex.exp (s * (Real.log (weilNormC z) : ℂ)) • ρ z v) =
      Complex.exp (s * (Real.log (weilNormC z) : ℂ)) • σ z (e.toLinearEquiv v)
    rw [map_smul]
    exact congrArg _ (congrArg (fun L => L v) (e.isIntertwining' z))

private noncomputable def normTwistR_equivCongr {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : ℂ) {ρ : Representation ℂ RealWeil V} {σ : Representation ℂ RealWeil W}
    (e : ρ.Equiv σ) : (normTwistR s ρ).Equiv (normTwistR s σ) :=
  Representation.Equiv.mk e.toLinearEquiv fun w => by
    apply LinearMap.ext; intro v
    change e.toLinearEquiv (Complex.exp (s * (Real.log (weilNormR w) : ℂ)) • ρ w v) =
      Complex.exp (s * (Real.log (weilNormR w) : ℂ)) • σ w (e.toLinearEquiv v)
    rw [map_smul]
    exact congrArg _ (congrArg (fun L => L v) (e.isIntertwining' w))

private noncomputable def normTwistC_prod {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : ℂ) (ρ₁ : Representation ℂ ComplexWeil V) (ρ₂ : Representation ℂ ComplexWeil W) :
    (normTwistC s (ρ₁.prod ρ₂)).Equiv ((normTwistC s ρ₁).prod (normTwistC s ρ₂)) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ (V × W)) fun _ => by
    apply LinearMap.ext; rintro ⟨_, _⟩; rfl

private noncomputable def normTwistR_prod {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : ℂ) (ρ₁ : Representation ℂ RealWeil V) (ρ₂ : Representation ℂ RealWeil W) :
    (normTwistR s (ρ₁.prod ρ₂)).Equiv ((normTwistR s ρ₁).prod (normTwistR s ρ₂)) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ (V × W)) fun _ => by
    apply LinearMap.ext; rintro ⟨_, _⟩; rfl

private noncomputable def sgnTwistR_equivCongr {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ RealWeil V} {σ : Representation ℂ RealWeil W}
    (e : ρ.Equiv σ) : (sgnTwistR ρ).Equiv (sgnTwistR σ) :=
  Representation.Equiv.mk e.toLinearEquiv fun w => by
    apply LinearMap.ext; intro v
    change e.toLinearEquiv (signC (recR w : ℝ) • ρ w v) =
      signC (recR w : ℝ) • σ w (e.toLinearEquiv v)
    rw [map_smul]
    exact congrArg _ (congrArg (fun L => L v) (e.isIntertwining' w))

private noncomputable def sgnTwistR_prod {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ RealWeil V) (ρ₂ : Representation ℂ RealWeil W) :
    (sgnTwistR (ρ₁.prod ρ₂)).Equiv ((sgnTwistR ρ₁).prod (sgnTwistR ρ₂)) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ (V × W)) fun _ => by
    apply LinearMap.ext; rintro ⟨_, _⟩; rfl

private noncomputable def repListC_normTwist_equiv (s : ℂ) (l : List IrredParamC) :
    (normTwistC s (repListC l).2).Equiv (repListC (l.map (twistParamC s))).2 :=
  match l with
  | [] => Representation.Equiv.mk (LinearEquiv.refl ℂ (Fin 0 → ℂ)) fun _ => by
      apply LinearMap.ext; intro v
      exact (Subsingleton.elim (α := Fin 0 → ℂ) _ _)
  | (n, t) :: rest =>
    (normTwistC_equivCongr s (repConsC_equiv_prod n t (repListC rest).2)).trans <|
      (normTwistC_prod s (repC n t) (repListC rest).2).trans <|
        (prodEquivCongr (normTwistC_repC n t s) (repListC_normTwist_equiv s rest)).trans
          (repConsC_equiv_prod n (t + s) (repListC (rest.map (twistParamC s))).2).symm

private noncomputable def repListR_normTwist_equiv (s : ℂ) (l : List IrredParamR) :
    (normTwistR s (repListR l).2).Equiv (repListR (l.map (twistParamR s))).2 :=
  match l with
  | [] => Representation.Equiv.mk (LinearEquiv.refl ℂ (Fin 0 → ℂ)) fun _ => by
      apply LinearMap.ext; intro v
      exact (Subsingleton.elim (α := Fin 0 → ℂ) _ _)
  | Sum.inl (δ, t) :: rest =>
    (normTwistR_equivCongr s (repConsR1_equiv_prod δ t (repListR rest).2)).trans <|
      (normTwistR_prod s (repR1 δ t) (repListR rest).2).trans <|
        (prodEquivCongr (normTwistR_repR1 δ t s) (repListR_normTwist_equiv s rest)).trans
          (repConsR1_equiv_prod δ (t + s) (repListR (rest.map (twistParamR s))).2).symm
  | Sum.inr (n, t) :: rest =>
    (normTwistR_equivCongr s (repConsR2_equiv_prod n t (repListR rest).2)).trans <|
      (normTwistR_prod s (repR2 (n : ℤ) t) (repListR rest).2).trans <|
        (prodEquivCongr (normTwistR_repR2 (n : ℤ) t s) (repListR_normTwist_equiv s rest)).trans
          (repConsR2_equiv_prod n (t + s) (repListR (rest.map (twistParamR s))).2).symm

private noncomputable def repListR_sgnTwist_equiv (l : List IrredParamR) :
    (sgnTwistR (repListR l).2).Equiv (repListR (l.map twistSgnParamR)).2 :=
  match l with
  | [] => Representation.Equiv.mk (LinearEquiv.refl ℂ (Fin 0 → ℂ)) fun _ => by
      apply LinearMap.ext; intro v
      exact (Subsingleton.elim (α := Fin 0 → ℂ) _ _)
  | Sum.inl (δ, t) :: rest =>
    (sgnTwistR_equivCongr (repConsR1_equiv_prod δ t (repListR rest).2)).trans <|
      (sgnTwistR_prod (repR1 δ t) (repListR rest).2).trans <|
        (prodEquivCongr (sgnTwistR_repR1_equiv δ t) (repListR_sgnTwist_equiv rest)).trans
          (repConsR1_equiv_prod (δ + 1) t (repListR (rest.map twistSgnParamR)).2).symm
  | Sum.inr (n, t) :: rest =>
    (sgnTwistR_equivCongr (repConsR2_equiv_prod n t (repListR rest).2)).trans <|
      (sgnTwistR_prod (repR2 (n : ℤ) t) (repListR rest).2).trans <|
        (prodEquivCongr (sgnTwistR_repR2_equiv (n : ℤ) t) (repListR_sgnTwist_equiv rest)).trans
          (repConsR2_equiv_prod n t (repListR (rest.map twistSgnParamR)).2).symm

private def compEquivCongr {G H V W : Type*} [Monoid G] [Monoid H] (φ : G →* H)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ H V} {σ : Representation ℂ H W} (e : ρ.Equiv σ) :
    Representation.Equiv (ρ.comp φ) (σ.comp φ) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => e.isIntertwining' (φ g)

private def resParamList : IrredParamR → List IrredParamC
  | Sum.inl (_, t) => [(0, t)]
  | Sum.inr (n, t) => [((n : ℤ), t), (-(n : ℤ), t)]

private lemma coe_resParamList (p : IrredParamR) :
    Multiset.ofList (resParamList p) = resParam p := by
  cases p <;> rfl

private noncomputable def repListR_res_equiv (l : List IrredParamR) :
    Representation.Equiv ((repListR l).2.comp complexToRealWeil) (repListC (l.flatMap resParamList)).2 :=
  match l with
  | [] =>
      Representation.Equiv.mk (LinearEquiv.refl ℂ (Fin 0 → ℂ)) fun _ => by
        apply LinearMap.ext; intro v
        exact (Subsingleton.elim (α := Fin 0 → ℂ) _ _)
  | Sum.inl (δ, t) :: rest =>
    (compEquivCongr complexToRealWeil (repConsR1_equiv_prod δ t (repListR rest).2)).trans <|
      (prodEquivCongr (restrict_repR1_equiv δ t) (repListR_res_equiv rest)).trans
        (repConsC_equiv_prod 0 t (repListC (rest.flatMap resParamList)).2).symm
  | Sum.inr (n, t) :: rest =>
    (compEquivCongr complexToRealWeil (repConsR2_equiv_prod n t (repListR rest).2)).trans <|
      (prodEquivCongr (restrict_repR2_equiv (n : ℤ) t) (repListR_res_equiv rest)).trans <|
        (prodAssocEquiv (repC (n : ℤ) t) (repC (-(n : ℤ)) t)
          (repListC (rest.flatMap resParamList)).2).trans <|
          (prodEquivCongr (Representation.Equiv.refl _)
            (repConsC_equiv_prod (-(n : ℤ)) t (repListC (rest.flatMap resParamList)).2).symm).trans
            (repConsC_equiv_prod (n : ℤ) t
              (repConsC (-(n : ℤ)) t (repListC (rest.flatMap resParamList)).2)).symm

private noncomputable def indEquivCongr {G H V W : Type*} [Group G] [Group H] (φ : G →* H)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    (Representation.ind φ ρ).Equiv (Representation.ind φ σ) :=
  let toMap : Representation.IndV φ ρ →ₗ[ℂ] Representation.IndV φ σ :=
    Representation.Coinvariants.map _ _
      ⟨e.toLinearEquiv.toLinearMap.lTensor _, fun g => by
        apply TensorProduct.ext'; intro a v
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul,
          Representation.tprod_apply, TensorProduct.map_tmul,
          MonoidHom.comp_apply]
        congr 1; exact congrArg (fun L => L v) (e.isIntertwining' g)⟩
  let invMap : Representation.IndV φ σ →ₗ[ℂ] Representation.IndV φ ρ :=
    Representation.Coinvariants.map _ _
      ⟨e.toLinearEquiv.symm.toLinearMap.lTensor _, fun g => by
        apply TensorProduct.ext'; intro a w
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul,
          Representation.tprod_apply, TensorProduct.map_tmul,
          MonoidHom.comp_apply]
        congr 1
        have hi := congrArg (fun L => L (e.toLinearEquiv.symm w)) (e.isIntertwining' g)
        change e.toLinearEquiv (ρ g (e.toLinearEquiv.symm w)) =
          σ g (e.toLinearEquiv (e.toLinearEquiv.symm w)) at hi
        rw [e.toLinearEquiv.apply_symm_apply] at hi
        apply e.toLinearEquiv.injective
        change e.toLinearEquiv (e.toLinearEquiv.symm (σ g w)) =
          e.toLinearEquiv (ρ g (e.toLinearEquiv.symm w))
        rw [e.toLinearEquiv.apply_symm_apply]
        exact hi.symm⟩
  Representation.Equiv.mk
    { toFun := toMap
      map_add' := toMap.map_add
      map_smul' := toMap.map_smul
      invFun := invMap
      left_inv := fun x => by
        have hcomp : invMap.comp toMap = LinearMap.id := by
          apply Representation.IndV.hom_ext; intro h; apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearMap.id_apply, toMap, invMap,
            Representation.IndV.mk, Representation.Coinvariants.map_mk,
            Representation.IntertwiningMap.coe_mk, TensorProduct.mk_apply,
            LinearMap.lTensor_tmul]
          congr 2; exact e.toLinearEquiv.symm_apply_apply v
        exact congrArg (fun L => L x) hcomp
      right_inv := fun y => by
        have hcomp : toMap.comp invMap = LinearMap.id := by
          apply Representation.IndV.hom_ext; intro h; apply LinearMap.ext; intro w
          simp only [LinearMap.comp_apply, LinearMap.id_apply, toMap, invMap,
            Representation.IndV.mk, Representation.Coinvariants.map_mk,
            Representation.IntertwiningMap.coe_mk, TensorProduct.mk_apply,
            LinearMap.lTensor_tmul]
          congr 2; exact e.toLinearEquiv.apply_symm_apply w
        exact congrArg (fun L => L y) hcomp }
    (fun h => by
      apply Representation.IndV.hom_ext; intro h₁; apply LinearMap.ext; intro v
      simp [toMap])

private noncomputable def indProdEquiv {G H V W : Type*} [Group G] [Group H] (φ : G →* H)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ G V) (ρ₂ : Representation ℂ G W) :
    (Representation.ind φ (ρ₁.prod ρ₂)).Equiv
      ((Representation.ind φ ρ₁).prod (Representation.ind φ ρ₂)) :=
  let toL : Representation.IndV φ (ρ₁.prod ρ₂) →ₗ[ℂ] Representation.IndV φ ρ₁ :=
    Representation.Coinvariants.map _ _
      ⟨(LinearMap.fst ℂ V W).lTensor _, fun g => by
        apply TensorProduct.ext; apply MonoidAlgebra.lhom_ext'; intro h
        apply LinearMap.ext_ring; apply LinearMap.ext; rintro ⟨v, w⟩; rfl⟩
  let toR : Representation.IndV φ (ρ₁.prod ρ₂) →ₗ[ℂ] Representation.IndV φ ρ₂ :=
    Representation.Coinvariants.map _ _
      ⟨(LinearMap.snd ℂ V W).lTensor _, fun g => by
        apply TensorProduct.ext; apply MonoidAlgebra.lhom_ext'; intro h
        apply LinearMap.ext_ring; apply LinearMap.ext; rintro ⟨v, w⟩; rfl⟩
  let invL : Representation.IndV φ ρ₁ →ₗ[ℂ] Representation.IndV φ (ρ₁.prod ρ₂) :=
    Representation.Coinvariants.map _ _
      ⟨(LinearMap.inl ℂ V W).lTensor _, fun g => by
        apply TensorProduct.ext; apply MonoidAlgebra.lhom_ext'; intro h
        apply LinearMap.ext_ring; apply LinearMap.ext; intro v
        simp [Representation.tprod_apply]⟩
  let invR : Representation.IndV φ ρ₂ →ₗ[ℂ] Representation.IndV φ (ρ₁.prod ρ₂) :=
    Representation.Coinvariants.map _ _
      ⟨(LinearMap.inr ℂ V W).lTensor _, fun g => by
        apply TensorProduct.ext; apply MonoidAlgebra.lhom_ext'; intro h
        apply LinearMap.ext_ring; apply LinearMap.ext; intro w
        simp [Representation.tprod_apply]⟩
  let toProd : Representation.IndV φ (ρ₁.prod ρ₂) →ₗ[ℂ]
      Representation.IndV φ ρ₁ × Representation.IndV φ ρ₂ := toL.prod toR
  let invCoprod : Representation.IndV φ ρ₁ × Representation.IndV φ ρ₂ →ₗ[ℂ]
      Representation.IndV φ (ρ₁.prod ρ₂) := invL.coprod invR
  Representation.Equiv.mk
    { toLinearMap := toProd
      invFun := invCoprod
      left_inv := fun x => by
        have hcomp : invCoprod.comp toProd = LinearMap.id := by
          apply Representation.IndV.hom_ext; intro h; apply LinearMap.ext; rintro ⟨v, w⟩
          change invL (Representation.IndV.mk φ ρ₁ h v) + invR (Representation.IndV.mk φ ρ₂ h w) =
            Representation.IndV.mk φ (ρ₁.prod ρ₂) h (v, w)
          simp only [invL, invR, Representation.IndV.mk, LinearMap.comp_apply,
            Representation.Coinvariants.map_mk, Representation.IntertwiningMap.coe_mk,
            TensorProduct.mk_apply, LinearMap.lTensor_tmul,
            LinearMap.inl_apply, LinearMap.inr_apply,
            ← map_add, ← TensorProduct.tmul_add]
          simp
        exact congrArg (fun L => L x) hcomp
      right_inv := fun p => by
        rcases p with ⟨x, y⟩
        refine Prod.ext ?_ ?_
        · change toL (invL x + invR y) = x
          rw [map_add]
          have h1 : toL.comp invL = LinearMap.id := by
            apply Representation.IndV.hom_ext; intro h; apply LinearMap.ext; intro v
            simp [toL, invL]
          have h2 : toL.comp invR = 0 := by
            apply Representation.IndV.hom_ext; intro h; apply LinearMap.ext; intro w
            simp [toL, invR]
          change (toL.comp invL) x + (toL.comp invR) y = x
          rw [h1, h2]; simp
        · change toR (invL x + invR y) = y
          rw [map_add]
          have h1 : toR.comp invL = 0 := by
            apply Representation.IndV.hom_ext; intro h; apply LinearMap.ext; intro v
            simp [toR, invL]
          have h2 : toR.comp invR = LinearMap.id := by
            apply Representation.IndV.hom_ext; intro h; apply LinearMap.ext; intro w
            simp [toR, invR]
          change (toR.comp invL) x + (toR.comp invR) y = y
          rw [h1, h2]; simp }
    (fun h => by
      apply Representation.IndV.hom_ext; intro h₁; apply LinearMap.ext; rintro ⟨v, w⟩
      simp [toProd, toL, toR])

private noncomputable def indTrivialZeroEquiv :
    (Representation.ind complexToRealWeil (Representation.trivial ℂ ComplexWeil (Fin 0 → ℂ))).Equiv
      (Representation.trivial ℂ RealWeil (Fin 0 → ℂ)) :=
  Representation.Equiv.mk
    { toFun := fun _ => 0
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun _ _ => by simp
      invFun := fun _ => 0
      left_inv := fun x => by
        have hz : (LinearMap.id : Representation.IndV complexToRealWeil
            (Representation.trivial ℂ ComplexWeil (Fin 0 → ℂ)) →ₗ[ℂ] _) = 0 := by
          apply Representation.IndV.hom_ext; intro h; apply LinearMap.ext; intro v
          change Representation.IndV.mk complexToRealWeil
            (Representation.trivial ℂ ComplexWeil (Fin 0 → ℂ)) h v = 0
          rw [Subsingleton.elim v 0, map_zero]
        exact (congrArg (fun L => L x) hz).symm
      right_inv := fun v => Subsingleton.elim _ _ }
    (fun _ => by apply LinearMap.ext; intro _; exact Subsingleton.elim _ _)

private def indParamList (p : IrredParamC) : List IrredParamR :=
  if h : p.1 = 0 then [Sum.inl (0, p.2), Sum.inl (1, p.2)]
  else [Sum.inr (⟨p.1.natAbs, Int.natAbs_pos.mpr h⟩, p.2)]

private lemma coe_indParamList (p : IrredParamC) :
    Multiset.ofList (indParamList p) = indParam p := by
  by_cases h : p.1 = 0 <;> simp [indParamList, indParam, h]; rfl

private noncomputable def repListC_ind_equiv (l : List IrredParamC) :
    (Representation.ind complexToRealWeil (repListC l).2).Equiv
      (repListR (l.flatMap indParamList)).2 :=
  match l with
  | [] => indTrivialZeroEquiv
  | (n, t) :: rest =>
    (indEquivCongr complexToRealWeil (repConsC_equiv_prod n t (repListC rest).2)).trans <|
      (indProdEquiv complexToRealWeil (repC n t) (repListC rest).2).trans <|
        if h : n = 0 then
          by
            subst h
            change ((Representation.ind complexToRealWeil (repC 0 t)).prod
              (Representation.ind complexToRealWeil (repListC rest).2)).Equiv
              (repConsR1 0 t (repConsR1 1 t (repListR (rest.flatMap indParamList)).2))
            exact (prodEquivCongr (ind_repC_zero_equiv t) (repListC_ind_equiv rest)).trans <|
              (prodAssocEquiv (repR1 0 t) (repR1 1 t)
                (repListR (rest.flatMap indParamList)).2).trans <|
                (prodEquivCongr (Representation.Equiv.refl _)
                  (repConsR1_equiv_prod 1 t (repListR (rest.flatMap indParamList)).2).symm).trans
                  (repConsR1_equiv_prod 0 t
                    (repConsR1 1 t (repListR (rest.flatMap indParamList)).2)).symm
        else
          by
            have hflat : ((n, t) :: rest).flatMap indParamList =
                Sum.inr (⟨n.natAbs, Int.natAbs_pos.mpr h⟩, t) :: rest.flatMap indParamList := by
              simp [indParamList, h]
            rw [hflat]
            exact (prodEquivCongr (ind_repC_equiv_repR2_abs n t) (repListC_ind_equiv rest)).trans
              (repConsR2_equiv_prod ⟨n.natAbs, Int.natAbs_pos.mpr h⟩ t
                (repListR (rest.flatMap indParamList)).2).symm

private lemma det_repEquiv {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) (g : G) :
    LinearMap.det (ρ g) = LinearMap.det (σ g) := by
  have h : σ g = e.toLinearEquiv.conj (ρ g) := by
    apply LinearMap.ext; intro w
    have hi := congrArg (fun L => L (e.toLinearEquiv.symm w)) (e.isIntertwining' g)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hi
    change σ g w = e.toLinearEquiv (ρ g (e.toLinearEquiv.symm w))
    change e.toLinearEquiv (ρ g (e.toLinearEquiv.symm w)) =
      σ g (e.toLinearEquiv (e.toLinearEquiv.symm w)) at hi
    rw [e.toLinearEquiv.apply_symm_apply] at hi
    exact hi.symm
  rw [h]
  change LinearMap.det (ρ g) =
    LinearMap.det (e.toLinearEquiv.toLinearMap ∘ₗ ρ g ∘ₗ e.toLinearEquiv.symm.toLinearMap)
  exact (LinearMap.det_conj (ρ g) e.toLinearEquiv).symm

private lemma det_repListC (l : List IrredParamC) (z : ComplexWeil) :
    LinearMap.det ((repListC l).2 z) = detMultisetC (Multiset.ofList l) z := by
  induction l with
  | nil =>
    change LinearMap.det (LinearMap.id : (Fin 0 → ℂ) →ₗ[ℂ] (Fin 0 → ℂ)) = 1
    exact LinearMap.det_id
  | cons p rest ih =>
    rcases p with ⟨n, t⟩
    change LinearMap.det ((repConsC n t (repListC rest).2) z) = _
    rw [det_repEquiv (repConsC_equiv_prod n t (repListC rest).2) z]
    change LinearMap.det ((repC n t z).prodMap ((repListC rest).2 z)) = _
    rw [LinearMap.det_prodMap, ih]
    have h1 : LinearMap.det (repC n t z) = (complexChar n t z : ℂ) := by
      have heq : repC n t z = LinearMap.lsmul ℂ ℂ (complexChar n t z : ℂ) := rfl
      rw [heq]; simp
    rw [h1]; simp [detMultisetC, detIrredC]

private lemma det_repListR (l : List IrredParamR) (w : RealWeil) :
    LinearMap.det ((repListR l).2 w) = detMultisetR (Multiset.ofList l) (recR w) := by
  induction l with
  | nil =>
    change LinearMap.det (LinearMap.id : (Fin 0 → ℂ) →ₗ[ℂ] (Fin 0 → ℂ)) = 1
    exact LinearMap.det_id
  | cons p rest ih =>
    cases p with
    | inl dt =>
      rcases dt with ⟨δ, t⟩
      change LinearMap.det ((repConsR1 δ t (repListR rest).2) w) = _
      rw [det_repEquiv (repConsR1_equiv_prod δ t (repListR rest).2) w]
      change LinearMap.det ((repR1 δ t w).prodMap ((repListR rest).2 w)) = _
      rw [LinearMap.det_prodMap, ih]
      have h1 : LinearMap.det (repR1 δ t w) = (realChar δ t (recR w) : ℂ) := by
        have heq : repR1 δ t w = LinearMap.lsmul ℂ ℂ (realChar δ t (recR w) : ℂ) := rfl
        rw [heq]; simp
      rw [h1]
      simp only [detMultisetR, detIrredR, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]
    | inr nt =>
      rcases nt with ⟨n, t⟩
      change LinearMap.det ((repConsR2 n t (repListR rest).2) w) = _
      rw [det_repEquiv (repConsR2_equiv_prod n t (repListR rest).2) w]
      change LinearMap.det ((repR2 (n : ℤ) t w).prodMap ((repListR rest).2 w)) = _
      rw [LinearMap.det_prodMap, ih, det_repR2]
      simp only [detMultisetR, detIrredR, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]
      norm_cast

lemma isContinuousRep_normTwistC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [ContinuousSMul ℂ V]
    {ρ : Representation ℂ ComplexWeil V} (h : IsContinuousRep ρ) (s : ℂ) :
    IsContinuousRep (normTwistC s ρ) := fun v => by
  have hw : Continuous weilNormC := by
    have : weilNormC = fun z : ComplexWeil => ‖(z : ℂ)‖ ^ 2 := by
      funext z; exact Complex.normSq_eq_norm_sq (z : ℂ)
    rw [this]
    exact (continuous_norm.comp Units.continuous_val).pow 2
  have hc : Continuous fun z : ComplexWeil =>
      Complex.exp (s * (Real.log (weilNormC z) : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (hw.log fun z => (Complex.normSq_pos.mpr z.ne_zero).ne')))
  exact hc.smul (h v)

lemma isContinuousRep_normTwistR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [ContinuousSMul ℂ V]
    {ρ : Representation ℂ RealWeil V} (h : IsContinuousRep ρ) (s : ℂ) :
    IsContinuousRep (normTwistR s ρ) := fun v => by
  have hw : Continuous weilNormR := continuous_abs.comp (Units.continuous_val.comp continuous_recR)
  have hc : Continuous fun w : RealWeil =>
      Complex.exp (s * (Real.log (weilNormR w) : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (hw.log fun w => abs_ne_zero.mpr (recR w).ne_zero)))
  exact hc.smul (h v)

lemma isContinuousRep_sgnTwistR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [ContinuousSMul ℂ V]
    {ρ : Representation ℂ RealWeil V} (h : IsContinuousRep ρ) :
    IsContinuousRep (sgnTwistR ρ) := fun v =>
  (continuous_signC_units.comp continuous_recR).smul (h v)

lemma isContinuousRep_res {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {ρ : Representation ℂ RealWeil V} (h : IsContinuousRep ρ) :
    IsContinuousRep (ρ.comp complexToRealWeil) := fun v =>
  (h v).comp continuous_complexToRealWeil

/-! #### Functorial bridge theorems for `paramOfRepC` and `paramOfRepR` -/

theorem card_paramOfRepC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    (paramOfRepC ρ hcont hss).card = Module.finrank ℂ V := by
  obtain ⟨e⟩ := paramOfRepC_equiv_repOfMultisetC ρ hcont hss
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  simp [repOfMultisetC, repListC_fst]

theorem weight_sum_paramOfRepR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    ((paramOfRepR ρ hcont hss).map IrredParamR.weight).sum = Module.finrank ℂ V := by
  obtain ⟨e⟩ := paramOfRepR_equiv_repOfMultisetR ρ hcont hss
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  simp only [repOfMultisetR, repListR_fst, weightListR]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]

theorem paramOfRepC_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    (ρ₁ : Representation ℂ ComplexWeil V) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ ComplexWeil W) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (hss : (ρ₁.prod ρ₂).IsSemisimpleRepresentation) :
    paramOfRepC (ρ₁.prod ρ₂) (h₁.prod h₂) hss =
      paramOfRepC ρ₁ h₁ hs₁ + paramOfRepC ρ₂ h₂ hs₂ := by
  obtain ⟨e₁⟩ := paramOfRepC_equiv_repOfMultisetC ρ₁ h₁ hs₁
  obtain ⟨e₂⟩ := paramOfRepC_equiv_repOfMultisetC ρ₂ h₂ hs₂
  exact paramOfRepC_eq_of_equiv_repOfMultisetC (h₁.prod h₂) hss
    ((prodEquivCongr e₁ e₂).trans (repOfMultisetC_add_equiv _ _))

theorem paramOfRepR_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    (ρ₁ : Representation ℂ RealWeil V) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ RealWeil W) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (hss : (ρ₁.prod ρ₂).IsSemisimpleRepresentation) :
    paramOfRepR (ρ₁.prod ρ₂) (h₁.prod h₂) hss =
      paramOfRepR ρ₁ h₁ hs₁ + paramOfRepR ρ₂ h₂ hs₂ := by
  obtain ⟨e₁⟩ := paramOfRepR_equiv_repOfMultisetR ρ₁ h₁ hs₁
  obtain ⟨e₂⟩ := paramOfRepR_equiv_repOfMultisetR ρ₂ h₂ hs₂
  exact paramOfRepR_eq_of_equiv_repOfMultisetR (h₁.prod h₂) hss
    ((prodEquivCongr e₁ e₂).trans (repOfMultisetR_add_equiv _ _))

theorem paramOfRepC_normTwistC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (s₀ : ℂ) (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hsst : (normTwistC s₀ ρ).IsSemisimpleRepresentation) :
    paramOfRepC (normTwistC s₀ ρ) (isContinuousRep_normTwistC hcont s₀) hsst =
      (paramOfRepC ρ hcont hss).map (twistParamC s₀) := by
  set m := paramOfRepC ρ hcont hss
  obtain ⟨e⟩ := paramOfRepC_equiv_repOfMultisetC ρ hcont hss
  have hperm : (m.toList.map (twistParamC s₀)).Perm (m.map (twistParamC s₀)).toList := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList]
  obtain ⟨ep⟩ := repListC_perm_equiv hperm
  exact paramOfRepC_eq_of_equiv_repOfMultisetC _ hsst
    ((normTwistC_equivCongr s₀ e).trans ((repListC_normTwist_equiv s₀ m.toList).trans ep))

theorem paramOfRepR_normTwistR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (s₀ : ℂ) (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hsst : (normTwistR s₀ ρ).IsSemisimpleRepresentation) :
    paramOfRepR (normTwistR s₀ ρ) (isContinuousRep_normTwistR hcont s₀) hsst =
      (paramOfRepR ρ hcont hss).map (twistParamR s₀) := by
  set m := paramOfRepR ρ hcont hss
  obtain ⟨e⟩ := paramOfRepR_equiv_repOfMultisetR ρ hcont hss
  have hperm : (m.toList.map (twistParamR s₀)).Perm (m.map (twistParamR s₀)).toList := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList]
  obtain ⟨ep⟩ := repListR_perm_equiv hperm
  exact paramOfRepR_eq_of_equiv_repOfMultisetR _ hsst
    ((normTwistR_equivCongr s₀ e).trans ((repListR_normTwist_equiv s₀ m.toList).trans ep))

theorem paramOfRepR_sgnTwistR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hsst : (sgnTwistR ρ).IsSemisimpleRepresentation) :
    paramOfRepR (sgnTwistR ρ) (isContinuousRep_sgnTwistR hcont) hsst =
      (paramOfRepR ρ hcont hss).map twistSgnParamR := by
  set m := paramOfRepR ρ hcont hss
  obtain ⟨e⟩ := paramOfRepR_equiv_repOfMultisetR ρ hcont hss
  have hperm : (m.toList.map twistSgnParamR).Perm (m.map twistSgnParamR).toList := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList]
  obtain ⟨ep⟩ := repListR_perm_equiv hperm
  exact paramOfRepR_eq_of_equiv_repOfMultisetR _ hsst
    ((sgnTwistR_equivCongr e).trans ((repListR_sgnTwist_equiv m.toList).trans ep))

theorem paramOfRepC_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [TopologicalSpace (Module.Dual ℂ V)] [IsTopologicalAddGroup (Module.Dual ℂ V)]
    [ContinuousSMul ℂ (Module.Dual ℂ V)] [T2Space (Module.Dual ℂ V)]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hdcont : IsContinuousRep ρ.dual) (hdss : ρ.dual.IsSemisimpleRepresentation) :
    paramOfRepC ρ.dual hdcont hdss = (paramOfRepC ρ hcont hss).map dualParamC := by
  set m := paramOfRepC ρ hcont hss
  obtain ⟨e⟩ := paramOfRepC_equiv_repOfMultisetC ρ hcont hss
  have hperm : (m.toList.map dualParamC).Perm (m.map dualParamC).toList := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList]
  obtain ⟨ep⟩ := repListC_perm_equiv hperm
  exact paramOfRepC_eq_of_equiv_repOfMultisetC hdcont hdss
    ((dualEquivCongr e).trans ((repListC_dual_equiv m.toList).trans ep))

theorem paramOfRepR_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [TopologicalSpace (Module.Dual ℂ V)] [IsTopologicalAddGroup (Module.Dual ℂ V)]
    [ContinuousSMul ℂ (Module.Dual ℂ V)] [T2Space (Module.Dual ℂ V)]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hdcont : IsContinuousRep ρ.dual) (hdss : ρ.dual.IsSemisimpleRepresentation) :
    paramOfRepR ρ.dual hdcont hdss = (paramOfRepR ρ hcont hss).map dualParamR := by
  set m := paramOfRepR ρ hcont hss
  obtain ⟨e⟩ := paramOfRepR_equiv_repOfMultisetR ρ hcont hss
  have hperm : (m.toList.map dualParamR).Perm (m.map dualParamR).toList := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList]
  obtain ⟨ep⟩ := repListR_perm_equiv hperm
  exact paramOfRepR_eq_of_equiv_repOfMultisetR hdcont hdss
    ((dualEquivCongr e).trans ((repListR_dual_equiv m.toList).trans ep))

theorem paramOfRepC_res {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hrss : Representation.IsSemisimpleRepresentation (ρ.comp complexToRealWeil)) :
    paramOfRepC (ρ.comp complexToRealWeil) (isContinuousRep_res hcont) hrss =
      resMultiset (paramOfRepR ρ hcont hss) := by
  set m := paramOfRepR ρ hcont hss
  obtain ⟨e⟩ := paramOfRepR_equiv_repOfMultisetR ρ hcont hss
  have hperm : (m.toList.flatMap resParamList).Perm (resMultiset m).toList := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, resMultiset]
    calc Multiset.ofList (m.toList.flatMap resParamList)
        = (Multiset.ofList m.toList).bind (fun p => Multiset.ofList (resParamList p)) := by
            rw [← Multiset.coe_bind]
      _ = m.bind resParam := by
            rw [Multiset.coe_toList]
            congr 1; funext p; exact coe_resParamList p
  obtain ⟨ep⟩ := repListC_perm_equiv hperm
  exact paramOfRepC_eq_of_equiv_repOfMultisetC _ hrss
    ((compEquivCongr complexToRealWeil e).trans ((repListR_res_equiv m.toList).trans ep))

theorem paramOfRepR_ind {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    [TopologicalSpace (Representation.IndV complexToRealWeil ρ)]
    [IsTopologicalAddGroup (Representation.IndV complexToRealWeil ρ)]
    [ContinuousSMul ℂ (Representation.IndV complexToRealWeil ρ)]
    [FiniteDimensional ℂ (Representation.IndV complexToRealWeil ρ)]
    [T2Space (Representation.IndV complexToRealWeil ρ)]
    (hicont : IsContinuousRep (Representation.ind complexToRealWeil ρ))
    (hiss : (Representation.ind complexToRealWeil ρ).IsSemisimpleRepresentation) :
    paramOfRepR (Representation.ind complexToRealWeil ρ) hicont hiss =
      indMultiset (paramOfRepC ρ hcont hss) := by
  set m := paramOfRepC ρ hcont hss
  obtain ⟨e⟩ := paramOfRepC_equiv_repOfMultisetC ρ hcont hss
  have hperm : (m.toList.flatMap indParamList).Perm (indMultiset m).toList := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, indMultiset]
    calc Multiset.ofList (m.toList.flatMap indParamList)
        = (Multiset.ofList m.toList).bind (fun p => Multiset.ofList (indParamList p)) := by
            rw [← Multiset.coe_bind]
      _ = m.bind indParam := by
            rw [Multiset.coe_toList]
            congr 1; funext p; exact coe_indParamList p
  obtain ⟨ep⟩ := repListR_perm_equiv hperm
  exact paramOfRepR_eq_of_equiv_repOfMultisetR hicont hiss
    ((indEquivCongr complexToRealWeil e).trans ((repListC_ind_equiv m.toList).trans ep))

theorem detMultisetC_paramOfRepC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (z : ComplexWeil) :
    detMultisetC (paramOfRepC ρ hcont hss) z = LinearMap.det (ρ z) := by
  obtain ⟨e⟩ := paramOfRepC_equiv_repOfMultisetC ρ hcont hss
  rw [det_repEquiv e z, repOfMultisetC, det_repListC, Multiset.coe_toList]

theorem detMultisetR_paramOfRepR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (w : RealWeil) :
    detMultisetR (paramOfRepR ρ hcont hss) (recR w) = LinearMap.det (ρ w) := by
  obtain ⟨e⟩ := paramOfRepR_equiv_repOfMultisetR ρ hcont hss
  rw [det_repEquiv e w, repOfMultisetR, det_repListR, Multiset.coe_toList]

/-- Local `L`-factor of a continuous finite-dimensional semisimple representation of `W_ℂ`. -/
noncomputable def LFactorC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) : ℂ :=
  LFactorMultisetC (paramOfRepC ρ hcont hss) s

/-- Local `ε`-factor of a continuous finite-dimensional semisimple representation of `W_ℂ`. -/
noncomputable def epsFactorC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℂˣ) : ℂ :=
  epsFactorMultisetC (paramOfRepC ρ hcont hss) s a

/-- Local `γ`-factor of a continuous finite-dimensional semisimple representation of `W_ℂ`.

Note: defined via pointwise division of totalized Gamma values; see `gammaFactorMultisetC`
for behavior at removable singularities. -/
noncomputable def gammaFactorC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℂˣ) : ℂ :=
  gammaFactorMultisetC (paramOfRepC ρ hcont hss) s a

/-- Local `L`-factor of a continuous finite-dimensional semisimple representation of `W_ℝ`. -/
noncomputable def LFactorR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) : ℂ :=
  LFactorMultisetR (paramOfRepR ρ hcont hss) s

/-- Local `ε`-factor of a continuous finite-dimensional semisimple representation of `W_ℝ`. -/
noncomputable def epsFactorR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℝˣ) : ℂ :=
  epsFactorMultisetR (paramOfRepR ρ hcont hss) s a

/-- Local `γ`-factor of a continuous finite-dimensional semisimple representation of `W_ℝ`.

Note: defined via pointwise division of totalized Gamma values; see `gammaFactorMultisetR`
for behavior at removable singularities. -/
noncomputable def gammaFactorR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℝˣ) : ℂ :=
  gammaFactorMultisetR (paramOfRepR ρ hcont hss) s a

-- Isomorphism invariance (Tate 1979, §3.4)
theorem LFactorC_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ ComplexWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ ComplexWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) :
    LFactorC ρ₁ h₁ hs₁ s = LFactorC ρ₂ h₂ hs₂ s := by
  rw [LFactorC, LFactorC, paramOfRepC_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem epsFactorC_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ ComplexWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ ComplexWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) (a : ℂˣ) :
    epsFactorC ρ₁ h₁ hs₁ s a = epsFactorC ρ₂ h₂ hs₂ s a := by
  rw [epsFactorC, epsFactorC, paramOfRepC_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem gammaFactorC_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ ComplexWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ ComplexWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) (a : ℂˣ) :
    gammaFactorC ρ₁ h₁ hs₁ s a = gammaFactorC ρ₂ h₂ hs₂ s a := by
  rw [gammaFactorC, gammaFactorC, paramOfRepC_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem LFactorR_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ RealWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ RealWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) :
    LFactorR ρ₁ h₁ hs₁ s = LFactorR ρ₂ h₂ hs₂ s := by
  rw [LFactorR, LFactorR, paramOfRepR_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem epsFactorR_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ RealWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ RealWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) (a : ℝˣ) :
    epsFactorR ρ₁ h₁ hs₁ s a = epsFactorR ρ₂ h₂ hs₂ s a := by
  rw [epsFactorR, epsFactorR, paramOfRepR_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem gammaFactorR_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ RealWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ RealWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) (a : ℝˣ) :
    gammaFactorR ρ₁ h₁ hs₁ s a = gammaFactorR ρ₂ h₂ hs₂ s a := by
  rw [gammaFactorR, gammaFactorR, paramOfRepR_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

/-! #### Representation-level local-factor laws (Tate 1979, §§3.2–3.4; Deligne 1979, §5.3) -/

theorem LFactorC_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    (ρ₁ : Representation ℂ ComplexWeil V) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ ComplexWeil W) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (hss : (ρ₁.prod ρ₂).IsSemisimpleRepresentation) (s : ℂ) :
    LFactorC (ρ₁.prod ρ₂) (h₁.prod h₂) hss s = LFactorC ρ₁ h₁ hs₁ s * LFactorC ρ₂ h₂ hs₂ s := by
  simp only [LFactorC, paramOfRepC_prod ρ₁ h₁ hs₁ ρ₂ h₂ hs₂ hss, LFactorMultisetC_add]

theorem epsFactorC_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    (ρ₁ : Representation ℂ ComplexWeil V) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ ComplexWeil W) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (hss : (ρ₁.prod ρ₂).IsSemisimpleRepresentation) (s : ℂ) (a : ℂˣ) :
    epsFactorC (ρ₁.prod ρ₂) (h₁.prod h₂) hss s a =
      epsFactorC ρ₁ h₁ hs₁ s a * epsFactorC ρ₂ h₂ hs₂ s a := by
  simp only [epsFactorC, paramOfRepC_prod ρ₁ h₁ hs₁ ρ₂ h₂ hs₂ hss, epsFactorMultisetC_add]

theorem gammaFactorC_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    (ρ₁ : Representation ℂ ComplexWeil V) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ ComplexWeil W) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (hss : (ρ₁.prod ρ₂).IsSemisimpleRepresentation) (s : ℂ) (a : ℂˣ) :
    gammaFactorC (ρ₁.prod ρ₂) (h₁.prod h₂) hss s a =
      gammaFactorC ρ₁ h₁ hs₁ s a * gammaFactorC ρ₂ h₂ hs₂ s a := by
  simp only [gammaFactorC, paramOfRepC_prod ρ₁ h₁ hs₁ ρ₂ h₂ hs₂ hss, gammaFactorMultisetC_add]

theorem LFactorR_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    (ρ₁ : Representation ℂ RealWeil V) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ RealWeil W) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (hss : (ρ₁.prod ρ₂).IsSemisimpleRepresentation) (s : ℂ) :
    LFactorR (ρ₁.prod ρ₂) (h₁.prod h₂) hss s = LFactorR ρ₁ h₁ hs₁ s * LFactorR ρ₂ h₂ hs₂ s := by
  simp only [LFactorR, paramOfRepR_prod ρ₁ h₁ hs₁ ρ₂ h₂ hs₂ hss, LFactorMultisetR_add]

theorem epsFactorR_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    (ρ₁ : Representation ℂ RealWeil V) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ RealWeil W) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (hss : (ρ₁.prod ρ₂).IsSemisimpleRepresentation) (s : ℂ) (a : ℝˣ) :
    epsFactorR (ρ₁.prod ρ₂) (h₁.prod h₂) hss s a =
      epsFactorR ρ₁ h₁ hs₁ s a * epsFactorR ρ₂ h₂ hs₂ s a := by
  simp only [epsFactorR, paramOfRepR_prod ρ₁ h₁ hs₁ ρ₂ h₂ hs₂ hss, epsFactorMultisetR_add]

theorem gammaFactorR_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    (ρ₁ : Representation ℂ RealWeil V) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ RealWeil W) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (hss : (ρ₁.prod ρ₂).IsSemisimpleRepresentation) (s : ℂ) (a : ℝˣ) :
    gammaFactorR (ρ₁.prod ρ₂) (h₁.prod h₂) hss s a =
      gammaFactorR ρ₁ h₁ hs₁ s a * gammaFactorR ρ₂ h₂ hs₂ s a := by
  simp only [gammaFactorR, paramOfRepR_prod ρ₁ h₁ hs₁ ρ₂ h₂ hs₂ hss, gammaFactorMultisetR_add]

theorem LFactorC_normTwistC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (s s₀ : ℂ) (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (hsst : (normTwistC s₀ ρ).IsSemisimpleRepresentation) :
    LFactorC (normTwistC s₀ ρ) (isContinuousRep_normTwistC hcont s₀) hsst s =
      LFactorC ρ hcont hss (s + s₀) := by
  rw [LFactorC, LFactorC, paramOfRepC_normTwistC s₀ ρ hcont hss hsst, LFactorMultisetC_twist]

theorem epsFactorC_normTwistC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (s s₀ : ℂ) (a : ℂˣ) (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (hsst : (normTwistC s₀ ρ).IsSemisimpleRepresentation) :
    epsFactorC (normTwistC s₀ ρ) (isContinuousRep_normTwistC hcont s₀) hsst s a =
      epsFactorC ρ hcont hss (s + s₀) a := by
  rw [epsFactorC, epsFactorC, paramOfRepC_normTwistC s₀ ρ hcont hss hsst, epsFactorMultisetC_twist]

theorem LFactorR_normTwistR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (s s₀ : ℂ) (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (hsst : (normTwistR s₀ ρ).IsSemisimpleRepresentation) :
    LFactorR (normTwistR s₀ ρ) (isContinuousRep_normTwistR hcont s₀) hsst s =
      LFactorR ρ hcont hss (s + s₀) := by
  rw [LFactorR, LFactorR, paramOfRepR_normTwistR s₀ ρ hcont hss hsst, LFactorMultisetR_twist]

theorem epsFactorR_normTwistR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (s s₀ : ℂ) (a : ℝˣ) (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (hsst : (normTwistR s₀ ρ).IsSemisimpleRepresentation) :
    epsFactorR (normTwistR s₀ ρ) (isContinuousRep_normTwistR hcont s₀) hsst s a =
      epsFactorR ρ hcont hss (s + s₀) a := by
  rw [epsFactorR, epsFactorR, paramOfRepR_normTwistR s₀ ρ hcont hss hsst, epsFactorMultisetR_twist]

theorem epsFactorC_scale {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℂˣ) :
    epsFactorC ρ hcont hss s a =
      LinearMap.det (ρ a) *
        (((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (s - 1 / 2)) ^ Module.finrank ℂ V *
        epsFactorC ρ hcont hss s 1 := by
  rw [epsFactorC, epsFactorC, epsFactorMultisetC_scale,
    detMultisetC_paramOfRepC, card_paramOfRepC]

theorem epsFactorR_scale {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℝˣ) (w : RealWeil) (hw : recR w = a) :
    epsFactorR ρ hcont hss s a =
      LinearMap.det (ρ w) *
        (((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2)) ^ Module.finrank ℂ V *
        epsFactorR ρ hcont hss s 1 := by
  rw [epsFactorR, epsFactorR, epsFactorMultisetR_scale, ← hw,
    detMultisetR_paramOfRepR, weight_sum_paramOfRepR]

theorem epsFactorC_mul_dual_neg {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [TopologicalSpace (Module.Dual ℂ V)] [IsTopologicalAddGroup (Module.Dual ℂ V)]
    [ContinuousSMul ℂ (Module.Dual ℂ V)] [T2Space (Module.Dual ℂ V)]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hdcont : IsContinuousRep ρ.dual) (hdss : ρ.dual.IsSemisimpleRepresentation)
    (s : ℂ) (a : ℂˣ) :
    epsFactorC ρ hcont hss s a * epsFactorC ρ.dual hdcont hdss (1 - s) (-a) = 1 := by
  rw [epsFactorC, epsFactorC, paramOfRepC_dual ρ hcont hss hdcont hdss]
  exact epsFactorMultisetC_mul_dual_neg _ s a

theorem epsFactorC_mul_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [TopologicalSpace (Module.Dual ℂ V)] [IsTopologicalAddGroup (Module.Dual ℂ V)]
    [ContinuousSMul ℂ (Module.Dual ℂ V)] [T2Space (Module.Dual ℂ V)]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hdcont : IsContinuousRep ρ.dual) (hdss : ρ.dual.IsSemisimpleRepresentation)
    (s : ℂ) (a : ℂˣ) :
    epsFactorC ρ hcont hss s a * epsFactorC ρ.dual hdcont hdss (1 - s) a =
      LinearMap.det (ρ (-1)) := by
  rw [epsFactorC, epsFactorC, paramOfRepC_dual ρ hcont hss hdcont hdss,
    epsFactorMultisetC_mul_dual, detMultisetC_paramOfRepC]

theorem gammaFactorC_mul_dual_neg {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [TopologicalSpace (Module.Dual ℂ V)] [IsTopologicalAddGroup (Module.Dual ℂ V)]
    [ContinuousSMul ℂ (Module.Dual ℂ V)] [T2Space (Module.Dual ℂ V)]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hdcont : IsContinuousRep ρ.dual) (hdss : ρ.dual.IsSemisimpleRepresentation)
    (s : ℂ) (a : ℂˣ)
    (h1 : LFactorC ρ hcont hss s ≠ 0) (h2 : LFactorC ρ.dual hdcont hdss (1 - s) ≠ 0) :
    gammaFactorC ρ hcont hss s a * gammaFactorC ρ.dual hdcont hdss (1 - s) (-a) = 1 := by
  rw [gammaFactorC, gammaFactorC, paramOfRepC_dual ρ hcont hss hdcont hdss]
  exact gammaFactorMultisetC_mul_dual_neg _ s a h1
    (by rwa [LFactorC, paramOfRepC_dual ρ hcont hss hdcont hdss] at h2)

theorem epsFactorR_mul_dual_neg {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [TopologicalSpace (Module.Dual ℂ V)] [IsTopologicalAddGroup (Module.Dual ℂ V)]
    [ContinuousSMul ℂ (Module.Dual ℂ V)] [T2Space (Module.Dual ℂ V)]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hdcont : IsContinuousRep ρ.dual) (hdss : ρ.dual.IsSemisimpleRepresentation)
    (s : ℂ) (a : ℝˣ) :
    epsFactorR ρ hcont hss s a * epsFactorR ρ.dual hdcont hdss (1 - s) (-a) = 1 := by
  rw [epsFactorR, epsFactorR, paramOfRepR_dual ρ hcont hss hdcont hdss]
  exact epsFactorMultisetR_mul_dual_neg _ s a

theorem epsFactorR_mul_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [TopologicalSpace (Module.Dual ℂ V)] [IsTopologicalAddGroup (Module.Dual ℂ V)]
    [ContinuousSMul ℂ (Module.Dual ℂ V)] [T2Space (Module.Dual ℂ V)]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hdcont : IsContinuousRep ρ.dual) (hdss : ρ.dual.IsSemisimpleRepresentation)
    (s : ℂ) (a : ℝˣ) (w : RealWeil) (hw : recR w = -1) :
    epsFactorR ρ hcont hss s a * epsFactorR ρ.dual hdcont hdss (1 - s) a =
      LinearMap.det (ρ w) := by
  rw [epsFactorR, epsFactorR, paramOfRepR_dual ρ hcont hss hdcont hdss,
    epsFactorMultisetR_mul_dual, ← hw, detMultisetR_paramOfRepR]

theorem gammaFactorR_mul_dual_neg {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [TopologicalSpace (Module.Dual ℂ V)] [IsTopologicalAddGroup (Module.Dual ℂ V)]
    [ContinuousSMul ℂ (Module.Dual ℂ V)] [T2Space (Module.Dual ℂ V)]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hdcont : IsContinuousRep ρ.dual) (hdss : ρ.dual.IsSemisimpleRepresentation)
    (s : ℂ) (a : ℝˣ)
    (h1 : LFactorR ρ hcont hss s ≠ 0) (h2 : LFactorR ρ.dual hdcont hdss (1 - s) ≠ 0) :
    gammaFactorR ρ hcont hss s a * gammaFactorR ρ.dual hdcont hdss (1 - s) (-a) = 1 := by
  rw [gammaFactorR, gammaFactorR, paramOfRepR_dual ρ hcont hss hdcont hdss]
  exact gammaFactorMultisetR_mul_dual_neg _ s a h1
    (by rwa [LFactorR, paramOfRepR_dual ρ hcont hss hdcont hdss] at h2)

theorem LFactorR_ind {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    [TopologicalSpace (Representation.IndV complexToRealWeil ρ)]
    [IsTopologicalAddGroup (Representation.IndV complexToRealWeil ρ)]
    [ContinuousSMul ℂ (Representation.IndV complexToRealWeil ρ)]
    [FiniteDimensional ℂ (Representation.IndV complexToRealWeil ρ)]
    [T2Space (Representation.IndV complexToRealWeil ρ)]
    (hicont : IsContinuousRep (Representation.ind complexToRealWeil ρ))
    (hiss : (Representation.ind complexToRealWeil ρ).IsSemisimpleRepresentation)
    (s : ℂ) :
    LFactorR (Representation.ind complexToRealWeil ρ) hicont hiss s =
      LFactorC ρ hcont hss s := by
  rw [LFactorR, LFactorC, paramOfRepR_ind ρ hcont hss hicont hiss, LFactorMultisetR_indMultiset]

theorem epsFactorR_ind {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    [TopologicalSpace (Representation.IndV complexToRealWeil ρ)]
    [IsTopologicalAddGroup (Representation.IndV complexToRealWeil ρ)]
    [ContinuousSMul ℂ (Representation.IndV complexToRealWeil ρ)]
    [FiniteDimensional ℂ (Representation.IndV complexToRealWeil ρ)]
    [T2Space (Representation.IndV complexToRealWeil ρ)]
    (hicont : IsContinuousRep (Representation.ind complexToRealWeil ρ))
    (hiss : (Representation.ind complexToRealWeil ρ).IsSemisimpleRepresentation)
    (s : ℂ) (a : ℝˣ) :
    epsFactorR (Representation.ind complexToRealWeil ρ) hicont hiss s a =
      langlandsLambda a ^ Module.finrank ℂ V *
        epsFactorC ρ hcont hss s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
  rw [epsFactorR, epsFactorC, paramOfRepR_ind ρ hcont hss hicont hiss,
    epsFactorMultisetR_indMultiset, card_paramOfRepC]

theorem epsFactorR_ind_degree_zero {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [TopologicalSpace V₁] [IsTopologicalAddGroup V₁] [ContinuousSMul ℂ V₁]
    [FiniteDimensional ℂ V₁] [T2Space V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [TopologicalSpace V₂] [IsTopologicalAddGroup V₂] [ContinuousSMul ℂ V₂]
    [FiniteDimensional ℂ V₂] [T2Space V₂]
    (ρ₁ : Representation ℂ ComplexWeil V₁) (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    (ρ₂ : Representation ℂ ComplexWeil V₂) (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    [TopologicalSpace (Representation.IndV complexToRealWeil ρ₁)]
    [IsTopologicalAddGroup (Representation.IndV complexToRealWeil ρ₁)]
    [ContinuousSMul ℂ (Representation.IndV complexToRealWeil ρ₁)]
    [FiniteDimensional ℂ (Representation.IndV complexToRealWeil ρ₁)]
    [T2Space (Representation.IndV complexToRealWeil ρ₁)]
    [TopologicalSpace (Representation.IndV complexToRealWeil ρ₂)]
    [IsTopologicalAddGroup (Representation.IndV complexToRealWeil ρ₂)]
    [ContinuousSMul ℂ (Representation.IndV complexToRealWeil ρ₂)]
    [FiniteDimensional ℂ (Representation.IndV complexToRealWeil ρ₂)]
    [T2Space (Representation.IndV complexToRealWeil ρ₂)]
    (hi₁ : IsContinuousRep (Representation.ind complexToRealWeil ρ₁))
    (his₁ : (Representation.ind complexToRealWeil ρ₁).IsSemisimpleRepresentation)
    (hi₂ : IsContinuousRep (Representation.ind complexToRealWeil ρ₂))
    (his₂ : (Representation.ind complexToRealWeil ρ₂).IsSemisimpleRepresentation)
    (hdim : Module.finrank ℂ V₁ = Module.finrank ℂ V₂) (s : ℂ) (a : ℝˣ) :
    epsFactorR (Representation.ind complexToRealWeil ρ₁) hi₁ his₁ s a /
        epsFactorR (Representation.ind complexToRealWeil ρ₂) hi₂ his₂ s a =
      epsFactorC ρ₁ h₁ hs₁ s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) /
        epsFactorC ρ₂ h₂ hs₂ s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
  rw [epsFactorR_ind ρ₁ h₁ hs₁ hi₁ his₁, epsFactorR_ind ρ₂ h₂ hs₂ hi₂ his₂, hdim]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (langlandsLambda_ne_zero a))

theorem LFactorC_res {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hrss : Representation.IsSemisimpleRepresentation (ρ.comp complexToRealWeil))
    (hsgn : (sgnTwistR ρ).IsSemisimpleRepresentation) (s : ℂ) :
    LFactorC (ρ.comp complexToRealWeil) (isContinuousRep_res hcont) hrss s =
      LFactorR ρ hcont hss s * LFactorR (sgnTwistR ρ) (isContinuousRep_sgnTwistR hcont) hsgn s := by
  rw [LFactorC, LFactorR, LFactorR, paramOfRepC_res ρ hcont hss hrss,
    paramOfRepR_sgnTwistR ρ hcont hss hsgn, LFactorMultisetC_resMultiset]

theorem epsFactorC_res {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation)
    (hrss : Representation.IsSemisimpleRepresentation (ρ.comp complexToRealWeil))
    (hsgn : (sgnTwistR ρ).IsSemisimpleRepresentation) (s : ℂ) (a : ℝˣ) :
    epsFactorC (ρ.comp complexToRealWeil) (isContinuousRep_res hcont) hrss s
        (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
      (langlandsLambda a)⁻¹ ^ Module.finrank ℂ V *
        epsFactorR ρ hcont hss s a *
        epsFactorR (sgnTwistR ρ) (isContinuousRep_sgnTwistR hcont) hsgn s a := by
  rw [epsFactorC, epsFactorR, epsFactorR, paramOfRepC_res ρ hcont hss hrss,
    paramOfRepR_sgnTwistR ρ hcont hss hsgn, epsFactorMultisetC_resMultiset,
    weight_sum_paramOfRepR]

/-! ### Uniqueness of `(L, ε)` on semisimple representations (Deligne 1979, §5.3; Tate 1979, §3.4) -/

/-- Any pair `(L', ε')` of isomorphism-invariant assignments on `SemisimpleRepC` and
`SemisimpleRepR` that is multiplicative on direct sums (`Representation.prod`), satisfies
`L'(Ind ρ) = L'(ρ)` and degree-0 inductivity for `ε'` (with Mathlib's `Representation.ind`),
takes value `1` on the zero representation, and agrees with `(L, ε)` on all 1-dimensional
quasicharacters `repC n t` and `repR1 δ t` coincides identically with `(LFactorC/R, epsFactorC/R)`. -/
theorem localFactors_unique
    (L'C : ∀ {d : ℕ}, SemisimpleRepC d → ℂ → ℂ)
    (L'R : ∀ {d : ℕ}, SemisimpleRepR d → ℂ → ℂ)
    (eps'C : ∀ {d : ℕ}, SemisimpleRepC d → ℂ → ℂˣ → ℂ)
    (eps'R : ∀ {d : ℕ}, SemisimpleRepR d → ℂ → ℝˣ → ℂ)
    (hLC_inv : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepC d), Nonempty (ρ₁.1.Equiv ρ₂.1) → ∀ s, L'C ρ₁ s = L'C ρ₂ s)
    (hLR_inv : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepR d), Nonempty (ρ₁.1.Equiv ρ₂.1) → ∀ s, L'R ρ₁ s = L'R ρ₂ s)
    (hEC_inv : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepC d), Nonempty (ρ₁.1.Equiv ρ₂.1) → ∀ s a, eps'C ρ₁ s a = eps'C ρ₂ s a)
    (hER_inv : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepR d), Nonempty (ρ₁.1.Equiv ρ₂.1) → ∀ s a, eps'R ρ₁ s a = eps'R ρ₂ s a)
    (hLC_zero : ∀ (ρ : SemisimpleRepC 0) s, L'C ρ s = 1)
    (hLR_zero : ∀ (ρ : SemisimpleRepR 0) s, L'R ρ s = 1)
    (hEC_zero : ∀ (ρ : SemisimpleRepC 0) s a, eps'C ρ s a = 1)
    (hER_zero : ∀ (ρ : SemisimpleRepR 0) s a, eps'R ρ s a = 1)
    (hLC_prod : ∀ {d₁ d₂ : ℕ} (ρ₁ : SemisimpleRepC d₁) (ρ₂ : SemisimpleRepC d₂)
      (ρ : SemisimpleRepC (d₁ + d₂)), Nonempty (ρ.1.Equiv (ρ₁.1.prod ρ₂.1)) →
      ∀ s, L'C ρ s = L'C ρ₁ s * L'C ρ₂ s)
    (hLR_prod : ∀ {d₁ d₂ : ℕ} (ρ₁ : SemisimpleRepR d₁) (ρ₂ : SemisimpleRepR d₂)
      (ρ : SemisimpleRepR (d₁ + d₂)), Nonempty (ρ.1.Equiv (ρ₁.1.prod ρ₂.1)) →
      ∀ s, L'R ρ s = L'R ρ₁ s * L'R ρ₂ s)
    (hEC_prod : ∀ {d₁ d₂ : ℕ} (ρ₁ : SemisimpleRepC d₁) (ρ₂ : SemisimpleRepC d₂)
      (ρ : SemisimpleRepC (d₁ + d₂)), Nonempty (ρ.1.Equiv (ρ₁.1.prod ρ₂.1)) →
      ∀ s a, eps'C ρ s a = eps'C ρ₁ s a * eps'C ρ₂ s a)
    (hER_prod : ∀ {d₁ d₂ : ℕ} (ρ₁ : SemisimpleRepR d₁) (ρ₂ : SemisimpleRepR d₂)
      (ρ : SemisimpleRepR (d₁ + d₂)), Nonempty (ρ.1.Equiv (ρ₁.1.prod ρ₂.1)) →
      ∀ s a, eps'R ρ s a = eps'R ρ₁ s a * eps'R ρ₂ s a)
    (hL_ind : ∀ {d : ℕ} (ρ : SemisimpleRepC d) (ρind : SemisimpleRepR (2 * d)),
      Nonempty (ρind.1.Equiv (Representation.ind complexToRealWeil ρ.1)) →
      ∀ s, L'R ρind s = L'C ρ s)
    (hE_ind0 : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepC d)
      (ρind₁ ρind₂ : SemisimpleRepR (2 * d)),
      Nonempty (ρind₁.1.Equiv (Representation.ind complexToRealWeil ρ₁.1)) →
      Nonempty (ρind₂.1.Equiv (Representation.ind complexToRealWeil ρ₂.1)) →
      ∀ s a, eps'R ρind₁ s a / eps'R ρind₂ s a =
        eps'C ρ₁ s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) /
          eps'C ρ₂ s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a))
    (hLC_one : ∀ (n : ℤ) (t : ℂ) (ρ : SemisimpleRepC 1),
      Nonempty (ρ.1.Equiv (repC n t)) → ∀ s, L'C ρ s = LFactorIrredC n t s)
    (hLR_one : ∀ (δ : ZMod 2) (t : ℂ) (ρ : SemisimpleRepR 1),
      Nonempty (ρ.1.Equiv (repR1 δ t)) → ∀ s, L'R ρ s = LFactorIrredR1 δ t s)
    (hEC_one : ∀ (n : ℤ) (t : ℂ) (ρ : SemisimpleRepC 1),
      Nonempty (ρ.1.Equiv (repC n t)) → ∀ s a, eps'C ρ s a = epsFactorIrredC n t s a)
    (hER_one : ∀ (δ : ZMod 2) (t : ℂ) (ρ : SemisimpleRepR 1),
      Nonempty (ρ.1.Equiv (repR1 δ t)) → ∀ s a, eps'R ρ s a = epsFactorIrredR1 δ t s a) :
    (∀ {d : ℕ} (ρ : SemisimpleRepC d) s, L'C ρ s = LFactorC ρ.1 ρ.2.1 ρ.2.2 s) ∧
    (∀ {d : ℕ} (ρ : SemisimpleRepR d) s, L'R ρ s = LFactorR ρ.1 ρ.2.1 ρ.2.2 s) ∧
    (∀ {d : ℕ} (ρ : SemisimpleRepC d) s a, eps'C ρ s a = epsFactorC ρ.1 ρ.2.1 ρ.2.2 s a) ∧
    (∀ {d : ℕ} (ρ : SemisimpleRepR d) s a, eps'R ρ s a = epsFactorR ρ.1 ρ.2.1 ρ.2.2 s a) := by
  let mkC : ∀ (m : Multiset IrredParamC), SemisimpleRepC m.card := fun m =>
    Quotient.out (semisimpleParamEquivC m.card |>.symm ⟨m, rfl⟩)
  let mkR : ∀ (m : Multiset IrredParamR), SemisimpleRepR (m.map IrredParamR.weight).sum := fun m =>
    Quotient.out (semisimpleParamEquivR (m.map IrredParamR.weight).sum |>.symm ⟨m, rfl⟩)
  have hmkC_equiv : ∀ (m : Multiset IrredParamC), Nonempty ((mkC m).1.Equiv (repOfMultisetC m).2) := by
    intro m
    have hq : semisimpleParamEquivC m.card (Quotient.mk _ (mkC m)) = ⟨m, rfl⟩ := by
      rw [Quotient.out_eq]; exact (semisimpleParamEquivC m.card).apply_symm_apply _
    have hp : paramOfRepC (mkC m).1 (mkC m).2.1 (mkC m).2.2 = m := congrArg Subtype.val hq
    have h := paramOfRepC_equiv_repOfMultisetC (mkC m).1 (mkC m).2.1 (mkC m).2.2
    rwa [hp] at h
  have hmkR_equiv : ∀ (m : Multiset IrredParamR), Nonempty ((mkR m).1.Equiv (repOfMultisetR m).2) := by
    intro m
    have hq : semisimpleParamEquivR (m.map IrredParamR.weight).sum (Quotient.mk _ (mkR m)) = ⟨m, rfl⟩ := by
      rw [Quotient.out_eq]; exact (semisimpleParamEquivR _).apply_symm_apply _
    have hp : paramOfRepR (mkR m).1 (mkR m).2.1 (mkR m).2.2 = m := congrArg Subtype.val hq
    have h := paramOfRepR_equiv_repOfMultisetR (mkR m).1 (mkR m).2.1 (mkR m).2.2
    rwa [hp] at h
  have hind_card : ∀ (m : Multiset IrredParamC),
      ((indMultiset m).map IrredParamR.weight).sum = 2 * m.card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp [indMultiset]
    | cons p m ih =>
      have hbind : indMultiset (p ::ₘ m) = indParam p + indMultiset m :=
        Multiset.cons_bind p m indParam
      rw [hbind, Multiset.map_add, Multiset.sum_add, Multiset.card_cons, ih]
      have hp : ((indParam p).map IrredParamR.weight).sum = 2 := by
        by_cases h : p.1 = 0 <;> simp [indParam, h, IrredParamR.weight]
      omega
  have hmkC_add_equiv : ∀ (m₁ m₂ : Multiset IrredParamC),
      Nonempty ((mkC (m₁ + m₂)).1.Equiv ((mkC m₁).1.prod (mkC m₂).1)) := by
    intro m₁ m₂
    obtain ⟨e⟩ := hmkC_equiv (m₁ + m₂)
    obtain ⟨e₁⟩ := hmkC_equiv m₁
    obtain ⟨e₂⟩ := hmkC_equiv m₂
    exact ⟨e.trans ((repOfMultisetC_add_equiv m₁ m₂).symm.trans (prodEquivCongr e₁.symm e₂.symm))⟩
  have hmkR_add_equiv : ∀ (m₁ m₂ : Multiset IrredParamR),
      Nonempty ((mkR (m₁ + m₂)).1.Equiv ((mkR m₁).1.prod (mkR m₂).1)) := by
    intro m₁ m₂
    obtain ⟨e⟩ := hmkR_equiv (m₁ + m₂)
    obtain ⟨e₁⟩ := hmkR_equiv m₁
    obtain ⟨e₂⟩ := hmkR_equiv m₂
    exact ⟨e.trans ((repOfMultisetR_add_equiv m₁ m₂).symm.trans (prodEquivCongr e₁.symm e₂.symm))⟩
  have hmkR_ind_equiv : ∀ (m : Multiset IrredParamC),
      Nonempty ((mkR (indMultiset m)).1.Equiv
        (Representation.ind complexToRealWeil (mkC m).1)) := by
    intro m
    obtain ⟨eR⟩ := hmkR_equiv (indMultiset m)
    obtain ⟨eC⟩ := hmkC_equiv m
    have hperm : (m.toList.flatMap indParamList).Perm (indMultiset m).toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, indMultiset]
      calc Multiset.ofList (m.toList.flatMap indParamList)
          = (Multiset.ofList m.toList).bind (fun p => Multiset.ofList (indParamList p)) := by
              rw [← Multiset.coe_bind]
        _ = m.bind indParam := by
              rw [Multiset.coe_toList]
              congr 1; funext p; exact coe_indParamList p
    obtain ⟨ep⟩ := repListR_perm_equiv hperm
    exact ⟨eR.trans (ep.symm.trans ((repListC_ind_equiv m.toList).symm.trans
      (indEquivCongr complexToRealWeil eC.symm)))⟩
  have hmkC_one_equiv : ∀ (p : IrredParamC), Nonempty ((mkC {p}).1.Equiv (repC p.1 p.2)) := by
    intro p
    obtain ⟨e⟩ := hmkC_equiv {p}
    have hperm : ([p]).Perm ({p} : Multiset IrredParamC).toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList]; rfl
    obtain ⟨ep⟩ := repListC_perm_equiv hperm
    have h1 : (repListC [p]).2.Equiv (repC p.1 p.2) :=
      (repConsC_equiv_prod p.1 p.2 (Representation.trivial ℂ ComplexWeil (Fin 0 → ℂ))).trans <|
        Representation.Equiv.mk
          { toFun := fun q => q.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun c => (c, 0)
            left_inv := fun q => Prod.ext rfl (Subsingleton.elim _ _)
            right_inv := fun _ => rfl }
          (fun _ => by apply LinearMap.ext; rintro ⟨_, _⟩; rfl)
    exact ⟨e.trans (ep.symm.trans h1)⟩
  have hmkR_one_equiv : ∀ (δ : ZMod 2) (t : ℂ),
      Nonempty ((mkR {Sum.inl (δ, t)}).1.Equiv (repR1 δ t)) := by
    intro δ t
    obtain ⟨e⟩ := hmkR_equiv {Sum.inl (δ, t)}
    have hperm : ([Sum.inl (δ, t)]).Perm ({Sum.inl (δ, t)} : Multiset IrredParamR).toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList]; rfl
    obtain ⟨ep⟩ := repListR_perm_equiv hperm
    have h1 : (repListR [Sum.inl (δ, t)]).2.Equiv (repR1 δ t) :=
      (repConsR1_equiv_prod δ t (Representation.trivial ℂ RealWeil (Fin 0 → ℂ))).trans <|
        Representation.Equiv.mk
          { toFun := fun q => q.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun c => (c, 0)
            left_inv := fun q => Prod.ext rfl (Subsingleton.elim _ _)
            right_inv := fun _ => rfl }
          (fun _ => by apply LinearMap.ext; rintro ⟨_, _⟩; rfl)
    exact ⟨e.trans (ep.symm.trans h1)⟩
  have hcastLC : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ : SemisimpleRepC d₁) (s : ℂ),
      L'C (cast (congrArg SemisimpleRepC h) ρ) s = L'C ρ s := by
    rintro d _ rfl ρ s; rfl
  have hcastEC : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ : SemisimpleRepC d₁) (s : ℂ) (u : ℂˣ),
      eps'C (cast (congrArg SemisimpleRepC h) ρ) s u = eps'C ρ s u := by
    rintro d _ rfl ρ s u; rfl
  have hcastLR : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ : SemisimpleRepR d₁) (s : ℂ),
      L'R (cast (congrArg SemisimpleRepR h) ρ) s = L'R ρ s := by
    rintro d _ rfl ρ s; rfl
  have hcastER : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ : SemisimpleRepR d₁) (s : ℂ) (u : ℝˣ),
      eps'R (cast (congrArg SemisimpleRepR h) ρ) s u = eps'R ρ s u := by
    rintro d _ rfl ρ s u; rfl
  have hcastEqC : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ₁ : SemisimpleRepC d₁) (σ : Representation ℂ ComplexWeil (Fin d₂ → ℂ)),
      Nonempty (ρ₁.1.Equiv σ) → Nonempty ((cast (congrArg SemisimpleRepC h) ρ₁).1.Equiv σ) := by
    rintro d _ rfl ρ₁ σ he; exact he
  have hcastEqR : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ₁ : SemisimpleRepR d₁) (σ : Representation ℂ RealWeil (Fin d₂ → ℂ)),
      Nonempty (ρ₁.1.Equiv σ) → Nonempty ((cast (congrArg SemisimpleRepR h) ρ₁).1.Equiv σ) := by
    rintro d _ rfl ρ₁ σ he; exact he
  have hcastEqC' : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ₁ : SemisimpleRepC d₁) {V : Type}
      [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ ComplexWeil V),
      Nonempty (ρ₁.1.Equiv σ) → Nonempty ((cast (congrArg SemisimpleRepC h) ρ₁).1.Equiv σ) := by
    rintro d _ rfl ρ₁ _ _ _ σ he; exact he
  have hcastEqR' : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ₁ : SemisimpleRepR d₁) {V : Type}
      [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ RealWeil V),
      Nonempty (ρ₁.1.Equiv σ) → Nonempty ((cast (congrArg SemisimpleRepR h) ρ₁).1.Equiv σ) := by
    rintro d _ rfl ρ₁ _ _ _ σ he; exact he
  have hLC_one_m : ∀ (p : IrredParamC) s, L'C (mkC {p}) s = LFactorIrredC p.1 p.2 s := by
    intro p s
    have h1 : ({p} : Multiset IrredParamC).card = 1 := Multiset.card_singleton p
    rw [← hcastLC h1 (mkC {p}) s]
    exact hLC_one p.1 p.2 (cast (congrArg SemisimpleRepC h1) (mkC {p}))
      (hcastEqC' h1 (mkC {p}) (repC p.1 p.2) (hmkC_one_equiv p)) s
  have hEC_one_m : ∀ (p : IrredParamC) s a, eps'C (mkC {p}) s a = epsFactorIrredC p.1 p.2 s a := by
    intro p s a
    have h1 : ({p} : Multiset IrredParamC).card = 1 := Multiset.card_singleton p
    rw [← hcastEC h1 (mkC {p}) s a]
    exact hEC_one p.1 p.2 (cast (congrArg SemisimpleRepC h1) (mkC {p}))
      (hcastEqC' h1 (mkC {p}) (repC p.1 p.2) (hmkC_one_equiv p)) s a
  have hLR_one_m : ∀ (δ : ZMod 2) (t : ℂ) s,
      L'R (mkR {Sum.inl (δ, t)}) s = LFactorIrredR1 δ t s := by
    intro δ t s
    have h1 : (({Sum.inl (δ, t)} : Multiset IrredParamR).map IrredParamR.weight).sum = 1 := by
      simp [IrredParamR.weight]
    rw [← hcastLR h1 (mkR {Sum.inl (δ, t)}) s]
    exact hLR_one δ t (cast (congrArg SemisimpleRepR h1) (mkR {Sum.inl (δ, t)}))
      (hcastEqR' h1 (mkR {Sum.inl (δ, t)}) (repR1 δ t) (hmkR_one_equiv δ t)) s
  have hER_one_m : ∀ (δ : ZMod 2) (t : ℂ) s a,
      eps'R (mkR {Sum.inl (δ, t)}) s a = epsFactorIrredR1 δ t s a := by
    intro δ t s a
    have h1 : (({Sum.inl (δ, t)} : Multiset IrredParamR).map IrredParamR.weight).sum = 1 := by
      simp [IrredParamR.weight]
    rw [← hcastER h1 (mkR {Sum.inl (δ, t)}) s a]
    exact hER_one δ t (cast (congrArg SemisimpleRepR h1) (mkR {Sum.inl (δ, t)}))
      (hcastEqR' h1 (mkR {Sum.inl (δ, t)}) (repR1 δ t) (hmkR_one_equiv δ t)) s a
  have hLC_add : ∀ (m₁ m₂ : Multiset IrredParamC) s,
      L'C (mkC (m₁ + m₂)) s = L'C (mkC m₁) s * L'C (mkC m₂) s := by
    intro m₁ m₂ s
    have hc : (m₁ + m₂).card = m₁.card + m₂.card := Multiset.card_add m₁ m₂
    rw [← hcastLC hc (mkC (m₁ + m₂)) s]
    exact hLC_prod (mkC m₁) (mkC m₂) (cast (congrArg SemisimpleRepC hc) (mkC (m₁ + m₂)))
      (hcastEqC' hc (mkC (m₁ + m₂)) ((mkC m₁).1.prod (mkC m₂).1) (hmkC_add_equiv m₁ m₂)) s
  have hEC_add : ∀ (m₁ m₂ : Multiset IrredParamC) s a,
      eps'C (mkC (m₁ + m₂)) s a = eps'C (mkC m₁) s a * eps'C (mkC m₂) s a := by
    intro m₁ m₂ s a
    have hc : (m₁ + m₂).card = m₁.card + m₂.card := Multiset.card_add m₁ m₂
    rw [← hcastEC hc (mkC (m₁ + m₂)) s a]
    exact hEC_prod (mkC m₁) (mkC m₂) (cast (congrArg SemisimpleRepC hc) (mkC (m₁ + m₂)))
      (hcastEqC' hc (mkC (m₁ + m₂)) ((mkC m₁).1.prod (mkC m₂).1) (hmkC_add_equiv m₁ m₂)) s a
  have hLR_add : ∀ (m₁ m₂ : Multiset IrredParamR) s,
      L'R (mkR (m₁ + m₂)) s = L'R (mkR m₁) s * L'R (mkR m₂) s := by
    intro m₁ m₂ s
    have hc : ((m₁ + m₂).map IrredParamR.weight).sum =
        (m₁.map IrredParamR.weight).sum + (m₂.map IrredParamR.weight).sum := by
      simp [Multiset.map_add, Multiset.sum_add]
    rw [← hcastLR hc (mkR (m₁ + m₂)) s]
    exact hLR_prod (mkR m₁) (mkR m₂) (cast (congrArg SemisimpleRepR hc) (mkR (m₁ + m₂)))
      (hcastEqR' hc (mkR (m₁ + m₂)) ((mkR m₁).1.prod (mkR m₂).1) (hmkR_add_equiv m₁ m₂)) s
  have hER_add : ∀ (m₁ m₂ : Multiset IrredParamR) s a,
      eps'R (mkR (m₁ + m₂)) s a = eps'R (mkR m₁) s a * eps'R (mkR m₂) s a := by
    intro m₁ m₂ s a
    have hc : ((m₁ + m₂).map IrredParamR.weight).sum =
        (m₁.map IrredParamR.weight).sum + (m₂.map IrredParamR.weight).sum := by
      simp [Multiset.map_add, Multiset.sum_add]
    rw [← hcastER hc (mkR (m₁ + m₂)) s a]
    exact hER_prod (mkR m₁) (mkR m₂) (cast (congrArg SemisimpleRepR hc) (mkR (m₁ + m₂)))
      (hcastEqR' hc (mkR (m₁ + m₂)) ((mkR m₁).1.prod (mkR m₂).1) (hmkR_add_equiv m₁ m₂)) s a
  have hL_ind_m : ∀ (m : Multiset IrredParamC) s, L'R (mkR (indMultiset m)) s = L'C (mkC m) s := by
    intro m s
    have hc := hind_card m
    rw [← hcastLR hc (mkR (indMultiset m)) s]
    exact hL_ind (mkC m) (cast (congrArg SemisimpleRepR hc) (mkR (indMultiset m)))
      (hcastEqR' hc (mkR (indMultiset m)) (Representation.ind complexToRealWeil (mkC m).1)
        (hmkR_ind_equiv m)) s
  have hE_ind0_m : ∀ (m₁ m₂ : Multiset IrredParamC) (_ : m₁.card = m₂.card) s a,
      eps'R (mkR (indMultiset m₁)) s a / eps'R (mkR (indMultiset m₂)) s a =
      eps'C (mkC m₁) s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) /
        eps'C (mkC m₂) s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
    intro m₁ m₂ hcard s a
    have hc₁ := hind_card m₁
    have hc₂ : ((indMultiset m₂).map IrredParamR.weight).sum = 2 * m₁.card := by
      rw [hind_card m₂, hcard]
    have he₁ := hcastEqR' hc₁ (mkR (indMultiset m₁))
      (Representation.ind complexToRealWeil (mkC m₁).1) (hmkR_ind_equiv m₁)
    have hcast_ind : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (ρ : SemisimpleRepC d₁)
        (ρind : SemisimpleRepR (2 * d₂)),
        Nonempty (ρind.1.Equiv (Representation.ind complexToRealWeil ρ.1)) →
        Nonempty (ρind.1.Equiv (Representation.ind complexToRealWeil
          (cast (congrArg SemisimpleRepC h) ρ).1)) := by
      rintro d _ rfl ρ ρind he; exact he
    have he₂ := hcast_ind hcard.symm (mkC m₂)
      (cast (congrArg SemisimpleRepR hc₂) (mkR (indMultiset m₂)))
      (hcastEqR' hc₂ (mkR (indMultiset m₂))
        (Representation.ind complexToRealWeil (mkC m₂).1) (hmkR_ind_equiv m₂))
    have hres := hE_ind0 (mkC m₁) (cast (congrArg SemisimpleRepC hcard.symm) (mkC m₂))
      (cast (congrArg SemisimpleRepR hc₁) (mkR (indMultiset m₁)))
      (cast (congrArg SemisimpleRepR hc₂) (mkR (indMultiset m₂)))
      he₁ he₂ s a
    rw [hcastER hc₁, hcastER hc₂, hcastEC hcard.symm] at hres; exact hres
  have hLC_m : ∀ (m : Multiset IrredParamC) s, L'C (mkC m) s = LFactorMultisetC m s := by
    intro m s
    induction m using Multiset.induction_on with
    | empty => exact hLC_zero (mkC 0) s
    | cons p m ih =>
      rw [show L'C (mkC (p ::ₘ m)) s = L'C (mkC ({p} + m)) s by congr!,
        hLC_add {p} m s, hLC_one_m p s, ih]
      simp [LFactorMultisetC_cons]
  have hEC_m : ∀ (m : Multiset IrredParamC) s a, eps'C (mkC m) s a = epsFactorMultisetC m s a := by
    intro m s a
    induction m using Multiset.induction_on with
    | empty => exact hEC_zero (mkC 0) s a
    | cons p m ih =>
      rw [show eps'C (mkC (p ::ₘ m)) s a = eps'C (mkC ({p} + m)) s a by congr!,
        hEC_add {p} m s a, hEC_one_m p s a, ih]
      simp [epsFactorMultisetC_cons]
  have hR_eq : ∀ {m₁ m₂ : Multiset IrredParamR} (_ : m₁ = m₂) (s : ℂ),
      L'R (mkR m₁) s = L'R (mkR m₂) s := by rintro m _ rfl s; rfl
  have hER_eq : ∀ {m₁ m₂ : Multiset IrredParamR} (_ : m₁ = m₂) (s : ℂ) (a : ℝˣ),
      eps'R (mkR m₁) s a = eps'R (mkR m₂) s a := by rintro m _ rfl s a; rfl
  have hLR_m : ∀ (m : Multiset IrredParamR) s, L'R (mkR m) s = LFactorMultisetR m s := by
    intro m s
    induction m using Multiset.induction_on with
    | empty => exact hLR_zero (mkR 0) s
    | cons p m ih =>
      rw [hR_eq (show p ::ₘ m = {p} + m from (Multiset.singleton_add p m).symm) s,
        hLR_add {p} m s, ih, LFactorMultisetR_cons]
      congr 1
      cases p with
      | inl dt => exact hLR_one_m dt.1 dt.2 s
      | inr nt =>
        have hi : indMultiset {((nt.1 : ℤ), nt.2)} = {Sum.inr nt} := by
          simp only [indMultiset, Multiset.singleton_bind, indParam,
            Int.natCast_eq_zero, PNat.ne_zero, ↓reduceDIte]
          exact congrArg (fun x => ({Sum.inr x} : Multiset IrredParamR))
            (Prod.ext (PNat.eq (Int.natAbs_natCast nt.1)) rfl)
        have hind := hL_ind_m {((nt.1 : ℤ), nt.2)} s
        rw [hLC_one_m ((nt.1 : ℤ), nt.2) s] at hind
        rw [hR_eq hi.symm s, hind]; simp [LFactorIrredR, LFactorIrredR2, LFactorIrredC]
  have hER_m : ∀ (m : Multiset IrredParamR) s a, eps'R (mkR m) s a = epsFactorMultisetR m s a := by
    intro m s a
    induction m using Multiset.induction_on with
    | empty => exact hER_zero (mkR 0) s a
    | cons p m ih =>
      rw [hER_eq (show p ::ₘ m = {p} + m from (Multiset.singleton_add p m).symm) s a,
        hER_add {p} m s a, ih, epsFactorMultisetR_cons]
      congr 1
      cases p with
      | inl dt => exact hER_one_m dt.1 dt.2 s a
      | inr nt =>
        let p₁ : IrredParamC := ((nt.1 : ℤ), nt.2)
        let p₀ : IrredParamC := (0, 0)
        have hind := hE_ind0_m {p₁} {p₀} (by simp) s a
        rw [hEC_one_m p₁ s _, hEC_one_m p₀ s _] at hind
        have hi₁ : indMultiset {p₁} = {Sum.inr nt} := by
          simp only [indMultiset, Multiset.singleton_bind, p₁, indParam,
            Int.natCast_eq_zero, PNat.ne_zero, ↓reduceDIte]
          exact congrArg (fun x => ({Sum.inr x} : Multiset IrredParamR))
            (Prod.ext (PNat.eq (Int.natAbs_natCast nt.1)) rfl)
        have hi₀ : indMultiset {p₀} = {Sum.inl (0, 0)} + {Sum.inl (1, 0)} := by
          simp [indMultiset, indParam, p₀]
        have hval₀ : eps'R (mkR (indMultiset {p₀})) s a =
            epsFactorIrredR1 0 0 s a * epsFactorIrredR1 1 0 s a := by
          rw [hER_eq hi₀ s a, hER_add,
            hER_one_m 0 0, hER_one_m 1 0]
        rw [hER_eq hi₁.symm s a]
        rw [hval₀, epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC 0 s a] at hind
        have hden_ne : langlandsLambda a * epsFactorIrredC 0 0 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) ≠ 0 :=
          mul_ne_zero (langlandsLambda_ne_zero a) (epsFactorIrredC_ne_zero 0 0 s _)
        have h0_ne : epsFactorIrredC 0 0 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) ≠ 0 :=
          epsFactorIrredC_ne_zero 0 0 s _
        have hmul := (div_eq_iff hden_ne).mp hind
        rw [hmul, show epsFactorIrredC p₁.1 p₁.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) /
            epsFactorIrredC 0 0 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) *
            (langlandsLambda a * epsFactorIrredC 0 0 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a)) =
            langlandsLambda a * epsFactorIrredC p₁.1 p₁.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) by
          field_simp [h0_ne]]
        exact epsFactorIrredR2_eq_lambda_mul_epsFactorIrredC (nt.1 : ℤ) nt.2 s a
  have hrepC : ∀ {d : ℕ} (ρ : SemisimpleRepC d),
      ∃ (heq : (paramOfRepC ρ.1 ρ.2.1 ρ.2.2).card = d),
        Nonempty (ρ.1.Equiv (mkC (paramOfRepC ρ.1 ρ.2.1 ρ.2.2)).1) := by
    intro d ρ
    let m := semisimpleParamEquivC d (Quotient.mk _ ρ)
    have hm_eq : m.1 = paramOfRepC ρ.1 ρ.2.1 ρ.2.2 := rfl
    refine ⟨hm_eq ▸ m.2, ?_⟩
    obtain ⟨eρ⟩ := paramOfRepC_equiv_repOfMultisetC ρ.1 ρ.2.1 ρ.2.2
    obtain ⟨em⟩ := hmkC_equiv (paramOfRepC ρ.1 ρ.2.1 ρ.2.2)
    exact ⟨eρ.trans em.symm⟩
  have hrepR : ∀ {d : ℕ} (ρ : SemisimpleRepR d),
      ∃ (heq : ((paramOfRepR ρ.1 ρ.2.1 ρ.2.2).map IrredParamR.weight).sum = d),
        Nonempty (ρ.1.Equiv (mkR (paramOfRepR ρ.1 ρ.2.1 ρ.2.2)).1) := by
    intro d ρ
    let m := semisimpleParamEquivR d (Quotient.mk _ ρ)
    have hm_eq : m.1 = paramOfRepR ρ.1 ρ.2.1 ρ.2.2 := rfl
    refine ⟨hm_eq ▸ m.2, ?_⟩
    obtain ⟨eρ⟩ := paramOfRepR_equiv_repOfMultisetR ρ.1 ρ.2.1 ρ.2.2
    obtain ⟨em⟩ := hmkR_equiv (paramOfRepR ρ.1 ρ.2.1 ρ.2.2)
    exact ⟨eρ.trans em.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d ρ s
    obtain ⟨heq, he⟩ := hrepC ρ
    have he' : Nonempty (ρ.1.Equiv (cast (congrArg SemisimpleRepC heq) (mkC _)).1) :=
      (hcastEqC heq (mkC _) ρ.1 (let ⟨e⟩ := he; ⟨e.symm⟩)).map (·.symm)
    rw [hLC_inv ρ _ he' s, hcastLC heq, hLC_m]; rfl
  · intro d ρ s
    obtain ⟨heq, he⟩ := hrepR ρ
    have he' : Nonempty (ρ.1.Equiv (cast (congrArg SemisimpleRepR heq) (mkR _)).1) :=
      (hcastEqR heq (mkR _) ρ.1 (let ⟨e⟩ := he; ⟨e.symm⟩)).map (·.symm)
    rw [hLR_inv ρ _ he' s, hcastLR heq, hLR_m]; rfl
  · intro d ρ s a
    obtain ⟨heq, he⟩ := hrepC ρ
    have he' : Nonempty (ρ.1.Equiv (cast (congrArg SemisimpleRepC heq) (mkC _)).1) :=
      (hcastEqC heq (mkC _) ρ.1 (let ⟨e⟩ := he; ⟨e.symm⟩)).map (·.symm)
    rw [hEC_inv ρ _ he' s a, hcastEC heq, hEC_m]; rfl
  · intro d ρ s a
    obtain ⟨heq, he⟩ := hrepR ρ
    have he' : Nonempty (ρ.1.Equiv (cast (congrArg SemisimpleRepR heq) (mkR _)).1) :=
      (hcastEqR heq (mkR _) ρ.1 (let ⟨e⟩ := he; ⟨e.symm⟩)).map (·.symm)
    rw [hER_inv ρ _ he' s a, hcastER heq, hER_m]; rfl

end TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil
