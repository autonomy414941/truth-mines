/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.IdelicShell
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Centering the idelic Mellin integral of mirabolic theta

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic
theorem mirabolicReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') z,
    ← Complex.ofReal_log hx.le]

/-- Rank-`n` idelic Mellin transform `∫_{K^× \ 𝔸_K^×} F(t) χ(t)^n |t|_{𝔸_K}^{n s} d^×t`. -/
def mirabolicZeta {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (F : Idele K → ℂ) (χ : CFT.Hecke K) (s : ℂ) : ℂ :=
  Thesis.Tate.zeta F (χ ^ n) ((n : ℂ) * s)

/-- Rank-`n` double-difference operator `Δ_{a, |a|^n} ∘ Δ_{a, 1}` annihilating both `1` and
`|t|_{𝔸_K}^{-n}` in the rank-`n` Mirabolic Poisson identity. -/
def mirabolicCentered {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (F : Idele K → ℂ) (a : Idele K) : Idele K → ℂ :=
  Thesis.Tate.diff (Thesis.Tate.diff F a 1) a (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ)

/-- Rank-`n` double-difference denominator
`(1 - χ(a)^{-n} |a|^{-n s}) (1 - χ(a)^{-n} |a|^{-n(s - 1)})`. -/
def mirabolicDenom {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) : ℂ :=
  Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * s) *
    Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * (s - 1))

/-- Entire numerator of the rank-`n` Mirabolic Eisenstein series:
`χ(det g) |det g|_{𝔸_K}^s ∫_{K^× \ 𝔸_K^×} (mirabolicCentered n Θ(Φ, g, ·) a)(t) χ(t)^n |t|^{n s} d^×t`. -/
def mirabolicCompletedNum {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K)
    (a : Idele K) (s : ℂ) : ℂ :=
  (χ (adelicGLDetIdele g) : ℂ) * (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
    mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ s

/-- Auxiliary raw quotient `mirabolicCompletedNum / mirabolicDenom` for an auxiliary idele `a`. -/
def mirabolicRaw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K)
    (a : Idele K) (s : ℂ) : ℂ :=
  mirabolicCompletedNum Φ χ g a s / mirabolicDenom n χ a s

/-- Canonical base idele `a₀ ∈ 𝔸_K^×` with `|a₀|_{𝔸_K} = exp 1 > 1`. -/
def mirabolicBaseIdele (K : Type*) [Field K] [NumberField K] : Idele K :=
  (Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1).choose

theorem mirabolicBaseIdele_moduleCharacter (K : Type*) [Field K] [NumberField K] :
    Idele.moduleCharacter (mirabolicBaseIdele K) = Real.exp 1 :=
  (Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1).choose_spec.1

theorem one_lt_mirabolicBaseIdele_moduleCharacter (K : Type*) [Field K] [NumberField K] :
    1 < Idele.moduleCharacter (mirabolicBaseIdele K) := by
  rw [mirabolicBaseIdele_moduleCharacter]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Normal-form meromorphic continuation of the rank-`n` global Mirabolic Eisenstein series
`E(g; Φ, χ, s)` on `ℂ`. -/
def mirabolicEisenstein {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K) : ℂ → ℂ :=
  toMeromorphicNFOn (mirabolicRaw Φ χ g (mirabolicBaseIdele K)) Set.univ

theorem mirabolicEisenstein_meromorphicNFOn {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K) :
    MeromorphicNFOn (mirabolicEisenstein Φ χ g) Set.univ :=
  meromorphicNFOn_toMeromorphicNFOn _ Set.univ

theorem analyticAt_mirabolicDenom {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicDenom n χ a) s := by
  unfold mirabolicDenom
  have h1 : AnalyticAt ℂ ((Thesis.Tate.delta (χ ^ n) a) ∘ fun z : ℂ => (n : ℂ) * z) s :=
    AnalyticAt.comp (Thesis.Tate.delta_analytic (χ ^ n) a ((n : ℂ) * s))
      (analyticAt_const.mul analyticAt_id)
  have h2 : AnalyticAt ℂ ((Thesis.Tate.delta (χ ^ n) a) ∘ fun z : ℂ => (n : ℂ) * (z - 1)) s :=
    AnalyticAt.comp (Thesis.Tate.delta_analytic (χ ^ n) a ((n : ℂ) * (s - 1)))
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  exact h1.mul h2

theorem mirabolicDenom_ne_of_one_lt_re {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (χ : CFT.Hecke K) {a : Idele K}
    (ha : Idele.moduleCharacter a ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    mirabolicDenom n χ a s ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hre1 : ((n : ℂ) * s).re ≠ 0 := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact (mul_pos hn_pos (lt_trans zero_lt_one hs)).ne'
  have hre2 : ((n : ℂ) * (s - 1)).re ≠ 0 := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.sub_re,
      Complex.one_re, zero_mul, sub_zero]
    exact (mul_pos hn_pos (sub_pos.mpr hs)).ne'
  exact mul_ne_zero (Thesis.Tate.delta_ne (χ ^ n) ha hre1)
    (Thesis.Tate.delta_ne (χ ^ n) ha hre2)

theorem exists_mirabolicDenom_ne {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (χ : CFT.Hecke K) (s : ℂ)
    (hs : χ ^ n = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a : Idele K, Idele.moduleCharacter a ≠ 1 ∧ mirabolicDenom n χ a s ≠ 0 := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hs0 : s.re = 0
  · obtain ⟨a, ha_ne, hdel1⟩ := Thesis.Tate.exists_delta_ne (χ ^ n) ((n : ℂ) * s)
      (fun hχ => mul_ne_zero hn_c (hs hχ).1)
    have hre2 : ((n : ℂ) * (s - 1)).re ≠ 0 := by
      simp [hs0, hn_r]
    exact ⟨a, ha_ne, mul_ne_zero hdel1 (Thesis.Tate.delta_ne (χ ^ n) ha_ne hre2)⟩
  · obtain ⟨a, ha_ne, hdel2⟩ := Thesis.Tate.exists_delta_ne (χ ^ n) ((n : ℂ) * (s - 1))
      (fun hχ => mul_ne_zero hn_c (sub_ne_zero.mpr (hs hχ).2))
    have hre1 : ((n : ℂ) * s).re ≠ 0 := by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_ne_zero hn_r hs0
    exact ⟨a, ha_ne, mul_ne_zero (Thesis.Tate.delta_ne (χ ^ n) ha_ne hre1) hdel2⟩

theorem mirabolicDenom_dual {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    mirabolicDenom n χ⁻¹ a⁻¹ (1 - s) = mirabolicDenom n χ a s := by
  have hpow_inv : (χ⁻¹ : CFT.Hecke K) ^ n = (χ ^ n)⁻¹ := inv_pow χ n
  have hfac1 : Thesis.Tate.delta (χ⁻¹ ^ n) a⁻¹ ((n : ℂ) * (1 - s)) =
      Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * (s - 1)) := by
    unfold Thesis.Tate.delta
    rw [hpow_inv, inv_inv, CFT.Hecke.zetaTwist_apply, CFT.Hecke.zetaTwist_apply,
      CFT.Hecke.inv_apply, ← map_inv (χ ^ n), map_inv Idele.moduleCharacter]
    have ha_pos : 0 < Idele.moduleCharacter a := Idele.moduleCharacter_pos a
    have hcpow : ((Idele.moduleCharacter a : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s)) =
        (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * (s - 1)) := by
      rw [← Complex.ofReal_inv, mirabolicReal_cpow_eq_exp ha_pos,
        mirabolicReal_cpow_eq_exp (inv_pos.mpr ha_pos), Real.log_inv, Complex.ofReal_neg]
      congr 1
      ring
    rw [hcpow, Complex.ofReal_inv]
  have hfac2 : Thesis.Tate.delta (χ⁻¹ ^ n) a⁻¹ ((n : ℂ) * ((1 - s) - 1)) =
      Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * s) := by
    unfold Thesis.Tate.delta
    rw [hpow_inv, inv_inv, CFT.Hecke.zetaTwist_apply, CFT.Hecke.zetaTwist_apply,
      CFT.Hecke.inv_apply, ← map_inv (χ ^ n), map_inv Idele.moduleCharacter]
    have ha_pos : 0 < Idele.moduleCharacter a := Idele.moduleCharacter_pos a
    have hcpow : ((Idele.moduleCharacter a : ℝ) : ℂ) ^ ((n : ℂ) * ((1 - s) - 1)) =
        (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s) := by
      rw [← Complex.ofReal_inv, mirabolicReal_cpow_eq_exp ha_pos,
        mirabolicReal_cpow_eq_exp (inv_pos.mpr ha_pos), Real.log_inv, Complex.ofReal_neg]
      congr 1
      ring
    rw [hcpow, Complex.ofReal_inv]
  unfold mirabolicDenom
  rw [hfac1, hfac2, mul_comm]

/-- Raw convergence of the rank-`n` Mirabolic zeta integral on `Re(s) > 1` (`n ≥ 1`). -/
theorem integrable_mirabolicTheta_twist {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Thesis.Tate.twist (mirabolicTheta Φ g) (χ ^ n) ((n : ℂ) * s))
      (Idele.classSlice K) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  let ε₁ : ℝ := (n : ℝ) * (s.re - 1)
  have hε₁_pos : 0 < ε₁ := mul_pos hn_pos (sub_pos.mpr hs)
  obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) * s.re + 1)
  let ε₂ : ℝ := (M : ℝ) - (n : ℝ) * s.re
  have hε₂_pos : 0 < ε₂ := by dsimp only [ε₂]; linarith
  obtain ⟨C_le, hC_le_nn, hbd_le⟩ := mirabolicTheta_bound_le_one hΦ g
  obtain ⟨C_ge, hC_ge_nn, hbd_ge⟩ := mirabolicTheta_rapid_decay_ge_one hΦ g M
  let S_le : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ 1}
  let S_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
  have hdom : Integrable
      (fun t : Idele K =>
        C_le * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ ε₁) t +
        C_ge * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε₂)) t)
      (Idele.classSlice K) :=
    ((integrableOn_idele_le_rpow (K := K) zero_lt_one hε₁_pos).const_mul C_le).add
      ((integrableOn_idele_ge_neg_rpow (K := K) zero_lt_one hε₂_pos).const_mul C_ge)
  have hmeas : AEStronglyMeasurable
      (Thesis.Tate.twist (mirabolicTheta Φ g) (χ ^ n) ((n : ℂ) * s))
      (Idele.classSlice K) :=
    ((measurable_mirabolicTheta hΦ g).mul
      ((χ ^ n).continuous_zetaTwist ((n : ℂ) * s)).measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun t => ?_)
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  unfold Thesis.Tate.twist
  rw [norm_mul, CFT.Hecke.norm_zetaTwist]
  have hre : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
  rw [hre]
  rcases le_total (Idele.moduleCharacter t) 1 with htle | htge
  · have h1 := mul_le_mul_of_nonneg_right (hbd_le t htle)
      (Real.rpow_nonneg ht_pos.le ((n : ℝ) * s.re))
    have hexp : ((Idele.moduleCharacter t) ^ n)⁻¹ *
        (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) = (Idele.moduleCharacter t) ^ ε₁ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      dsimp only [ε₁]
      congr 1
      ring
    rw [mul_assoc, hexp] at h1
    have hmem : t ∈ S_le := htle
    have h2_nn : 0 ≤ C_ge * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε₂)) t := by
      refine mul_nonneg hC_ge_nn ?_
      by_cases h : t ∈ S_ge
      · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
      · rw [Set.indicator_of_notMem h]
    rw [Set.indicator_of_mem hmem]
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (hbd_ge t htge)
      (Real.rpow_nonneg ht_pos.le ((n : ℝ) * s.re))
    have hexp : ((Idele.moduleCharacter t) ^ M)⁻¹ *
        (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) = (Idele.moduleCharacter t) ^ (-ε₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      dsimp only [ε₂]
      congr 1
      ring
    rw [mul_assoc, hexp] at h1
    have hmem : t ∈ S_ge := htge
    have h2_nn : 0 ≤ C_le * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ ε₁) t := by
      refine mul_nonneg hC_le_nn ?_
      by_cases h : t ∈ S_le
      · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
      · rw [Set.indicator_of_notMem h]
    rw [Set.indicator_of_mem hmem]
    linarith

theorem periodic_mirabolicTwist {K : Type*} [Field K] [NumberField K]
    {F : Idele K → ℂ} (hF : Idele.Periodic F) (n : ℕ) (χ : CFT.Hecke K) (s : ℂ) :
    Idele.Periodic (Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s)) := by
  intro t x
  unfold Thesis.Tate.twist
  rw [hF t x, map_mul, CFT.Hecke.zetaTwist_diag, mul_one]

private lemma integrable_diff_mirabolicTwist {K : Type*} [Field K] [NumberField K]
    {F : Idele K → ℂ} (hF : Idele.Periodic F) {n : ℕ} {χ : CFT.Hecke K} {s : ℂ}
    (hint : Integrable (Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s)) (Idele.classSlice K))
    (a : Idele K) (k : ℂ) :
    Integrable (Thesis.Tate.twist (Thesis.Tate.diff F a k) (χ ^ n) ((n : ℂ) * s))
      (Idele.classSlice K) ∧
      mirabolicZeta n (Thesis.Tate.diff F a k) χ s =
        (1 - k * ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹) * mirabolicZeta n F χ s := by
  have hper := periodic_mirabolicTwist hF n χ s
  obtain ⟨hsh_int, hsh_eq⟩ := Idele.Periodic.shift hper a
  have hsh_int' : Integrable
      (fun t => Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s) (a * t))
      (Idele.classSlice K) := hsh_int.mpr hint
  have hpt : (fun t => F (a * t) * ((χ ^ n).zetaTwist ((n : ℂ) * s)) t) =
      fun t => (((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹) *
        Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s) (a * t) := by
    funext t
    unfold Thesis.Tate.twist
    have hmul : ((χ ^ n).zetaTwist ((n : ℂ) * s)) t =
        ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹ *
          ((χ ^ n).zetaTwist ((n : ℂ) * s)) (a * t) := by
      rw [← map_mul, inv_mul_cancel_left]
    rw [hmul]
    ring
  have h2_int : Integrable
      (fun t => k * (F (a * t) * ((χ ^ n).zetaTwist ((n : ℂ) * s)) t))
      (Idele.classSlice K) := by
    simp_rw [congrFun hpt]
    exact (hsh_int'.const_mul _).const_mul k
  have hdiff_eq : Thesis.Tate.twist (Thesis.Tate.diff F a k) (χ ^ n) ((n : ℂ) * s) =
      fun t => Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s) t -
        k * (F (a * t) * ((χ ^ n).zetaTwist ((n : ℂ) * s)) t) := by
    funext t
    unfold Thesis.Tate.twist Thesis.Tate.diff
    ring
  refine ⟨by rw [hdiff_eq]; exact hint.sub h2_int, ?_⟩
  unfold mirabolicZeta Thesis.Tate.zeta
  rw [hdiff_eq, integral_sub hint h2_int]
  have hint_shift_val :
      (∫ t, k * (F (a * t) * ((χ ^ n).zetaTwist ((n : ℂ) * s)) t) ∂Idele.classSlice K) =
        (k * ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹) *
          ∫ t, Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s) t ∂Idele.classSlice K := by
    simp_rw [congrFun hpt]
    rw [integral_const_mul, integral_const_mul, hsh_eq, mul_assoc]
  rw [hint_shift_val]
  ring

theorem mirabolicZeta_centered {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) {s : ℂ} (hs : 1 < s.re) :
    mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ s =
      mirabolicDenom n χ a s * mirabolicZeta n (mirabolicTheta Φ g) χ s := by
  have hper0 := mirabolicTheta_periodic Φ g
  have hint0 := integrable_mirabolicTheta_twist hn hΦ χ g hs
  obtain ⟨hint1, hval1⟩ := integrable_diff_mirabolicTwist hper0 hint0 a 1
  have hper1 : Idele.Periodic (Thesis.Tate.diff (mirabolicTheta Φ g) a 1) := by
    intro t x
    dsimp only [Thesis.Tate.diff]
    rw [← mul_assoc, hper0 t x, hper0 (a * t) x]
  obtain ⟨_, hval2⟩ := integrable_diff_mirabolicTwist hper1 hint1 a
    (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ)
  unfold mirabolicCentered
  rw [hval2, hval1]
  have hfac1 : (1 : ℂ) - 1 * ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹ =
      Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * s) := by
    unfold Thesis.Tate.delta
    ring
  have hfac2 : (1 : ℂ) - (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) *
        ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹ =
      Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * (s - 1)) := by
    unfold Thesis.Tate.delta
    rw [CFT.Hecke.zetaTwist_apply, CFT.Hecke.zetaTwist_apply, map_inv Idele.moduleCharacter]
    have ha_pos : 0 < Idele.moduleCharacter a := Idele.moduleCharacter_pos a
    have hcpow : (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) *
        (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s) =
        (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * (s - 1)) := by
      rw [← Complex.ofReal_inv, mirabolicReal_cpow_eq_exp (inv_pos.mpr ha_pos),
        mirabolicReal_cpow_eq_exp (inv_pos.mpr ha_pos), Real.log_inv, Complex.ofReal_neg]
      have hpow_exp : (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) =
          Complex.exp ((n : ℂ) * (Real.log (Idele.moduleCharacter a) : ℂ)) := by
        have h1 : (n : ℂ) * (Real.log (Idele.moduleCharacter a) : ℂ) =
            ((n * Real.log (Idele.moduleCharacter a) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, ← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log (pow_pos ha_pos n)]
      rw [hpow_exp, ← Complex.exp_add]
      congr 1
      ring
    simp only [Complex.ofReal_inv] at hcpow ⊢
    calc (1 : ℂ) - (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) *
            (↑((χ ^ n) a⁻¹) * (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s))
        = 1 - ↑((χ ^ n) a⁻¹) * ((((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) *
            (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s)) := by ring
      _ = 1 - ↑((χ ^ n) a⁻¹) * (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * (s - 1)) := by
            rw [hcpow]
  rw [hfac1, hfac2]
  unfold mirabolicDenom
  ring


end TruthMines.Core.NumberTheory.Automorphic
