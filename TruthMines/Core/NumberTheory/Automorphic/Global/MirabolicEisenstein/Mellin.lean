/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.IdelicShell

/-! # Centering the idelic Mellin integral of mirabolic theta -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.Global
theorem mirabolicReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') z,
    ← Complex.ofReal_log hx.le]

/-- Rank-`n` idelic Mellin transform `∫_{K^× \ 𝔸_K^×} F(t) χ(t) |t|_{𝔸_K}^{n s} d^×t`. -/
def mirabolicZeta {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (F : Idele K → ℂ) (χ : CFT.Hecke K) (s : ℂ) : ℂ :=
  Thesis.Tate.zeta F χ ((n : ℂ) * s)

/-- Rank-`n` double-difference operator `Δ_{a, |a|^n} ∘ Δ_{a, 1}` annihilating both `1` and
`|t|_{𝔸_K}^{-n}` in the rank-`n` Mirabolic Poisson identity. -/
def mirabolicCentered {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (F : Idele K → ℂ) (a : Idele K) : Idele K → ℂ :=
  Thesis.Tate.centeredWeight n F a

/-- Rank-`n` double-difference denominator
`(1 - χ(a)^{-1} |a|^{-n s}) (1 - χ(a)^{-1} |a|^{-n(s - 1)})`. -/
def mirabolicDenom {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) : ℂ :=
  Thesis.Tate.denomWeight χ n a s

/-- Entire numerator of the rank-`n` Mirabolic Eisenstein series:
`|det g|_{𝔸_K}^s ∫_{K^× \ 𝔸_K^×} (mirabolicCentered n Θ(Φ, g, ·) a)(t) χ(t) |t|^{n s} d^×t`. -/
def mirabolicCompletedNum {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K)
    (a : Idele K) (s : ℂ) : ℂ :=
  (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
    mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ s

/-- Auxiliary raw quotient `mirabolicCompletedNum / mirabolicDenom` for an auxiliary idele `a`. -/
def mirabolicRaw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K)
    (a : Idele K) (s : ℂ) : ℂ :=
  mirabolicCompletedNum Φ χ g a s / mirabolicDenom n χ a s

theorem mirabolicRaw_factor {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (ω : CFT.Hecke K) (g : AdelicGL n K)
    (a : Idele K) (s : ℂ) :
    mirabolicRaw Φ ω g a s = ((determinantModulus n K g : ℝ) : ℂ)^s *
      Thesis.Tate.rawWeight n (mirabolicTheta Φ g) ω a s := by
  simp only [mirabolicRaw, mirabolicCompletedNum, mirabolicZeta, mirabolicDenom, mirabolicCentered,
    Thesis.Tate.rawWeight, Thesis.Tate.centeredWeight, Complex.ofReal_pow, mul_div_assoc]

/-- Canonical base idele `a₀ ∈ 𝔸_K^×` with `|a₀|_{𝔸_K} = exp 1 > 1`. -/
def mirabolicBaseIdele (K : Type*) [Field K] [NumberField K] : Idele K :=
  realCenterIdele ((Module.finrank ℚ K : ℝ)⁻¹)

theorem mirabolicBaseIdele_moduleCharacter (K : Type*) [Field K] [NumberField K] :
    Idele.moduleCharacter (mirabolicBaseIdele K) = Real.exp 1 :=
  by
    rw [mirabolicBaseIdele, moduleCharacter_realCenterIdele, inv_mul_cancel₀]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'

theorem one_lt_mirabolicBaseIdele_moduleCharacter (K : Type*) [Field K] [NumberField K] :
    1 < Idele.moduleCharacter (mirabolicBaseIdele K) := by
  rw [mirabolicBaseIdele_moduleCharacter]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Normal-form meromorphic continuation of the rank-`n` global Mirabolic Eisenstein series
`E(g; Φ, χ, s)` on `ℂ`. -/
def mirabolicEisenstein {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K) : ℂ → ℂ :=
  Thesis.Tate.completedWeight n (mirabolicTheta Φ g) χ (mirabolicBaseIdele K)
    (fun s => ((determinantModulus n K g : ℝ) : ℂ)^s)

theorem mirabolicEisenstein_eq_nf {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (ω : CFT.Hecke K) (g : AdelicGL n K) :
    mirabolicEisenstein Φ ω g = toMeromorphicNFOn (mirabolicRaw Φ ω g (mirabolicBaseIdele K)) Set.univ := by
  simp only [mirabolicEisenstein, Thesis.Tate.completedWeight]
  congr 1
  exact funext (fun s => (mirabolicRaw_factor Φ ω g _ s).symm)

theorem mirabolicEisenstein_meromorphicNFOn {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K) :
    MeromorphicNFOn (mirabolicEisenstein Φ χ g) Set.univ :=
  meromorphicNFOn_toMeromorphicNFOn _ Set.univ

theorem analyticAt_mirabolicDenom {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicDenom n χ a) s := by
  unfold mirabolicDenom Thesis.Tate.denomWeight
  have h1 : AnalyticAt ℂ ((Thesis.Tate.delta χ a) ∘ fun z : ℂ => (n : ℂ) * z) s :=
    AnalyticAt.comp (Thesis.Tate.delta_analytic χ a ((n : ℂ) * s))
      (analyticAt_const.mul analyticAt_id)
  have h2 : AnalyticAt ℂ ((Thesis.Tate.delta χ a) ∘ fun z : ℂ => (n : ℂ) * (z - 1)) s :=
    AnalyticAt.comp (Thesis.Tate.delta_analytic χ a ((n : ℂ) * (s - 1)))
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  exact h1.mul h2

theorem mirabolicDenom_ne_of_one_lt_re {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (χ : CFT.Hecke K) {a : Idele K}
    (ha : Idele.moduleCharacter a ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    mirabolicDenom n χ a s ≠ 0 :=
  Thesis.Tate.denomWeight_ne hn χ ha hs

theorem exists_mirabolicDenom_ne {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (χ : CFT.Hecke K) (s : ℂ)
    (hs : χ = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a : Idele K, Idele.moduleCharacter a ≠ 1 ∧ mirabolicDenom n χ a s ≠ 0 :=
  Thesis.Tate.exists_denomWeight_ne hn χ s hs

theorem mirabolicDenom_dual {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    mirabolicDenom n χ⁻¹ a⁻¹ (1 - s) = mirabolicDenom n χ a s :=
  Thesis.Tate.denomWeight_dual χ n a s

/-- Raw convergence of the rank-`n` Mirabolic zeta integral on `Re(s) > 1` (`n ≥ 1`). -/
theorem integrable_mirabolicTheta_twist {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Thesis.Tate.twist (mirabolicTheta Φ g) χ ((n : ℂ) * s))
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
      (Thesis.Tate.twist (mirabolicTheta Φ g) χ ((n : ℂ) * s))
      (Idele.classSlice K) :=
    ((measurable_mirabolicTheta hΦ g).mul
      (χ.continuous_zetaTwist ((n : ℂ) * s)).measurable).aestronglyMeasurable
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
    Idele.Periodic (Thesis.Tate.twist F χ ((n : ℂ) * s)) :=
  Thesis.Tate.periodic_twist_of_periodic χ hF _

theorem periodic_mirabolicCentered {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {F : Idele K → ℂ} (hF : Idele.Periodic F) (a : Idele K) :
    Idele.Periodic (mirabolicCentered n F a) := by
  intro t x
  dsimp only [mirabolicCentered, Thesis.Tate.centeredWeight, Thesis.Tate.diff]
  rw [← mul_assoc a t, ← mul_assoc a (a * t), hF t x, hF (a * t) x, hF (a * (a * t)) x]

theorem mirabolicCentered_halfPlane {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (z : ℂ) (hz : (n : ℝ) < z.re) :
    Integrable (Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a) χ z)
      (Idele.classSlice K) := by
  let s := z / (n : ℂ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 1 < s.re := by
    change 1 < (z / (↑(n : ℝ) : ℂ)).re
    rw [Complex.div_ofReal_re]
    exact (one_lt_div hn').mpr hz
  have he : (n : ℂ) * s = z := by
    change (n : ℂ) * (z / (n : ℂ)) = z
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn]
  have h := (Thesis.Tate.zeta_centeredWeight χ n (mirabolicTheta_periodic Φ g) (s := s)
    (integrable_mirabolicTheta_twist hn hΦ χ g hs) a).1
  simpa only [mirabolicCentered, he] using h

end TruthMines.Core.NumberTheory.Automorphic.Global
