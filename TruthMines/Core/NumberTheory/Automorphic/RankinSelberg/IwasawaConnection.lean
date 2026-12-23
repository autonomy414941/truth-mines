/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.ChamberAveraging
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral

/-!
# Connecting true Iwasawa orbit integration to equal-rank local zeta
rationality and absolute convergence

Apply the shared nonnegative and Bochner Iwasawa integration formulas
to the actual quotient kernel; no orbit integration hypotheses remain.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Filter Topology Polynomial Representation
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Finset Whittaker
open scoped ENNReal

/-- Translation from the nonnegative coordinate grid to the true
integer chamber above its data-dependent lower bound. -/
def shiftedChamberEquiv {m : ℕ} (L : Fin m → ℤ) :
    (Fin m → ℕ) ≃ {b : Fin m → ℤ // ∀ i, L i ≤ b i} where
  toFun a := ⟨fun i => L i + a i, fun i => by
    change L i ≤ L i + (a i : ℤ)
    omega⟩
  invFun b i := (b.val i - L i).toNat
  left_inv a := by
    funext i
    change (L i + (a i : ℤ) - L i).toNat = a i
    omega
  right_inv b := by
    apply Subtype.ext
    funext i
    change L i + ((b.val i - L i).toNat : ℤ) = b.val i
    have h := b.property i
    omega

theorem tsum_shiftedChamber {m : ℕ} {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (L : Fin m → ℤ) (f : (Fin m → ℤ) → E)
    (hzero : ∀ b, (∃ i, b i < L i) → f b = 0) :
    (∑' b, f b) = ∑' a : Fin m → ℕ, f (fun i => L i + a i) := by
  classical
  let S : Set (Fin m → ℤ) := {b | ∀ i, L i ≤ b i}
  have hs : Function.support f ⊆ S := by
    intro b hb
    by_contra hn
    simp only [S, Set.mem_ofPred_eq, not_forall, not_le] at hn
    exact hb (hzero b hn)
  rw [← tsum_subtype_eq_of_support_subset hs]
  exact ((shiftedChamberEquiv L).tsum_eq (fun b : S => f b.val)).symm

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G" => FinitePlaceGL (n+1) v
local notation "K₀" => finitePlaceIntegralSubgroup (n+1) v
local notation "Q" => LeftUnipotentQuotient (n+1) v
local notation "μ" => finitePlaceSphericalHaar (n+1) v
local notation "ν" => leftUnipotentQuotientMeasure (n+1) v

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The equal-rank JPSS half-plane absolute convergence and common rational
denominator, for every smooth admissible finitely generated representation
pair and arbitrary linear functionals with the indicated opposite Whittaker
covariance (including zero). The denominator need not be minimal; no
Whittaker-model uniqueness or normalized L-factor is asserted here. -/
theorem exists_equalRank_rationality
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hρadm : IsAdmissible ρ)
    {I : Type*} [Finite I] (gρ : I → V)
    (hρgen : Submodule.span ℂ (Set.range (fun gi : G × I => ρ gi.1 (gρ gi.2))) = ⊤)
    (τ : Representation ℂ G W) (hτ : IsSmooth τ)
    (hτadm : IsAdmissible τ)
    {J : Type*} [Finite J] (gτ : J → W)
    (hτgen : Submodule.span ℂ (Set.range (fun gi : G × J => τ gi.1 (gτ gi.2))) = ⊤) :
    ∃ (D : Polynomial ℂ) (R : ℝ), D.eval 0 = 1 ∧
      (∀ s : ℂ, R < s.re → D.eval (GodementJacquet.spectralUnit v s : ℂ) ≠ 0) ∧
      ∀ (ell : V →ₗ[ℂ] ℂ) (m : W →ₗ[ℂ] ℂ),
      (∀ u w, ell (ρ u.val w) =
        (upperUnipotentWhittakerCharacter v (n+1) u).val * ell w) →
      (∀ u z, m (τ u.val z) =
        ((upperUnipotentWhittakerCharacter v (n+1) u)⁻¹).val * m z) →
      ∀ (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ),
      IsLocallyConstant Φ → HasCompactSupport Φ →
      ∃ A : LaurentPolynomial ℂ, ∀ s : ℂ, R < s.re →
        Integrable (equalRankZetaKernel v ρ ell τ m w z Φ s) ν ∧
        equalRankZeta v ρ ell τ m ν w z Φ s =
          finitePlaceLaurentEvaluate v A s / D.eval (GodementJacquet.spectralUnit v s : ℂ) := by
  classical
  have hNonnegative : ∀ f : Q → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂ν) = ∑' l : Fin (n+1) → ℤ,
        ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum l)) *
          ∫⁻ k in K₀, f (leftUnipotentProjection v
            (Gn.diag (fun i => v.uniformizer ^ l i) * k)) ∂μ := by
    intro f hf
    simpa only [iwasawaDiagonal] using lintegral_leftUnipotentQuotient_iwasawa_arithmetic v hf
  have hBochner : ∀ f : Q → ℂ, Measurable f → Integrable f ν →
      HasSum (fun l : Fin (n+1) → ℤ =>
        ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum l)) •
          (∫ k in K₀, f (leftUnipotentProjection v
            (Gn.diag (fun i => v.uniformizer ^ l i) * k)) ∂μ))
        (∫ x, f x ∂ν) := by
    intro f hf hi
    simpa only [iwasawaDiagonal] using hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic v hf hi
  obtain ⟨D, r, hD, hr, hden⟩ := exists_compactChamber_common_denominator v
    ρ hρ hρadm gρ hρgen τ hτ hτadm gτ hτgen
  let S : Set ℂ := {t | D.eval t ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun D.continuous continuous_const
  have h0 : 0 ∈ S := by change D.eval 0 ≠ 0; rw [hD]; exact one_ne_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hS.mem_nhds h0)
  obtain ⟨R, hR⟩ := exists_right_halfPlane_parameter_norm_lt v (min r δ) (lt_min hr hδ)
  have hDne (s : ℂ) (hs : R < s.re) :
      D.eval (GodementJacquet.spectralUnit v s : ℂ) ≠ 0 := by
    have h := (hR s hs).trans_le (min_le_right r δ)
    exact hball (by simpa only [Metric.mem_ball, dist_zero_right] using h)
  refine ⟨D, R, hD, hDne, fun ell m hcovl hcovm w z Φ hΦ hΦc => ?_⟩
  obtain ⟨L, P, hsupp, hA⟩ := hden ell m hcovl hcovm w z Φ hΦ hΦc
  let A : LaurentPolynomial ℂ :=
    LaurentPolynomial.C ((v.asIdeal.absNorm : ℂ) ^ chamberModulusOrder L) *
      LaurentPolynomial.T (chamberDetOrder L) * P.toLaurent
  refine ⟨A, fun s hsR => ?_⟩
  have hs := (hR s hsR).trans_le (min_le_left r δ)
  obtain ⟨hInt, hAbs, hNum⟩ := hA s hs
  let f := equalRankZetaKernel v ρ ell τ m w z Φ s
  have hf : Continuous f := continuous_equalRankZetaKernel v ρ hρ ell τ hτ m
    hcovl hcovm w z Φ hΦ s
  let wt (l : Fin (n+1) → ℤ) : ℝ := (v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum l)
  have hw (l : Fin (n+1) → ℤ) : 0 < wt l :=
    zpow_pos (finitePlaceResidueCard_pos v) _
  let d (l : Fin (n+1) → ℤ) : G := Gn.diag (fun i => v.uniformizer ^ l i)
  let g (b : Fin (n+1) → ℤ) (k : G) := chamberSpectralWeight v b s *
    chamberPairAt v ρ ell τ m w z Φ b k
  have hK : MeasurableSet (K₀ : Set G) := (finitePlaceIntegralSubgroup_isOpen _ v).measurableSet
  have hg (b : Fin (n+1) → ℤ) (k : G) (hk : k ∈ K₀) :
      g b k = (wt (chamberExponent b) : ℂ) * f (leftUnipotentProjection v (d (chamberExponent b) * k)) := by
    calc
      g b k = (wt (chamberExponent b) : ℂ) *
          (finitePlaceDetModule v (Gn.diag (chamberCoordinates v b)) : ℂ) ^ s *
            chamberPairAt v ρ ell τ m w z Φ b k := by
        dsimp only [g, wt]
        rw [chamberSpectralWeight_eq_det, Complex.ofReal_zpow]
      _ = (wt (chamberExponent b) : ℂ) *
          f (leftUnipotentProjection v (d (chamberExponent b) * k)) := by
        change _ = _ * equalRankZetaKernel v ρ ell τ m w z Φ s
          (leftUnipotentProjection v (Gn.diag (chamberCoordinates v b) * k))
        rw [equalRankZetaKernel_projection v ρ ell τ m hcovl hcovm,
          finitePlaceDetModule_mul, finitePlaceDetModule_eq_one_of_integral v hk, mul_one]
        simp only [chamberPairAt]
        ring
  let av (b : Fin (n+1) → ℤ) : ℂ := ∫ k in K₀, g b k ∂μ
  let absAv (b : Fin (n+1) → ℤ) : ℝ := ∫ k in K₀, ‖g b k‖ ∂μ
  have hgzero (b : Fin (n+1) → ℤ) (hb : ∃ i, b i < L i) (k : G) (hk : k ∈ K₀) :
      g b k = 0 := by simp only [g, hsupp b hb k hk, mul_zero]
  have hAvZero (b : Fin (n+1) → ℤ) (hb : ∃ i, b i < L i) : av b = 0 := by
    rw [show av b = ∫ k in K₀, (0 : ℂ) ∂μ from setIntegral_congr_fun hK (hgzero b hb)]
    simp
  have hAbsZero (b : Fin (n+1) → ℤ) (hb : ∃ i, b i < L i) : absAv b = 0 := by
    rw [show absAv b = ∫ k in K₀, (0 : ℝ) ∂μ from
      setIntegral_congr_fun hK (fun k hk => by rw [hgzero b hb k hk, norm_zero])]
    simp
  have hAbsCell (b : Fin (n+1) → ℤ) :
      ENNReal.ofReal (wt (chamberExponent b)) *
        (∫⁻ k in K₀, ‖f (leftUnipotentProjection v (d (chamberExponent b) * k))‖ₑ ∂μ) =
      ENNReal.ofReal (absAv b) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show ENNReal.ofReal (absAv b) = ∫⁻ k in K₀, ‖g b k‖ₑ ∂μ from
        ofReal_integral_norm_eq_lintegral_enorm (hInt b)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hK] with k hk
    rw [hg b k hk, ← ofReal_norm, ← ofReal_norm, norm_mul,
      Complex.norm_of_nonneg (hw (chamberExponent b)).le, ENNReal.ofReal_mul (hw _).le]
  have hAvCell (b : Fin (n+1) → ℤ) :
      wt (chamberExponent b) •
        (∫ k in K₀, f (leftUnipotentProjection v (d (chamberExponent b) * k)) ∂μ) = av b := by
    rw [Complex.real_smul, ← integral_const_mul]
    exact setIntegral_congr_fun hK fun k hk => (hg b k hk).symm
  have hIntegrable : Integrable f ν := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖f x‖ₑ ∂ν) < ∞
    have hsum : (∫⁻ x, ‖f x‖ₑ ∂ν) = ∑' b : Fin (n+1) → ℤ, ENNReal.ofReal (absAv b) := by
      rw [hNonnegative (fun x => ‖f x‖ₑ) hf.measurable.enorm]
      rw [← (chamberExponentEquiv n).tsum_eq]
      exact tsum_congr hAbsCell
    rw [hsum, tsum_shiftedChamber L (fun b => ENNReal.ofReal (absAv b))
      (fun b hb => by rw [hAbsZero b hb, ENNReal.ofReal_zero])]
    exact hAbs.tsum_ofReal_lt_top
  refine ⟨hIntegrable, ?_⟩
  have hIntegral : equalRankZeta v ρ ell τ m ν w z Φ s = ∑' a : Fin (n+1) → ℕ, av (fun i => L i + a i) := by
    change (∫ x, f x ∂ν) = _
    rw [← (hBochner f hf.measurable hIntegrable).tsum_eq, ← (chamberExponentEquiv n).tsum_eq]
    calc
      _ = ∑' b : Fin (n+1) → ℤ, av b := tsum_congr hAvCell
      _ = _ := tsum_shiftedChamber L av hAvZero
  apply (eq_div_iff (hDne s hsR)).2
  rw [mul_comm, hIntegral, hNum]
  simp only [A, finitePlaceLaurentEvaluate, map_mul, LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent, Units.val_zpow_eq_zpow_val,
    RingHom.id_apply, Polynomial.eval₂_id, chamberSpectralWeight]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
