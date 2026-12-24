/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaStabilizerMass

/-!
# Integration by the integer Iwasawa orbits

The genuine Weil quotient is the countable disjoint union of its
hyperspecial orbits. The diagonal torus is the disjoint union of its
uniformizer translates of the diagonal unit group. The unit group has
mass one and is absorbed into the hyperspecial Haar average, so the
usual torus integral becomes a sum of the normalized orbit integrals.
We give the nonnegative and the complex Bochner forms, without imposing
right invariance. See Kurinczuk–Matringe, Corollary 2.6, for the classical
Iwasawa formula on compactly supported locally constant tests.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}

local notation "F[" v "]" => Place.Completion (Place.fin v)
local notation "G[" v "]" => FinitePlaceGL n v
local notation "K[" v "]" => finitePlaceIntegralSubgroup n v
local notation "N[" v "]" => Gn.N n F[v]
local notation "a[" v ", " ell "]" => iwasawaDiagonal v ell
local notation "d[" v ", " ell "]" =>
  finitePlaceUnipotentHaar n v (compactStabilizer N[v] K[v] a[v, ell])

private theorem lintegral_iwasawaQuotientOrbit (v : FinPlace F) (ell : Fin n → ℤ)
    {f : LeftUnipotentQuotient n v → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in iwasawaQuotientOrbit v ell, f q ∂leftUnipotentQuotientMeasure n v) =
      d[v, ell]⁻¹ *
        ∫⁻ k in K[v], f (leftUnipotentProjection v (a[v, ell] * k)) ∂finitePlaceSphericalHaar n v := by
  change (∫⁻ q in leftUnipotentProjection v '' compactSlice K[v] a[v, ell],
    f q ∂leftUnipotentQuotientMeasure n v) = _
  have hP : Measurable (fun k : G[v] => leftUnipotentProjection v (a[v, ell] * k)) :=
    (measurable_inverseCoset N[v]).comp (measurable_const_mul a[v, ell])
  rw [leftUnipotentQuotientMeasure_restrict_hyperspecialOrbit_map_mul, lintegral_smul_measure,
    lintegral_map hf hP, smul_eq_mul]

/-- The nonnegative integral is the full sum of compact Haar averages.
It holds before any proof of integrability of a complex test or its norm. -/
private theorem lintegral_leftUnipotentQuotient_iwasawa (v : FinPlace F)
    {f : LeftUnipotentQuotient n v → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂leftUnipotentQuotientMeasure n v) =
      ∑' ell : Fin n → ℤ, d[v, ell]⁻¹ *
        ∫⁻ k in K[v], f (leftUnipotentProjection v (a[v, ell] * k))
          ∂finitePlaceSphericalHaar n v := by
  obtain ⟨hpair, hcover⟩ := iwasawaQuotientOrbit_partition (n := n) v
  have hs := lintegral_iUnion (μ := leftUnipotentQuotientMeasure n v)
    (fun ell => (isOpen_iwasawaQuotientOrbit (n := n) v ell).measurableSet) hpair f
  rw [hcover, Measure.restrict_univ] at hs
  exact hs.trans (tsum_congr fun ell => lintegral_iwasawaQuotientOrbit v ell hf)

/-- The nonnegative orbit sum with the coefficient in the actual
residue-field cardinality, not the topological valuation norm. -/
theorem lintegral_leftUnipotentQuotient_iwasawa_arithmetic (v : FinPlace F)
    {f : LeftUnipotentQuotient n v → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂leftUnipotentQuotientMeasure n v) =
      ∑' ell : Fin n → ℤ,
        ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) *
          ∫⁻ k in K[v], f (leftUnipotentProjection v (a[v, ell] * k))
            ∂finitePlaceSphericalHaar n v := by
  simpa only [finitePlaceUnipotentHaar_diagonalStabilizer_inv_eq_zpow] using
    lintegral_leftUnipotentQuotient_iwasawa v hf

/-- All integer Iwasawa orbits contribute their actual compact Haar
averages, with reciprocal stabilizer mass. This is a summable series
on the genuine quotient, for an integrable complex test. -/
private theorem hasSum_integral_leftUnipotentQuotient_iwasawa (v : FinPlace F)
    {f : LeftUnipotentQuotient n v → ℂ}
    (hf : Measurable f) (hi : Integrable f (leftUnipotentQuotientMeasure n v)) :
    HasSum (fun ell : Fin n → ℤ => (d[v, ell]⁻¹).toReal •
      ∫ k in K[v], f (leftUnipotentProjection v (a[v, ell] * k)) ∂finitePlaceSphericalHaar n v)
      (∫ q, f q ∂leftUnipotentQuotientMeasure n v) := by
  obtain ⟨hpair, hcover⟩ := iwasawaQuotientOrbit_partition (n := n) v
  have hi' : IntegrableOn f (⋃ ell, iwasawaQuotientOrbit v ell)
      (leftUnipotentQuotientMeasure n v) := by
    rw [hcover]
    exact hi.integrableOn
  have hs := hasSum_integral_iUnion
    (fun ell => (isOpen_iwasawaQuotientOrbit (n := n) v ell).measurableSet) hpair hi'
  rw [hcover, setIntegral_univ] at hs
  have he (ell : Fin n → ℤ) :
      (∫ q in iwasawaQuotientOrbit v ell, f q ∂leftUnipotentQuotientMeasure n v) =
        (d[v, ell]⁻¹).toReal •
          ∫ k in K[v], f (leftUnipotentProjection v (a[v, ell] * k)) ∂finitePlaceSphericalHaar n v :=
    integral_leftUnipotentQuotient_hyperspecialOrbit v a[v, ell] hf
  simpa only [show (fun ell => ∫ q in iwasawaQuotientOrbit v ell,
      f q ∂leftUnipotentQuotientMeasure n v) = _ from funext he] using hs

/-- The same summable Iwasawa decomposition with the coefficient
written in the true residue-field cardinality, independently of the
topological norm step. -/
theorem hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic (v : FinPlace F)
    {f : LeftUnipotentQuotient n v → ℂ}
    (hf : Measurable f) (hi : Integrable f (leftUnipotentQuotientMeasure n v)) :
    HasSum (fun ell : Fin n → ℤ =>
      ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) •
        ∫ k in K[v], f (leftUnipotentProjection v (a[v, ell] * k)) ∂finitePlaceSphericalHaar n v)
      (∫ q, f q ∂leftUnipotentQuotientMeasure n v) := by
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have hCoeff (ell : Fin n → ℤ) :
      (d[v, ell]⁻¹).toReal = (v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell) := by
    rw [finitePlaceUnipotentHaar_diagonalStabilizer_inv_eq_zpow,
      ENNReal.toReal_ofReal (zpow_pos hq _).le]
  simpa only [hCoeff] using hasSum_integral_leftUnipotentQuotient_iwasawa v hf hi

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
