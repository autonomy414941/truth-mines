/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaOrbitGeometry

/-!
# Integration by the integer Iwasawa orbits

The genuine Weil quotient is the countable disjoint union of its
hyperspecial orbits. Apply its compact averaging formula on each orbit
to a general integrable test, without imposing right invariance.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open scoped ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}

local notation "F[" v "]" => (Place.fin v).Completion
local notation "G[" v "]" => FinitePlaceGL n v
local notation "K[" v "]" => finitePlaceIntegralSubgroup n v
local notation "N[" v "]" => Gn.N n F[v]
local notation "a[" v ", " ell "]" => Gn.diag (fun i => v.uniformizer ^ ell i)
local notation "d[" v ", " ell "]" =>
  finitePlaceUnipotentHaar n v (compactStabilizer N[v] K[v] a[v, ell])

/-- All integer Iwasawa orbits contribute their actual compact Haar
averages, with reciprocal stabilizer mass. This is a summable series
on the genuine quotient, for an integrable complex test. -/
theorem hasSum_integral_leftUnipotentQuotient_iwasawa (v : FinPlace F)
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

/-- The Iwasawa integral as the resulting countable sum. -/
theorem integral_leftUnipotentQuotient_iwasawa (v : FinPlace F)
    {f : LeftUnipotentQuotient n v → ℂ}
    (hf : Measurable f) (hi : Integrable f (leftUnipotentQuotientMeasure n v)) :
    (∫ q, f q ∂leftUnipotentQuotientMeasure n v) =
      ∑' ell : Fin n → ℤ, (d[v, ell]⁻¹).toReal •
        ∫ k in K[v], f (leftUnipotentProjection v (a[v, ell] * k)) ∂finitePlaceSphericalHaar n v :=
  (hasSum_integral_leftUnipotentQuotient_iwasawa v hf hi).tsum_eq.symm

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
