/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaConnection
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.ZetaFractionalIdeal

/-!
# The normalized equal-rank local zeta factor

Combine the absolute convergence and common rational denominator with
the true unit test and simultaneous right translations. This gives
the unique inverse-polynomial generator of the ordinary complex span
of the rational continuations, exactly the local fractional ideal of
Jacquet–Piatetski-Shapiro–Shalika §2.7(ii).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Filter Topology Polynomial Representation
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Whittaker
open scoped ENNReal

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G" => FinitePlaceGL (n+1) v
local notation "K₀" => finitePlaceIntegralSubgroup (n+1) v
local notation "Q" => LeftUnipotentQuotient (n+1) v
local notation "μ" => finitePlaceSphericalHaar (n+1) v
local notation "ν" => leftUnipotentQuotientMeasure (n+1) v

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The classical normalized principal fractional ideal of the actual
finite-place equal-rank JPSS integrals, with all absolute convergence
and rationality inputs supplied by the preceding theorem. The proof
identifies the auxiliary real-axis germ set with the actual complex
right-half-plane continuations before giving the normalized generator.
The generator
is unique for the fixed functionals; no independence of functional choice
for non-Whittaker-type representations is claimed. -/
theorem existsUnique_equalRank_LFactor
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hρadm : IsAdmissible ρ)
    {I : Type*} [Finite I] (gρ : I → V)
    (hρgen : Submodule.span ℂ (Set.range (fun gi : G × I => ρ gi.1 (gρ gi.2))) = ⊤)
    (τ : Representation ℂ G W) (hτ : IsSmooth τ)
    (hτadm : IsAdmissible τ)
    {J : Type*} [Finite J] (gτ : J → W)
    (hτgen : Submodule.span ℂ (Set.range (fun gi : G × J => τ gi.1 (gτ gi.2))) = ⊤)
    (ell : V →ₗ[ℂ] ℂ) (hl : ell ≠ 0) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n+1) Fv) w,
      ell (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n+1) u).val * ell w)
    (hcovm : ∀ (u : Gn.N (n+1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n+1) u)⁻¹).val * m z) :
    ∃! P : Polynomial ℂ, P.eval 0 = 1 ∧
      (rationalEqualRankZetaComplexSpan v ρ ell τ m : Set (RatFunc ℂ)) =
        {z : RatFunc ℂ | ∃ a : LaurentPolynomial ℂ,
          z = laurentToRatFunc a / (P : RatFunc ℂ)} := by
  obtain ⟨D, R, hD, hDne, hRat⟩ := exists_equalRank_rationality v
    ρ hρ hρadm gρ hρgen τ hτ hτadm gτ hτgen
  have hd0 : D ≠ 0 := by intro he; rw [he, Polynomial.eval_zero] at hD; exact zero_ne_one hD
  have hset : rationalEqualRankZetaSet v ρ ell τ m =
      rationalEqualRankZetaComplexSet v ρ ell τ m := by
    ext F
    constructor
    · rintro ⟨w, z, Φ, hΦ, hΦc, hF⟩
      obtain ⟨A, hA⟩ := hRat ell m hcovl hcovm w z Φ hΦ hΦc
      have hG : finitePlaceRationalGerm v (laurentToRatFunc A / (D : RatFunc ℂ)) =
          ((fun s : ℝ => equalRankZeta v ρ ell τ m ν w z Φ (s : ℂ)) :
            Filter.Germ (atTop : Filter ℝ) ℂ) := by
        rw [finitePlaceRationalGerm_fraction v A D hd0]
        apply Germ.coe_eq.2
        filter_upwards [eventually_gt_atTop R] with s hs
        exact (hA (s : ℂ) (by simpa using hs)).2.symm
      refine ⟨w, z, Φ, hΦ, hΦc, A, D, R, hD,
        finitePlaceRationalGerm_injective v (hF.trans hG.symm), ?_⟩
      exact fun s hs => ⟨hDne s hs, hA s hs⟩
    · rintro ⟨w, z, Φ, hΦ, hΦc, A, B, T, hB, hFB, hA⟩
      refine ⟨w, z, Φ, hΦ, hΦc, ?_⟩
      have hB0 : B ≠ 0 := by intro he; rw [he, Polynomial.eval_zero] at hB; exact zero_ne_one hB
      rw [hFB, finitePlaceRationalGerm_fraction v A B hB0]
      apply Germ.coe_eq.2
      filter_upwards [eventually_gt_atTop T] with s hs
      exact (hA (s : ℂ) (by simpa using hs)).2.2.symm
  have hspanEq : rationalEqualRankZetaSpan v ρ ell τ m =
      rationalEqualRankZetaComplexSpan v ρ ell τ m :=
    congrArg (Submodule.span ℂ) hset
  have hconv : EqualRankEventuallyIntegrable v ρ ell τ m := by
    intro w z Φ hΦ hΦc
    obtain ⟨A, hA⟩ := hRat ell m hcovl hcovm w z Φ hΦ hΦc
    filter_upwards [eventually_gt_atTop R] with s hs
    exact (hA (s : ℂ) (by simpa using hs)).1
  have hden : EqualRankCommonLaurentDenominator v ρ ell τ m D := by
    intro w z Φ hΦ hΦc
    obtain ⟨A, hA⟩ := hRat ell m hcovl hcovm w z Φ hΦ hΦc
    refine ⟨A, ?_⟩
    rw [finitePlaceRationalGerm_fraction v A D hd0]
    apply Germ.coe_eq.2
    filter_upwards [eventually_gt_atTop R] with s hs
    exact (hA (s : ℂ) (by simpa using hs)).2.symm
  obtain ⟨P, hP, hspan⟩ := rationalEqualRankZetaSpan_principal_fractionalIdeal v ρ ell τ m
    hcovl hcovm hρ hl hτ hm hconv D hD hden
  rw [hspanEq] at hspan
  refine ⟨P, ⟨hP, hspan⟩, fun B hB => ?_⟩
  exact normalized_laurentFraction_generator_unique hB.1 hP (hB.2.symm.trans hspan)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
