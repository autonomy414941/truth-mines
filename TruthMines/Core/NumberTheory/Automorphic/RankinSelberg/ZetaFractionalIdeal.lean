/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.ZetaRationalSpan
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.EqualRankLaurent

/-!
# The actual rational local zeta span and its fractional ideal

The ordinary complex span of the rational continuations is stable under
the entire Laurent ring by simultaneous right translation of the real
test triples. The normalized unit integral and the common denominator
therefore yield the inverse polynomial generator of JPSS.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Topology Polynomial Filter Representation
open _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset Whittaker

variable {K : Type*} [Field K] [NumberField K]
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
local notation "𝒢" => Filter.Germ (atTop : Filter ℝ) ℂ

/-- The actual unit integral proves that the rational zeta span contains
the constant rational function one. -/
theorem one_mem_rationalEqualRankZetaSpan (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ)
    (hcovl : ∀ (u : Gn.N (n+1) (Place.Completion (Place.fin v))) (w : V),
      ell (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n+1) u).val * ell w)
    (hcovm : ∀ (u : Gn.N (n+1) (Place.Completion (Place.fin v))) (z : W),
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n+1) u)⁻¹).val * m z)
    (hρ : IsSmooth ρ) (hl : ell ≠ 0)
    (hτ : IsSmooth τ) (hm : m ≠ 0) :
    1 ∈ rationalEqualRankZetaSpan v ρ ell τ m := by
  obtain ⟨w, z, Φ, f, hΦ, hΦc, _, hproj, _, hI⟩ :=
    exists_equalRank_JPSS_unit v ρ hρ ell hl τ hτ m hm hcovl hcovm
  apply Submodule.subset_span
  refine ⟨w, z, Φ, hΦ, hΦc, ?_⟩
  rw [map_one]
  exact Germ.coe_eq.2 (Eventually.of_forall fun s => by
    change 1 = equalRankZeta v ρ ell τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ (s : ℂ)
    have he : equalRankZetaKernel v ρ ell τ m w z Φ (s : ℂ) = f := by
      funext q
      obtain ⟨g, rfl⟩ := inverseCoset_surj (Gn.N (n+1) (Place.Completion (Place.fin v))) q
      exact (equalRankZetaKernel_projection v ρ ell τ m hcovl hcovm w z Φ (s : ℂ) g).trans
        (hproj g (s : ℂ)).symm
    rw [equalRankZeta, he, hI])

/-- Right translation makes Laurent monomials preserve the actual
set of single-test rational continuations, not just an enlarged module. -/
theorem monomial_mul_mem_rationalEqualRankZetaSet (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ)
    (hcovl : ∀ (u : Gn.N (n+1) (Place.Completion (Place.fin v))) (w : V),
      ell (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n+1) u).val * ell w)
    (hcovm : ∀ (u : Gn.N (n+1) (Place.Completion (Place.fin v))) (z : W),
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n+1) u)⁻¹).val * m z)
    (hconv : EqualRankEventuallyIntegrable v ρ ell τ m)
    (k : ℤ) {F : RatFunc ℂ} (hF : F ∈ rationalEqualRankZetaSet v ρ ell τ m) :
    laurentToRatFunc (LaurentPolynomial.T k) * F ∈ rationalEqualRankZetaSet v ρ ell τ m := by
  rcases hF with ⟨w, z, Φ, hΦ, hΦc, hF⟩
  obtain ⟨w', z', Φ', f', hΦ', hΦc', hproj', hI⟩ :=
    exists_equalRank_JPSS_translate v ρ ell τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ
      (equalRankZetaKernel v ρ ell τ m w z Φ) hΦ hΦc
      (fun g s => equalRankZetaKernel_projection v ρ ell τ m hcovl hcovm w z Φ s g)
      (monomialShift v k)
  refine ⟨w', z', Φ', hΦ', hΦc', ?_⟩
  rw [map_mul, finitePlaceRationalGerm_laurent, hF]
  apply Germ.coe_eq.2
  filter_upwards [hconv w z Φ hΦ hΦc] with s hs
  have he : equalRankZetaKernel v ρ ell τ m w' z' Φ' (s : ℂ) = f' (s : ℂ) := by
    funext q
    obtain ⟨g, rfl⟩ := inverseCoset_surj (Gn.N (n+1) (Place.Completion (Place.fin v))) q
    exact (equalRankZetaKernel_projection v ρ ell τ m hcovl hcovm w' z' Φ' (s : ℂ) g).trans
      (hproj' g (s : ℂ)).symm
  change finitePlaceLaurentEvaluate v (LaurentPolynomial.T k) (s : ℂ) *
    equalRankZeta v ρ ell τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ (s : ℂ) =
      equalRankZeta v ρ ell τ m (leftUnipotentQuotientMeasure (n+1) v) w' z' Φ' (s : ℂ)
  rw [finitePlaceLaurentEvaluate, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
  change ((v.asIdeal.absNorm : ℂ) ^ (-(s : ℂ))) ^ k *
      equalRankZeta v ρ ell τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ (s : ℂ) = _
  rw [equalRankZeta, equalRankZeta, he, (hI (s : ℂ) hs).2, monomialShift_exponent v]

/-- The ordinary complex span of actual rational continuations is
already a Laurent module. -/
theorem laurent_mul_mem_rationalEqualRankZetaSpan (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ)
    (hcovl : ∀ (u : Gn.N (n+1) (Place.Completion (Place.fin v))) (w : V),
      ell (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n+1) u).val * ell w)
    (hcovm : ∀ (u : Gn.N (n+1) (Place.Completion (Place.fin v))) (z : W),
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n+1) u)⁻¹).val * m z)
    (hconv : EqualRankEventuallyIntegrable v ρ ell τ m)
    (a : LaurentPolynomial ℂ) {F : RatFunc ℂ} (hF : F ∈ rationalEqualRankZetaSpan v ρ ell τ m) :
    laurentToRatFunc a * F ∈ rationalEqualRankZetaSpan v ρ ell τ m := by
  have hm (k : ℤ) :
      ∀ z ∈ rationalEqualRankZetaSpan v ρ ell τ m,
        laurentToRatFunc (LaurentPolynomial.T k) * z ∈ rationalEqualRankZetaSpan v ρ ell τ m := by
    intro z hz
    change z ∈ Submodule.span ℂ (rationalEqualRankZetaSet v ρ ell τ m) at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      exact Submodule.subset_span (monomial_mul_mem_rationalEqualRankZetaSet v ρ ell τ m
        hcovl hcovm hconv k hx)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, add_mul]; exact Submodule.add_mem _ ha hb
  | C_mul_T k c =>
    have hc : laurentToRatFunc (LaurentPolynomial.C c : LaurentPolynomial ℂ) = RatFunc.C c := by
      rw [laurentToRatFunc, LaurentPolynomial.eval₂_C]
    rw [map_mul, hc, mul_assoc, ← RatFunc.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hm k F hF)

private theorem exists_cleared_numerator_of_mem (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ)
    (D : Polynomial ℂ)
    (hden : EqualRankCommonLaurentDenominator v ρ ell τ m D)
    {F : RatFunc ℂ} (hF : F ∈ rationalEqualRankZetaSpan v ρ ell τ m) :
    ∃ a : LaurentPolynomial ℂ, F = laurentToRatFunc a / (D : RatFunc ℂ) := by
  change F ∈ Submodule.span ℂ (rationalEqualRankZetaSet v ρ ell τ m) at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, z, Φ, hΦ, hΦc, hx⟩ := hx
    obtain ⟨a, ha⟩ := hden w z Φ hΦ hΦc
    exact ⟨a, finitePlaceRationalGerm_injective v (hx.trans ha.symm)⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    exact ⟨a+b, by rw [map_add, add_div]⟩
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨LaurentPolynomial.C c * a, ?_⟩
    rw [RatFunc.smul_eq_C_mul, map_mul, show laurentToRatFunc
      (LaurentPolynomial.C c : LaurentPolynomial ℂ) = RatFunc.C c from by
        rw [laurentToRatFunc, LaurentPolynomial.eval₂_C]]
    ring

/-- The normalized inverse polynomial generates precisely the ordinary
complex span of actual rational zeta continuations. The inputs here are
the common denominator and eventual integrability supplied by the adopted
`exists_equalRank_rationality`. -/
theorem rationalEqualRankZetaSpan_principal_fractionalIdeal (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ)
    (hcovl : ∀ (u : Gn.N (n+1) (Place.Completion (Place.fin v))) (w : V),
      ell (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n+1) u).val * ell w)
    (hcovm : ∀ (u : Gn.N (n+1) (Place.Completion (Place.fin v))) (z : W),
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n+1) u)⁻¹).val * m z)
    (hρ : IsSmooth ρ) (hl : ell ≠ 0) (hτ : IsSmooth τ) (hm : m ≠ 0)
    (hconv : EqualRankEventuallyIntegrable v ρ ell τ m)
    (D : Polynomial ℂ) (hD : D.eval 0 = 1)
    (hden : EqualRankCommonLaurentDenominator v ρ ell τ m D) :
    ∃ P : Polynomial ℂ, P.eval 0 = 1 ∧
      (rationalEqualRankZetaSpan v ρ ell τ m : Set (RatFunc ℂ)) =
        {z : RatFunc ℂ | ∃ a : LaurentPolynomial ℂ, z = laurentToRatFunc a / (P : RatFunc ℂ)} := by
  let I : Ideal (LaurentPolynomial ℂ) :=
    { carrier := {a | laurentToRatFunc a / (D : RatFunc ℂ) ∈ rationalEqualRankZetaSpan v ρ ell τ m}
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, add_div]
        exact Submodule.add_mem _ ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        change laurentToRatFunc (c * a) / (D : RatFunc ℂ) ∈ rationalEqualRankZetaSpan v ρ ell τ m
        rw [map_mul, mul_div_assoc]
        exact laurent_mul_mem_rationalEqualRankZetaSpan v ρ ell τ m hcovl hcovm hconv c ha }
  have hd0 : (D : RatFunc ℂ) ≠ 0 := RatFunc.algebraMap_ne_zero (by
    intro h
    rw [h, Polynomial.eval_zero] at hD
    exact zero_ne_one hD)
  have hdI : D.toLaurent ∈ I := by
    change laurentToRatFunc D.toLaurent / (D : RatFunc ℂ) ∈ rationalEqualRankZetaSpan v ρ ell τ m
    rw [laurentToRatFunc_toLaurent, div_self hd0]
    exact one_mem_rationalEqualRankZetaSpan v ρ ell τ m hcovl hcovm hρ hl hτ hm
  obtain ⟨P, hP, hI⟩ := exists_normalized_laurentFraction_generator D hD I hdI
  refine ⟨P, hP, ?_⟩
  rw [← hI]
  ext F
  constructor
  · intro hF
    obtain ⟨a, ha⟩ := exists_cleared_numerator_of_mem v ρ ell τ m D hden hF
    refine ⟨a, ?_, ha⟩
    change laurentToRatFunc a / (D : RatFunc ℂ) ∈ rationalEqualRankZetaSpan v ρ ell τ m
    rw [← ha]
    exact hF
  · rintro ⟨a, ha, rfl⟩
    exact ha

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
