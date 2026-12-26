module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.HarperCriterion
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.ImaginaryQuadratic
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.KummerSynthesis
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.MotzkinFiltration

/-!
# Euclidean Rings of Algebraic Integers: Weinberger–Lenstra & Motzkin–Samuel Classification

This module assembles the established classical and ERH-dependent theorems characterizing Euclidean
rings of algebraic integers `𝓞 K` across all algebraic number fields `K`:

1. **Quantitative Number-Field Artin Primitive Root Density (`numberField_artin_primitive_root_density`,
   Lenstra 1977, Theorems 3.1 & 4.6, Corollary 4.8)**:
   For every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, there exist constants `c > 0` and
   `X₀ ≥ 2` such that for every `x ≥ X₀`, `unitSurjectivePrimesUpTo K x` is finite and has
   cardinality at least `c * x / Real.log x`.
2. **Infinitude of Unit-Surjective Primes (`infinite_primes_surjective_units`,
   Lenstra 1977; Murty–Petersen 2013, Conjecture 1.2)**:
   For every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, infinitely many nonzero prime
   ideals `𝔭` of `𝓞 K` have surjective unit reduction `(𝓞 K)ˣ →* (𝓞 K ⧸ 𝔭.asIdeal)ˣ`.
3. **Weinberger–Lenstra PID-iff-Euclidean Equivalence (`weinberger_euclidean_conjecture`,
   `weinberger_isEuclideanDomain_iff`, Weinberger 1973; Lenstra 1977, Theorem 9.1)**:
   For every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, `𝓞 K` admits a compatible
   `EuclideanDomain` structure (`∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K))`,
   equivalently `IsEuclideanDomain (𝓞 K)`) if and only if `IsPrincipalIdealRing (𝓞 K)`.
4. **Finite-Unit-Group Classification (`exists_euclideanDomain_of_not_infinite_units_iff`,
   Motzkin 1949; Samuel 1971; independent of ERH)** and **Complete Classification
   (`exists_euclideanDomain_ringOfIntegers_iff`, `isEuclideanDomain_ringOfIntegers_iff`)**:
   For every algebraic number field `K`, `𝓞 K` is a Euclidean domain if and only if
   `IsPrincipalIdealRing (𝓞 K) ∧ (Infinite (𝓞 K)ˣ ∨ (NumberField.discr K).natAbs ≤ 11)`.

**Provenance note on ERH usage:** `exists_euclideanDomain_of_not_infinite_units_iff`,
`MotzkinFiltration`, `ImaginaryQuadratic`, `LargeSieve` (which privately imports only the
ERH-independent helpers `ExtendedRiemannHypothesis.Primes.Digit.{Balance,Coord}`), and
`HarperCriterion` have no dependency on `dedekindZeta_criticalLine`. `KummerDensity`'s Range 1
Chebotarev lower bound uses `ExtendedRiemannHypothesis.Primes.{frobAnalytic, chebotarev}`
(`openai/math` commit `0a7d702b`). The density and infinite-unit / complete classification theorems
(`numberField_artin_primitive_root_density`, `infinite_primes_surjective_units`,
`weinberger_euclidean_conjecture`, `exists_euclideanDomain_ringOfIntegers_iff`) derive their
Dedekind-zeta zero-free half-plane from the adapted upstream theorem
`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
(`openai/math` commit `0a7d702b`), matching the classical GRH/ERH proofs of Weinberger (1973) and
Lenstra (1977).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EuclideanNumberFields

open NumberField IsDedekindDomain

/-- **Quantitative Number-Field Artin Primitive Root Density** (Lenstra 1977, Theorems 3.1 & 4.6, Corollary 4.8; via `ExtendedRiemannHypothesis.dedekindZeta_criticalLine`):
for every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, there exist `c > 0` and `X₀ ≥ 2`
such that for all `x ≥ X₀`, the set `unitSurjectivePrimesUpTo K x` of nonzero prime ideals `𝔭` of
`𝓞 K` with `(Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x` and surjective unit reduction
`(𝓞 K)ˣ →* (𝓞 K ⧸ 𝔭.asIdeal)ˣ` is finite of cardinality at least `c * x / Real.log x`
(establishing a positive lower-density bound of order `x / log x` and implying both the
`x / (log x) ^ 2` threshold of `harper_murty_criterion` and Murty–Petersen 2013, Conjecture 1.2). -/
theorem numberField_artin_primitive_root_density (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] :
    ∃ c X₀ : ℝ, 0 < c ∧ 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        (unitSurjectivePrimesUpTo K x).Finite ∧
          c * x / Real.log x ≤ ((unitSurjectivePrimesUpTo K x).ncard : ℝ) :=
  numberField_artin_primitive_root_density_proved K

/-- **Infinitude of Unit-Surjective Primes** (Lenstra 1977; Murty–Petersen 2013, Conjecture 1.2; via `ExtendedRiemannHypothesis.dedekindZeta_criticalLine`):
for every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, there are infinitely many nonzero
prime ideals `𝔭` of `𝓞 K` such that `(𝓞 K)ˣ` maps surjectively onto `(𝓞 K ⧸ 𝔭.asIdeal)ˣ`. -/
theorem infinite_primes_surjective_units (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] :
    {𝔭 : HeightOneSpectrum (𝓞 K) | IsUnitSurjectivePrime K 𝔭}.Infinite := by
  intro hfin
  obtain ⟨c, X₀, hc_pos, _, hbound⟩ := numberField_artin_primitive_root_density K
  let N : ℕ := {𝔭 : HeightOneSpectrum (𝓞 K) | IsUnitSurjectivePrime K 𝔭}.ncard
  let u : ℝ := 2 * ((N : ℝ) + 1) / c + 2
  let x : ℝ := max X₀ (Real.exp u)
  have hx_ge_X₀ : X₀ ≤ x := le_max_left _ _
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hx_ge_exp : Real.exp u ≤ x := le_max_right _ _
  have hx_gt1 : 1 < x := (Real.one_lt_exp_iff.mpr hu_pos).trans_le hx_ge_exp
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
  set t : ℝ := Real.log x
  have ht_ge : u ≤ t := by
    have h := Real.log_le_log (Real.exp_pos u) hx_ge_exp
    rwa [Real.log_exp] at h
  have ht_pos : 0 < t := lt_of_lt_of_le hu_pos ht_ge
  have hexp_quad : t ^ 2 / 2 < x := by
    have h4 := Real.sum_le_exp_of_nonneg ht_pos.le 4
    have hex : x = Real.exp t := (Real.exp_log (zero_lt_one.trans hx_gt1)).symm
    rw [hex]
    have hcalc : ∑ i ∈ Finset.range 4, t ^ i / (Nat.factorial i : ℝ) =
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      ring
    linarith [pow_pos ht_pos 3]
  have hx_gt : (N : ℝ) < c * x / Real.log x := by
    rw [lt_div_iff₀ hlog_pos]
    have htu : u * t ≤ t ^ 2 := by nlinarith
    have hcx : c * (u * t / 2) < c * x := mul_lt_mul_of_pos_left (by linarith) hc_pos
    have hcu : c * (u * t / 2) = ((N : ℝ) + 1) * t + c * t := by
      dsimp [u]
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp [hc_ne]
    nlinarith [mul_pos hc_pos ht_pos]
  obtain ⟨_, hcard_ge⟩ := hbound x hx_ge_X₀
  have hsub : unitSurjectivePrimesUpTo K x ⊆
      {𝔭 : HeightOneSpectrum (𝓞 K) | IsUnitSurjectivePrime K 𝔭} :=
    fun _ h => h.1
  have hncard_le : (unitSurjectivePrimesUpTo K x).ncard ≤ N :=
    Set.ncard_le_ncard hsub hfin
  have hcast_le : ((unitSurjectivePrimesUpTo K x).ncard : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hncard_le
  linarith

/-- **Weinberger–Lenstra Theorem** (Weinberger 1973; Lenstra 1977, Theorem 9.1; Murty–Petersen 2013, Conjecture 1.1; via `ExtendedRiemannHypothesis.dedekindZeta_criticalLine`):
for every algebraic number field `K` whose ring of integers `𝓞 K` has infinitely many units
(`Infinite (𝓞 K)ˣ`), `𝓞 K` admits a `EuclideanDomain` structure extending its canonical `CommRing`
structure if and only if `𝓞 K` is a Principal Ideal Domain (`IsPrincipalIdealRing (𝓞 K)`). -/
theorem weinberger_euclidean_conjecture (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] :
    (∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K))) ↔
      IsPrincipalIdealRing (𝓞 K) := by
  constructor
  · exact isPrincipalIdealRing_of_exists_euclideanDomain
  · intro hPID
    have _ : IsPrincipalIdealRing (𝓞 K) := hPID
    obtain ⟨c, X₀, hc_pos, hX₀_ge2, hbound⟩ := numberField_artin_primitive_root_density K
    let X₁ : ℝ := max X₀ (Real.exp 1)
    have hX₁_ge2 : 2 ≤ X₁ := hX₀_ge2.trans (le_max_left _ _)
    have hEucl : IsEuclideanDomain (𝓞 K) := by
      refine harper_murty_criterion K ⟨c, X₁, hc_pos, hX₁_ge2, ?_⟩
      intro x hx
      have hx_ge_X₀ : X₀ ≤ x := (le_max_left _ _).trans hx
      have hx_ge_e : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
      obtain ⟨hfin, hcard⟩ := hbound x hx_ge_X₀
      refine ⟨hfin, ?_⟩
      have hlog_ge1 : 1 ≤ Real.log x := by
        have h := Real.log_le_log (Real.exp_pos 1) hx_ge_e
        rwa [Real.log_exp] at h
      have hx_nn : 0 ≤ x := by linarith
      have hdiv_le : c * x / (Real.log x) ^ 2 ≤ c * x / Real.log x := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
        nlinarith [mul_nonneg hc_pos.le hx_nn]
      exact hdiv_le.trans hcard
    exact (isEuclideanDomain_ringOfIntegers_iff_exists_euclideanDomain K).mp hEucl

/-- Textbook `IsEuclideanDomain` form of the **Weinberger–Lenstra Theorem** (Weinberger 1973; Lenstra 1977, Theorem 9.1). -/
theorem weinberger_isEuclideanDomain_iff (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] :
    IsEuclideanDomain (𝓞 K) ↔ IsPrincipalIdealRing (𝓞 K) := by
  rw [isEuclideanDomain_ringOfIntegers_iff_exists_euclideanDomain, weinberger_euclidean_conjecture]

/-- Classification of Euclidean rings of algebraic integers in the finite-unit-group regime
(`¬ Infinite (𝓞 K)ˣ`, comprising `ℚ` and imaginary quadratic fields): `𝓞 K` admits a compatible
`EuclideanDomain` structure if and only if `(NumberField.discr K).natAbs ≤ 11`. -/
theorem exists_euclideanDomain_of_not_infinite_units_iff
    (K : Type*) [Field K] [NumberField K] (hfin : ¬ Infinite (𝓞 K)ˣ) :
    (∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K))) ↔
      (NumberField.discr K).natAbs ≤ 11 :=
  exists_euclideanDomain_of_not_infinite_units_iff_proved K hfin

/-- **Complete Classification of Euclidean Rings of Algebraic Integers**:
for every algebraic number field `K`, the ring of integers `𝓞 K` admits a compatible
`EuclideanDomain` structure if and only if `𝓞 K` is a Principal Ideal Domain and either `(𝓞 K)ˣ` is
infinite (unit rank at least `1`) or `|disc(K)| ≤ 11` (`ℚ` with `disc = 1`, or the five
norm-Euclidean imaginary quadratic fields of discriminants `-3, -4, -7, -8, -11`). -/
theorem exists_euclideanDomain_ringOfIntegers_iff
    (K : Type*) [Field K] [NumberField K] :
    (∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K))) ↔
      IsPrincipalIdealRing (𝓞 K) ∧
        (Infinite (𝓞 K)ˣ ∨ (NumberField.discr K).natAbs ≤ 11) := by
  by_cases hinf : Infinite (𝓞 K)ˣ
  · have : Infinite (𝓞 K)ˣ := hinf
    rw [weinberger_euclidean_conjecture K]
    exact ⟨fun h => ⟨h, Or.inl hinf⟩, fun h => h.1⟩
  · constructor
    · intro hE
      exact ⟨isPrincipalIdealRing_of_exists_euclideanDomain hE,
        Or.inr ((exists_euclideanDomain_of_not_infinite_units_iff K hinf).mp hE)⟩
    · rintro ⟨_, hdiscr⟩
      rcases hdiscr with hinf' | hle
      · exact False.elim (hinf hinf')
      · exact (exists_euclideanDomain_of_not_infinite_units_iff K hinf).mpr hle

/-- Textbook `IsEuclideanDomain` form of the **Complete Classification of Euclidean Number Fields**. -/
theorem isEuclideanDomain_ringOfIntegers_iff
    (K : Type*) [Field K] [NumberField K] :
    IsEuclideanDomain (𝓞 K) ↔
      IsPrincipalIdealRing (𝓞 K) ∧
        (Infinite (𝓞 K)ˣ ∨ (NumberField.discr K).natAbs ≤ 11) := by
  rw [isEuclideanDomain_ringOfIntegers_iff_exists_euclideanDomain,
    exists_euclideanDomain_ringOfIntegers_iff]

end TruthMines.Core.NumberTheory.EuclideanNumberFields
