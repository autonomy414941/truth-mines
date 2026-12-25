module

public import TruthMines.Core.NumberTheory.EuclideanNumberFields.KummerDensity

/-!
# Four-Range Analytic & Sieve Synthesis and Universe Transfer for Quantitative Artin Density

This module completes the ERH-dependent proof of the Weinberger–Lenstra quantitative
number-field Artin primitive-root density theorem (`numberField_artin_primitive_root_density_proved`,
Lenstra 1977, Theorems 3.1 & 4.6, Corollary 4.8) for every algebraic number field
`(K : Type*) [Field K] [NumberField K] [Infinite (𝓞 K)ˣ]` via
`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`, by combining:

1. **Lagrange Four-Range Dichotomy (`nonSurjective_ones_dichotomy`)**:
   Every degree-one prime `𝔭 ∈ ones K₀ p` failing `IsUnitSurjectivePrime K₀ 𝔭` either satisfies
   `failsAtPrime K₀ 𝔭 ℓ` for some prime `ℓ ≤ Y₂` (split into `ℓ ≤ Z₀`, `Z₀ < ℓ ≤ Y₁`, and
   `Y₁ < ℓ ≤ Y₂`) or has `Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤ p.val / (Y₂ + 1)`.
2. **Range 2 Uniform ERH Upper Bound (`range2_kummerStep_upper_bound`)**:
   Lifts `failsAtPrime K₀ 𝔭 ℓ` (`Z₀ < ℓ ≤ Y₁ := ⌊√x / (log x)^4⌋₊`) to complete splitting in
   `H_ℓ = kummerStep K₀ ℓ (kummerRoot ε ℓ)` via `IsArithFrobAt.exists_of_isInvariant` and
   `Primes.weight_push`, applies `UniformDegreeOnePrimeBound.degreeOne_primes_count_le_of_erh` together with
   `kummerStep_finrank_and_discr`, and telescopes `∑_{ℓ > Z₀} 1 / (ℓ (ℓ - 1)) ≤ 1 / Z₀`.
3. **Range 3 Selberg Sieve + Effective Chebyshev Bound (`range3_sieve_upper_bound`)**:
   Bounds `#{p ≤ x : p ≡ 1 (mod ℓ)}` for `Y₁ < ℓ ≤ Y₂ := ⌊√x (log x)^4⌋₊` via
   `Sieve.linearFormsPrimeCount_one_le_of_cutoff` (`z = ⌊x^{1/8}⌋₊`) and dyadic block summation
   with `ExplicitPrimeBounds.chebyshev_psi_le`.
4. **Range 4 Small-Image Bound (`range4_small_range_upper_bound`)**:
   Bounds degree-one primes with `|(Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range| ≤ p / (Y₂ + 1)` via
   `HarperCriterion.card_primes_small_unitRange_le`.
5. **Four-Range Synthesis & Universe Transfer (`numberField_artin_primitive_root_density_proved`)**:
   Combines Ranges 1–4 on `K₀ : IntermediateField ℚ ℂ` and transfers across universes via
   `IsAlgClosed.lift` and `UniverseTransfer.image_unitSurjectivePrimesUpTo_eq`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EuclideanNumberFields

open Filter Polynomial NumberField IsDedekindDomain IntermediateField
open scoped Classical Topology BigOperators Algebra
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Prime.PIT
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory.Sieve
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds

/-! ## Section 4A: Lagrange Four-Range Dichotomy and Unramifiedness by Discriminant Non-Divisibility -/

/-- If a rational prime `p` does not divide `(NumberField.discr F).natAbs`, every place
`v ∈ pPlaces F p` is unramified (`v.e = 1`). -/
lemma ramificationIdx_eq_one_of_not_dvd_natAbs_discr
    {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ (NumberField.discr F).natAbs) {v : FinPlace F} (hv : v ∈ pPlaces F p) :
    v.e = 1 := by
  have hnd_int : ¬ (p : ℤ) ∣ NumberField.discr F := by
    rw [Int.natCast_dvd]
    exact hnd
  have hun := (NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F)
    (Nat.prime_iff_prime_int.mp hp)).mp hnd_int
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  exact hun.ramificationIdx_eq_one ⟨by rw [v.under_int, hvp]⟩

/-- **Lagrange Four-Range Dichotomy (`nonSurjective_ones_dichotomy`)**:
for any number field `K`, rational prime `p : Nat.Primes`, degree-one prime ideal `𝔭 ∈ ones K p`,
and cutoff `Y₂ : ℕ`, if `¬ IsUnitSurjectivePrime K 𝔭`, then either `failsAtPrime K 𝔭 ℓ` holds for
some `ℓ ≤ Y₂`, or `Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤ p.val / (Y₂ + 1)`. -/
lemma nonSurjective_ones_dichotomy
    {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {𝔭 : FinPlace K}
    (h𝔭 : 𝔭 ∈ ones K p) (Y₂ : ℕ) (hnot : ¬ IsUnitSurjectivePrime K 𝔭) :
    (∃ ℓ : ℕ, ℓ ≤ Y₂ ∧ failsAtPrime K 𝔭 ℓ) ∨
      Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤ p.val / (Y₂ + 1) := by
  have h𝔭_p : 𝔭.resPrime = p := Primes.mem_pPlaces_iff.mp (Finset.mem_filter.mp h𝔭).1
  have h𝔭_f : 𝔭.f = 1 := (Finset.mem_filter.mp h𝔭).2
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭.asIdeal 𝔭.ne_bot
  let _ : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ 𝔭.asIdeal)
  have hcard_F : Fintype.card (𝓞 K ⧸ 𝔭.asIdeal) = p.val := by
    rw [← Nat.card_eq_fintype_card]
    change Ideal.absNorm 𝔭.asIdeal = p.val
    rw [𝔭.absNorm_eq, h𝔭_f, pow_one, h𝔭_p]
  let G := (𝓞 K ⧸ 𝔭.asIdeal)ˣ
  have hcard_G : Nat.card G = p.val - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard_F]
  let R : Subgroup G := (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range
  have hlagrange : Nat.card R * R.index = p.val - 1 :=
    (Subgroup.card_mul_index R).trans hcard_G
  have hp_ge2 : 2 ≤ p.val := p.prop.two_le
  have hR_ne_top : R ≠ ⊤ := by
    intro htop
    apply hnot
    intro y
    have hy : y ∈ R := htop ▸ Subgroup.mem_top y
    exact hy
  have hind_ne1 : R.index ≠ 1 := mt Subgroup.index_eq_one.mp hR_ne_top
  have hind_ne0 : R.index ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlagrange
    omega
  obtain ⟨ℓ, hℓ_prime, hℓ_dvd_ind⟩ := Nat.exists_prime_and_dvd hind_ne1
  by_cases hℓ_le : ℓ ≤ Y₂
  · left
    refine ⟨ℓ, hℓ_le, hℓ_prime, ?_, ?_⟩
    · rw [h𝔭_p]
      exact hℓ_dvd_ind.trans ⟨Nat.card R, by rw [mul_comm]; exact hlagrange.symm⟩
    · intro u
      rw [h𝔭_p]
      rcases hℓ_dvd_ind with ⟨k, hk⟩
      have hdiv_eq : (p.val - 1) / ℓ = Nat.card R * k := by
        have h1 : p.val - 1 = ℓ * (Nat.card R * k) := by
          rw [← hlagrange, hk]; ring
        rw [h1, Nat.mul_div_cancel_left _ hℓ_prime.pos]
      rw [hdiv_eq]
      let _ : Fintype R := Fintype.ofFinite R
      let y : R := ⟨(Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom) u, ⟨u, rfl⟩⟩
      have hy_pow : y ^ Nat.card R = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hy_pow_k : y ^ (Nat.card R * k) = 1 := by
        rw [pow_mul, hy_pow, one_pow]
      exact congrArg Subtype.val hy_pow_k
  · right
    have hY_le_ind : Y₂ + 1 ≤ R.index := by
      have hℓ_le_ind : ℓ ≤ R.index := Nat.le_of_dvd (Nat.pos_of_ne_zero hind_ne0) hℓ_dvd_ind
      omega
    have hmul_le : Nat.card R * (Y₂ + 1) ≤ p.val := by
      calc
        Nat.card R * (Y₂ + 1) ≤ Nat.card R * R.index := Nat.mul_le_mul_left _ hY_le_ind
        _ = p.val - 1 := hlagrange
        _ ≤ p.val := Nat.sub_le _ _
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos Y₂)).mpr hmul_le

/-! ## Section 4B: Range 2 Uniform ERH Upper Bound on Kummer Step Fields `H_ℓ` -/

/-- Abstract relative Frobenius root-fixing and splitting lemma on bare `Type*` number fields
`K₀ ⊆ H`: if `H / K₀` is Galois and generated over `K₀` by `{ζ, α}` (`ζ^ℓ = 1`, `α^ℓ = ε`),
`𝔭 ∈ ones K₀ p` (`p ≠ ℓ`) satisfies `failsAtPrime K₀ 𝔭 ℓ`, and `w ∈ pPlaces H p` lies over `𝔭`,
then `w.f = 1` (`w ∈ ones H p`). -/
lemma abstract_kummerStep_place_mem_ones
    {K₀ H : Type*} [Field K₀] [Field H] [NumberField K₀] [NumberField H]
    [Algebra K₀ H] [IsGalois K₀ H]
    (ε : (𝓞 K₀)ˣ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (ζ α : H) (hζ : ζ ^ ℓ = 1) (hα : α ^ ℓ = algebraMap K₀ H (ε : K₀))
    (hgen : Algebra.adjoin K₀ ({ζ, α} : Set H) = ⊤)
    {p : Nat.Primes} (hpℓ : p.val ≠ ℓ)
    {𝔭 : FinPlace K₀} (h𝔭_ones : 𝔭 ∈ ones K₀ p) (hfail : failsAtPrime K₀ 𝔭 ℓ)
    {w : FinPlace H} (hw_p : w ∈ pPlaces H p.val)
    (hw_comap : w.comap (algebraMap K₀ H) = 𝔭) :
    w ∈ ones H p := by
  have hw_res : w.resPrime = p := Primes.mem_pPlaces_iff.mp hw_p
  have hw_ne_ℓ : w.resPrime.val ≠ ℓ := by rwa [hw_res]
  have h𝔭_res : 𝔭.resPrime = p := Primes.mem_pPlaces_iff.mp (Finset.mem_filter.mp h𝔭_ones).1
  have h𝔭_f : 𝔭.f = 1 := (Finset.mem_filter.mp h𝔭_ones).2
  refine Finset.mem_filter.mpr ⟨hw_p, ?_⟩
  have _ : Finite (𝓞 H ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K₀) Gal(H/K₀) w.asIdeal
  have hcard_base : Nat.card (𝓞 K₀ ⧸ w.asIdeal.under (𝓞 K₀)) = p.val := by
    change Ideal.absNorm (w.comap (algebraMap K₀ H)).asIdeal = p.val
    rw [hw_comap, 𝔭.absNorm_eq, h𝔭_f, pow_one, h𝔭_res]
  have hσ_frob : ∀ y : 𝓞 H, σ • y - y ^ p.val ∈ w.asIdeal := by
    intro y
    have h := hσ y
    rwa [hcard_base] at h
  rcases hfail with ⟨_, hℓ_dvd_𝔭, hpow_all⟩
  rw [h𝔭_res] at hℓ_dvd_𝔭 hpow_all
  have hp_ge2 : 2 ≤ p.val := p.prop.two_le
  have hmul_div : ℓ * ((p.val - 1) / ℓ) = p.val - 1 := Nat.mul_div_cancel' hℓ_dvd_𝔭
  have hp_eq : (p.val - 1) + 1 = p.val := by omega
  -- Helper showing `σ` fixes any `θ : 𝓞 H` with `θ ^ ℓ = (u : 𝓞 H)` for `u : (𝓞 H)ˣ` fixed by `σ`
  -- and `(u : 𝓞 H) ^ ((p - 1) / ℓ) - 1 ∈ w.asIdeal`
  have hfix_root :
      ∀ (u : (𝓞 H)ˣ), σ • (u : 𝓞 H) = (u : 𝓞 H) →
        (u : 𝓞 H) ^ ((p.val - 1) / ℓ) - 1 ∈ w.asIdeal →
        ∀ (θ : 𝓞 H), θ ^ ℓ = (u : 𝓞 H) → σ • θ = θ := by
    intro u hu_fix hu_congr θ hθ
    have hθ_p1 : θ ^ (p.val - 1) - 1 ∈ w.asIdeal := by
      have hpow_eq : θ ^ (p.val - 1) = (u : 𝓞 H) ^ ((p.val - 1) / ℓ) := by
        conv_lhs => rw [← hmul_div, pow_mul, hθ]
      rwa [hpow_eq]
    have hθ_p : θ ^ p.val - θ ∈ w.asIdeal := by
      have hfac : θ ^ p.val - θ = θ * (θ ^ (p.val - 1) - 1) := by
        conv_lhs => rw [← hp_eq, pow_succ']
        ring
      rw [hfac]; exact w.asIdeal.mul_mem_left θ hθ_p1
    have hσ_sub : σ • θ - θ ∈ w.asIdeal := by
      have hsum := w.asIdeal.add_mem (hσ_frob θ) hθ_p
      have hEq : (σ • θ - θ ^ p.val) + (θ ^ p.val - θ) = σ • θ - θ := by ring
      rwa [hEq] at hsum
    let θ_inv : 𝓞 H := θ ^ (ℓ - 1) * ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H)
    have hθ_mul_inv : θ * θ_inv = 1 := by
      dsimp [θ_inv]; rw [← mul_assoc]
      have hpow_ell : θ * θ ^ (ℓ - 1) = θ ^ ℓ := by
        have hℓ1 : 1 + (ℓ - 1) = ℓ := by have := hℓ.one_le; omega
        conv_rhs => rw [← hℓ1, pow_add, pow_one]
      rw [hpow_ell, hθ]; exact Units.mul_inv u
    let z : 𝓞 H := (σ • θ) * θ_inv
    have hz_sub : z - 1 ∈ w.asIdeal := by
      have hfac : z - 1 = (σ • θ - θ) * θ_inv := by dsimp [z]; rw [sub_mul, hθ_mul_inv]
      rw [hfac]; exact w.asIdeal.mul_mem_right θ_inv hσ_sub
    have hz_pow : z ^ ℓ = 1 := by
      dsimp [z, θ_inv]; rw [mul_pow, mul_pow]
      have hsmul_pow : (σ • θ) ^ ℓ = (u : 𝓞 H) := by
        have hhom : ((σ • θ) ^ ℓ : 𝓞 H) = σ • (θ ^ ℓ) := by
          apply Subtype.ext; change (σ (θ : H)) ^ ℓ = σ (((θ ^ ℓ : 𝓞 H) : H)); rw [← map_pow]; rfl
        rw [hhom, hθ, hu_fix]
      have hinv_pow : (θ ^ (ℓ - 1)) ^ ℓ * (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) ^ ℓ) = ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) := by
        rw [← pow_mul, mul_comm (ℓ - 1) ℓ, pow_mul, hθ]
        have hcancel : (u : 𝓞 H) * ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) = 1 := Units.mul_inv u
        have hℓ_split : ℓ = (ℓ - 1) + 1 := by have := hℓ.one_le; omega
        conv_lhs => rw [show (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) ^ ℓ) =
          (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) ^ (ℓ - 1)) * ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) by
            conv_lhs => rw [hℓ_split, pow_add, pow_one]]
        rw [← mul_assoc, ← mul_pow, hcancel, one_pow, one_mul]
      rw [hsmul_pow, hinv_pow]; exact Units.mul_inv u
    have hz1 : z = 1 := eq_one_of_pow_prime_eq_one_of_sub_one_mem hℓ hw_ne_ℓ hz_pow hz_sub
    calc
      σ • θ = (σ • θ) * 1 := (mul_one _).symm
      _ = (σ • θ) * (θ_inv * θ) := by rw [mul_comm θ_inv θ, hθ_mul_inv]
      _ = z * θ := (mul_assoc _ _ _).symm
      _ = 1 * θ := by rw [hz1]
      _ = θ := one_mul _
  -- Apply `hfix_root` to `ζ` (`u = 1`) and `α` (`u = map ε`)
  let θ_ζ : 𝓞 H := ⟨ζ, IsIntegral.of_pow hℓ.pos (hζ.symm ▸ isIntegral_one)⟩
  have hσ_ζ : σ ζ = ζ := by
    have h1 := hfix_root 1 (Subtype.ext (map_one σ))
      (by rw [Units.val_one, one_pow, sub_self]; exact w.asIdeal.zero_mem)
      θ_ζ (Subtype.ext hζ)
    exact congrArg Subtype.val h1
  let j : 𝓞 K₀ →+* 𝓞 H := RingOfIntegers.mapRingHom (algebraMap K₀ H)
  let u_ε : (𝓞 H)ˣ := Units.map j.toMonoidHom ε
  have hu_ε_fix : σ • (u_ε : 𝓞 H) = (u_ε : 𝓞 H) := Subtype.ext (σ.commutes (ε : K₀))
  have hu_ε_congr : (u_ε : 𝓞 H) ^ ((p.val - 1) / ℓ) - 1 ∈ w.asIdeal := by
    have hq1 := hpow_all ε
    have hval1 : Ideal.Quotient.mk 𝔭.asIdeal (((ε : 𝓞 K₀) ^ ((p.val - 1) / ℓ)) - 1) = 0 := by
      rw [map_sub, map_one, map_pow]
      have hqval : (Ideal.Quotient.mk 𝔭.asIdeal (ε : 𝓞 K₀)) ^ ((p.val - 1) / ℓ) = 1 := by
        simpa using congrArg Units.val hq1
      rw [hqval, sub_self]
    have hmem_𝔭 : (ε : 𝓞 K₀) ^ ((p.val - 1) / ℓ) - 1 ∈ 𝔭.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp hval1
    rw [← hw_comap, FinPlace.mem_comap_asIdeal, map_sub, map_one, map_pow] at hmem_𝔭
    exact hmem_𝔭
  let θ_α : 𝓞 H := ⟨α, IsIntegral.of_pow hℓ.pos (hα.symm ▸ (u_ε : 𝓞 H).2)⟩
  have hσ_α : σ α = α := by
    have h1 := hfix_root u_ε hu_ε_fix hu_ε_congr θ_α (Subtype.ext hα)
    exact congrArg Subtype.val h1
  -- Since `Algebra.adjoin K₀ {ζ, α} = ⊤`, `σ = 1` on all of `H`
  have hσ_id : ∀ z : H, σ z = z := by
    let E_eq : Subalgebra K₀ H := AlgHom.equalizer σ.toAlgHom (AlgHom.id K₀ H)
    have htop_le : (⊤ : Subalgebra K₀ H) ≤ E_eq := by
      rw [← hgen, Algebra.adjoin_le_iff]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | h2
      · exact hσ_ζ
      · rw [Set.mem_singleton_iff.mp h2]; exact hσ_α
    intro z
    exact htop_le (Algebra.mem_top : z ∈ ⊤)
  rw [← Primes.pow_fixed_iff, hw_res]
  intro y
  have hsy : σ • y = y := Subtype.ext (hσ_id (y : H))
  simpa only [hsy] using hσ_frob y

/-- Telescoping reciprocal-product sum `∑_{m ∈ Ioc Z Y} 1 / (m * (m - 1)) ≤ 1 / Z` for `Z ≥ 1`. -/
lemma sum_Ioc_inv_mul_pred_le {Z : ℕ} (hZ : 1 ≤ Z) (Y : ℕ) :
    (∑ m ∈ Finset.Ioc Z Y, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) ≤ 1 / (Z : ℝ) := by
  have hstrong :
      ∀ n : ℕ,
        (∑ m ∈ Finset.Ioc Z n, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) ≤
          if Z ≤ n then 1 / (Z : ℝ) - 1 / (n : ℝ) else 0 := by
    intro n
    induction n with
    | zero =>
        have hnot : ¬ Z ≤ 0 := by omega
        simp [hnot]
    | succ k ih =>
        by_cases hZk : Z ≤ k
        · have hZk1 : Z ≤ k + 1 := Nat.le_succ_of_le hZk
          rw [Finset.sum_Ioc_succ_top hZk]
          simp only [hZk1, ↓reduceIte]
          simp only [hZk, ↓reduceIte] at ih
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le zero_lt_one (hZ.trans hZk))
          have hterm :
              (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) =
                1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            have hc : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
            rw [hc]
            have hc2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            rw [hc2]
            field_simp [hk_pos.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']
            ring
          rw [hterm]
          linarith only [ih]
        · by_cases hZk1 : Z ≤ k + 1
          · have hZ_eq : Z = k + 1 := by omega
            subst hZ_eq
            simp
          · have hemp : Finset.Ioc Z (k + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
            simp [hemp, hZk1]
  refine (hstrong Y).trans ?_
  by_cases hZY : Z ≤ Y
  · simp only [hZY, ↓reduceIte]
    have : (0 : ℝ) ≤ 1 / (Y : ℝ) := by positivity
    linarith only [this]
  · simp only [hZY, ↓reduceIte]
    positivity

private lemma range2_erh_rewrite {dK dH C x L s discL : ℝ} (hdH : dH ≠ 0) :
    (dK / dH) * (C * (x / L + s * L * (dH + discL))) =
      (dK * C) * (1 / dH) * (x / L) + (dK * C) * (s * L * (1 + discL / dH)) := by
  field_simp [hdH]

private lemma abstract_two_step_adjoin_eq_top
    {K₀ C H : Type*} [Field K₀] [Field C] [Field H]
    [Algebra K₀ C] [Algebra C H] [Algebra K₀ H] [IsScalarTower K₀ C H]
    (ζ : C) (α : H)
    (hC_alg : Algebra.adjoin K₀ ({ζ} : Set C) = ⊤)
    (hH_alg : Algebra.adjoin C ({α} : Set H) = ⊤) :
    Algebra.adjoin K₀ ({algebraMap C H ζ, α} : Set H) = ⊤ := by
  rw [eq_top_iff]
  let S_sub : Subalgebra K₀ H := Algebra.adjoin K₀ ({algebraMap C H ζ, α} : Set H)
  have hζ_S : algebraMap C H ζ ∈ S_sub := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hα_S : α ∈ S_sub :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let C_pull : Subalgebra K₀ C := S_sub.comap (IsScalarTower.toAlgHom K₀ C H)
  have hC_top : (⊤ : Subalgebra K₀ C) ≤ C_pull := by
    rw [← hC_alg, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hζ_S
  let S_sub_C : Subalgebra C H :=
    { S_sub with algebraMap_mem' := fun y => hC_top (Algebra.mem_top : y ∈ ⊤) }
  have hH_top : (⊤ : Subalgebra C H) ≤ S_sub_C := by
    rw [← hH_alg, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hα_S
  intro z _
  exact hH_top (Algebra.mem_top : z ∈ ⊤)

private lemma exists_kummerStep_witness
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀))
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ (H : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ H) (i_ℓ : K₀ →+* H)
      (ζ_H α_H : H),
      @IsGalois K₀ _ H _ i_ℓ.toAlgebra ∧
      ζ_H ^ ℓ = 1 ∧
      α_H ^ ℓ = i_ℓ (ε : K₀) ∧
      @Algebra.adjoin K₀ H _ _ i_ℓ.toAlgebra ({ζ_H, α_H} : Set H) = ⊤ ∧
      ℓ * (ℓ - 1) ≤ Module.finrank ℚ H ∧
      (NumberField.discr H).natAbs ∣
        (ℓ ^ 2 * (NumberField.discr K₀).natAbs) ^ (Module.finrank ℚ H) := by
  have hα_pow : (kummerRoot ε ℓ) ^ ℓ = ((ε : K₀) : ℂ) := kummerRoot_pow ε hℓ.pos
  obtain ⟨hfdC, hfdH⟩ := finiteDimensional_kummerStep K₀ ε hℓ hα_pow
  have _ : FiniteDimensional ℚ (kummerCyclotomic K₀ ℓ) := hfdC
  have _ : FiniteDimensional ℚ (kummerStep K₀ ℓ (kummerRoot ε ℓ)) := hfdH
  obtain ⟨hgalKH, _, hdegHQ_ge, hdiscrH_dvd⟩ :=
    kummerStep_finrank_and_discr K₀ ε hε_prim hℓ hα_pow
  let hAlgKC : Algebra K₀ (kummerCyclotomic K₀ ℓ) :=
    (IntermediateField.inclusion (le_kummerCyclotomic K₀ ℓ)).toRingHom.toAlgebra
  let hAlgCH : Algebra (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ (kummerRoot ε ℓ)) :=
    (IntermediateField.inclusion
      (kummerCyclotomic_le_kummerStep K₀ ℓ (kummerRoot ε ℓ))).toRingHom.toAlgebra
  let i_ℓ : K₀ →+* kummerStep K₀ ℓ (kummerRoot ε ℓ) :=
    (IntermediateField.inclusion (le_kummerStep K₀ ℓ (kummerRoot ε ℓ))).toRingHom
  let hAlgKH : Algebra K₀ (kummerStep K₀ ℓ (kummerRoot ε ℓ)) := i_ℓ.toAlgebra
  have hTower : @IsScalarTower K₀ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ (kummerRoot ε ℓ))
      hAlgKC.toSMul hAlgCH.toSMul hAlgKH.toSMul :=
    @IsScalarTower.of_algebraMap_eq K₀ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ (kummerRoot ε ℓ))
      _ _ _ hAlgKC hAlgCH hAlgKH fun _ => Subtype.ext rfl
  obtain ⟨_, hC_alg⟩ := adjoinComplex_adjoin_eq_top K₀ (isIntegral_rat_primRootComplex hℓ.ne_zero)
  have hint_ε_Z : IsIntegral ℤ (((ε : K₀) : ℂ)) :=
    IsIntegral.map K₀.val.toRingHom.toIntAlgHom (ε : 𝓞 K₀).2
  have hint_α : IsIntegral ℚ (kummerRoot ε ℓ) :=
    IsIntegral.tower_top (IsIntegral.of_pow hℓ.pos (hα_pow.symm ▸ hint_ε_Z))
  obtain ⟨_, hH_alg⟩ := adjoinComplex_adjoin_eq_top (kummerCyclotomic K₀ ℓ) hint_α
  let ζ_C : kummerCyclotomic K₀ ℓ := ⟨primRootComplex ℓ, mem_adjoinComplex_self K₀ _⟩
  let ζ_H : kummerStep K₀ ℓ (kummerRoot ε ℓ) := @algebraMap _ _ _ _ hAlgCH ζ_C
  let α_H : kummerStep K₀ ℓ (kummerRoot ε ℓ) :=
    ⟨kummerRoot ε ℓ, mem_adjoinComplex_self (kummerCyclotomic K₀ ℓ) _⟩
  have hgen_KH : @Algebra.adjoin K₀ _ _ _ hAlgKH ({ζ_H, α_H} : Set _) = ⊤ :=
    @abstract_two_step_adjoin_eq_top K₀ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ (kummerRoot ε ℓ))
      _ _ _ hAlgKC hAlgCH hAlgKH hTower ζ_C α_H hC_alg hH_alg
  exact ⟨kummerStep K₀ ℓ (kummerRoot ε ℓ), hfdH, i_ℓ, ζ_H, α_H, hgalKH,
    Subtype.ext (isPrimitiveRoot_primRootComplex hℓ.ne_zero).pow_eq_one,
    Subtype.ext hα_pow, hgen_KH, hdegHQ_ge, hdiscrH_dvd⟩

private lemma range2_err_cancel {A x s L : ℝ} (hL : L ≠ 0) (hs : s * s = x) :
    (s / L ^ 4) * (A * (s * L ^ 2)) = A * (x / L ^ 2) := by
  have h1 : (s / L ^ 4) * (A * (s * L ^ 2)) = A * ((s * s) * L ^ 2 / L ^ 4) := by ring
  rw [h1, hs]
  field_simp [hL]

/-- **Range 2 Uniform ERH Upper Bound (`range2_kummerStep_upper_bound`)**:
there exist constants `C_R2 > 0` and `C_R2_err > 0` (depending only on `K₀`) such that for every
cutoff `Z₀ ≥ 2` and every `x ≥ max 16 (2 * |(NumberField.discr K₀).natAbs| + 16)`, setting
`Y₁ := ⌊Real.sqrt x / (Real.log x) ^ 4⌋₊`, the number of pairs `(𝔭, ℓ)` with
`p ∈ dyadicHalfBand.primes (1 / x)`, `𝔭 ∈ ones K₀ p`, `Z₀ < ℓ ≤ Y₁`, and `failsAtPrime K₀ 𝔭 ℓ`
is at most `(C_R2 / (Z₀ : ℝ)) * (x / Real.log x) + C_R2_err * (x / (Real.log x) ^ 2)`. -/
lemma range2_kummerStep_upper_bound
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀)) :
    ∃ C_R2 C_R2_err : ℝ, 0 < C_R2 ∧ 0 < C_R2_err ∧
      ∀ (Z₀ : ℕ), 2 ≤ Z₀ →
      ∀ (x : ℝ), max 16 (2 * ((NumberField.discr K₀).natAbs : ℝ) + 16) ≤ x →
        let Y₁ : ℕ := ⌊Real.sqrt x / (Real.log x) ^ 4⌋₊
        (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime,
          ∑ p ∈ dyadicHalfBand.primes (1 / x),
            (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) ≤
          (C_R2 / (Z₀ : ℝ)) * (x / Real.log x) + C_R2_err * (x / (Real.log x) ^ 2) := by
  obtain ⟨C_ERH, hCERH_pos, hERH⟩ := degreeOne_primes_count_le_of_erh
  obtain ⟨dK, hdK_eq⟩ : ∃ dK : ℝ, dK = (Module.finrank ℚ K₀ : ℝ) := ⟨_, rfl⟩
  have hdK_pos : 0 < dK := by
    rw [hdK_eq]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K₀))
  obtain ⟨D_K, hDK_eq⟩ : ∃ D_K : ℕ, D_K = (NumberField.discr K₀).natAbs := ⟨_, rfl⟩
  have hDK_pos : 0 < D_K := by
    rw [hDK_eq]; exact Int.natAbs_pos.mpr (NumberField.discr_ne_zero K₀)
  have hlogDK_nn : 0 ≤ Real.log (D_K : ℝ) := Real.log_nonneg (by exact_mod_cast hDK_pos)
  let C_R2 : ℝ := dK * C_ERH
  let C_R2_err : ℝ := dK * C_ERH * (3 + Real.log (D_K : ℝ)) + 1
  refine ⟨C_R2, C_R2_err, by positivity, by positivity, fun Z₀ hZ₀ x hx => ?_⟩
  intro Y₁
  have hx_ge16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx_ge2 : 2 ≤ x := by linarith only [hx_ge16]
  have hx_pos : 0 < x := by linarith only [hx_ge16]
  have hDK_lt_half : (D_K : ℝ) < x / 2 := by
    have h1 : 2 * (D_K : ℝ) + 16 ≤ x := by
      rw [hDK_eq]; exact (le_max_right _ _).trans hx
    linarith only [h1]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := Real.exp_one_lt_d9.le.trans (by linarith only [hx_ge16])
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge1
  have hY₁_le_real : (Y₁ : ℝ) ≤ Real.sqrt x / (Real.log x) ^ 4 :=
    Nat.floor_le (by positivity)
  have hsqrtx_lt_half : Real.sqrt x < x / 2 := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have hs16 : Real.sqrt 16 = 4 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have hs4 : (4 : ℝ) ≤ Real.sqrt x := by
      rw [← hs16]; exact Real.sqrt_le_sqrt hx_ge16
    nlinarith only [hsq, hs4]
  have hY₁_lt_half : (Y₁ : ℝ) < x / 2 := by
    have hpow1 : (1 : ℝ) ≤ (Real.log x) ^ 4 := one_le_pow₀ hlogx_ge1
    have hdiv_le : Real.sqrt x / (Real.log x) ^ 4 ≤ Real.sqrt x :=
      div_le_self (Real.sqrt_nonneg x) hpow1
    exact (hY₁_le_real.trans hdiv_le).trans_lt hsqrtx_lt_half
  have hper_ell :
      ∀ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime,
        (∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) ≤
          C_R2 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) * (x / Real.log x) +
            (dK * C_ERH * (3 + Real.log (D_K : ℝ))) *
              (Real.sqrt x * (Real.log x) ^ 2) := by
    intro ℓ hℓ_mem
    have hℓ_Ioc := (Finset.mem_filter.mp hℓ_mem).1
    have hℓ : ℓ.Prime := (Finset.mem_filter.mp hℓ_mem).2
    have hℓ_le_Y₁ : ℓ ≤ Y₁ := (Finset.mem_Ioc.mp hℓ_Ioc).2
    have hℓ_lt_half : (ℓ : ℝ) < x / 2 :=
      ((Nat.cast_le.mpr hℓ_le_Y₁ : (ℓ : ℝ) ≤ (Y₁ : ℝ))).trans_lt hY₁_lt_half
    obtain ⟨H_ℓ, hfdH, i_ℓ, ζ_H, α_H, hgalKH, hζ_H_pow, hα_H_pow, hgen_KH,
        hdegHQ_ge, hdiscrH_dvd⟩ :=
      exists_kummerStep_witness K₀ ε hε_prim hℓ
    have _ : FiniteDimensional ℚ H_ℓ := hfdH
    let _ : Algebra K₀ H_ℓ := i_ℓ.toAlgebra
    have _ : IsGalois K₀ H_ℓ := hgalKH
    obtain ⟨dH, hdH_eq⟩ : ∃ dH : ℝ, dH = (Module.finrank ℚ H_ℓ : ℝ) := ⟨_, rfl⟩
    have hdH_pos : 0 < dH := by
      rw [hdH_eq]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := H_ℓ))
    have hprime_lift :
        ∀ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ) ≤
            (dK / dH) * ((ones H_ℓ p).card : ℝ) := by
      intro p hp_band
      obtain ⟨hp_lo, _⟩ := (mem_dyadicHalfBand_primes_inv hx_pos).mp hp_band
      have hp_gt_ℓ : ℓ < p.val := by
        have : (ℓ : ℝ) < (p.val : ℝ) := lt_of_lt_of_le hℓ_lt_half hp_lo
        exact_mod_cast this
      have hp_gt_DK : D_K < p.val := by
        have : (D_K : ℝ) < (p.val : ℝ) := lt_of_lt_of_le hDK_lt_half hp_lo
        exact_mod_cast this
      have hp_not_dvd_discrH : ¬ p.val ∣ (NumberField.discr H_ℓ).natAbs := by
        intro hdvd
        have hd1 := p.prop.dvd_of_dvd_pow (hdvd.trans hdiscrH_dvd)
        rw [← hDK_eq] at hd1
        rcases p.prop.dvd_mul.mp hd1 with hd_ell2 | hd_DK
        · have hd_ell := p.prop.dvd_of_dvd_pow hd_ell2
          have := Nat.le_of_dvd hℓ.pos hd_ell
          omega
        · have := Nat.le_of_dvd hDK_pos hd_DK
          omega
      let badP := (ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)
      have hpush_C :=
        congrArg Complex.re
          (Primes.weight_push i_ℓ p (fun u => if u ∈ badP then (1 : ℂ) else 0))
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hpush_C
      have hrhs_eq :
          (∑ u ∈ pPlaces K₀ p.val, u.place.weight * (if u ∈ badP then (1 : ℂ) else 0).re) =
            (badP.card : ℝ) / dK := by
        have hsub_p : badP ⊆ pPlaces K₀ p.val :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hrew :
            (∑ u ∈ pPlaces K₀ p.val, u.place.weight * (if u ∈ badP then (1 : ℂ) else 0).re) =
              ∑ u ∈ badP, u.place.weight := by
          symm
          refine (Finset.sum_congr rfl fun u hu => by simp [hu]).trans
            (Finset.sum_subset hsub_p fun u _ hu => by simp [hu])
        rw [hrew]
        have hu_wt : ∀ u ∈ badP, u.place.weight = 1 / dK := by
          intro u hu
          have hu_ones : u ∈ ones K₀ p := (Finset.mem_filter.mp hu).1
          have hu_p : u ∈ pPlaces K₀ p.val := (Finset.mem_filter.mp hu_ones).1
          have hu_f : u.f = 1 := (Finset.mem_filter.mp hu_ones).2
          have hp_gt_DK' : (NumberField.discr K₀).natAbs < p.val := by rwa [← hDK_eq]
          have hu_e : u.e = 1 := ramificationIdx_eq_one_of_gt_natAbs_discr p.prop hp_gt_DK' hu_p
          rw [hdK_eq]
          simp [Place.weight, FinPlace.deg, hu_e, hu_f]
        rw [Finset.sum_congr rfl hu_wt, Finset.sum_const, nsmul_eq_mul]
        ring
      have hlhs_le :
          (∑ w ∈ pPlaces H_ℓ p.val,
              w.place.weight * (if w.comap i_ℓ ∈ badP then (1 : ℂ) else 0).re) ≤
            ((ones H_ℓ p).card : ℝ) / dH := by
        have hfil :
            (∑ w ∈ pPlaces H_ℓ p.val,
                w.place.weight * (if w.comap i_ℓ ∈ badP then (1 : ℂ) else 0).re) =
              ∑ w ∈ (pPlaces H_ℓ p.val).filter (fun w => w.comap i_ℓ ∈ badP), w.place.weight := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h : w.comap i_ℓ ∈ badP <;> simp [h]
        rw [hfil]
        have hsub_onesH :
            (pPlaces H_ℓ p.val).filter (fun w => w.comap i_ℓ ∈ badP) ⊆ ones H_ℓ p := by
          intro w hw
          obtain ⟨hw_p, hw_bad⟩ := Finset.mem_filter.mp hw
          obtain ⟨h_ones, h_fail⟩ := Finset.mem_filter.mp hw_bad
          exact abstract_kummerStep_place_mem_ones ε hℓ ζ_H α_H hζ_H_pow hα_H_pow hgen_KH
            (Nat.ne_of_gt hp_gt_ℓ) h_ones h_fail hw_p rfl
        have hw_wt : ∀ w ∈ ones H_ℓ p, w.place.weight = 1 / dH := by
          intro w hw
          have hw_p : w ∈ pPlaces H_ℓ p.val := (Finset.mem_filter.mp hw).1
          have hw_f : w.f = 1 := (Finset.mem_filter.mp hw).2
          have hw_e : w.e = 1 :=
            ramificationIdx_eq_one_of_not_dvd_natAbs_discr p.prop hp_not_dvd_discrH hw_p
          rw [hdH_eq]
          simp [Place.weight, FinPlace.deg, hw_e, hw_f]
        calc
          (∑ w ∈ (pPlaces H_ℓ p.val).filter (fun w => w.comap i_ℓ ∈ badP), w.place.weight)
              ≤ ∑ w ∈ ones H_ℓ p, w.place.weight :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_onesH fun w _ _ => w.place.weight_pos.le
          _ = ((ones H_ℓ p).card : ℝ) / dH := by
                rw [Finset.sum_congr rfl hw_wt, Finset.sum_const, nsmul_eq_mul]; ring
      have hdiv_le : (badP.card : ℝ) / dK ≤ ((ones H_ℓ p).card : ℝ) / dH := by
        rw [← hrhs_eq, ← hpush_C]; exact hlhs_le
      have hmul := mul_le_mul_of_nonneg_left hdiv_le hdK_pos.le
      have h1 : dK * ((badP.card : ℝ) / dK) = (badP.card : ℝ) :=
        mul_div_cancel₀ _ hdK_pos.ne'
      have h2 : dK * (((ones H_ℓ p).card : ℝ) / dH) = (dK / dH) * ((ones H_ℓ p).card : ℝ) := by
        ring
      rwa [h1, h2] at hmul
    have hsum_p :
        (∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) ≤
          (dK / dH) * ∑ p ∈ primes ⌊x⌋₊, ((ones H_ℓ p).card : ℝ) := by
      calc
        (∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ))
            ≤ ∑ p ∈ dyadicHalfBand.primes (1 / x), (dK / dH) * ((ones H_ℓ p).card : ℝ) :=
              Finset.sum_le_sum hprime_lift
        _ = (dK / dH) * ∑ p ∈ dyadicHalfBand.primes (1 / x), ((ones H_ℓ p).card : ℝ) := by
              rw [← Finset.mul_sum]
        _ ≤ (dK / dH) * ∑ p ∈ primes ⌊x⌋₊, ((ones H_ℓ p).card : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg
                  (dyadicHalfBand_primes_subset_primes hx_pos) fun _ _ _ => Nat.cast_nonneg _)
                (by positivity)
    have hERH_H := hERH H_ℓ x hx_ge2
    rw [← hdH_eq] at hERH_H
    have hdH_ge : ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) ≤ dH := by
      have hcast : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤ dH := by
        rw [hdH_eq]; exact_mod_cast hdegHQ_ge
      have hℓ1 : 1 ≤ ℓ := hℓ.one_le
      rwa [Nat.cast_mul, Nat.cast_sub hℓ1, Nat.cast_one] at hcast
    have hinv_dH : 1 / dH ≤ 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
      have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
      exact one_div_le_one_div_of_le (by nlinarith only [hℓ_ge2]) hdH_ge
    obtain ⟨discH_log, hdiscH_log_eq⟩ :
        ∃ discH_log : ℝ, discH_log = Real.log ((NumberField.discr H_ℓ).natAbs : ℝ) := ⟨_, rfl⟩
    rw [← hdiscH_log_eq] at hERH_H
    have hlog_discrH_div : discH_log / dH ≤ 2 * Real.log x + Real.log (D_K : ℝ) := by
      have hbase_pos : 0 < ℓ ^ 2 * D_K := Nat.mul_pos (pow_pos hℓ.pos 2) hDK_pos
      have hdvd' : (NumberField.discr H_ℓ).natAbs ∣ (ℓ ^ 2 * D_K) ^ (Module.finrank ℚ H_ℓ) := by
        rwa [hDK_eq]
      have hdvd_le :
          ((NumberField.discr H_ℓ).natAbs : ℝ) ≤
            (((ℓ ^ 2 * D_K) ^ (Module.finrank ℚ H_ℓ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (pow_pos hbase_pos _) hdvd'
      have hdiscrH_pos : (0 : ℝ) < ((NumberField.discr H_ℓ).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero H_ℓ)
      have hlog1 := Real.log_le_log hdiscrH_pos hdvd_le
      rw [Nat.cast_pow, Real.log_pow, ← hdiscH_log_eq, ← hdH_eq] at hlog1
      have hdiv1 : discH_log / dH ≤ Real.log ((ℓ ^ 2 * D_K : ℕ) : ℝ) := by
        rw [div_le_iff₀ hdH_pos, mul_comm]; exact hlog1
      have hlog2 : Real.log ((ℓ ^ 2 * D_K : ℕ) : ℝ) ≤ 2 * Real.log x + Real.log (D_K : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow,
          Real.log_mul (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hℓ.ne_zero))
            (Nat.cast_ne_zero.mpr hDK_pos.ne'),
          Real.log_pow]
        have hℓ_le_x : (ℓ : ℝ) ≤ x := by linarith only [hℓ_lt_half, hx_pos]
        have hlog_ell : Real.log (ℓ : ℝ) ≤ Real.log x :=
          Real.log_le_log (Nat.cast_pos.mpr hℓ.pos) hℓ_le_x
        push_cast
        linarith only [hlog_ell]
      exact hdiv1.trans hlog2
    have hmul_ERH := mul_le_mul_of_nonneg_left hERH_H (by positivity : 0 ≤ dK / dH)
    refine hsum_p.trans (hmul_ERH.trans ?_)
    have hrewrite :
        (dK / dH) * (C_ERH * (x / Real.log x + Real.sqrt x * Real.log x * (dH + discH_log))) =
          C_R2 * (1 / dH) * (x / Real.log x) +
            (dK * C_ERH) * (Real.sqrt x * Real.log x * (1 + discH_log / dH)) :=
      range2_erh_rewrite hdH_pos.ne'
    rw [hrewrite]
    have ht1 :
        C_R2 * (1 / dH) * (x / Real.log x) ≤
          C_R2 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) * (x / Real.log x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_dH (by dsimp [C_R2]; positivity))
        (by positivity)
    have ht2 :
        (dK * C_ERH) * (Real.sqrt x * Real.log x * (1 + discH_log / dH)) ≤
          (dK * C_ERH * (3 + Real.log (D_K : ℝ))) * (Real.sqrt x * (Real.log x) ^ 2) := by
      have hbr : 1 + discH_log / dH ≤ (3 + Real.log (D_K : ℝ)) * Real.log x := by
        have h1 : 1 + (2 * Real.log x + Real.log (D_K : ℝ)) ≤
            (3 + Real.log (D_K : ℝ)) * Real.log x := by
          nlinarith only [hlogx_ge1, hlogDK_nn]
        linarith only [hlog_discrH_div, h1]
      calc
        (dK * C_ERH) * (Real.sqrt x * Real.log x * (1 + discH_log / dH))
            ≤ (dK * C_ERH) * (Real.sqrt x * Real.log x * ((3 + Real.log (D_K : ℝ)) * Real.log x)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbr (by positivity))
                (by positivity)
        _ = (dK * C_ERH * (3 + Real.log (D_K : ℝ))) * (Real.sqrt x * (Real.log x) ^ 2) := by ring
    exact add_le_add ht1 ht2
  calc
    (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime,
      ∑ p ∈ dyadicHalfBand.primes (1 / x),
        (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ))
        ≤ ∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime,
            (C_R2 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) * (x / Real.log x) +
              (dK * C_ERH * (3 + Real.log (D_K : ℝ))) * (Real.sqrt x * (Real.log x) ^ 2)) :=
          Finset.sum_le_sum hper_ell
    _ = C_R2 * (x / Real.log x) *
          (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime, 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) +
        (((Finset.Ioc Z₀ Y₁).filter Nat.Prime).card : ℝ) *
          ((dK * C_ERH * (3 + Real.log (D_K : ℝ))) * (Real.sqrt x * (Real.log x) ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => by ring
    _ ≤ (C_R2 / (Z₀ : ℝ)) * (x / Real.log x) + C_R2_err * (x / (Real.log x) ^ 2) := by
          have hsum_inv :
              (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime, 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) ≤
                1 / (Z₀ : ℝ) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
              (sum_Ioc_inv_mul_pred_le (by omega) Y₁)
            intro m hm _
            have hm_gt : Z₀ < m := (Finset.mem_Ioc.mp hm).1
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
            have : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith only [hm2]
            positivity
          have hmain_le :
              C_R2 * (x / Real.log x) *
                  (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime, 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) ≤
                (C_R2 / (Z₀ : ℝ)) * (x / Real.log x) := by
            calc
              C_R2 * (x / Real.log x) *
                  (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime, 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))
                  ≤ C_R2 * (x / Real.log x) * (1 / (Z₀ : ℝ)) :=
                    mul_le_mul_of_nonneg_left hsum_inv (by dsimp [C_R2]; positivity)
              _ = (C_R2 / (Z₀ : ℝ)) * (x / Real.log x) := by ring
          have hcard_le : (((Finset.Ioc Z₀ Y₁).filter Nat.Prime).card : ℝ) ≤ (Y₁ : ℝ) := by
            have h1 : ((Finset.Ioc Z₀ Y₁).filter Nat.Prime).card ≤ (Finset.Ioc Z₀ Y₁).card :=
              Finset.card_filter_le _ _
            have h2 : (Finset.Ioc Z₀ Y₁).card ≤ Y₁ := by rw [Nat.card_Ioc]; omega
            exact_mod_cast h1.trans h2
          have herr_le :
              (((Finset.Ioc Z₀ Y₁).filter Nat.Prime).card : ℝ) *
                  ((dK * C_ERH * (3 + Real.log (D_K : ℝ))) * (Real.sqrt x * (Real.log x) ^ 2)) ≤
                C_R2_err * (x / (Real.log x) ^ 2) := by
            calc
              (((Finset.Ioc Z₀ Y₁).filter Nat.Prime).card : ℝ) *
                  ((dK * C_ERH * (3 + Real.log (D_K : ℝ))) * (Real.sqrt x * (Real.log x) ^ 2))
                  ≤ (Real.sqrt x / (Real.log x) ^ 4) *
                      ((dK * C_ERH * (3 + Real.log (D_K : ℝ))) * (Real.sqrt x * (Real.log x) ^ 2)) :=
                    mul_le_mul_of_nonneg_right (hcard_le.trans hY₁_le_real) (by positivity)
              _ = (dK * C_ERH * (3 + Real.log (D_K : ℝ))) * (x / (Real.log x) ^ 2) :=
                    range2_err_cancel hlogx_pos.ne' (Real.mul_self_sqrt hx_pos.le)
              _ ≤ C_R2_err * (x / (Real.log x) ^ 2) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    dsimp [C_R2_err]; linarith only []
          exact add_le_add hmain_le herr_le

/-! ## Section 4C: Range 3 Selberg Linear-Form Sieve + Dyadic Chebyshev Bound -/

/-- Elementary logarithm bound `(Real.log t) ^ 2 ≤ 4 * t` for all `t ≥ 1`. -/
private lemma sq_log_le_four_mul {t : ℝ} (ht : 1 ≤ t) : (Real.log t) ^ 2 ≤ 4 * t := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht_pos.le]; ring
  have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t :=
    (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)).trans (by linarith)
  have hnn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hle : Real.log t ≤ 2 * Real.sqrt t := by linarith only [h1, h2]
  calc
    (Real.log t) ^ 2 ≤ (2 * Real.sqrt t) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = 4 * (Real.sqrt t) ^ 2 := by ring
    _ = 4 * t := by rw [Real.sq_sqrt ht_pos.le]

/-- Elementary Fractional-Power Log Bound: for every `r > 0` and `x > 0`,
`Real.log x ≤ (1 / r) * x ^ r`. -/
private lemma log_le_inv_mul_rpow {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    Real.log x ≤ (1 / r) * x ^ r := by
  have hxr_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx r
  have h1 : Real.log (x ^ r) ≤ x ^ r :=
    (Real.log_le_sub_one_of_pos hxr_pos).trans (by linarith)
  rw [Real.log_rpow hx] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / r)
  have hcancelL : (1 / r) * (r * Real.log x) = Real.log x := by field_simp [hr.ne']
  linarith only [hmul, hcancelL]

/-- Explicit upper bound `chebyshevConst ≤ 2`. -/
private lemma chebyshevConst_le_two : chebyshevConst ≤ 2 := by
  have h := chebyshev_theta_error_bounds (Q := 15500) (by norm_num)
  have h1 := h.1 15500 (by norm_num) le_rfl
  have h2 := h.2 15500 (by norm_num) le_rfl
  linarith only [h1, h2]

/-- Dyadic prime-reciprocal sum bound via `chebyshev_psi_le`:
for every `U ≥ 2`, `∑_{ℓ ∈ (U, 2 U] prime} 1 / ℓ ≤ 30 / log U`. -/
private lemma sum_Ioc_primes_inv_le_of_dyadic {U : ℕ} (hU : 2 ≤ U) :
    (∑ ℓ ∈ (Finset.Ioc U (2 * U)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) ≤
      30 / Real.log (U : ℝ) := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hU_ge2 : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have hlogU_pos : 0 < Real.log (U : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hterm :
      ∀ ℓ ∈ (Finset.Ioc U (2 * U)).filter Nat.Prime,
        (1 : ℝ) / (ℓ : ℝ) ≤ (1 / ((U : ℝ) * Real.log (U : ℝ))) * Real.log (ℓ : ℝ) := by
    intro ℓ hℓ_mem
    have hU_lt : U < ℓ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ_mem).1).1
    have hU_le_ℓ : (U : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU_lt.le
    have hlog_le : Real.log (U : ℝ) ≤ Real.log (ℓ : ℝ) := Real.log_le_log hU_pos hU_le_ℓ
    have hinv_le : 1 / (ℓ : ℝ) ≤ 1 / (U : ℝ) := one_div_le_one_div_of_le hU_pos hU_le_ℓ
    have hdiv_log : 1 ≤ Real.log (ℓ : ℝ) / Real.log (U : ℝ) := (one_le_div hlogU_pos).mpr hlog_le
    calc
      (1 : ℝ) / (ℓ : ℝ) ≤ (1 / (U : ℝ)) * (Real.log (ℓ : ℝ) / Real.log (U : ℝ)) := by
            have := mul_le_mul hinv_le hdiv_log zero_le_one (by positivity)
            simpa using this
      _ = (1 / ((U : ℝ) * Real.log (U : ℝ))) * Real.log (ℓ : ℝ) := by ring
  have hsum_log :
      (∑ ℓ ∈ (Finset.Ioc U (2 * U)).filter Nat.Prime, Real.log (ℓ : ℝ)) ≤
        30 * (U : ℝ) := by
    have hsub :
        (Finset.Ioc U (2 * U)).filter Nat.Prime ⊆
          (Finset.Icc 0 ⌊((2 * U : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
      intro ℓ hℓ
      rw [Nat.floor_natCast]
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hℓ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
    have hle_theta :
        (∑ ℓ ∈ (Finset.Ioc U (2 * U)).filter Nat.Prime, Real.log (ℓ : ℝ)) ≤
          Chebyshev.theta ((2 * U : ℕ) : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hℓ).2.one_lt.le)
    have hpsi := (hle_theta.trans (Chebyshev.theta_le_psi _)).trans
      (chebyshev_psi_le (Nat.cast_nonneg (2 * U)))
    have hcast2U : ((2 * U : ℕ) : ℝ) = 2 * (U : ℝ) := by push_cast; ring
    rw [hcast2U] at hpsi
    have hlin : (6 / 5 : ℝ) * chebyshevConst * (2 * (U : ℝ)) ≤ 5 * (U : ℝ) := by
      have hA := chebyshevConst_le_two
      nlinarith only [hA, hU_pos]
    have hlog_sq : (Real.log (2 * (U : ℝ) + 1)) ^ 2 ≤ 10 * (U : ℝ) := by
      have h1 := sq_log_le_four_mul (t := 2 * (U : ℝ) + 1) (by linarith only [hU_ge2])
      linarith only [h1, hU_ge2]
    linarith only [hpsi, hlin, hlog_sq]
  calc
    (∑ ℓ ∈ (Finset.Ioc U (2 * U)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ))
        ≤ ∑ ℓ ∈ (Finset.Ioc U (2 * U)).filter Nat.Prime,
            (1 / ((U : ℝ) * Real.log (U : ℝ))) * Real.log (ℓ : ℝ) := Finset.sum_le_sum hterm
    _ = (1 / ((U : ℝ) * Real.log (U : ℝ))) *
          ∑ ℓ ∈ (Finset.Ioc U (2 * U)).filter Nat.Prime, Real.log (ℓ : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ (1 / ((U : ℝ) * Real.log (U : ℝ))) * (30 * (U : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_log (by positivity)
    _ = 30 / Real.log (U : ℝ) := by
          field_simp [hU_pos.ne', hlogU_pos.ne']

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion :
          (∑ x ∈ t a ∪ s.biUnion t, f x) ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
        have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
        have hint : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
        linarith only [h, hint]
      linarith only [hunion, ih]

private lemma range3_ratio_simp {l2 s L d : ℝ} (hl2 : l2 ≠ 0) (hs : s ≠ 0) (hL : L = s * s) :
    16 * d * ((120 * ((20 / l2) * s)) / L) = (38400 * d / l2) / s := by
  subst hL
  field_simp [hl2, hs]
  ring

/-- **Range 3 Selberg Sieve + Dyadic Chebyshev Upper Bound (`range3_sieve_upper_bound`)**:
for every `ε_tol > 0`, there exists `X_R3 ≥ 2` such that for all `x ≥ X_R3`, setting
`Y₁ := ⌊Real.sqrt x / (Real.log x) ^ 4⌋₊` and `Y₂ := ⌊Real.sqrt x * (Real.log x) ^ 4⌋₊`,
the number of pairs `(𝔭, ℓ)` with `p ∈ dyadicHalfBand.primes (1 / x)`, `𝔭 ∈ ones K₀ p`,
`Y₁ < ℓ ≤ Y₂`, and `failsAtPrime K₀ 𝔭 ℓ` is at most `ε_tol * x / Real.log x`. -/
lemma range3_sieve_upper_bound
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    {ε_tol : ℝ} (hε_tol : 0 < ε_tol) :
    ∃ X_R3 : ℝ, 2 ≤ X_R3 ∧
      ∀ x : ℝ, X_R3 ≤ x →
        let Y₁ : ℕ := ⌊Real.sqrt x / (Real.log x) ^ 4⌋₊
        let Y₂ : ℕ := ⌊Real.sqrt x * (Real.log x) ^ 4⌋₊
        (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
          ∑ p ∈ dyadicHalfBand.primes (1 / x),
            (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) ≤
          ε_tol * x / Real.log x := by
  obtain ⟨dK, hdK_eq⟩ : ∃ dK : ℝ, dK = (Module.finrank ℚ K₀ : ℝ) := ⟨_, rfl⟩
  have hdK_pos : 0 < dK := by
    rw [hdK_eq]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K₀))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M_log : ℝ := (80000 * dK / (Real.log 2 * ε_tol)) + 16
  let X_R3 : ℝ :=
    max (max 256 ((4 * (64 : ℝ) ^ 4) ^ 16))
      (max (Real.exp (M_log ^ 2)) ((8 * dK * (64 : ℝ) ^ 5 / ε_tol + 2) ^ 8))
  have hX_ge2 : 2 ≤ X_R3 :=
    (by norm_num : (2 : ℝ) ≤ 256).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨X_R3, hX_ge2, fun x hx => ?_⟩
  intro Y₁ Y₂
  have hx_ge256 : 256 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < x := by linarith only [hx_ge256]
  have hx_rpow16 : (4 * (64 : ℝ) ^ 4) ^ 16 ≤ x :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_expM : Real.exp (M_log ^ 2) ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_err8 : (8 * dK * (64 : ℝ) ^ 5 / ε_tol + 2) ^ 8 ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hM_ge16 : 16 ≤ M_log := by
    dsimp [M_log]
    have hnn : 0 ≤ 80000 * dK / (Real.log 2 * ε_tol) := by positivity
    linarith only [hnn]
  have hlogx_ge_M2 : M_log ^ 2 ≤ Real.log x := by
    have hl := Real.log_le_log (Real.exp_pos _) hx_expM
    rwa [Real.log_exp] at hl
  have hlogx_ge16 : 16 ≤ Real.log x := by nlinarith only [hM_ge16, hlogx_ge_M2]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge16]
  have hlog_le_x64 : Real.log x ≤ 64 * x ^ (1 / 64 : ℝ) := by
    simpa using log_le_inv_mul_rpow (r := (1 / 64 : ℝ)) (by norm_num) hx_pos
  have hlog4_le : (Real.log x) ^ 4 ≤ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    have hpow4 : (Real.log x) ^ 4 ≤ (64 * x ^ (1 / 64 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlogx_pos.le hlog_le_x64 4
    have h64_4 : (64 * x ^ (1 / 64 : ℝ)) ^ 4 = (64 : ℝ) ^ 4 * x ^ (1 / 16 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 64 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hx_3_16 : 4 * (64 : ℝ) ^ 4 ≤ x ^ (3 / 16 : ℝ) := by
      have h1 : ((4 * (64 : ℝ) ^ 4) ^ 16) ^ (1 / 16 : ℝ) ≤ x ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hx_rpow16 (by norm_num)
      rw [← Real.rpow_natCast (4 * (64 : ℝ) ^ 4) 16, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      have hcube : x ^ (1 / 16 : ℝ) ≤ x ^ (3 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ge256]) (by norm_num)
      have hnum : (4 : ℝ) * (64 : ℝ) ^ 4 = 67108864 := by norm_num
      rw [hnum]
      exact h1.trans hcube
    have hprod :
        (64 : ℝ) ^ 4 * x ^ (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) * (x ^ (3 / 16 : ℝ) * x ^ (1 / 16 : ℝ)) := by
      nlinarith only [hx_3_16, Real.rpow_pos_of_pos hx_pos (1 / 16 : ℝ)]
    have hexp_add : x ^ (3 / 16 : ℝ) * x ^ (1 / 16 : ℝ) = x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [h64_4] at hpow4
    rw [hexp_add] at hprod
    exact hpow4.trans hprod
  have hx14_ge4 : 4 ≤ x ^ (1 / 4 : ℝ) := by
    have h1 : (256 : ℝ) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hx_ge256 (by norm_num)
    have h256 : (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
    rw [h256, ← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hY₁_ge_x14 : x ^ (1 / 4 : ℝ) ≤ (Y₁ : ℝ) := by
    have hsqrt_eq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    have hdiv_ge : 4 * x ^ (1 / 4 : ℝ) ≤ Real.sqrt x / (Real.log x) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hlogx_pos 4), hsqrt_eq]
      nlinarith only [hlog4_le, hx14_ge4]
    have hlt_fl : Real.sqrt x / (Real.log x) ^ 4 < (Y₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hdiv_ge, hx14_ge4, hlt_fl]
  have hY₁_ge4 : 4 ≤ Y₁ := by
    have : (4 : ℝ) ≤ (Y₁ : ℝ) := hx14_ge4.trans hY₁_ge_x14
    exact_mod_cast this
  let z : ℕ := ⌊x ^ (1 / 8 : ℝ)⌋₊
  have hx18_ge2 : 2 ≤ x ^ (1 / 8 : ℝ) := by
    have h1 : (256 : ℝ) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hx_ge256 (by norm_num)
    have h256 : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
    rw [h256, ← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hz_ge1 : 1 ≤ z := (Nat.le_floor_iff (by positivity)).mpr (by linarith only [hx18_ge2])
  have hlogz1_ge : (1 / 8 : ℝ) * Real.log x ≤ Real.log ((z : ℝ) + 1) := by
    have hz1_gt : x ^ (1 / 8 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hz1_gt.le
    rwa [Real.log_rpow hx_pos] at hl
  have hz_err_le : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * x ^ (1 / 4 : ℝ) := by
    have hz_le : (z : ℝ) ≤ x ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
    have hz_ge1_R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
    have h1 : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * (z : ℝ) ^ 2 := by nlinarith only [hz_ge1_R]
    have h2 : (z : ℝ) ^ 2 ≤ (x ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 2
    have h3 : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
    linarith only [h1, h2, h3]
  have hper_ell_R3 :
      ∀ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
        (∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) ≤
          (16 * dK * x / Real.log x) * (1 / (ℓ : ℝ)) + 2 * dK * x ^ (1 / 4 : ℝ) := by
    intro ℓ hℓ_mem
    have hℓ : ℓ.Prime := (Finset.mem_filter.mp hℓ_mem).2
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ.pos
    let P_cong : Finset Nat.Primes :=
      (dyadicHalfBand.primes (1 / x)).filter (fun p => ℓ ∣ (p.val - 1))
    have hsum_le_Pcong :
        (∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) ≤
          dK * (P_cong.card : ℝ) := by
      have hsplit_p :
          ∀ p ∈ dyadicHalfBand.primes (1 / x),
            (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ) ≤
              if ℓ ∣ (p.val - 1) then dK else 0 := by
        intro p _
        by_cases hdvd : ℓ ∣ (p.val - 1)
        · simp only [hdvd, ↓reduceIte]
          have : Fact p.val.Prime := ⟨p.prop⟩
          have hcard1 : ((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card ≤
              (pPlaces K₀ p.val).card :=
            Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          have hcard2 := hcard1.trans (card_pPlaces_le K₀ p.val)
          rw [hdK_eq]; exact_mod_cast hcard2
        · simp only [hdvd, ↓reduceIte]
          have hemp : (ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro 𝔭 h𝔭_ones hfail
            have hres : 𝔭.resPrime = p :=
              Primes.mem_pPlaces_iff.mp (Finset.mem_filter.mp h𝔭_ones).1
            have hd := hfail.2.1
            rw [hres] at hd
            exact hdvd hd
          simp [hemp]
      refine (Finset.sum_le_sum hsplit_p).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hPcong_le_sieve :
        P_cong.card ≤
          linearFormsPrimeCount 1 (fun _ => (ℓ : ℤ)) (fun _ => (1 : ℤ)) (x / (ℓ : ℝ)) := by
      dsimp [linearFormsPrimeCount]
      refine Finset.card_le_card_of_injOn (fun p : Nat.Primes => (p.val - 1) / ℓ) ?_ ?_
      · intro p hp_in
        obtain ⟨hp_band, hdvd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp_in)
        have hp_hi : (p.val : ℝ) ≤ x := (mem_dyadicHalfBand_primes_inv hx_pos).mp hp_band |>.2
        have hp_ge2 : 2 ≤ p.val := p.prop.two_le
        have hmul_eq : ℓ * ((p.val - 1) / ℓ) = p.val - 1 := Nat.mul_div_cancel' hdvd
        have hn_pos : 1 ≤ (p.val - 1) / ℓ := by
          by_contra h0
          have hzero : (p.val - 1) / ℓ = 0 := Nat.eq_zero_of_not_pos h0
          rw [hzero, mul_zero] at hmul_eq; omega
        have hn_le_fl : (p.val - 1) / ℓ ≤ ⌊x / (ℓ : ℝ)⌋₊ := by
          refine (Nat.le_floor_iff (by positivity)).mpr ?_
          rw [le_div_iff₀' hℓ_pos]
          have h1 : ((ℓ * ((p.val - 1) / ℓ) : ℕ) : ℝ) ≤ x := by
            rw [hmul_eq]
            have : ((p.val - 1 : ℕ) : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast Nat.sub_le p.val 1
            exact this.trans hp_hi
          rwa [Nat.cast_mul] at h1
        rw [Finset.mem_coe, mem_linearFormsPrimeFinset_iff]
        refine ⟨⟨hn_pos, hn_le_fl⟩, fun _ => ⟨p.val, p.prop, ?_⟩⟩
        have hnat_eq : ℓ * ((p.val - 1) / ℓ) + 1 = p.val := by rw [hmul_eq]; omega
        exact_mod_cast hnat_eq
      · intro p₁ hp₁ p₂ hp₂ hEq
        dsimp only at hEq
        have hd₁ : ℓ ∣ (p₁.val - 1) := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
        have hd₂ : ℓ ∣ (p₂.val - 1) := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
        have hm₁ := Nat.mul_div_cancel' hd₁
        have hm₂ := Nat.mul_div_cancel' hd₂
        have hp₁_ge2 := p₁.prop.two_le
        have hp₂_ge2 := p₂.prop.two_le
        have hsub_eq : p₁.val - 1 = p₂.val - 1 := by rw [← hm₁, hEq, hm₂]
        apply Subtype.ext; omega
    have hsieve :=
      linearFormsPrimeCount_one_le_of_cutoff hℓ.one_le (1 : ℤ)
        (hy := div_nonneg hx_pos.le hℓ_pos.le) hz_ge1
    have htot_le2 : ((ℓ : ℝ) / (ℓ.totient : ℝ)) ≤ 2 := by
      rw [Nat.totient_prime hℓ]
      have hℓ2 : 2 ≤ ℓ := hℓ.two_le
      rw [Nat.cast_sub hℓ.one_le, Nat.cast_one]
      have hℓ2_R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      rw [div_le_iff₀ (by linarith only [hℓ2_R])]
      linarith only [hℓ2_R]
    have hsieve_bound :
        (P_cong.card : ℝ) ≤ (16 * x / Real.log x) * (1 / (ℓ : ℝ)) + 2 * x ^ (1 / 4 : ℝ) := by
      have h1 : (P_cong.card : ℝ) ≤
          (linearFormsPrimeCount 1 (fun _ => (ℓ : ℤ)) (fun _ => (1 : ℤ)) (x / (ℓ : ℝ)) : ℝ) := by
        exact_mod_cast hPcong_le_sieve
      have hmain_part :
          ((ℓ : ℝ) / (ℓ.totient : ℝ)) * ((x / (ℓ : ℝ)) / Real.log ((z : ℝ) + 1)) ≤
            (16 * x / Real.log x) * (1 / (ℓ : ℝ)) := by
        have hdiv_z :
            (x / (ℓ : ℝ)) / Real.log ((z : ℝ) + 1) ≤
              (x / (ℓ : ℝ)) / ((1 / 8 : ℝ) * Real.log x) :=
          div_le_div_of_nonneg_left (by positivity)
            (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hlogx_pos) hlogz1_ge
        have hlogz1_pos : 0 < Real.log ((z : ℝ) + 1) :=
          lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hlogx_pos) hlogz1_ge
        calc
          ((ℓ : ℝ) / (ℓ.totient : ℝ)) * ((x / (ℓ : ℝ)) / Real.log ((z : ℝ) + 1))
              ≤ 2 * ((x / (ℓ : ℝ)) / ((1 / 8 : ℝ) * Real.log x)) :=
                mul_le_mul htot_le2 hdiv_z
                  (div_nonneg (div_nonneg hx_pos.le hℓ_pos.le) hlogz1_pos.le) zero_le_two
          _ = (16 * x / Real.log x) * (1 / (ℓ : ℝ)) := by
                field_simp [hℓ_pos.ne', hlogx_pos.ne']
                ring
      linarith only [h1, hsieve, hmain_part, hz_err_le]
    calc
      (∑ p ∈ dyadicHalfBand.primes (1 / x),
        (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ))
          ≤ dK * (P_cong.card : ℝ) := hsum_le_Pcong
      _ ≤ dK * ((16 * x / Real.log x) * (1 / (ℓ : ℝ)) + 2 * x ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsieve_bound hdK_pos.le
      _ = (16 * dK * x / Real.log x) * (1 / (ℓ : ℝ)) + 2 * dK * x ^ (1 / 4 : ℝ) := by ring
  let K_dyad : ℕ := ⌈8 * Real.log (Real.log x) / Real.log 2⌉₊ + 1
  have hY₂_le_dyad : Y₂ ≤ Y₁ * 2 ^ K_dyad := by
    have hK_ge : 8 * Real.log (Real.log x) / Real.log 2 + 1 ≤ (K_dyad : ℝ) := by
      dsimp [K_dyad]; push_cast
      linarith [Nat.le_ceil (8 * Real.log (Real.log x) / Real.log 2)]
    have hexp_K : 2 * (Real.log x) ^ 8 ≤ (2 : ℝ) ^ K_dyad := by
      have hmul_log2 := mul_le_mul_of_nonneg_left hK_ge hlog2_pos.le
      have hlhs_eq :
          Real.log 2 * (8 * Real.log (Real.log x) / Real.log 2 + 1) =
            8 * Real.log (Real.log x) + Real.log 2 := by
        field_simp [hlog2_pos.ne']
      rw [hlhs_eq] at hmul_log2
      have hexp := Real.exp_le_exp.mpr hmul_log2
      rw [Real.exp_add, Real.exp_log zero_lt_two,
        show 8 * Real.log (Real.log x) = ((8 : ℕ) : ℝ) * Real.log (Real.log x) by norm_num,
        Real.exp_nat_mul, Real.exp_log hlogx_pos] at hexp
      have hrhs_exp : Real.exp (Real.log 2 * (K_dyad : ℝ)) = (2 : ℝ) ^ K_dyad := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log zero_lt_two]
      rw [hrhs_exp] at hexp
      linarith only [hexp]
    have hY₁_ge_half : (1 / 2 : ℝ) * (Real.sqrt x / (Real.log x) ^ 4) ≤ (Y₁ : ℝ) := by
      have hlt_fl : Real.sqrt x / (Real.log x) ^ 4 < (Y₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hge4 : (4 : ℝ) ≤ Real.sqrt x / (Real.log x) ^ 4 := by
        have hY₁_le : (Y₁ : ℝ) ≤ Real.sqrt x / (Real.log x) ^ 4 := Nat.floor_le (by positivity)
        have h4 : (4 : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast hY₁_ge4
        exact h4.trans hY₁_le
      linarith only [hlt_fl, hge4]
    have hY₂_le_real : (Y₂ : ℝ) ≤ (Y₁ : ℝ) * (2 : ℝ) ^ K_dyad := by
      have hfl2 : (Y₂ : ℝ) ≤ Real.sqrt x * (Real.log x) ^ 4 := Nat.floor_le (by positivity)
      have hprod := mul_le_mul hY₁_ge_half hexp_K (by positivity) (Nat.cast_nonneg Y₁)
      have hprod_eq :
          ((1 / 2 : ℝ) * (Real.sqrt x / (Real.log x) ^ 4)) * (2 * (Real.log x) ^ 8) =
            Real.sqrt x * (Real.log x) ^ 4 := by
        field_simp [hlogx_pos.ne']
      rw [hprod_eq] at hprod
      exact hfl2.trans hprod
    exact_mod_cast hY₂_le_real
  have hsum_inv_R3 :
      (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) ≤
        (120 * (K_dyad : ℝ)) / Real.log x := by
    have hcover :
        (Finset.Ioc Y₁ Y₂).filter Nat.Prime ⊆
          (Finset.range K_dyad).biUnion
            (fun j => (Finset.Ioc (Y₁ * 2 ^ j) (Y₁ * 2 ^ (j + 1))).filter Nat.Prime) := by
      intro ℓ hℓ
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hIoc
      have hle_top : ℓ ≤ Y₁ * 2 ^ K_dyad := hle.trans hY₂_le_dyad
      have hex_j : ∀ m : ℕ, ℓ ≤ Y₁ * 2 ^ m → ∃ j < m, Y₁ * 2 ^ j < ℓ ∧ ℓ ≤ Y₁ * 2 ^ (j + 1) := by
        intro m
        induction m with
        | zero => intro hm0; simp at hm0; omega
        | succ m ihm =>
            intro hmm
            by_cases h_m : ℓ ≤ Y₁ * 2 ^ m
            · obtain ⟨j, hj, h1, h2⟩ := ihm h_m
              exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
            · exact ⟨m, Nat.lt_succ_self m, not_le.mp h_m, hmm⟩
      obtain ⟨j, hj, h1, h2⟩ := hex_j K_dyad hle_top
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hpr⟩⟩
    calc
      (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ))
          ≤ ∑ ℓ ∈ (Finset.range K_dyad).biUnion
              (fun j => (Finset.Ioc (Y₁ * 2 ^ j) (Y₁ * 2 ^ (j + 1))).filter Nat.Prime),
              (1 : ℝ) / (ℓ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Finset.range K_dyad,
            ∑ ℓ ∈ (Finset.Ioc (Y₁ * 2 ^ j) (Y₁ * 2 ^ (j + 1))).filter Nat.Prime,
              (1 : ℝ) / (ℓ : ℝ) :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => by positivity
      _ ≤ ∑ _j ∈ Finset.range K_dyad, (120 / Real.log x) := by
            refine Finset.sum_le_sum fun j _ => ?_
            let U : ℕ := Y₁ * 2 ^ j
            have hpow_ge1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 zero_lt_two
            have hU_ge_Y₁ : Y₁ ≤ U := Nat.le_mul_of_pos_right Y₁ hpow_ge1
            have hU_ge2 : 2 ≤ U := (by omega : 2 ≤ Y₁).trans hU_ge_Y₁
            have h2U : Y₁ * 2 ^ (j + 1) = 2 * U := by dsimp [U]; rw [pow_succ]; ring
            rw [h2U]
            have hdy := sum_Ioc_primes_inv_le_of_dyadic hU_ge2
            have hlogU_ge : (1 / 4 : ℝ) * Real.log x ≤ Real.log (U : ℝ) := by
              have hU_ge_x14 : x ^ (1 / 4 : ℝ) ≤ (U : ℝ) :=
                hY₁_ge_x14.trans (by exact_mod_cast hU_ge_Y₁)
              have hl := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hU_ge_x14
              rwa [Real.log_rpow hx_pos] at hl
            calc
              (∑ ℓ ∈ (Finset.Ioc U (2 * U)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ))
                  ≤ 30 / Real.log (U : ℝ) := hdy
              _ ≤ 30 / ((1 / 4 : ℝ) * Real.log x) :=
                    div_le_div_of_nonneg_left (by norm_num)
                      (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hlogx_pos) hlogU_ge
              _ = 120 / Real.log x := by field_simp [hlogx_pos.ne']; norm_num
      _ = (120 * (K_dyad : ℝ)) / Real.log x := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hK_le : (K_dyad : ℝ) ≤ (20 / Real.log 2) * Real.sqrt (Real.log x) := by
    have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith only [hlogx_ge16])
    have hceil_lt :
        (⌈8 * Real.log (Real.log x) / Real.log 2⌉₊ : ℝ) <
          8 * Real.log (Real.log x) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hll_le : Real.log (Real.log x) ≤ 2 * Real.sqrt (Real.log x) := by
      have hsq := sq_log_le_four_mul (t := Real.log x) (by linarith only [hlogx_ge16])
      have h1 : Real.sqrt ((Real.log (Real.log x)) ^ 2) ≤ Real.sqrt (4 * Real.log x) :=
        Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hll_nn, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at h1
      exact h1
    have hsqrt_log_ge4 : 4 ≤ Real.sqrt (Real.log x) := by
      have h16 : Real.sqrt 16 = 4 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [← h16]; exact Real.sqrt_le_sqrt hlogx_ge16
    have hl2_lt1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hK_eq : (K_dyad : ℝ) = (⌈8 * Real.log (Real.log x) / Real.log 2⌉₊ : ℝ) + 1 :=
      Nat.cast_add_one _
    have h8 : 8 * Real.log (Real.log x) / Real.log 2 ≤
        (16 / Real.log 2) * Real.sqrt (Real.log x) := by
      calc
        8 * Real.log (Real.log x) / Real.log 2
            ≤ 8 * (2 * Real.sqrt (Real.log x)) / Real.log 2 :=
              div_le_div_of_nonneg_right (by linarith only [hll_le]) hlog2_pos.le
        _ = (16 / Real.log 2) * Real.sqrt (Real.log x) := by ring
    have h2_div : (2 : ℝ) ≤ (4 / Real.log 2) * Real.sqrt (Real.log x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      nlinarith only [hl2_lt1, hsqrt_log_ge4]
    have hsum20 :
        (16 / Real.log 2) * Real.sqrt (Real.log x) + (4 / Real.log 2) * Real.sqrt (Real.log x) =
          (20 / Real.log 2) * Real.sqrt (Real.log x) := by ring
    rw [hK_eq]
    linarith only [hceil_lt, h8, h2_div, hsum20]
  have hmain_R3 :
      (16 * dK * x / Real.log x) *
          (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) ≤
        (ε_tol / 2) * x / Real.log x := by
    have hsqrt_ge_M : M_log ≤ Real.sqrt (Real.log x) := by
      have hM_nn : 0 ≤ M_log := by linarith only [hM_ge16]
      rw [← Real.sqrt_sq hM_nn]
      exact Real.sqrt_le_sqrt hlogx_ge_M2
    have hratio_le :
        16 * dK * ((120 * (K_dyad : ℝ)) / Real.log x) ≤ ε_tol / 2 := by
      have hlog_eq : Real.log x = Real.sqrt (Real.log x) * Real.sqrt (Real.log x) :=
        (Real.mul_self_sqrt hlogx_pos.le).symm
      have h1 :
          16 * dK * ((120 * (K_dyad : ℝ)) / Real.log x) ≤
            (38400 * dK / Real.log 2) / Real.sqrt (Real.log x) := by
        calc
          16 * dK * ((120 * (K_dyad : ℝ)) / Real.log x)
              ≤ 16 * dK * ((120 * ((20 / Real.log 2) * Real.sqrt (Real.log x))) / Real.log x) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hlogx_pos.le)
                  (by positivity)
          _ = (38400 * dK / Real.log 2) / Real.sqrt (Real.log x) :=
                range3_ratio_simp hlog2_pos.ne' (Real.sqrt_pos.mpr hlogx_pos).ne' hlog_eq
      have h2 :
          (38400 * dK / Real.log 2) / Real.sqrt (Real.log x) ≤
            (38400 * dK / Real.log 2) / (80000 * dK / (Real.log 2 * ε_tol)) := by
        have hM_gt : 80000 * dK / (Real.log 2 * ε_tol) < M_log := by dsimp [M_log]; linarith
        exact div_le_div_of_nonneg_left (by positivity)
          (div_pos (mul_pos (by norm_num) hdK_pos) (mul_pos hlog2_pos hε_tol))
          (hM_gt.le.trans hsqrt_ge_M)
      have h3 :
          (38400 * dK / Real.log 2) / (80000 * dK / (Real.log 2 * ε_tol)) ≤ ε_tol / 2 := by
        have hEq :
            (38400 * dK / Real.log 2) / (80000 * dK / (Real.log 2 * ε_tol)) =
              (38400 / 80000 : ℝ) * ε_tol := by
          field_simp [hdK_pos.ne', hlog2_pos.ne', hε_tol.ne']
        rw [hEq]
        linarith only [hε_tol]
      exact h1.trans (h2.trans h3)
    calc
      (16 * dK * x / Real.log x) *
          (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ))
          ≤ (16 * dK * x / Real.log x) * ((120 * (K_dyad : ℝ)) / Real.log x) :=
            mul_le_mul_of_nonneg_left hsum_inv_R3 (by positivity)
      _ = (16 * dK * ((120 * (K_dyad : ℝ)) / Real.log x)) * (x / Real.log x) := by ring
      _ ≤ (ε_tol / 2) * (x / Real.log x) :=
            mul_le_mul_of_nonneg_right hratio_le (by positivity)
      _ = (ε_tol / 2) * x / Real.log x := by ring
  have herr_R3 :
      (((Finset.Ioc Y₁ Y₂).filter Nat.Prime).card : ℝ) * (2 * dK * x ^ (1 / 4 : ℝ)) ≤
        (ε_tol / 2) * x / Real.log x := by
    have hcard_Y₂ : (((Finset.Ioc Y₁ Y₂).filter Nat.Prime).card : ℝ) ≤
        Real.sqrt x * (Real.log x) ^ 4 := by
      have hc1 : ((Finset.Ioc Y₁ Y₂).filter Nat.Prime).card ≤ Y₂ :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
      exact (Nat.cast_le.mpr hc1).trans (Nat.floor_le (by positivity))
    have hlog5_le : (Real.log x) ^ 5 ≤ (64 : ℝ) ^ 5 * x ^ (1 / 8 : ℝ) := by
      have hp5 : (Real.log x) ^ 5 ≤ (64 * x ^ (1 / 64 : ℝ)) ^ 5 :=
        pow_le_pow_left₀ hlogx_pos.le hlog_le_x64 5
      have heq5 : (64 * x ^ (1 / 64 : ℝ)) ^ 5 = (64 : ℝ) ^ 5 * x ^ (5 / 64 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 64 : ℝ)) 5, ← Real.rpow_mul hx_pos.le]; norm_num
      have hexp_le : x ^ (5 / 64 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ge256]) (by norm_num)
      rw [heq5] at hp5
      exact hp5.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hx18_ge_err : 8 * dK * (64 : ℝ) ^ 5 / ε_tol ≤ x ^ (1 / 8 : ℝ) := by
      have h1 : ((8 * dK * (64 : ℝ) ^ 5 / ε_tol + 2) ^ 8) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hx_err8 (by norm_num)
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      linarith only [h1]
    rw [le_div_iff₀ hlogx_pos]
    calc
      (((Finset.Ioc Y₁ Y₂).filter Nat.Prime).card : ℝ) * (2 * dK * x ^ (1 / 4 : ℝ)) * Real.log x
          ≤ (Real.sqrt x * (Real.log x) ^ 4) * (2 * dK * x ^ (1 / 4 : ℝ)) * Real.log x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard_Y₂ (by positivity)) hlogx_pos.le
      _ = 2 * dK * (Real.sqrt x * x ^ (1 / 4 : ℝ)) * (Real.log x) ^ 5 := by ring
      _ ≤ 2 * dK * (Real.sqrt x * x ^ (1 / 4 : ℝ)) * ((64 : ℝ) ^ 5 * x ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog5_le (by positivity)
      _ = (2 * dK * (64 : ℝ) ^ 5) * (x ^ (7 / 8 : ℝ)) := by
            have hprod_x : Real.sqrt x * x ^ (1 / 4 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (7 / 8 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
            calc
              2 * dK * (Real.sqrt x * x ^ (1 / 4 : ℝ)) * ((64 : ℝ) ^ 5 * x ^ (1 / 8 : ℝ))
                  = (2 * dK * (64 : ℝ) ^ 5) * (Real.sqrt x * x ^ (1 / 4 : ℝ) * x ^ (1 / 8 : ℝ)) := by
                    ring
              _ = (2 * dK * (64 : ℝ) ^ 5) * x ^ (7 / 8 : ℝ) := by rw [hprod_x]
      _ ≤ (ε_tol / 2) * x := by
            have hx_split : x = x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ) := by
              conv_lhs => rw [← Real.rpow_one x]
              rw [← Real.rpow_add hx_pos]; norm_num
            have hmul_tol : 2 * dK * (64 : ℝ) ^ 5 ≤ (ε_tol / 2) * x ^ (1 / 8 : ℝ) := by
              have hm := mul_le_mul_of_nonneg_left hx18_ge_err (by positivity : 0 ≤ ε_tol / 2)
              have hlhs : (ε_tol / 2) * (8 * dK * (64 : ℝ) ^ 5 / ε_tol) = 4 * dK * (64 : ℝ) ^ 5 := by
                field_simp [hε_tol.ne']; ring
              rw [hlhs] at hm
              have hnn : 0 ≤ dK * (64 : ℝ) ^ 5 := by positivity
              linarith only [hm, hnn]
            calc
              (2 * dK * (64 : ℝ) ^ 5) * x ^ (7 / 8 : ℝ)
                  ≤ ((ε_tol / 2) * x ^ (1 / 8 : ℝ)) * x ^ (7 / 8 : ℝ) :=
                    mul_le_mul_of_nonneg_right hmul_tol (by positivity)
              _ = (ε_tol / 2) * (x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ)) := by ring
              _ = (ε_tol / 2) * x := by rw [← hx_split]
  calc
    (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
      ∑ p ∈ dyadicHalfBand.primes (1 / x),
        (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ))
        ≤ ∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
            ((16 * dK * x / Real.log x) * (1 / (ℓ : ℝ)) + 2 * dK * x ^ (1 / 4 : ℝ)) :=
          Finset.sum_le_sum hper_ell_R3
    _ = (16 * dK * x / Real.log x) *
          (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) +
        (((Finset.Ioc Y₁ Y₂).filter Nat.Prime).card : ℝ) * (2 * dK * x ^ (1 / 4 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ε_tol / 2) * x / Real.log x + (ε_tol / 2) * x / Real.log x :=
          add_le_add hmain_R3 herr_R3
    _ = ε_tol * x / Real.log x := by ring

/-! ## Section 4D: Range 4 Gupta–Murty Small-Image Upper Bound -/

private lemma div_sqrt_mul_eq {x s p4 : ℝ} (hs : s ≠ 0) (hp4 : p4 ≠ 0) (hx : s * s = x) :
    x / (s * p4) = s / p4 := by
  subst hx
  field_simp [hs, hp4]

/-- **Range 4 Small-Image Upper Bound (`range4_small_range_upper_bound`)**:
for any number field `K₀` with `Infinite (𝓞 K₀)ˣ`, there exists `C_R4 > 0` such that for all
`x ≥ max 16 ((4 * 64 ^ 4) ^ 16)`, setting `Y₂ := ⌊Real.sqrt x * (Real.log x) ^ 4⌋₊`, the total
number of degree-one primes `𝔭 ∈ ones K₀ p` (`p ∈ dyadicHalfBand.primes (1 / x)`) with
`Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤ p.val / (Y₂ + 1)` is at most
`C_R4 * (x / (Real.log x) ^ 2)`. -/
lemma range4_small_range_upper_bound
    (K₀ : Type*) [Field K₀] [NumberField K₀] [Infinite (𝓞 K₀)ˣ] :
    ∃ C_R4 : ℝ, 0 < C_R4 ∧
      ∀ x : ℝ, max 16 ((4 * (64 : ℝ) ^ 4) ^ 16) ≤ x →
        let Y₂ : ℕ := ⌊Real.sqrt x * (Real.log x) ^ 4⌋₊
        (∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter
            (fun 𝔭 => Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤
              p.val / (Y₂ + 1))).card : ℝ)) ≤
          C_R4 * (x / (Real.log x) ^ 2) := by
  obtain ⟨C_GM, hCGM_ge1, hGM⟩ := card_primes_small_unitRange_le K₀
  refine ⟨4 * C_GM, by linarith only [hCGM_ge1], fun x hx => ?_⟩
  intro Y₂
  have hx_ge16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx_rpow16 : (4 * (64 : ℝ) ^ 4) ^ 16 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith only [hx_ge16]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := Real.exp_one_lt_d9.le.trans (by linarith only [hx_ge16])
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge1
  -- Show `1 ≤ Real.sqrt x / (Real.log x) ^ 4`
  have hratio_ge1 : 1 ≤ Real.sqrt x / (Real.log x) ^ 4 := by
    have hlog_le_x64 : Real.log x ≤ 64 * x ^ (1 / 64 : ℝ) := by
      simpa using log_le_inv_mul_rpow (r := (1 / 64 : ℝ)) (by norm_num) hx_pos
    have hpow4 : (Real.log x) ^ 4 ≤ (64 : ℝ) ^ 4 * x ^ (1 / 16 : ℝ) := by
      refine (pow_le_pow_left₀ hlogx_pos.le hlog_le_x64 4).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 64 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]; norm_num
    have h1 : 4 * (64 : ℝ) ^ 4 ≤ x ^ (1 / 16 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hx_rpow16 (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      have hnum : (4 : ℝ) * (64 : ℝ) ^ 4 = 67108864 := by norm_num
      rwa [hnum]
    have hsqrt_ge : (Real.log x) ^ 4 ≤ Real.sqrt x := by
      have hx_exp : x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ge16]) (by norm_num)
      have hp : (64 : ℝ) ^ 4 * x ^ (1 / 16 : ℝ) ≤ x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) := by
        nlinarith only [h1, Real.rpow_pos_of_pos hx_pos (1 / 16 : ℝ)]
      exact hpow4.trans (hp.trans hx_exp)
    exact (one_le_div (pow_pos hlogx_pos 4)).mpr hsqrt_ge
  let Y_GM : ℕ := max 1 ⌊Real.sqrt x / (Real.log x) ^ 4⌋₊
  have hYGM_ge1 : 1 ≤ Y_GM := le_max_left 1 _
  have hYGM_le : (Y_GM : ℝ) ≤ 2 * Real.sqrt x / (Real.log x) ^ 4 := by
    have hfl : (⌊Real.sqrt x / (Real.log x) ^ 4⌋₊ : ℝ) ≤ Real.sqrt x / (Real.log x) ^ 4 :=
      Nat.floor_le (by positivity)
    have hpos_r : 0 ≤ Real.sqrt x / (Real.log x) ^ 4 := by positivity
    rw [Nat.cast_max, Nat.cast_one, two_mul, add_div]
    exact max_le (by linarith only [hratio_ge1, hpos_r]) (by linarith only [hfl, hpos_r])
  let F_p : Nat.Primes → Finset (FinPlace K₀) :=
    fun p => (ones K₀ p).filter
      (fun 𝔭 => Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤ p.val / (Y₂ + 1))
  have hdisj_Fp : (dyadicHalfBand.primes (1 / x) : Set Nat.Primes).PairwiseDisjoint F_p := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun 𝔭 h₁ h₂ => hne ?_
    have hr₁ : 𝔭.resPrime = p₁ :=
      Primes.mem_pPlaces_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
    have hr₂ : 𝔭.resPrime = p₂ :=
      Primes.mem_pPlaces_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
    exact hr₁.symm.trans hr₂
  let S_R4 : Finset (HeightOneSpectrum (𝓞 K₀)) := (dyadicHalfBand.primes (1 / x)).biUnion F_p
  have hcard_S :
      (∑ p ∈ dyadicHalfBand.primes (1 / x), ((F_p p).card : ℝ)) = (S_R4.card : ℝ) := by
    dsimp [S_R4]
    rw [Finset.card_biUnion hdisj_Fp, Nat.cast_sum]
  have hS_bound : ∀ 𝔭 ∈ S_R4, Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤ Y_GM := by
    intro 𝔭 h𝔭
    rcases Finset.mem_biUnion.mp h𝔭 with ⟨p, hp_band, h𝔭_F⟩
    have hp_hi : (p.val : ℝ) ≤ x := (mem_dyadicHalfBand_primes_inv hx_pos).mp hp_band |>.2
    have hle_div : Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤ p.val / (Y₂ + 1) :=
      (Finset.mem_filter.mp h𝔭_F).2
    have hdiv_le_YGM : p.val / (Y₂ + 1) ≤ Y_GM := by
      have hY₂_gt : Real.sqrt x * (Real.log x) ^ 4 < (Y₂ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : ((p.val / (Y₂ + 1) : ℕ) : ℝ) * ((Y₂ : ℝ) + 1) ≤ x := by
        have hnat : (p.val / (Y₂ + 1)) * (Y₂ + 1) ≤ p.val := Nat.div_mul_le_self _ _
        have hcast : (((p.val / (Y₂ + 1)) * (Y₂ + 1) : ℕ) : ℝ) ≤ (p.val : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        exact hcast.trans hp_hi
      have h2 : ((p.val / (Y₂ + 1) : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ 4 := by
        have hdiv : ((p.val / (Y₂ + 1) : ℕ) : ℝ) ≤ x / ((Y₂ : ℝ) + 1) :=
          (le_div_iff₀ (by positivity)).mpr h1
        have hdiv2 : x / ((Y₂ : ℝ) + 1) ≤ x / (Real.sqrt x * (Real.log x) ^ 4) :=
          div_le_div_of_nonneg_left hx_pos.le
            (mul_pos (Real.sqrt_pos.mpr hx_pos) (pow_pos hlogx_pos 4)) hY₂_gt.le
        have heq_sq : x / (Real.sqrt x * (Real.log x) ^ 4) = Real.sqrt x / (Real.log x) ^ 4 :=
          div_sqrt_mul_eq (Real.sqrt_pos.mpr hx_pos).ne' (pow_ne_zero 4 hlogx_pos.ne')
            (Real.mul_self_sqrt hx_pos.le)
        exact hdiv.trans (hdiv2.trans_eq heq_sq)
      exact ((Nat.le_floor_iff (by positivity)).mpr h2).trans (le_max_right 1 _)
    exact hle_div.trans hdiv_le_YGM
  rw [hcard_S]
  calc
    (S_R4.card : ℝ) ≤ C_GM * (Y_GM : ℝ) ^ 2 := hGM Y_GM hYGM_ge1 S_R4 hS_bound
    _ ≤ C_GM * (2 * Real.sqrt x / (Real.log x) ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg Y_GM) hYGM_le 2) (by linarith only [hCGM_ge1])
    _ = (4 * C_GM) * (x / (Real.log x) ^ 8) := by
          rw [div_pow, mul_pow, Real.sq_sqrt hx_pos.le]
          ring
    _ ≤ (4 * C_GM) * (x / (Real.log x) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hCGM_ge1])
          have hpow28 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 8 :=
            pow_le_pow_right₀ hlogx_ge1 (by decide)
          exact div_le_div_of_nonneg_left hx_pos.le (pow_pos hlogx_pos 2) hpow28

/-! ## Section 5: Four-Range Assembly and Universe-Polymorphic Isomorphic Transfer -/

/-- Finiteness of `unitSurjectivePrimesUpTo K x` for every algebraic number field `K` and `x : ℝ`. -/
lemma finite_unitSurjectivePrimesUpTo
    (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    (unitSurjectivePrimesUpTo K x).Finite := by
  by_cases hx : 0 ≤ x
  · let U : Finset (FinPlace K) := (Finset.Icc 1 ⌊x⌋₊).biUnion (fun p => pPlaces K p)
    refine U.finite_toSet.subset ?_
    intro 𝔭 h𝔭
    have hnorm_le : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x := h𝔭.2
    have hp_le_norm : (𝔭 : FinPlace K).resPrime.val ≤ Ideal.absNorm 𝔭.asIdeal := by
      rw [FinPlace.absNorm_eq]
      conv_lhs => rw [← pow_one (𝔭 : FinPlace K).resPrime.val]
      exact Nat.pow_le_pow_right (𝔭 : FinPlace K).resPrime.prop.pos (𝔭 : FinPlace K).f_pos
    have hp_le_fl : (𝔭 : FinPlace K).resPrime.val ≤ ⌊x⌋₊ :=
      (Nat.le_floor_iff hx).mpr ((Nat.cast_le.mpr hp_le_norm).trans hnorm_le)
    rw [Finset.mem_coe]
    exact Finset.mem_biUnion.mpr
      ⟨(𝔭 : FinPlace K).resPrime.val,
       Finset.mem_Icc.mpr ⟨(𝔭 : FinPlace K).resPrime.prop.one_le, hp_le_fl⟩,
       mem_pPlaces.mpr rfl⟩
  · refine Set.finite_empty.subset ?_
    intro 𝔭 h𝔭
    have hnn : (0 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := Nat.cast_nonneg _
    exact False.elim ((not_le.mp hx).not_ge (hnn.trans h𝔭.2))

/-- Four-range quantitative Artin primitive-root density lower bound on an embedded subfield
`K₀ : IntermediateField ℚ ℂ` with `Infinite (𝓞 K₀)ˣ`. -/
lemma artin_density_for_intermediateField
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] [Infinite (𝓞 K₀)ˣ] :
    ∃ c X₀ : ℝ, 0 < c ∧ 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        (unitSurjectivePrimesUpTo K₀ x).Finite ∧
          c * x / Real.log x ≤ ((unitSurjectivePrimesUpTo K₀ x).ncard : ℝ) := by
  obtain ⟨ε, hε_prim⟩ := exists_primitive_unit K₀
  obtain ⟨a₂, η, _, hη_prim, _, hη_nonsq⟩ := exists_max_two_pow_primitiveRoot K₀
  have hint_η_Z : IsIntegral ℤ (((η : K₀) : ℂ)) :=
    IsIntegral.map K₀.val.toRingHom.toIntAlgHom (η : 𝓞 K₀).2
  obtain ⟨ξ, hξ, _, _⟩ := exists_complex_nth_root (m := 2) (by decide) (((η : K₀) : ℂ)) hint_η_Z
  obtain ⟨c₁, hc₁_pos, hR1⟩ :=
    range1_chebotarev_lower_bound K₀ hη_prim hη_nonsq hξ ε hε_prim
  obtain ⟨C_R2, C_R2_err, hCR2_pos, hCR2_err_pos, hR2⟩ :=
    range2_kummerStep_upper_bound K₀ ε hε_prim
  let Z₀ : ℕ := max 2 (⌈8 * C_R2 / c₁⌉₊ + 1)
  have hZ₀_ge2 : 2 ≤ Z₀ := le_max_left 2 _
  have hCR2_div_Z₀ : C_R2 / (Z₀ : ℝ) ≤ c₁ / 8 := by
    have hZ_gt : 8 * C_R2 / c₁ < (Z₀ : ℝ) := by
      have h1 : 8 * C_R2 / c₁ < (⌈8 * C_R2 / c₁⌉₊ : ℝ) + 1 := by
        linarith [Nat.le_ceil (8 * C_R2 / c₁)]
      have h2 : (⌈8 * C_R2 / c₁⌉₊ : ℝ) + 1 ≤ (Z₀ : ℝ) := by
        have : ⌈8 * C_R2 / c₁⌉₊ + 1 ≤ Z₀ := le_max_right 2 _
        exact_mod_cast this
      exact h1.trans_le h2
    have hZ_pos : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hZ₀_ge2)
    rw [div_le_iff₀ hZ_pos]
    have hm := mul_le_mul_of_nonneg_left hZ_gt.le (by positivity : 0 ≤ c₁ / 8)
    have hlhs : (c₁ / 8) * (8 * C_R2 / c₁) = C_R2 := by field_simp [hc₁_pos.ne']
    rwa [hlhs] at hm
  obtain ⟨X₁, hX₁_ge2, hX₁⟩ := hR1 Z₀
  obtain ⟨X_R3, hXR3_ge2, hX_R3⟩ := range3_sieve_upper_bound K₀ (ε_tol := c₁ / 8) (by positivity)
  obtain ⟨C_R4, hCR4_pos, hR4⟩ := range4_small_range_upper_bound K₀
  obtain ⟨D_K, hDK_eq⟩ : ∃ D_K : ℕ, D_K = (NumberField.discr K₀).natAbs := ⟨_, rfl⟩
  let X₀ : ℝ :=
    max (max X₁ X_R3)
      (max (max 16 (2 * (D_K : ℝ) + 16))
        (max ((4 * (64 : ℝ) ^ 4) ^ 16) (Real.exp (8 * (C_R2_err + C_R4) / c₁ + 2))))
  have hX₀_ge2 : 2 ≤ X₀ := hX₁_ge2.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c₁ / 2, X₀, by positivity, hX₀_ge2, fun x hx => ?_⟩
  refine ⟨finite_unitSurjectivePrimesUpTo K₀ x, ?_⟩
  have hx_X₁ : X₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_R3 : X_R3 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_R2 : max 16 (2 * ((NumberField.discr K₀).natAbs : ℝ) + 16) ≤ x := by
    rw [← hDK_eq]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_R4 : max 16 ((4 * (64 : ℝ) ^ 4) ^ 16) ≤ x := by
    refine max_le ?_ ?_
    · exact ((le_max_left 16 _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hx
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_exp_err : Real.exp (8 * (C_R2_err + C_R4) / c₁ + 2) ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_two (hX₀_ge2.trans hx)
  have hlogx_ge_err : 8 * (C_R2_err + C_R4) / c₁ + 2 ≤ Real.log x := by
    have hl := Real.log_le_log (Real.exp_pos _) hx_exp_err
    rwa [Real.log_exp] at hl
  have hlogx_pos : 0 < Real.log x := by
    have : 0 < 8 * (C_R2_err + C_R4) / c₁ + 2 := by positivity
    linarith only [this, hlogx_ge_err]
  let Y₁ : ℕ := ⌊Real.sqrt x / (Real.log x) ^ 4⌋₊
  let Y₂ : ℕ := ⌊Real.sqrt x * (Real.log x) ^ 4⌋₊
  -- Pointwise four-range partition at each `p ∈ dyadicHalfBand.primes (1 / x)`
  have hper_p_union :
      ∀ p ∈ dyadicHalfBand.primes (1 / x),
        (((ones K₀ p).filter (fun 𝔭 => ∀ ℓ : ℕ, ℓ ≤ Z₀ → ¬ failsAtPrime K₀ 𝔭 ℓ)).card : ℝ) ≤
          (((ones K₀ p).filter (IsUnitSurjectivePrime K₀)).card : ℝ) +
          (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime,
            (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) +
          (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
            (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) +
          (((ones K₀ p).filter
            (fun 𝔭 => Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤
              p.val / (Y₂ + 1))).card : ℝ) := by
    intro p _
    let A := (ones K₀ p).filter (fun 𝔭 => ∀ ℓ : ℕ, ℓ ≤ Z₀ → ¬ failsAtPrime K₀ 𝔭 ℓ)
    let S_surj := (ones K₀ p).filter (IsUnitSurjectivePrime K₀)
    let S_2 := ((Finset.Ioc Z₀ Y₁).filter Nat.Prime).biUnion
      (fun ℓ => (ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ))
    let S_3 := ((Finset.Ioc Y₁ Y₂).filter Nat.Prime).biUnion
      (fun ℓ => (ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ))
    let S_4 := (ones K₀ p).filter
      (fun 𝔭 => Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤ p.val / (Y₂ + 1))
    have hsub_A : A ⊆ S_surj ∪ S_2 ∪ S_3 ∪ S_4 := by
      intro 𝔭 h𝔭
      obtain ⟨h_ones, h_noZ₀⟩ := Finset.mem_filter.mp h𝔭
      by_cases hsurj : IsUnitSurjectivePrime K₀ 𝔭
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h_ones, hsurj⟩)))
      · rcases nonSurjective_ones_dichotomy h_ones Y₂ hsurj with ⟨ℓ, hℓ_Y₂, hfail⟩ | hsmall
        · have hℓ_gt_Z₀ : Z₀ < ℓ := by
            by_contra hle
            exact h_noZ₀ ℓ (not_lt.mp hle) hfail
          by_cases hℓ_Y₁ : ℓ ≤ Y₁
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr
                ⟨Finset.mem_Ioc.mpr ⟨hℓ_gt_Z₀, hℓ_Y₁⟩, hfail.1⟩,
                Finset.mem_filter.mpr ⟨h_ones, hfail⟩⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr
                ⟨Finset.mem_Ioc.mpr ⟨not_le.mp hℓ_Y₁, hℓ_Y₂⟩, hfail.1⟩,
                Finset.mem_filter.mpr ⟨h_ones, hfail⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h_ones, hsmall⟩)
    have hnat_card :
        A.card ≤ S_surj.card +
          (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime,
            ((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card) +
          (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
            ((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card) +
          S_4.card := by
      have hu1 := (Finset.card_le_card hsub_A).trans (Finset.card_union_le _ _)
      have hu2 := Finset.card_union_le (S_surj ∪ S_2) S_3
      have hu3 := Finset.card_union_le S_surj S_2
      have hb2 : S_2.card ≤ ∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime,
          ((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card := Finset.card_biUnion_le
      have hb3 : S_3.card ≤ ∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
          ((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card := Finset.card_biUnion_le
      omega
    exact_mod_cast hnat_card
  -- Sum `hper_p_union` over `p ∈ dyadicHalfBand.primes (1 / x)` and combine Ranges 1–4
  have hsum_union :
      (∑ p ∈ dyadicHalfBand.primes (1 / x),
        (((ones K₀ p).filter (fun 𝔭 => ∀ ℓ : ℕ, ℓ ≤ Z₀ → ¬ failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) ≤
      (∑ p ∈ dyadicHalfBand.primes (1 / x),
        (((ones K₀ p).filter (IsUnitSurjectivePrime K₀)).card : ℝ)) +
      (∑ ℓ ∈ (Finset.Ioc Z₀ Y₁).filter Nat.Prime,
        ∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) +
      (∑ ℓ ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
        ∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (fun 𝔭 => failsAtPrime K₀ 𝔭 ℓ)).card : ℝ)) +
      (∑ p ∈ dyadicHalfBand.primes (1 / x),
        (((ones K₀ p).filter
          (fun 𝔭 => Nat.card (Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom).range ≤
            p.val / (Y₂ + 1))).card : ℝ)) := by
    refine (Finset.sum_le_sum hper_p_union).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := dyadicHalfBand.primes (1 / x))
          (t := (Finset.Ioc Z₀ Y₁).filter Nat.Prime),
        Finset.sum_comm (s := dyadicHalfBand.primes (1 / x))
          (t := (Finset.Ioc Y₁ Y₂).filter Nat.Prime)]
  have hb1 := hX₁ x hx_X₁
  have hb2 := hR2 Z₀ hZ₀_ge2 x hx_R2
  have hb3 := hX_R3 x hx_R3
  have hb4 := hR4 x hx_R4
  have hb2_main :
      (C_R2 / (Z₀ : ℝ)) * (x / Real.log x) ≤ (c₁ / 8) * x / Real.log x := by
    calc
      (C_R2 / (Z₀ : ℝ)) * (x / Real.log x) ≤ (c₁ / 8) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right hCR2_div_Z₀ (by positivity)
      _ = (c₁ / 8) * x / Real.log x := by ring
  have herr_24 :
      (C_R2_err + C_R4) * (x / (Real.log x) ^ 2) ≤ (c₁ / 8) * x / Real.log x := by
    have hcoeff : (C_R2_err + C_R4) / Real.log x ≤ c₁ / 8 := by
      rw [div_le_iff₀ hlogx_pos]
      have hgt : 8 * (C_R2_err + C_R4) / c₁ ≤ Real.log x := by linarith only [hlogx_ge_err]
      have hm := mul_le_mul_of_nonneg_left hgt (by positivity : 0 ≤ c₁ / 8)
      have hl : (c₁ / 8) * (8 * (C_R2_err + C_R4) / c₁) = C_R2_err + C_R4 := by
        field_simp [hc₁_pos.ne']
      rwa [hl] at hm
    calc
      (C_R2_err + C_R4) * (x / (Real.log x) ^ 2)
          = ((C_R2_err + C_R4) / Real.log x) * (x / Real.log x) := by
            field_simp [hlogx_pos.ne']
      _ ≤ (c₁ / 8) * (x / Real.log x) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (c₁ / 8) * x / Real.log x := by ring
  have hsurj_sum_ge :
      (c₁ / 2) * x / Real.log x ≤
        ∑ p ∈ dyadicHalfBand.primes (1 / x),
          (((ones K₀ p).filter (IsUnitSurjectivePrime K₀)).card : ℝ) := by
    have hpos_xlog : 0 < c₁ * (x / Real.log x) := by positivity
    have hrew_all :
        c₁ * x / Real.log x = c₁ * (x / Real.log x) ∧
        (c₁ / 8) * x / Real.log x = (c₁ / 8) * (x / Real.log x) ∧
        (c₁ / 2) * x / Real.log x = (c₁ / 2) * (x / Real.log x) ∧
        C_R2_err * (x / (Real.log x) ^ 2) + C_R4 * (x / (Real.log x) ^ 2) =
          (C_R2_err + C_R4) * (x / (Real.log x) ^ 2) :=
      ⟨by ring, by ring, by ring, by ring⟩
    linarith only [hb1, hsum_union, hb2, hb3, hb4, hb2_main, herr_24, hpos_xlog,
      hrew_all.1, hrew_all.2.1, hrew_all.2.2.1, hrew_all.2.2.2]
  -- Embed the disjoint biUnion of `(ones K₀ p).filter (IsUnitSurjectivePrime K₀)` into `unitSurjectivePrimesUpTo K₀ x`
  let G_p : Nat.Primes → Finset (FinPlace K₀) :=
    fun p => (ones K₀ p).filter (IsUnitSurjectivePrime K₀)
  have hdisj_Gp : (dyadicHalfBand.primes (1 / x) : Set Nat.Primes).PairwiseDisjoint G_p := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun 𝔭 h₁ h₂ => hne ?_
    have hr₁ : 𝔭.resPrime = p₁ :=
      Primes.mem_pPlaces_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
    have hr₂ : 𝔭.resPrime = p₂ :=
      Primes.mem_pPlaces_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
    exact hr₁.symm.trans hr₂
  let U_surj : Finset (HeightOneSpectrum (𝓞 K₀)) :=
    (dyadicHalfBand.primes (1 / x)).biUnion G_p
  have hU_sub : (U_surj : Set (HeightOneSpectrum (𝓞 K₀))) ⊆ unitSurjectivePrimesUpTo K₀ x := by
    intro 𝔭 h𝔭
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp h𝔭) with ⟨p, hp_band, h𝔭_G⟩
    obtain ⟨h_ones, h_surj⟩ := Finset.mem_filter.mp h𝔭_G
    have h_res : FinPlace.resPrime 𝔭 = p :=
      Primes.mem_pPlaces_iff.mp (Finset.mem_filter.mp h_ones).1
    have h_f : FinPlace.f 𝔭 = 1 := (Finset.mem_filter.mp h_ones).2
    have hp_hi : (p.val : ℝ) ≤ x := (mem_dyadicHalfBand_primes_inv hx_pos).mp hp_band |>.2
    refine ⟨h_surj, ?_⟩
    rw [FinPlace.absNorm_eq, h_f, pow_one, h_res]
    exact hp_hi
  have hU_card :
      (∑ p ∈ dyadicHalfBand.primes (1 / x), ((G_p p).card : ℝ)) = (U_surj.card : ℝ) := by
    dsimp [U_surj]
    rw [Finset.card_biUnion hdisj_Gp, Nat.cast_sum]
  have hncard_ge : U_surj.card ≤ (unitSurjectivePrimesUpTo K₀ x).ncard := by
    rw [← Set.ncard_coe_finset U_surj]
    exact Set.ncard_le_ncard hU_sub (finite_unitSurjectivePrimesUpTo K₀ x)
  exact hsurj_sum_ge.trans (hU_card.trans_le (by exact_mod_cast hncard_ge))

/-- **Quantitative Number-Field Artin Primitive Root Theorem (`numberField_artin_primitive_root_density_proved`)**:
for every algebraic number field `(K : Type*) [Field K] [NumberField K]` with `Infinite (𝓞 K)ˣ`,
there exist `c > 0` and `X₀ ≥ 2` such that for all `x ≥ X₀`, `unitSurjectivePrimesUpTo K x` is
finite and `c * x / Real.log x ≤ ((unitSurjectivePrimesUpTo K x).ncard : ℝ)`. -/
theorem numberField_artin_primitive_root_density_proved
    (K : Type*) [Field K] [NumberField K] [Infinite (𝓞 K)ˣ] :
    ∃ c X₀ : ℝ, 0 < c ∧ 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        (unitSurjectivePrimesUpTo K x).Finite ∧
          c * x / Real.log x ≤ ((unitSurjectivePrimesUpTo K x).ncard : ℝ) := by
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K₀ : IntermediateField ℚ ℂ := φ.fieldRange
  let e : K ≃ₐ[ℚ] K₀ := AlgEquiv.ofInjectiveField φ
  have _ : FiniteDimensional ℚ K₀ := Module.Finite.equiv e.toLinearEquiv
  have _ : Infinite (𝓞 K₀)ˣ :=
    (infinite_units_iff_of_ringEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv)).mp inferInstance
  obtain ⟨c, X₀, hc_pos, hX₀_ge2, hK₀⟩ := artin_density_for_intermediateField K₀
  refine ⟨c, X₀, hc_pos, hX₀_ge2, fun x hx => ?_⟩
  obtain ⟨hfin₀, hcard₀⟩ := hK₀ x hx
  let E := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e.symm.toRingEquiv)
  have himg : E '' unitSurjectivePrimesUpTo K₀ x = unitSurjectivePrimesUpTo K x :=
    image_unitSurjectivePrimesUpTo_eq e.symm.toRingEquiv x
  have hfinK : (unitSurjectivePrimesUpTo K x).Finite := himg ▸ hfin₀.image E
  have hncard_eq : (unitSurjectivePrimesUpTo K x).ncard = (unitSurjectivePrimesUpTo K₀ x).ncard := by
    rw [← himg]
    exact Set.ncard_image_of_injective _ E.injective
  refine ⟨hfinK, ?_⟩
  rwa [hncard_eq]

end TruthMines.Core.NumberTheory.EuclideanNumberFields
end
