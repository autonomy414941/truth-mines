module

public import TruthMines.CyclicCubicTwoPartBsd.CyclicCubicStructureAndClassOne
public import TruthMines.Core.NumberTheory.Arith.CFT.Kummer
public import TruthMines.Core.NumberTheory.Arith.CFT.FieldLocal
public import TruthMines.Core.NumberTheory.Arith.CFT.GalMatch
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.Infinity
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Class-Group Parity, Kummer Unit Descent, and Local-Global Square Witnesses Over `CyclicCubicField p`

Establishes the five class-field-theoretic and Dedekind-domain descent results over
`CyclicCubicField p` (`p` prime, `p % 3 = 1`) connecting parity of `NumberField.classNumber` to
`2`-Selmer units and local squares:

1. `inertHeightOneSpectrum`, `eq_inertHeightOneSpectrum_of_natCast_mem`,
   `inert_ne_conductor_cyclicCubicField`, and `adicCompletionAlgEquivPlaceCompletion`.
2. `exists_unit_mul_inert_prod_of_even_valuation` and
   `exists_norm_one_unit_mul_neg_pow_cyclicCubicField`.
3. `isSquare_adicCompletion_of_norm_eq_one_and_odd_inert`.
4. `unit_isSquare_of_four_dvd_sub_sq`.
5. `exists_even_val_principal_prime_local_square_nonSquare_of_even_classNumber`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
open scoped Classical BigOperators nonZeroDivisors
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.CFT

namespace TruthMines.CyclicCubicTwoPartBsd

private theorem pow_eq_of_mod_eq_aux {M : Type*} [CommMonoid M] {ζ : M} {p : ℕ}
    (hζ : ζ ^ p = 1) {a b : ℕ} (hab : a % p = b % p) :
    ζ ^ a = ζ ^ b := by
  conv_lhs => rw [← Nat.div_add_mod a p, pow_add, pow_mul, hζ, one_pow, one_mul]
  conv_rhs => rw [← Nat.div_add_mod b p, pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [hab]

/-! ## Section 1: Inert Prime Ideals, Valuations, and Completion Bridge -/

section InertPrimeIdealAndValuation

variable {K : Type} [Field K] [NumberField K]

/-- The canonical prime ideal `(ℓ) · 𝓞 K : HeightOneSpectrum (𝓞 K)` attached to a rational prime `ℓ`
inert in `K` (`IsInertPrimeInNumberField K ℓ`). -/
def inertHeightOneSpectrum (K : Type) [Field K] [NumberField K] (ℓ : ℕ)
    (hℓ : IsInertPrimeInNumberField K ℓ) : HeightOneSpectrum (𝓞 K) where
  asIdeal := Ideal.span {(ℓ : 𝓞 K)}
  isPrime := hℓ.2
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact hℓ.1.ne_zero

@[simp]
theorem inertHeightOneSpectrum_asIdeal (ℓ : ℕ) (hℓ : IsInertPrimeInNumberField K ℓ) :
    (inertHeightOneSpectrum K ℓ hℓ).asIdeal = Ideal.span {(ℓ : 𝓞 K)} := rfl

theorem inertHeightOneSpectrum_isPrincipal (ℓ : ℕ) (hℓ : IsInertPrimeInNumberField K ℓ) :
    (inertHeightOneSpectrum K ℓ hℓ).asIdeal.IsPrincipal :=
  ⟨⟨(ℓ : 𝓞 K), rfl⟩⟩

/-- When `ℓ` is inert in `K`, `inertHeightOneSpectrum K ℓ hℓ` is the unique prime ideal of `𝓞 K`
containing `(ℓ : 𝓞 K)`. -/
theorem eq_inertHeightOneSpectrum_of_natCast_mem {ℓ : ℕ} (hℓ : IsInertPrimeInNumberField K ℓ)
    {v : HeightOneSpectrum (𝓞 K)} (hmem : (ℓ : 𝓞 K) ∈ v.asIdeal) :
    v = inertHeightOneSpectrum K ℓ hℓ := by
  let v₀ := inertHeightOneSpectrum K ℓ hℓ
  have hle : v₀.asIdeal ≤ v.asIdeal := by
    rw [inertHeightOneSpectrum_asIdeal, Ideal.span_singleton_le_iff_mem]
    exact hmem
  exact HeightOneSpectrum.ext (v₀.isMaximal.eq_of_le v.isPrime.ne_top hle).symm

@[simp]
theorem resPrime_inertHeightOneSpectrum (ℓ : ℕ) (hℓ : IsInertPrimeInNumberField K ℓ) :
    (FinPlace.resPrime (inertHeightOneSpectrum K ℓ hℓ) : ℕ) = ℓ := by
  have hmem : (ℓ : 𝓞 K) ∈ (inertHeightOneSpectrum K ℓ hℓ).asIdeal :=
    Ideal.mem_span_singleton_self _
  exact (FinPlace.prime_mem_iff (inertHeightOneSpectrum K ℓ hℓ) ℓ hℓ.1).mp hmem

theorem eq_inertHeightOneSpectrum_iff_resPrime {ℓ : ℕ} (hℓ : IsInertPrimeInNumberField K ℓ)
    (v : HeightOneSpectrum (𝓞 K)) :
    v = inertHeightOneSpectrum K ℓ hℓ ↔ (FinPlace.resPrime v : ℕ) = ℓ := by
  constructor
  · rintro rfl
    exact resPrime_inertHeightOneSpectrum ℓ hℓ
  · intro hv
    apply eq_inertHeightOneSpectrum_of_natCast_mem hℓ
    rw [FinPlace.prime_mem_iff v ℓ hℓ.1]
    exact hv

theorem intValuation_inertHeightOneSpectrum_self (ℓ : ℕ) (hℓ : IsInertPrimeInNumberField K ℓ) :
    (inertHeightOneSpectrum K ℓ hℓ).intValuation (ℓ : 𝓞 K) = WithZero.exp (-1 : ℤ) := by
  let v := inertHeightOneSpectrum K ℓ hℓ
  have hne : (ℓ : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.1.ne_zero
  rw [v.intValuation_eq_exp_neg_multiplicity hne,
    show Ideal.span {(ℓ : 𝓞 K)} = v.asIdeal ^ 1 by simp [v, inertHeightOneSpectrum_asIdeal],
    multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
  simp

theorem valuation_inertHeightOneSpectrum_self (ℓ : ℕ) (hℓ : IsInertPrimeInNumberField K ℓ) :
    (inertHeightOneSpectrum K ℓ hℓ).valuation K (ℓ : K) = WithZero.exp (-1 : ℤ) := by
  rw [← map_natCast (algebraMap (𝓞 K) K) ℓ, HeightOneSpectrum.valuation_of_algebraMap]
  exact intValuation_inertHeightOneSpectrum_self ℓ hℓ

theorem valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum {ℓ : ℕ}
    (hℓ : IsInertPrimeInNumberField K ℓ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ≠ inertHeightOneSpectrum K ℓ hℓ) :
    v.valuation K (ℓ : K) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 K) K) ℓ, HeightOneSpectrum.valuation_of_algebraMap]
  refine v.intValuation_eq_one_iff.mpr fun hmem ↦ hv ?_
  exact eq_inertHeightOneSpectrum_of_natCast_mem hℓ hmem

theorem ord_inertHeightOneSpectrum_self (ℓ : ℕ) (hℓ : IsInertPrimeInNumberField K ℓ) :
    let v : FinPlace K := inertHeightOneSpectrum K ℓ hℓ
    v.ord ((Place.fin v).algebraUnits (Units.mk0 (ℓ : K) (Nat.cast_ne_zero.mpr hℓ.1.ne_zero))) = 1 := by
  intro v
  rw [FinPlace.ord_eq_iff, Place.coe_algebraUnits, Place.norm_algebraMap, Place.abv_fin,
    Units.val_mk0, FinPlace.abv_eq_step_zpow_iff]
  simpa [v] using valuation_inertHeightOneSpectrum_self (K := K) ℓ hℓ

theorem ord_natCast_eq_zero_of_ne_inertHeightOneSpectrum {ℓ : ℕ}
    (hℓ : IsInertPrimeInNumberField K ℓ) {v : FinPlace K}
    (hv : v ≠ inertHeightOneSpectrum K ℓ hℓ) :
    v.ord ((Place.fin v).algebraUnits (Units.mk0 (ℓ : K) (Nat.cast_ne_zero.mpr hℓ.1.ne_zero))) = 0 := by
  rw [FinPlace.ord_eq_iff, Place.coe_algebraUnits, Place.norm_algebraMap, Place.abv_fin,
    Units.val_mk0, neg_zero, FinPlace.abv_eq_step_zpow_iff, WithZero.exp_zero]
  exact valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum hℓ hv

theorem valuation_eq_exp_neg_ord (v : FinPlace K) {x : K} (hx : x ≠ 0) :
    v.valuation K x =
      WithZero.exp (-v.ord ((Place.fin v).algebraUnits (Units.mk0 x hx))) := by
  rw [← FinPlace.abv_eq_step_zpow_iff]
  have h := (v.ord_eq_iff ((Place.fin v).algebraUnits (Units.mk0 x hx)) _).mp rfl
  simpa [Place.coe_algebraUnits, Place.norm_algebraMap] using h

/-- The ramified conductor prime `p` (`p % 3 = 1`) is never inert in `CyclicCubicField p`. -/
theorem inert_ne_conductor_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    {ℓ : ℕ} (hℓ : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) ℓ) :
    ℓ ≠ p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  intro hEq
  have hp_inert : IsInertPrimeInNumberField (CyclicCubicField p) p := hEq ▸ hℓ
  let K := CyclicCubicField p
  let L := CyclotomicField p ℚ
  let b := gaussPeriodIntegralBasis p hp3
  let I_K : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  let I_L : Ideal (𝓞 L) := Ideal.span {(p : 𝓞 L)}
  let A := 𝓞 K ⧸ I_K
  let B := 𝓞 L ⧸ I_L
  let π_K : 𝓞 K →+* A := Ideal.Quotient.mk I_K
  let π_L : 𝓞 L →+* B := Ideal.Quotient.mk I_L
  have hCharA : CharP A p := by
    refine ⟨fun n ↦ ?_⟩
    rw [← map_natCast π_K, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, hz⟩
      have htr := congrArg (Algebra.trace ℤ (𝓞 K)) hz
      have htr_n : Algebra.trace ℤ (𝓞 K) (n : 𝓞 K) = 3 * (n : ℤ) := by
        have h1 := Algebra.coe_trace_int (K := K) (n : 𝓞 K)
        have hq : Algebra.trace ℚ K (algebraMap (𝓞 K) K (n : 𝓞 K)) = 3 * (n : ℚ) := by
          have : algebraMap (𝓞 K) K (n : 𝓞 K) = algebraMap ℚ K (n : ℚ) := by simp
          rw [this, Algebra.trace_algebraMap, finrank_cyclicCubicField p hp3]
          simp
        rw [hq] at h1
        exact_mod_cast h1
      have htr_pz : Algebra.trace ℤ (𝓞 K) ((p : 𝓞 K) * z) =
          (p : ℤ) * Algebra.trace ℤ (𝓞 K) z := by
        have : (p : 𝓞 K) * z = (p : ℤ) • z := by simp [zsmul_eq_mul]
        rw [this, LinearMap.map_smul, smul_eq_mul]
      rw [htr_n, htr_pz] at htr
      have hp_gt3 := prime_gt_three_of_mod_three_eq_one hp.out hp3
      have hcop : IsCoprime (p : ℤ) 3 :=
        ((Nat.coprime_primes hp.out Nat.prime_three).mpr (by omega)).isCoprime
      have hdvdZ : (p : ℤ) ∣ (n : ℤ) :=
        hcop.dvd_of_dvd_mul_left ⟨Algebra.trace ℤ (𝓞 K) z, htr⟩
      exact Int.natCast_dvd_natCast.mp hdvdZ
    · rintro ⟨k, rfl⟩
      exact ⟨(k : 𝓞 K), by push_cast; rfl⟩
  have hCharB : CharP B p := by
    refine ⟨fun n ↦ ?_⟩
    constructor
    · intro hnB
      have hmemL : (n : 𝓞 L) ∈ I_L := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa using hnB
      have hmemK : (n : 𝓞 K) ∈ I_K :=
        pullback_span_nat_from_cyclotomic p hp.out.ne_zero (n : 𝓞 K) (by simpa using hmemL)
      have hnA : (n : A) = 0 := by
        change π_K (n : 𝓞 K) = 0
        rwa [Ideal.Quotient.eq_zero_iff_mem]
      exact (CharP.cast_eq_zero_iff A p n).mp hnA
    · rintro ⟨k, rfl⟩
      change π_L ((p * k : ℕ) : 𝓞 L) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(k : 𝓞 L), by push_cast; rfl⟩
  let ζ := IsCyclotomicExtension.zeta p ℚ L
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
  let ζ_int : 𝓞 L := ⟨ζ, hζ.isIntegral hp.out.pos⟩
  have hζ_pow : ζ_int ^ p = 1 := Subtype.ext hζ.pow_eq_one
  have hb_frob : ∀ i : Fin 3,
      π_L (ringOfIntegersToCyclotomic p ((b i) ^ p)) = (((p - 1) / 3 : ℕ) : B) := by
    intro i
    have hb_map : ringOfIntegersToCyclotomic p (b i) =
        ∑ u ∈ cubicCosetFinset p i, ζ_int ^ ((u : ZMod p).val) := by
      apply Subtype.ext
      simp only [b, gaussPeriodIntegralBasis_apply]
      change gaussPeriodRaw p i =
        algebraMap (𝓞 L) L (∑ u ∈ cubicCosetFinset p i, ζ_int ^ ((u : ZMod p).val))
      unfold gaussPeriodRaw
      rw [map_sum]
      rfl
    rw [map_pow, map_pow, hb_map, map_sum, ← frobenius_def (R := B) p, map_sum]
    have hterm : ∀ u ∈ cubicCosetFinset p i,
        frobenius B p (π_L (ζ_int ^ ((u : ZMod p).val))) = 1 := by
      intro u _
      rw [frobenius_def, ← map_pow, ← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow, map_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_cubicCosetFinset p hp3 i,
      nsmul_one]
  have hsubL : ringOfIntegersToCyclotomic p ((b 0) ^ p - (b 1) ^ p) ∈ I_L := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hb_frob 0, hb_frob 1, sub_self]
  have hsubK : (b 0) ^ p - (b 1) ^ p ∈ I_K :=
    pullback_span_nat_from_cyclotomic p hp.out.ne_zero _ hsubL
  have hpowA : (π_K (b 0 - b 1)) ^ p = 0 := by
    rw [map_sub, sub_pow_char, ← map_pow π_K (b 0), ← map_pow π_K (b 1), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hsubK
  have hmem_prime : b 0 - b 1 ∈ I_K := by
    have : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I_K).mpr hp_inert.2
    exact Ideal.Quotient.eq_zero_iff_mem.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp hpowA)
  rw [Ideal.mem_span_singleton] at hmem_prime
  obtain ⟨z, hz⟩ := hmem_prime
  have hrepr := congrArg (fun w : 𝓞 K ↦ b.repr w 0) hz
  have hlhs : b.repr (b 0 - b 1) 0 = 1 := by
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, b.repr_self, b.repr_self]
    simp
  have hrhs : b.repr ((p : 𝓞 K) * z) 0 = (p : ℤ) * b.repr z 0 := by
    have : (p : 𝓞 K) * z = (p : ℤ) • z := by simp [zsmul_eq_mul]
    rw [this, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hlhs, hrhs] at hrepr
  have hp_dvd1 : (p : ℤ) ∣ 1 := ⟨b.repr z 0, hrepr⟩
  have hp1 : p = 1 := Int.natCast_dvd_natCast.mp hp_dvd1 |> Nat.dvd_one.mp
  exact hp.out.ne_one hp1

/-- Canonical `K`-algebra equivalence `(Place.fin v).Completion ≃ₐ[K] v.adicCompletion K` between
the normalized absolute-value completion in `TruthMines.Core.NumberTheory.Arith` and Mathlib's
`HeightOneSpectrum.adicCompletion`. -/
def adicCompletionAlgEquivPlaceCompletion (v : HeightOneSpectrum (𝓞 K)) :
    (Place.fin v).Completion ≃ₐ[K] v.adicCompletion K := by
  let vp : FinPlace K := v
  let f : K →+* v.adicCompletion K := algebraMap K (v.adicCompletion K)
  have hf_norm : ∀ x : K, ‖f x‖ = vp.abv x ^ vp.deg := by
    intro x
    rw [vp.abv_pow_deg, FinPlace.mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply]
    rfl
  let f₀ : WithAbs vp.abv →+* v.adicCompletion K :=
    f.comp (WithAbs.equiv vp.abv).toRingHom
  have hf₀_norm : ∀ x : WithAbs vp.abv, ‖f₀ x‖ = ‖x‖ ^ vp.deg := fun x ↦ hf_norm x.ofAbs
  have hf₀_cont : Continuous f₀ := by
    refine continuous_of_continuousAt_zero f₀.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds_nhds]
    intro ε hε
    have hd_pos : (0 : ℝ) < (vp.deg : ℝ) := Nat.cast_pos.mpr vp.deg_pos
    refine ⟨ε ^ (vp.deg : ℝ)⁻¹, Real.rpow_pos_of_pos hε _, fun x hx ↦ ?_⟩
    rw [dist_zero_right] at hx ⊢
    change ‖f₀ x‖ < ε
    rw [hf₀_norm]
    calc ‖x‖ ^ vp.deg
        = (‖x‖ ^ (vp.deg : ℝ)) := (Real.rpow_natCast ‖x‖ vp.deg).symm
      _ < ((ε ^ (vp.deg : ℝ)⁻¹) ^ (vp.deg : ℝ)) :=
          Real.rpow_lt_rpow (norm_nonneg x) hx hd_pos
      _ = ε := Real.rpow_inv_rpow hε.le hd_pos.ne'
  let g : (Place.fin vp).Completion →+* v.adicCompletion K :=
    (UniformSpace.Completion.extensionHom f₀ hf₀_cont).comp
      (Place.fin vp).completionEquiv.toRingHom
  have hg_alg : ∀ x : K, g (algebraMap K (Place.fin vp).Completion x) = f x := fun x ↦
    UniformSpace.Completion.extensionHom_coe f₀ hf₀_cont (WithAbs.toAbs vp.abv x)
  have hg_cont : Continuous g :=
    (UniformSpace.Completion.continuous_extension).comp
      (Place.fin vp).completionEquiv_isometry.continuous
  have hg_norm : ∀ z : (Place.fin vp).Completion, ‖g z‖ = ‖z‖ ^ vp.deg := by
    intro z
    refine (Place.fin vp).denseRange_algebraMap.induction_on z
      (isClosed_eq hg_cont.norm (continuous_norm.pow vp.deg)) fun x ↦ ?_
    rw [hg_alg, Place.norm_algebraMap, Place.abv_fin, hf_norm]
  have hg_closed : IsClosed (Set.range g) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq y hmem hlim
    choose z hz using hmem
    have hcauchy : CauchySeq z := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε ^ vp.deg) (pow_pos hε vp.deg)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rw [← hz m, ← hz n, dist_eq_norm, ← map_sub, hg_norm] at hmn
      rw [dist_eq_norm]
      by_contra hge
      push Not at hge
      exact not_le_of_gt hmn (pow_le_pow_left₀ hε.le hge vp.deg)
    obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hgz₀ : Tendsto (g ∘ z) atTop (𝓝 (g z₀)) := (hg_cont.tendsto z₀).comp hz₀
    have hgz_eq : (g ∘ z) = seq := funext hz
    rw [hgz_eq] at hgz₀
    exact ⟨z₀, tendsto_nhds_unique hgz₀ hlim⟩
  have hg_surj : Function.Surjective g := by
    intro y
    have hsub : Set.range f ⊆ Set.range g := by
      rintro _ ⟨x, rfl⟩
      exact ⟨algebraMap K (Place.fin vp).Completion x, hg_alg x⟩
    have hdense : DenseRange f := v.denseRange_algebraMap K
    have : y ∈ closure (Set.range g) :=
      closure_mono hsub (hdense y)
    rwa [hg_closed.closure_eq] at this
  exact AlgEquiv.ofBijective
    { toRingHom := g
      commutes' := hg_alg }
    ⟨g.injective, hg_surj⟩

end InertPrimeIdealAndValuation

/-! ## Section 2: Odd-Class-Number `S`-Supported Even-Valuation Decomposition -/

section OddClassNumberInertDecomposition

/-- Over any number field `K` with odd class number (`¬ (2 ∣ NumberField.classNumber K)`), every
nonzero `d ∈ K` whose `v`-adic valuation is even outside a finite set `S` of inert rational primes
decomposes as `d = (z : K) ^ 2 * (algebraMap (𝓞 K) K u₀) * ∏ s ∈ T, (s.1 : K)` for some `z : Kˣ`,
`u₀ : (𝓞 K)ˣ`, and subset `T ⊆ S`. -/
theorem exists_unit_mul_inert_prod_of_even_valuation
    {K : Type} [Field K] [NumberField K]
    (hh : ¬ (2 ∣ NumberField.classNumber K))
    (S : Finset {ℓ : ℕ // IsInertPrimeInNumberField K ℓ})
    {d : K} (hd : d ≠ 0)
    (heven : ∀ v : HeightOneSpectrum (𝓞 K),
      (∀ s ∈ S, v ≠ inertHeightOneSpectrum K s.1 s.2) →
      ∃ k : ℤ, v.valuation K d = WithZero.exp (2 * k)) :
    ∃ (z : Kˣ) (u₀ : (𝓞 K)ˣ) (T : Finset {ℓ : ℕ // IsInertPrimeInNumberField K ℓ}),
      T ⊆ S ∧
      d = (z : K) ^ 2 * algebraMap (𝓞 K) K (u₀ : 𝓞 K) * ∏ s ∈ T, (s.1 : K) := by
  let u_d : Kˣ := Units.mk0 d hd
  let vOf (s : {ℓ : ℕ // IsInertPrimeInNumberField K ℓ}) : FinPlace K :=
    inertHeightOneSpectrum K s.1 s.2
  have hvOf_inj : Function.Injective vOf := by
    intro s₁ s₂ hEq
    apply Subtype.ext
    have h1 := resPrime_inertHeightOneSpectrum (K := K) s₁.1 s₁.2
    have h2 := resPrime_inertHeightOneSpectrum (K := K) s₂.1 s₂.2
    change (FinPlace.resPrime (vOf s₁) : ℕ) = s₁.1 at h1
    change (FinPlace.resPrime (vOf s₂) : ℕ) = s₂.1 at h2
    rw [← h1, ← h2, hEq]
  let T : Finset {ℓ : ℕ // IsInertPrimeInNumberField K ℓ} :=
    S.filter fun s ↦ ¬ (2 : ℤ) ∣ (vOf s).ord ((Place.fin (vOf s)).algebraUnits u_d)
  let uOf (s : {ℓ : ℕ // IsInertPrimeInNumberField K ℓ}) : Kˣ :=
    Units.mk0 (s.1 : K) (Nat.cast_ne_zero.mpr s.2.1.ne_zero)
  let P_T : Kˣ := ∏ s ∈ T, uOf s
  let d' : Kˣ := u_d * P_T
  have hord_P : ∀ v : FinPlace K,
      v.ord ((Place.fin v).algebraUnits P_T) =
        ∑ s ∈ T, if v = vOf s then (1 : ℤ) else 0 := by
    intro v
    have hmap : v.ord ((Place.fin v).algebraUnits P_T) =
        Multiplicative.toAdd (v.ordHom ((Place.fin v).algebraUnits P_T)) := rfl
    rw [hmap]
    dsimp [P_T]
    rw [map_prod, map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change v.ord ((Place.fin v).algebraUnits (uOf s)) = if v = vOf s then 1 else 0
    split_ifs with hv
    · subst hv
      exact ord_inertHeightOneSpectrum_self s.1 s.2
    · exact ord_natCast_eq_zero_of_ne_inertHeightOneSpectrum s.2 hv
  have hall_even : ∀ v : FinPlace K,
      (2 : ℤ) ∣ v.ord ((Place.fin v).algebraUnits d') := by
    intro v
    have hmul : v.ord ((Place.fin v).algebraUnits d') =
        v.ord ((Place.fin v).algebraUnits u_d) + v.ord ((Place.fin v).algebraUnits P_T) := by
      dsimp [d']
      rw [map_mul, FinPlace.ord_mul]
    rw [hmul, hord_P v]
    by_cases hex : ∃ s ∈ S, v = vOf s
    · obtain ⟨s₀, hs₀S, rfl⟩ := hex
      by_cases hs₀T : s₀ ∈ T
      · have hsum : (∑ s ∈ T, if vOf s₀ = vOf s then (1 : ℤ) else 0) = 1 := by
          rw [Finset.sum_eq_single s₀]
          · simp
          · intro s _ hs_ne
            exact ite_eq_right (fun hEq ↦ hs_ne (hvOf_inj hEq).symm)
          · intro hnot
            exact (hnot hs₀T).elim
        rw [hsum]
        have hnot2 : ¬ (2 : ℤ) ∣ (vOf s₀).ord ((Place.fin (vOf s₀)).algebraUnits u_d) :=
          (Finset.mem_filter.mp hs₀T).2
        omega
      · have hsum : (∑ s ∈ T, if vOf s₀ = vOf s then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hsT ↦ ite_eq_right fun hEq ↦ hs₀T ?_
          rwa [hvOf_inj hEq]
        rw [hsum, add_zero]
        by_contra hnot2
        exact hs₀T (Finset.mem_filter.mpr ⟨hs₀S, hnot2⟩)
    · push Not at hex
      have hsum : (∑ s ∈ T, if v = vOf s then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun s hsT ↦ ite_eq_right (hex s (Finset.mem_filter.mp hsT).1)
      rw [hsum, add_zero]
      obtain ⟨k, hk⟩ := heven v hex
      rw [valuation_eq_exp_neg_ord v hd] at hk
      have hinj := WithZero.exp_injective hk
      exact ⟨-k, by linarith⟩
  choose y_fin hy_fin using fun v : FinPlace K ↦
    v.ord_surjective (v.ord ((Place.fin v).algebraUnits d') / 2)
  let y_raw : ∀ w : Place K, w.Completionˣ := fun w ↦
    match w with
    | .fin v => y_fin v
    | .inf _ => 1
  have hy_mem : ∀ᶠ w : Place K in cofinite, y_raw w ∈ w.subgroup := by
    rw [Place.eventually_iff_fin]
    have hfin := (Idele.diag d').2
    rw [Place.eventually_iff_fin] at hfin
    filter_upwards [hfin] with v hv
    rw [← Idele.mem_subgroup_ord]
    have hv0 : v.ord ((Place.fin v).algebraUnits d') = 0 :=
      Idele.mem_subgroup_ord.mpr hv
    dsimp [y_raw]
    rw [hy_fin v, hv0]
    norm_num
  let x_id : Idele K := ⟨y_raw, hy_mem⟩
  have hx_sq : (Idele.ideal x_id) ^ 2 = Idele.ideal (Idele.diag d') := by
    apply Idele.ideal_ext
    intro v
    rw [Units.val_pow_eq_pow_val, sq,
      FractionalIdeal.count_mul _ _ (Idele.ideal x_id).ne_zero (Idele.ideal x_id).ne_zero,
      Idele.count_ideal, Idele.count_ideal]
    dsimp [x_id, y_raw]
    rw [hy_fin v, ← two_mul, Int.mul_ediv_cancel' (hall_even v)]
    rfl
  have hcl_sq : (Idele.classMap x_id) ^ 2 = 1 := by
    unfold Idele.classMap
    rw [MonoidHom.comp_apply, ← map_pow, hx_sq]
    exact Idele.classMap_diag d'
  have hcl_one : Idele.classMap x_id = 1 := by
    let c := Idele.classMap x_id
    have hcard : c ^ NumberField.classNumber K = 1 := by
      unfold NumberField.classNumber
      exact pow_card_eq_one
    have hcop : Nat.Coprime 2 (NumberField.classNumber K) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hh
    have hgcd : c ^ Nat.gcd 2 (NumberField.classNumber K) = 1 :=
      pow_gcd_eq_one.mpr ⟨hcl_sq, hcard⟩
    rwa [hcop.gcd_eq_one, pow_one] at hgcd
  obtain ⟨z₀, hz₀⟩ := (Idele.classMap_eq_one x_id).mp hcl_one
  have hz₀_ord : ∀ v : FinPlace K,
      v.ord ((Place.fin v).algebraUnits d') = 2 * v.ord ((Place.fin v).algebraUnits z₀) := by
    intro v
    have h1 := congrArg (fun I : (FracIdeal K)ˣ ↦ FractionalIdeal.count K v I.val) hx_sq
    rw [← hz₀, ← Idele.ideal_diag z₀] at h1
    rw [Units.val_pow_eq_pow_val, sq,
      FractionalIdeal.count_mul _ _ (Idele.ideal (Idele.diag z₀)).ne_zero
        (Idele.ideal (Idele.diag z₀)).ne_zero,
      Idele.count_ideal, Idele.count_ideal] at h1
    change v.ord ((Place.fin v).algebraUnits z₀) + v.ord ((Place.fin v).algebraUnits z₀) =
      v.ord ((Place.fin v).algebraUnits d') at h1
    linarith
  let u_K : Kˣ := d' / z₀ ^ 2
  have hu_K_ord : ∀ v : FinPlace K, v.ord ((Place.fin v).algebraUnits u_K) = 0 := by
    intro v
    dsimp [u_K]
    have hmap : v.ord ((Place.fin v).algebraUnits (d' / z₀ ^ 2)) =
        Multiplicative.toAdd (v.ordHom ((Place.fin v).algebraUnits (d' / z₀ ^ 2))) := rfl
    rw [hmap, map_div, map_pow, map_div, map_pow, toAdd_div, toAdd_pow]
    change v.ord ((Place.fin v).algebraUnits d') - 2 • v.ord ((Place.fin v).algebraUnits z₀) = 0
    rw [hz₀_ord v, nsmul_eq_mul, Nat.cast_ofNat, sub_self]
  have hu_int : IsIntegral ℤ (u_K : K) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    have h1 := (v.ord_eq_iff ((Place.fin v).algebraUnits u_K) 0).mp (hu_K_ord v)
    simpa [Place.coe_algebraUnits, Place.norm_algebraMap] using h1.le
  have hu_inv_int : IsIntegral ℤ ((u_K⁻¹ : Kˣ) : K) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    have hord_inv : v.ord ((Place.fin v).algebraUnits u_K⁻¹) = 0 := by
      have hmap : v.ord ((Place.fin v).algebraUnits u_K⁻¹) =
          Multiplicative.toAdd (v.ordHom ((Place.fin v).algebraUnits u_K⁻¹)) := rfl
      rw [hmap, map_inv, map_inv, toAdd_inv,
        show Multiplicative.toAdd (v.ordHom _) = 0 from hu_K_ord v, neg_zero]
    have h1 := (v.ord_eq_iff ((Place.fin v).algebraUnits u_K⁻¹) 0).mp hord_inv
    simpa [Place.coe_algebraUnits, Place.norm_algebraMap] using h1.le
  let u₀ : (𝓞 K)ˣ :=
    { val := ⟨(u_K : K), hu_int⟩
      inv := ⟨((u_K⁻¹ : Kˣ) : K), hu_inv_int⟩
      val_inv := Subtype.ext (Units.mul_inv u_K)
      inv_val := Subtype.ext (Units.inv_mul u_K) }
  let z : Kˣ := z₀ / P_T
  refine ⟨z, u₀, T, Finset.filter_subset _ S, ?_⟩
  have hu_eq : (d' : K) = (z₀ : K) ^ 2 * (u_K : K) := by
    dsimp [u_K]
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      mul_div_cancel₀ _ (pow_ne_zero 2 z₀.ne_zero)]
  have hd'_eq : (d' : K) = d * (P_T : K) := Units.val_mul u_d P_T
  have hP_ne : (P_T : K) ≠ 0 := P_T.ne_zero
  have hz_eq : (z : K) = (z₀ : K) / (P_T : K) := Units.val_div_eq_div_val z₀ P_T
  have hP_val : (P_T : K) = ∏ s ∈ T, (s.1 : K) := by
    dsimp [P_T, uOf]
    simp
  change d = (z : K) ^ 2 * (u_K : K) * ∏ s ∈ T, (s.1 : K)
  rw [← hP_val, hz_eq, div_pow]
  have hcalc : d * (P_T : K) = (z₀ : K) ^ 2 * (u_K : K) := by
    rw [← hd'_eq, hu_eq]
  calc d
      = (d * (P_T : K)) / (P_T : K) := (mul_div_cancel_right₀ d hP_ne).symm
    _ = ((z₀ : K) ^ 2 * (u_K : K)) / (P_T : K) := by rw [hcalc]
    _ = ((z₀ : K) ^ 2 / (P_T : K) ^ 2) * (u_K : K) * (P_T : K) := by
          field_simp [hP_ne]

/-- In `CyclicCubicField p` (`p` prime, `p % 3 = 1`), `[K_p : ℚ] = 3` is odd, so every integral unit
`u₀ : (𝓞 (CyclicCubicField p))ˣ` factors as `(-1) ^ s * u` (`s ∈ {0, 1}`) with
`Algebra.norm ℤ (u : 𝓞 (CyclicCubicField p)) = 1`. -/
theorem exists_norm_one_unit_mul_neg_pow_cyclicCubicField
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ∀ u₀ : (𝓞 (CyclicCubicField p))ˣ,
      ∃ (s : Fin 2) (u : (𝓞 (CyclicCubicField p))ˣ),
        u₀ = (-1) ^ (s : ℕ) * u ∧
        Algebra.norm ℤ (u : 𝓞 (CyclicCubicField p)) = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  intro u₀
  have hunit_norm : IsUnit (Algebra.norm ℤ (u₀ : 𝓞 K)) :=
    u₀.isUnit.map (Algebra.norm ℤ)
  have hneg_norm : Algebra.norm ℤ (-1 : 𝓞 K) = -1 := by
    have hcoe := Algebra.coe_norm_int (K := K) (-1 : 𝓞 K)
    have hq : Algebra.norm ℚ (algebraMap (𝓞 K) K (-1 : 𝓞 K)) = (-1 : ℚ) := by
      have : algebraMap (𝓞 K) K (-1 : 𝓞 K) = algebraMap ℚ K (-1 : ℚ) := by simp
      rw [this, Algebra.norm_algebraMap, finrank_cyclicCubicField p hp3]
      norm_num
    rw [hq] at hcoe
    exact_mod_cast hcoe
  rcases Int.isUnit_iff.mp hunit_norm with h1 | hm1
  · exact ⟨0, u₀, by simp, h1⟩
  · refine ⟨1, -u₀, by simp, ?_⟩
    have : ((-u₀ : (𝓞 K)ˣ) : 𝓞 K) = (-1 : 𝓞 K) * (u₀ : 𝓞 K) := by simp
    rw [this, map_mul, hneg_norm, hm1]
    norm_num

end OddClassNumberInertDecomposition

/-! ## Section 3: Norm-`1` Units Are Local Squares at Odd Inert Primes -/

section OddInertNormOneUnitLocalSquare

/-- The canonical cyclic generator `σ_K : CyclicCubicField p ≃ₐ[ℚ] CyclicCubicField p` restricting
`(galCyclotomicEquivZModUnits p).symm (zmodPrimitiveRoot p)` and cycling the three Gauss periods
`gaussPeriod p hp3 i ↦ gaussPeriod p hp3 ⟨(i + 1) % 3, _⟩`. -/
def cyclicCubicGalGen (p : ℕ) [hp : Fact p.Prime] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    CyclicCubicField p ≃ₐ[ℚ] CyclicCubicField p := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let σ_L : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ :=
    (galCyclotomicEquivZModUnits p).symm (zmodPrimitiveRoot p)
  exact σ_L.restrictNormal (CyclicCubicField p)

theorem cyclicCubicGalGen_apply_val (p : ℕ) [hp : Fact p.Prime] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ∀ x : CyclicCubicField p,
      ((cyclicCubicGalGen p x : CyclicCubicField p) : CyclotomicField p ℚ) =
        (galCyclotomicEquivZModUnits p).symm (zmodPrimitiveRoot p)
          (x : CyclotomicField p ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  intro x
  exact AlgEquiv.restrictNormal_commutes
    ((galCyclotomicEquivZModUnits p).symm (zmodPrimitiveRoot p)) (CyclicCubicField p) x

theorem cyclicCubicGalGen_gaussPeriod (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (i : Fin 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    cyclicCubicGalGen p (gaussPeriod p hp3 i) =
      gaussPeriod p hp3 ⟨((i : ℕ) + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  apply Subtype.ext
  rw [cyclicCubicGalGen_apply_val p]
  change (galCyclotomicEquivZModUnits p).symm (zmodPrimitiveRoot p) (gaussPeriodRaw p i) =
    gaussPeriodRaw p ⟨((i : ℕ) + 1) % 3, Nat.mod_lt _ (by decide)⟩
  unfold gaussPeriodRaw
  rw [map_sum]
  let g := zmodPrimitiveRoot p
  let σ_L := (galCyclotomicEquivZModUnits p).symm g
  let ζ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hζ : IsPrimitiveRoot ζ p :=
    IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hσ_zeta : σ_L ζ = ζ ^ ((g : ZMod p).val) := by
    have hirr := Polynomial.cyclotomic.irreducible_rat hp.out.pos
    have h1 := hζ.autToPow_spec ℚ ((IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ) hirr).symm g)
    have h2 : hζ.autToPow ℚ ((IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ) hirr).symm g) = g :=
      (IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ) hirr).apply_symm_apply g
    rw [h2] at h1
    exact h1.symm
  have hg_mem1 : g ∈ cubicCosetFinset p 1 := by
    rw [mem_cubicCosetFinset_iff]
    change (g ^ 1)⁻¹ * g ∈ cubicPowerZModSubgroup p
    rw [pow_one, inv_mul_cancel]
    exact (cubicPowerZModSubgroup p).one_mem
  refine Finset.sum_bij (fun u _ ↦ g * u)
    (fun u hu ↦ (mul_mem_cubicCosetFinset_iff p hg_mem1 u).mpr hu)
    (fun u₁ _ u₂ _ h ↦ mul_left_cancel h)
    (fun v hv ↦ ⟨g⁻¹ * v,
      (mul_mem_cubicCosetFinset_iff p hg_mem1 (g⁻¹ * v)).mp (by simpa using hv),
      mul_inv_cancel_left _ _⟩)
    (fun u _ ↦ ?_)
  change σ_L (ζ ^ ((u : ZMod p).val)) = ζ ^ (((g * u : (ZMod p)ˣ) : ZMod p).val)
  rw [map_pow, hσ_zeta, ← pow_mul]
  refine pow_eq_of_mod_eq_aux hζ.pow_eq_one ?_
  rw [Units.val_mul, ZMod.val_mul, Nat.mul_comm ((g : ZMod p).val), Nat.mod_mod]

theorem cyclicCubicGalGen_pow_three (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (cyclicCubicGalGen p) ^ 3 = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hlin : (((cyclicCubicGalGen p) ^ 3).toLinearMap : CyclicCubicField p →ₗ[ℚ] CyclicCubicField p) =
      LinearMap.id := by
    refine (gaussPeriodRatBasis p hp3).ext fun i ↦ ?_
    have hb : gaussPeriodRatBasis p hp3 i = gaussPeriod p hp3 i := by
      dsimp [gaussPeriodRatBasis]
      simp [basisOfLinearIndependentOfCardEqFinrank]
    rw [hb]
    change (cyclicCubicGalGen p (cyclicCubicGalGen p (cyclicCubicGalGen p (gaussPeriod p hp3 i)))) =
      gaussPeriod p hp3 i
    rw [cyclicCubicGalGen_gaussPeriod, cyclicCubicGalGen_gaussPeriod, cyclicCubicGalGen_gaussPeriod]
    congr 1
    ext
    dsimp only
    have := i.isLt
    omega
  ext x
  exact congrArg Subtype.val (DFunLike.congr_fun hlin x)

theorem cyclicCubicGalGen_ne_one (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    cyclicCubicGalGen p ≠ 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  intro h1
  have h0 := congrArg (fun τ : CyclicCubicField p ≃ₐ[ℚ] CyclicCubicField p ↦
    τ (gaussPeriod p hp3 0)) h1
  rw [cyclicCubicGalGen_gaussPeriod p hp3 0] at h0
  change gaussPeriod p hp3 1 = gaussPeriod p hp3 0 at h0
  have hb : ∀ i : Fin 3, gaussPeriod p hp3 i = gaussPeriodRatBasis p hp3 i := by
    intro i
    dsimp [gaussPeriodRatBasis]
    simp [basisOfLinearIndependentOfCardEqFinrank]
  rw [hb 1, hb 0] at h0
  have : (1 : Fin 3) = 0 := (gaussPeriodRatBasis p hp3).injective h0
  exact absurd this (by decide)

theorem univ_gal_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (Finset.univ : Finset (CyclicCubicField p ≃ₐ[ℚ] CyclicCubicField p)) =
      {1, cyclicCubicGalGen p, (cyclicCubicGalGen p) ^ 2} := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set σ := cyclicCubicGalGen p
  have hne1 : σ ≠ 1 := cyclicCubicGalGen_ne_one p hp3
  have hpow3 : σ ^ 3 = 1 := cyclicCubicGalGen_pow_three p hp3
  have hne2_1 : σ ^ 2 ≠ 1 := by
    intro h2
    apply hne1
    calc σ = σ ^ 3 * (σ ^ 2)⁻¹ := by rw [pow_three, pow_two]; group
      _ = 1 * 1⁻¹ := by rw [hpow3, h2]
      _ = 1 := by simp
  have hne1_2 : σ ≠ σ ^ 2 := by
    intro h12
    apply hne1
    exact mul_left_cancel (a := σ) (by simpa [pow_two] using h12.symm)
  symm
  refine Finset.eq_univ_of_card _ ?_
  have hcardU : Fintype.card (CyclicCubicField p ≃ₐ[ℚ] CyclicCubicField p) = 3 := by
    rw [← Nat.card_eq_fintype_card, card_gal_cyclicCubicField p hp3]
  rw [hcardU, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne1_2]
  · simp [hne1.symm, hne2_1.symm]

/-- Over `K = CyclicCubicField p` (`p` prime, `p % 3 = 1`), every integral unit `u : (𝓞 K)ˣ` of
`ℤ`-norm `1` (`Algebra.norm ℤ (u : 𝓞 K) = 1`) maps to a square in the adic completion
`(inertHeightOneSpectrum K ℓ hℓ).adicCompletion K` at every odd inert prime `ℓ ≠ 2`. -/
theorem isSquare_adicCompletion_of_norm_eq_one_and_odd_inert
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    {ℓ : ℕ} (hℓ2 : ℓ ≠ 2)
    (hℓ : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) ℓ)
    (u : letI : NeZero p := ⟨hp.out.ne_zero⟩; (𝓞 (CyclicCubicField p))ˣ)
    (hnorm : letI : NeZero p := ⟨hp.out.ne_zero⟩
      Algebra.norm ℤ (u : 𝓞 (CyclicCubicField p)) = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let K := CyclicCubicField p
    let v := inertHeightOneSpectrum K ℓ hℓ
    IsSquare (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (u : 𝓞 K))) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hℓp : ℓ ≠ p := inert_ne_conductor_cyclicCubicField p hp3 hℓ
  have hℓ_prime : ℓ.Prime := hℓ.1
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  let K := CyclicCubicField p
  let L := CyclotomicField p ℚ
  let v : FinPlace K := inertHeightOneSpectrum K ℓ hℓ
  let I_K : Ideal (𝓞 K) := v.asIdeal
  let I_L : Ideal (𝓞 L) := Ideal.span {(ℓ : 𝓞 L)}
  let A := 𝓞 K ⧸ I_K
  let B := 𝓞 L ⧸ I_L
  let π_K : 𝓞 K →+* A := Ideal.Quotient.mk I_K
  let π_L : 𝓞 L →+* B := Ideal.Quotient.mk I_L
  have hCharA : CharP A ℓ := by
    refine ⟨fun n ↦ ?_⟩
    rw [← map_natCast π_K, Ideal.Quotient.eq_zero_iff_mem]
    change (n : 𝓞 K) ∈ v.asIdeal ↔ ℓ ∣ n
    rw [FinPlace.natCast_mem v, resPrime_inertHeightOneSpectrum ℓ hℓ]
  have hCharB : CharP B ℓ := by
    refine ⟨fun n ↦ ?_⟩
    constructor
    · intro hnB
      have hmemL : (n : 𝓞 L) ∈ I_L := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa using hnB
      have hmemK : (n : 𝓞 K) ∈ I_K :=
        pullback_span_nat_from_cyclotomic p hℓ_prime.ne_zero (n : 𝓞 K) (by simpa using hmemL)
      have hnA : (n : A) = 0 := by
        change π_K (n : 𝓞 K) = 0
        rwa [Ideal.Quotient.eq_zero_iff_mem]
      exact (CharP.cast_eq_zero_iff A ℓ n).mp hnA
    · rintro ⟨k, rfl⟩
      change π_L ((ℓ * k : ℕ) : 𝓞 L) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(k : 𝓞 L), by push_cast; rfl⟩
  let σ_K := cyclicCubicGalGen p
  let σ_int : 𝓞 K →+* 𝓞 K := RingOfIntegers.mapRingHom σ_K.toRingHom
  let b := gaussPeriodIntegralBasis p hp3
  have hσ_b : ∀ i : Fin 3,
      σ_int (b i) = b ⟨((i : ℕ) + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro i
    apply Subtype.ext
    change σ_K (b i : K) = (b ⟨((i : ℕ) + 1) % 3, _⟩ : K)
    rw [gaussPeriodIntegralBasis_apply, gaussPeriodIntegralBasis_apply]
    exact cyclicCubicGalGen_gaussPeriod p hp3 i
  have hℓ_zmod_ne : (ℓ : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hp.out hℓ_prime).mp h0).symm
  let u_ℓ : (ZMod p)ˣ := Units.mk0 (ℓ : ZMod p) hℓ_zmod_ne
  obtain ⟨c, hc_mem, _⟩ := existsUnique_mem_cubicCosetFinset p hp3 u_ℓ
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    rw [hc0, mem_cubicCosetFinset_iff] at hc_mem
    simp only [Fin.val_zero, pow_zero, inv_one, one_mul,
      mem_cubicPowerZModSubgroup_iff_pow_eq_one p hp3] at hc_mem
    have hpow_ne := ((isInertPrimeInNumberField_cyclicCubic_iff p hp3 hℓp).mp hℓ).2
    apply hpow_ne
    have h1 := congrArg (fun w : (ZMod p)ˣ ↦ (w : ZMod p)) hc_mem
    simpa [u_ℓ] using h1
  have hb_frob : ∀ i : Fin 3,
      π_K ((b i) ^ ℓ) = π_K (b ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩) := by
    intro i
    let ζ := IsCyclotomicExtension.zeta p ℚ L
    have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
    let ζ_int : 𝓞 L := ⟨ζ, hζ.isIntegral hp.out.pos⟩
    have hζ_pow_p : ζ_int ^ p = 1 := Subtype.ext hζ.pow_eq_one
    have hb_map : ∀ j : Fin 3,
        ringOfIntegersToCyclotomic p (b j) =
          ∑ w ∈ cubicCosetFinset p j, ζ_int ^ ((w : ZMod p).val) := by
      intro j
      apply Subtype.ext
      simp only [b, gaussPeriodIntegralBasis_apply]
      change gaussPeriodRaw p j =
        algebraMap (𝓞 L) L (∑ w ∈ cubicCosetFinset p j, ζ_int ^ ((w : ZMod p).val))
      unfold gaussPeriodRaw
      rw [map_sum]
      rfl
    have hB_eq : π_L (ringOfIntegersToCyclotomic p ((b i) ^ ℓ)) =
        π_L (ringOfIntegersToCyclotomic p
          (b ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩)) := by
      rw [map_pow, map_pow, hb_map i, hb_map ⟨((i : ℕ) + (c : ℕ)) % 3, _⟩,
        map_sum, map_sum, ← frobenius_def (R := B) ℓ, map_sum]
      refine Finset.sum_bij (fun w _ ↦ u_ℓ * w)
        (fun w hw ↦ (mul_mem_cubicCosetFinset_iff p hc_mem w).mpr hw)
        (fun w₁ _ w₂ _ h ↦ mul_left_cancel h)
        (fun w hv ↦ ⟨u_ℓ⁻¹ * w,
          (mul_mem_cubicCosetFinset_iff p hc_mem (u_ℓ⁻¹ * w)).mp (by simpa using hv),
          mul_inv_cancel_left _ _⟩)
        (fun w _ ↦ ?_)
      rw [frobenius_def, map_pow, map_pow, ← pow_mul]
      refine pow_eq_of_mod_eq_aux (by rw [← map_pow, hζ_pow_p, map_one]) ?_
      rw [Units.val_mul, Units.val_mk0, ZMod.val_mul, ZMod.val_natCast,
        Nat.mul_comm ((w : ZMod p).val)]
      conv_rhs => rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hsubL :
        ringOfIntegersToCyclotomic p
          ((b i) ^ ℓ - b ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩) ∈ I_L := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hB_eq, sub_self]
    have hsubK :
        (b i) ^ ℓ - b ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ ∈ I_K :=
      pullback_span_nat_from_cyclotomic p hℓ_prime.ne_zero _ hsubL
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hsubK
  have hnorm_prod : (1 : 𝓞 K) = (u : 𝓞 K) * σ_int (u : 𝓞 K) * σ_int (σ_int (u : 𝓞 K)) := by
    apply Subtype.ext
    have hcoe : ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℚ) =
        Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) :=
      Algebra.coe_norm_int (K := K) (u : 𝓞 K)
    rw [hnorm, Int.cast_one] at hcoe
    have hK_norm : algebraMap ℚ K (Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K))) = 1 := by
      rw [← hcoe, map_one]
    change (1 : K) = ((u : 𝓞 K) : K) * σ_K ((u : 𝓞 K) : K) * σ_K (σ_K ((u : 𝓞 K) : K))
    rw [← hK_norm, Algebra.norm_eq_prod_automorphisms ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)),
      univ_gal_cyclicCubicField p hp3]
    have hne1 : σ_K ≠ 1 := cyclicCubicGalGen_ne_one p hp3
    have hpow3 : σ_K ^ 3 = 1 := cyclicCubicGalGen_pow_three p hp3
    have hne2_1 : σ_K ^ 2 ≠ 1 := by
      intro h2
      apply hne1
      calc σ_K = σ_K ^ 3 * (σ_K ^ 2)⁻¹ := by rw [pow_three, pow_two]; group
        _ = 1 * 1⁻¹ := by rw [hpow3, h2]
        _ = 1 := by simp
    have hne1_2 : σ_K ≠ σ_K ^ 2 := by
      intro h12
      apply hne1
      exact mul_left_cancel (a := σ_K) (by simpa [pow_two] using h12.symm)
    have hnot1_mem : (1 : K ≃ₐ[ℚ] K) ∉ ({σ_K, σ_K ^ 2} : Finset (K ≃ₐ[ℚ] K)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1.symm, hne2_1.symm⟩
    have hnotσ_mem : σ_K ∉ ({σ_K ^ 2} : Finset (K ≃ₐ[ℚ] K)) := by
      simp only [Finset.mem_singleton]
      exact hne1_2
    rw [Finset.prod_insert hnot1_mem, Finset.prod_insert hnotσ_mem, Finset.prod_singleton]
    change ((u : 𝓞 K) : K) * (σ_K ((u : 𝓞 K) : K) * σ_K (σ_K ((u : 𝓞 K) : K))) =
      ((u : 𝓞 K) : K) * σ_K ((u : 𝓞 K) : K) * σ_K (σ_K ((u : 𝓞 K) : K))
    rw [mul_assoc]
  have hfrob_prod :
      (π_K (u : 𝓞 K)) ^ (1 + ℓ + ℓ ^ 2) = 1 := by
    have hlin_eq : ∀ τ : 𝓞 K →+* 𝓞 K,
        (∀ i : Fin 3, π_K ((b i) ^ ℓ) = π_K (τ (b i))) →
        ∀ x : 𝓞 K, (π_K x) ^ ℓ = π_K (τ x) := by
      intro τ hτ x
      let f₁ : 𝓞 K →ₗ[ℤ] A := ((frobenius A ℓ).comp π_K).toIntLinearMap
      let f₂ : 𝓞 K →ₗ[ℤ] A := (π_K.comp τ).toIntLinearMap
      have hf : f₁ = f₂ := b.ext fun i ↦ by
        change (π_K (b i)) ^ ℓ = π_K (τ (b i))
        rw [← map_pow]
        exact hτ i
      exact DFunLike.congr_fun hf x
    fin_cases c
    · exact absurd rfl hc_ne0
    · have hf1 : ∀ x : 𝓞 K, (π_K x) ^ ℓ = π_K (σ_int x) :=
        hlin_eq σ_int fun i ↦ by rw [hb_frob i, hσ_b i]
      have hf2 : (π_K (u : 𝓞 K)) ^ (ℓ ^ 2) = π_K (σ_int (σ_int (u : 𝓞 K))) := by
        rw [sq, pow_mul, hf1 (u : 𝓞 K), hf1 (σ_int (u : 𝓞 K))]
      calc (π_K (u : 𝓞 K)) ^ (1 + ℓ + ℓ ^ 2)
          = π_K (u : 𝓞 K) * (π_K (u : 𝓞 K)) ^ ℓ * (π_K (u : 𝓞 K)) ^ (ℓ ^ 2) := by ring
        _ = π_K ((u : 𝓞 K) * σ_int (u : 𝓞 K) * σ_int (σ_int (u : 𝓞 K))) := by
              rw [hf1, hf2, ← map_mul, ← map_mul]
        _ = 1 := by rw [← hnorm_prod, map_one]
    · have hf1 : ∀ x : 𝓞 K, (π_K x) ^ ℓ = π_K (σ_int (σ_int x)) :=
        hlin_eq (σ_int.comp σ_int) fun i ↦ by
          rw [hb_frob i]
          change π_K (b ⟨((i : ℕ) + 2) % 3, _⟩) = π_K (σ_int (σ_int (b i)))
          rw [hσ_b i, hσ_b]
          congr 2
          ext
          dsimp only
          have := i.isLt
          omega
      have hσ3 : ∀ x : 𝓞 K, σ_int (σ_int (σ_int x)) = x := by
        intro x
        apply Subtype.ext
        change ((σ_K ^ 3) (x : K)) = (x : K)
        rw [cyclicCubicGalGen_pow_three p hp3]
        rfl
      have hf2 : (π_K (u : 𝓞 K)) ^ (ℓ ^ 2) = π_K (σ_int (u : 𝓞 K)) := by
        rw [sq, pow_mul, hf1 (u : 𝓞 K), hf1 (σ_int (σ_int (u : 𝓞 K))), hσ3 (σ_int (u : 𝓞 K))]
      calc (π_K (u : 𝓞 K)) ^ (1 + ℓ + ℓ ^ 2)
          = π_K (u : 𝓞 K) * (π_K (u : 𝓞 K)) ^ (ℓ ^ 2) * (π_K (u : 𝓞 K)) ^ ℓ := by ring
        _ = π_K ((u : 𝓞 K) * σ_int (u : 𝓞 K) * σ_int (σ_int (u : 𝓞 K))) := by
              rw [hf1, hf2, ← map_mul, ← map_mul]
        _ = 1 := by rw [← hnorm_prod, map_one]
  have hℓ_odd : Odd ℓ := hℓ_prime.odd_of_ne_two hℓ2
  obtain ⟨k_ℓ, rfl⟩ := hℓ_odd
  let m : ℕ := 2 * k_ℓ ^ 2 + 3 * k_ℓ + 2
  have hm_eq : 2 * m = 1 + (2 * k_ℓ + 1) + (2 * k_ℓ + 1) ^ 2 + 1 := by
    dsimp [m]
    ring
  have hy₀_mem : ((u : 𝓞 K) ^ m) ^ 2 - (u : 𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π_K (((u : 𝓞 K) ^ m) ^ 2 - (u : 𝓞 K)) = 0
    rw [map_sub, map_pow, map_pow, ← pow_mul, mul_comm m 2, hm_eq, pow_add, pow_one,
      hfrob_prod, one_mul, sub_self]
  let F_v := (Place.fin v).Completion
  let R_v := Local.integers F_v
  have hu_norm1 : ‖algebraMap K F_v (algebraMap (𝓞 K) K (u : 𝓞 K))‖ = 1 := by
    rw [Place.norm_algebraMap, Place.abv_fin]
    exact (FinPlace.abv_eq_one_iff v (u : 𝓞 K)).mpr fun hmem ↦
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem u.isUnit)
  let u_loc : R_v := ⟨algebraMap K F_v (algebraMap (𝓞 K) K (u : 𝓞 K)), hu_norm1.le⟩
  let a₀ : R_v := u_loc ^ m
  let P_hen : Polynomial R_v := Polynomial.X ^ 2 - Polynomial.C u_loc
  have hP_monic : P_hen.Monic := Polynomial.monic_X_pow_sub_C u_loc (by decide)
  have hP_eval : P_hen.eval a₀ ∈ IsLocalRing.maximalIdeal R_v := by
    rw [Local.mem_maximalIdeal_iff_norm]
    change ‖((P_hen.eval a₀ : R_v) : F_v)‖ < 1
    have heval_coe : ((P_hen.eval a₀ : R_v) : F_v) =
        algebraMap K F_v (algebraMap (𝓞 K) K (((u : 𝓞 K) ^ m) ^ 2 - (u : 𝓞 K))) := by
      dsimp [P_hen, a₀, u_loc]
      simp [map_sub, map_pow]
    rw [heval_coe, Place.norm_algebraMap, Place.abv_fin]
    exact (FinPlace.abv_lt_one_iff v _).mpr hy₀_mem
  have h2_notMem : (2 : 𝓞 K) ∉ v.asIdeal := by
    intro h2m
    have hEq2 := (FinPlace.prime_mem_iff v 2 Nat.prime_two).mp h2m
    rw [resPrime_inertHeightOneSpectrum _ hℓ] at hEq2
    exact hℓ2 hEq2
  have h2_norm1 : ‖(2 : F_v)‖ = 1 := by
    have h2_eq : (2 : F_v) = algebraMap K F_v (algebraMap (𝓞 K) K (2 : 𝓞 K)) := by
      rw [map_ofNat, map_ofNat]
    rw [h2_eq, Place.norm_algebraMap, Place.abv_fin]
    exact (FinPlace.abv_eq_one_iff v (2 : 𝓞 K)).mpr h2_notMem
  have hderiv_unit : IsUnit (P_hen.derivative.eval a₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal, Local.mem_maximalIdeal_iff_norm, not_lt]
    change 1 ≤ ‖((P_hen.derivative.eval a₀ : R_v) : F_v)‖
    have hderiv_eq : P_hen.derivative.eval a₀ = 2 * a₀ := by
      dsimp [P_hen]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      norm_num
    have hderiv_coe : ((P_hen.derivative.eval a₀ : R_v) : F_v) = 2 * ((a₀ : R_v) : F_v) := by
      rw [hderiv_eq]
      push_cast
      rfl
    rw [hderiv_coe, norm_mul, h2_norm1, one_mul]
    change 1 ≤ ‖((u_loc : R_v) : F_v) ^ m‖
    rw [norm_pow, hu_norm1, one_pow]
  obtain ⟨y_loc, hy_eval, _⟩ :=
    HenselianRing.is_henselian P_hen hP_monic a₀ hP_eval
      (hderiv_unit.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R_v)))
  have hy_sq : ((y_loc : R_v) : F_v) ^ 2 = algebraMap K F_v (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
    have h0 : ((P_hen.eval y_loc : R_v) : F_v) = 0 := by rw [hy_eval]; rfl
    dsimp [P_hen] at h0
    simpa [sub_eq_zero] using h0
  let e := adicCompletionAlgEquivPlaceCompletion v
  refine ⟨e ((y_loc : R_v) : F_v), ?_⟩
  rw [← sq, ← map_pow, hy_sq, AlgEquiv.commutes]

end OddInertNormOneUnitLocalSquare

/-! ## Section 4: Complex-Subfield Realization and Mod-`4` Square Units Over Odd-`h` Cyclic Cubic Fields -/

section ComplexSubfieldAndOddClassNumberUnits

/-- Canonical realization of `CyclicCubicField p` as a `ℚ`-subfield of `ℂ` via an arbitrary
archimedean place. -/
def cyclicCubicComplexSubfield (p : ℕ) [NeZero p] : IntermediateField ℚ ℂ :=
  ((Classical.arbitrary (InfinitePlace (CyclicCubicField p))).embedding.toRatAlgHom).fieldRange

/-- Canonical `ℚ`-algebra equivalence `CyclicCubicField p ≃ₐ[ℚ] cyclicCubicComplexSubfield p`. -/
def cyclicCubicComplexEquiv (p : ℕ) [NeZero p] :
    CyclicCubicField p ≃ₐ[ℚ] cyclicCubicComplexSubfield p :=
  AlgEquiv.ofInjectiveField
    ((Classical.arbitrary (InfinitePlace (CyclicCubicField p))).embedding.toRatAlgHom)

instance instNumberFieldCyclicCubicComplexSubfield (p : ℕ) [NeZero p] :
    NumberField (cyclicCubicComplexSubfield p) :=
  NumberField.of_ringEquiv (CyclicCubicField p) (cyclicCubicComplexSubfield p)
    (cyclicCubicComplexEquiv p).toRingEquiv

theorem isTotallyReal_cyclicCubicComplexSubfield (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    NumberField.IsTotallyReal (cyclicCubicComplexSubfield p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hTR := isTotallyReal_cyclicCubicField p hp3
  refine ⟨fun w ↦ ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  ext z
  obtain ⟨x, rfl⟩ := (cyclicCubicComplexEquiv p).surjective z
  let wK : InfinitePlace (CyclicCubicField p) :=
    w.comap (cyclicCubicComplexEquiv p).toRingHom
  have hwK_eq : InfinitePlace.mk (w.embedding.comp (cyclicCubicComplexEquiv p).toRingHom) = wK := by
    dsimp [wK]
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  have hwK_mk : (InfinitePlace.mk (w.embedding.comp (cyclicCubicComplexEquiv p).toRingHom)).IsReal := by
    rw [hwK_eq]
    exact hTR.isReal wK
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hwK_mk
  exact RingHom.congr_fun hwK_mk x

/-- Ring equivalence `𝓞 K ≃+* 𝓞 L` induced by a ring equivalence `K ≃+* L` of number fields. -/
def ringOfIntegersRingEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    𝓞 K ≃+* 𝓞 L where
  toFun := RingOfIntegers.mapRingHom e.toRingHom
  invFun := RingOfIntegers.mapRingHom e.symm.toRingHom
  left_inv x := Subtype.ext (e.symm_apply_apply (x : K))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : L))
  map_mul' := map_mul _
  map_add' := map_add _

/-- Cardinality invariance `Nat.card (ClassGroup R) = Nat.card (ClassGroup S)` across a ring
equivalence `R ≃+* S` of Dedekind domains (abstract over `R, S` to avoid `FractionRing` unfolding). -/
theorem natCard_classGroup_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] (f : R ≃+* S) :
    Nat.card (ClassGroup R) = Nat.card (ClassGroup S) := by
  let e_units : (FractionalIdeal R⁰ (FractionRing R))ˣ ≃* (FractionalIdeal S⁰ (FractionRing S))ˣ :=
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) f).toMulEquiv
  have hmap : Subgroup.map e_units.toMonoidHom
      (toPrincipalIdeal R (FractionRing R)).range =
      (toPrincipalIdeal S (FractionRing S)).range := by
    simpa [e_units] using
      (FractionalIdeal.map_ringEquivOfRingEquiv_toPrincipalIdeal
        (K := FractionRing R) (L := FractionRing S) f)
  exact Nat.card_congr (QuotientGroup.congr _ _ e_units hmap).toEquiv

theorem classNumber_cyclicCubicComplexSubfield (p : ℕ) [NeZero p] :
    NumberField.classNumber (cyclicCubicComplexSubfield p) =
      NumberField.classNumber (CyclicCubicField p) := by
  symm
  unfold NumberField.classNumber
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact natCard_classGroup_eq_of_ringEquiv
    (ringOfIntegersRingEquiv (cyclicCubicComplexEquiv p).toRingEquiv)

theorem isPrimitiveRoot_neg_one_two {F : Type*} [Field F] [CharZero F] :
    IsPrimitiveRoot (-1 : F) 2 := by
  refine (IsPrimitiveRoot.iff_def (-1 : F) 2).mpr ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, (two_mul k).symm⟩
  · exfalso
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hl
    have h2 : (2 : F) = 0 := by linear_combination -hl
    exact two_ne_zero h2

/-- Relation between `ψ.parity w` and the real sign of `t : K_Cˣ` when `Match (Kummer.symbol _ t) ψ`
over a totally real field `K_C : IntermediateField ℚ ℂ`. -/
theorem hecke_parity_kummer_two_iff_pos [Reciprocity]
    {K_C : IntermediateField ℚ ℂ} [NumberField K_C] [hTR : NumberField.IsTotallyReal K_C]
    (h_neg1 : IsPrimitiveRoot (-1 : K_C) 2) (t : K_Cˣ)
    {ψ : Hecke K_C} (hm : Match (Kummer.symbol h_neg1 t) ψ)
    (w : InfinitePlace K_C) :
    (ψ.parity w = 1 ↔ 0 < w.embedding_of_isReal (hTR.isReal w) (t : K_C)) ∧
    (ψ.parity w = -1 ↔ w.embedding_of_isReal (hTR.isReal w) (t : K_C) < 0) := by
  have hw_real : w.IsReal := hTR.isReal w
  obtain ⟨g, hg⟩ := archEmb_surjective K_C w.embedding
  have hmk : InfinitePlace.mk (archEmb K_C g) = w := by
    rw [hg, InfinitePlace.mk_embedding]
  have hpar : ψ.parity w = Kummer.symbol h_neg1 t (archConjK K_C g) := by
    rw [← hmk]
    exact hm.parity_archEmb g
  let r : qbar := Kummer.root 2 t
  have hr_ne : r ≠ 0 := Kummer.root_ne t
  have hr_pow : r ^ 2 = inclQbar K_C (t : K_C) := Kummer.root_pow t
  have hgr_sq : ((g r : qbar) : ℂ) ^ 2 = ((w.embedding_of_isReal hw_real (t : K_C) : ℝ) : ℂ) := by
    have h1 : ((g (r ^ 2) : qbar) : ℂ) = archEmb K_C g (t : K_C) := by
      rw [hr_pow]
      rfl
    rw [map_pow] at h1
    change ((g r : qbar) : ℂ) ^ 2 = archEmb K_C g (t : K_C) at h1
    rw [h1, hg, InfinitePlace.embedding_of_isReal_apply hw_real]
  set t_R : ℝ := w.embedding_of_isReal hw_real (t : K_C)
  have ht_ne : t_R ≠ 0 :=
    (_root_.map_ne_zero (w.embedding_of_isReal hw_real)).mpr t.ne_zero
  have h1_ne_m1 : (1 : qbar) ≠ -1 := by
    intro hEq
    have h2 : (2 : qbar) = 0 := by linear_combination hEq
    exact two_ne_zero h2
  rcases lt_or_gt_of_ne ht_ne with hneg | hpos
  · have hI_sq : ((Complex.I * (Real.sqrt (-t_R) : ℂ)) ^ 2) = (t_R : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast
      ring
    have hconj_neg : starRingEnd ℂ ((g r : qbar) : ℂ) = -((g r : qbar) : ℂ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hgr_sq.trans hI_sq.symm) with hEq | hEq
      · rw [hEq, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      · rw [hEq, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
    have harch : (archConj g) r = -r := by
      apply g.injective
      rw [apply_archConj, map_neg]
      apply Subtype.ext
      rw [coe_conjQ]
      exact hconj_neg
    have hval : ψ.parity w = -1 := by
      rw [hpar, Kummer.symbol_apply]
      change (archConj g r) / r = -1
      rw [harch, neg_div, div_self hr_ne]
    exact ⟨⟨fun h1 ↦ absurd (h1.symm.trans hval) h1_ne_m1,
        fun hgt ↦ absurd hgt (not_lt.mpr hneg.le)⟩,
      ⟨fun _ ↦ hneg, fun _ ↦ hval⟩⟩
  · have hR_sq : ((Real.sqrt t_R : ℂ) ^ 2) = (t_R : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    have hconj_eq : starRingEnd ℂ ((g r : qbar) : ℂ) = ((g r : qbar) : ℂ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hgr_sq.trans hR_sq.symm) with hEq | hEq
      · rw [hEq, Complex.conj_ofReal]
      · rw [hEq, map_neg, Complex.conj_ofReal]
    have harch : (archConj g) r = r := by
      apply g.injective
      rw [apply_archConj]
      apply Subtype.ext
      rw [coe_conjQ]
      exact hconj_eq
    have hval : ψ.parity w = 1 := by
      rw [hpar, Kummer.symbol_apply]
      change (archConj g r) / r = 1
      rw [harch, div_self hr_ne]
    exact ⟨⟨fun _ ↦ hpos, fun _ ↦ hval⟩,
      ⟨fun hm1 ↦ absurd (hval.symm.trans hm1) h1_ne_m1,
        fun hlt ↦ absurd hlt (not_lt.mpr hpos.le)⟩⟩

/-- **Mod-`4` Square Units Are Global Squares When `¬ (2 ∣ classNumber (CyclicCubicField p))`**:
For every prime `p` (`p % 3 = 1`) with `¬ (2 ∣ NumberField.classNumber (CyclicCubicField p))`,
every unit `u : (𝓞 (CyclicCubicField p))ˣ` satisfying `∃ b c, (u : 𝓞 K_p) = b ^ 2 + 4 * c` is a
square in `(𝓞 (CyclicCubicField p))ˣ`. -/
theorem unit_isSquare_of_four_dvd_sub_sq
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (hh : letI : NeZero p := ⟨hp.out.ne_zero⟩
      ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)))
    (u : letI : NeZero p := ⟨hp.out.ne_zero⟩; (𝓞 (CyclicCubicField p))ˣ)
    (hmod4 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      ∃ b c : 𝓞 (CyclicCubicField p), (u : 𝓞 (CyclicCubicField p)) = b ^ 2 + 4 * c) :
    IsSquare u := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hCFT : CFT.Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have : Reciprocity := hCFT.toReciprocity
  let K := CyclicCubicField p
  let K_C := cyclicCubicComplexSubfield p
  have hTR_C : NumberField.IsTotallyReal K_C := isTotallyReal_cyclicCubicComplexSubfield p hp3
  let eK := cyclicCubicComplexEquiv p
  let eInt : 𝓞 K ≃+* 𝓞 K_C := ringOfIntegersRingEquiv eK.toRingEquiv
  let u_C : (𝓞 K_C)ˣ := Units.map eInt.toMonoidHom u
  obtain ⟨b, c, hbc⟩ := hmod4
  let b_C : 𝓞 K_C := eInt b
  let c_C : 𝓞 K_C := eInt c
  have hbc_C : (u_C : 𝓞 K_C) = b_C ^ 2 + 4 * c_C := by
    change eInt (u : 𝓞 K) = (eInt b) ^ 2 + 4 * eInt c
    rw [hbc, map_add, map_pow, map_mul, map_ofNat]
  let u_K : K_Cˣ := Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom u_C
  have hu_C_ord0 : ∀ (t : (𝓞 K_C)ˣ) (v : FinPlace K_C),
      v.ord ((Place.fin v).algebraUnits (Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t)) = 0 := by
    intro t v
    rw [FinPlace.ord_eq_iff, neg_zero, zpow_zero, Place.coe_algebraUnits, Place.norm_algebraMap,
      Place.abv_fin]
    have hval_eq : ((Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t : K_Cˣ) : K_C) =
        ((t : 𝓞 K_C) : K_C) := rfl
    rw [hval_eq]
    have hle1 : v.abv ((t : 𝓞 K_C) : K_C) ≤ 1 := v.abv_le_one (t : 𝓞 K_C)
    have hle2 : v.abv (((t⁻¹ : (𝓞 K_C)ˣ) : 𝓞 K_C) : K_C) ≤ 1 := v.abv_le_one ↑t⁻¹
    have hmul1 : v.abv ((t : 𝓞 K_C) : K_C) * v.abv (((t⁻¹ : (𝓞 K_C)ˣ) : 𝓞 K_C) : K_C) = 1 := by
      rw [← map_mul]
      have : ((t : 𝓞 K_C) : K_C) * (((t⁻¹ : (𝓞 K_C)ˣ) : 𝓞 K_C) : K_C) = 1 :=
        congrArg (algebraMap (𝓞 K_C) K_C) t.mul_inv
      rw [this, map_one]
    exact le_antisymm hle1 (by nlinarith [v.abv.nonneg ((t : 𝓞 K_C) : K_C)])
  have h_neg1 : IsPrimitiveRoot (-1 : K_C) 2 := isPrimitiveRoot_neg_one_two
  let χ : GalChar K_C := Kummer.symbol h_neg1 u_K
  let ψ : Hecke K_C := χ.hecke
  have hm : Match χ ψ := GalChar.match_hecke χ
  have hχ2 : χ ^ 2 = 1 := Kummer.symbol_pow h_neg1 u_K
  have hψ2 : ψ ^ 2 = 1 := by
    dsimp [ψ]
    rw [← GalChar.hecke_pow, hχ2, GalChar.hecke_one]
  have hψ_unram : ∀ v : FinPlace K_C, ψ.Unramified v := by
    intro v
    by_cases hv2 : v.resPrime.val = 2
    · obtain ⟨ι, hι⟩ := exists_finPlace K_C v
      rw [← hι, Match.unramified_iff ι hm]
      intro g hg
      rw [Kummer.symbol_apply]
      let r : qbar := Kummer.root 2 u_K
      have hr_ne : r ≠ 0 := Kummer.root_ne u_K
      rw [div_eq_one_iff_eq hr_ne]
      change resQ ι (g : GQp v.resPrime) r = r
      have hr_pow : r ^ 2 = inclQbar K_C (u_K : K_C) := Kummer.root_pow u_K
      let b_q : qbar := inclQbar K_C (b_C : K_C)
      let c_q : qbar := inclQbar K_C (c_C : K_C)
      have hbc_q : r ^ 2 = b_q ^ 2 + 4 * c_q := by
        rw [hr_pow]
        have hK : (u_K : K_C) = (b_C : K_C) ^ 2 + 4 * (c_C : K_C) :=
          congrArg (algebraMap (𝓞 K_C) K_C) hbc_C
        rw [hK, map_add, map_pow, map_mul, map_ofNat]
      let α : qbar := (r + b_q) / 2
      have hα_eq : α ^ 2 = b_q * α + c_q := by
        have h4 : (4 : qbar) * (α ^ 2 - (b_q * α + c_q)) = r ^ 2 - (b_q ^ 2 + 4 * c_q) := by
          dsimp [α]
          ring
        rw [hbc_q, sub_self] at h4
        exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))
      have hnorm_le1_of_int : ∀ x : 𝓞 K_C, ‖ι (inclQbar K_C (x : K_C))‖ ≤ 1 := by
        intro x
        change ‖emb K_C ι (x : K_C)‖ ≤ 1
        rw [← abv_finPlace]
        exact (finPlace K_C ι).abv_le_one x
      have hb_norm : ‖ι b_q‖ ≤ 1 := hnorm_le1_of_int b_C
      have hc_norm : ‖ι c_q‖ ≤ 1 := hnorm_le1_of_int c_C
      have hα_norm : ‖ι α‖ ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hsq_eq : (ι α) ^ 2 = ι b_q * ι α + ι c_q := by
          rw [← map_pow, hα_eq, map_add, map_mul]
        have hsq_le : ‖ι α‖ ^ 2 ≤ max (‖ι b_q‖ * ‖ι α‖) ‖ι c_q‖ := by
          rw [← norm_pow, hsq_eq, ← norm_mul]
          exact IsUltrametricDist.norm_add_le_max _ _
        have hmax_le : max (‖ι b_q‖ * ‖ι α‖) ‖ι c_q‖ ≤ ‖ι α‖ := by
          refine max_le ?_ (hc_norm.trans hgt.le)
          nlinarith [norm_nonneg (ι b_q)]
        nlinarith [hsq_le.trans hmax_le]
      have hr_norm1 : ‖ι r‖ = 1 := by
        have hu1 : ‖ι (inclQbar K_C (u_K : K_C))‖ ≤ 1 := hnorm_le1_of_int u_C
        have hu2 : ‖ι (inclQbar K_C ((u_K⁻¹ : K_Cˣ) : K_C))‖ ≤ 1 := hnorm_le1_of_int ↑u_C⁻¹
        have hmul1 : ‖ι (inclQbar K_C (u_K : K_C))‖ *
            ‖ι (inclQbar K_C ((u_K⁻¹ : K_Cˣ) : K_C))‖ = 1 := by
          rw [← norm_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, norm_one]
        have hu_eq1 : ‖ι (inclQbar K_C (u_K : K_C))‖ = 1 :=
          le_antisymm hu1 (by nlinarith [norm_nonneg (ι (inclQbar K_C (u_K : K_C)))])
        have hr2 : ‖ι r‖ ^ 2 = 1 := by
          rw [← norm_pow, ← map_pow, hr_pow, hu_eq1]
        nlinarith [norm_nonneg (ι r)]
      have hg_r2 : (resQ ι (g : GQp v.resPrime) r) ^ 2 = r ^ 2 := by
        rw [← map_pow, hr_pow]
        exact (mem_GK_iff_incl K_C).mp g.2 (u_K : K_C)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg_r2 with hEq | hNeg
      · exact hEq
      · exfalso
        have hg_b : (g : GQp v.resPrime) (ι b_q) = ι b_q := by
          rw [← resQ_apply, (mem_GK_iff_incl K_C).mp g.2 (b_C : K_C)]
        have hg_r : (g : GQp v.resPrime) (ι r) = -(ι r) := by
          rw [← resQ_apply, hNeg, map_neg]
        have hg_α : (g : GQp v.resPrime) (ι α) - ι α = -(ι r) := by
          have hι_α : ι α = (ι r + ι b_q) / 2 := by
            dsimp [α]
            rw [map_div₀, map_add, map_ofNat]
          rw [hι_α, map_div₀, map_add, hg_r, hg_b]
          have h2_g : (g : GQp v.resPrime) 2 = 2 := map_ofNat _ 2
          rw [h2_g]
          have h2_ne : (2 : Qpbar v.resPrime) ≠ 0 := two_ne_zero
          field_simp [h2_ne]
          ring
        have hlt1 : ‖(g : GQp v.resPrime) (ι α) - ι α‖ < 1 :=
          mem_inertia_iff_norm.mp hg (ι α) hα_norm
        rw [hg_α, norm_neg, hr_norm1] at hlt1
        exact lt_irrefl 1 hlt1
    · have hndvd : ¬ v.resPrime.val ∣ 2 := fun hdvd ↦
        hv2 ((Nat.prime_dvd_prime_iff_eq v.resPrime.2 Nat.prime_two).mp hdvd)
      refine Kummer.symbol_unramified h_neg1 u_K v hndvd ?_
      rw [hu_C_ord0 u_C v]
      exact dvd_zero 2
  have hdiag_unit_prod : ∀ t : (𝓞 K_C)ˣ,
      (∏ w : InfinitePlace K_C,
        ψ.component (.inf w) (Idele.diag (Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t) (.inf w))) = 1 := by
    intro t
    let t_K : K_Cˣ := Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t
    let x := Idele.diag t_K
    have hfin1 : ∀ v : FinPlace K_C, ψ.toChar.toMonoidHom (Idele.single (.fin v) (x (.fin v))) = 1 := by
      intro v
      change ψ.component (.fin v) (x (.fin v)) = 1
      apply hψ_unram v
      rw [← Idele.mem_subgroup_ord]
      exact hu_C_ord0 t v
    let S_inf : Finset (Place K_C) := (Finset.univ : Finset (InfinitePlace K_C)).image Place.inf
    have hsupp : ∀ w : Place K_C,
        w ∉ S_inf → ψ.toChar.toMonoidHom (Idele.single w (x w)) = 1 := by
      intro w hw
      cases w with
      | inf w_inf =>
        exact False.elim (hw (Finset.mem_image_of_mem Place.inf (Finset.mem_univ w_inf)))
      | fin v_fin =>
        exact hfin1 v_fin
    have hhas1 : HasProd (fun w : Place K_C ↦ ψ.toChar.toMonoidHom (Idele.single w (x w)))
        (ψ.toChar.toMonoidHom x) :=
      (Idele.hasProd_single x).map ψ.toChar.toMonoidHom ψ.continuous
    have hhas2 : HasProd (fun w : Place K_C ↦ ψ.toChar.toMonoidHom (Idele.single w (x w)))
        (∏ w ∈ S_inf, ψ.toChar.toMonoidHom (Idele.single w (x w))) :=
      hasProd_prod_of_ne_finset_one hsupp
    have hprod_eq :
        (∏ w ∈ S_inf, ψ.toChar.toMonoidHom (Idele.single w (x w))) = ψ.toChar.toMonoidHom x :=
      hhas2.unique hhas1
    dsimp [S_inf] at hprod_eq
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Place.inf.inj h)] at hprod_eq
    have hx_one : ψ x = 1 := ψ.apply_diag t_K
    simpa [Hecke.component_apply, x, t_K] using hprod_eq.trans hx_one
  have hinf_comp : ∀ (w : InfinitePlace K_C) (t : K_Cˣ),
      ψ.component (.inf w) (Idele.diag t (.inf w)) =
        if 0 < w.embedding_of_isReal (hTR_C.isReal w) (t : K_C) then 1 else ψ.parity w := by
    intro w t
    have hw_real := hTR_C.isReal w
    let eR : (Place.inf w).Completion ≃+* ℝ := Place.Infinity.ringEquivReal hw_real
    set t_R : ℝ := w.embedding_of_isReal hw_real (t : K_C)
    have ht_ne : t_R ≠ 0 := (_root_.map_ne_zero _).mpr t.ne_zero
    have heR_diag : eR ((Idele.diag t (.inf w) : (Place.inf w).Completionˣ) : (Place.inf w).Completion) = t_R := by
      apply Complex.ofReal_injective
      rw [Place.Infinity.coe_ringEquivReal hw_real, Idele.diag_apply_val,
        Place.Infinity.embedding_algebraMap, InfinitePlace.embedding_of_isReal_apply hw_real]
    split_ifs with hpos
    · let s_R : ℝ := Real.sqrt t_R
      have hs_ne : s_R ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      let y_comp : (Place.inf w).Completion := eR.symm s_R
      have hy_ne : y_comp ≠ 0 := (_root_.map_ne_zero eR.symm).mpr hs_ne
      let y_u : (Place.inf w).Completionˣ := Units.mk0 y_comp hy_ne
      have hy_sq : y_u ^ 2 = Idele.diag t (.inf w) := by
        apply Units.ext
        apply eR.injective
        rw [Units.val_pow_eq_pow_val, map_pow, heR_diag]
        dsimp [y_u, y_comp]
        rw [RingEquiv.apply_symm_apply, Real.sq_sqrt hpos.le]
      rw [← hy_sq, map_pow, ← Char.pow_apply]
      have hcomp2 : (ψ.component (.inf w)) ^ 2 = 1 := by
        rw [← Hecke.component_pow, hψ2, Hecke.component_one]
      rw [hcomp2, Char.one_apply]
    · have hneg : t_R < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht_ne
      let s_R : ℝ := Real.sqrt (-t_R)
      have hs_ne : s_R ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
      let y_comp : (Place.inf w).Completion := eR.symm s_R
      have hy_ne : y_comp ≠ 0 := (_root_.map_ne_zero eR.symm).mpr hs_ne
      let y_u : (Place.inf w).Completionˣ := Units.mk0 y_comp hy_ne
      have hy_sq : (-1 : (Place.inf w).Completionˣ) * y_u ^ 2 = Idele.diag t (.inf w) := by
        apply Units.ext
        apply eR.injective
        rw [Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val,
          map_mul, map_neg, map_one, map_pow, heR_diag]
        dsimp [y_u, y_comp]
        rw [RingEquiv.apply_symm_apply, Real.sq_sqrt (by linarith)]
        ring
      rw [← hy_sq, map_mul, map_pow, ← Char.pow_apply]
      have hcomp2 : (ψ.component (.inf w)) ^ 2 = 1 := by
        rw [← Hecke.component_pow, hψ2, Hecke.component_one]
      rw [hcomp2, Char.one_apply, mul_one]
      rfl
  have h1_ne_m1 : (1 : qbar) ≠ -1 := by
    intro hEq
    have h2 : (2 : qbar) = 0 := by linear_combination hEq
    exact two_ne_zero h2
  have hpar_prod_one : (∏ w : InfinitePlace K_C, ψ.parity w) = 1 := by
    have h := hdiag_unit_prod (-1 : (𝓞 K_C)ˣ)
    refine (Finset.prod_congr rfl fun w _ ↦ ?_).symm.trans h
    rw [hinf_comp w (Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom (-1 : (𝓞 K_C)ˣ))]
    have hneg1_val : w.embedding_of_isReal (hTR_C.isReal w)
        ((Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom (-1 : (𝓞 K_C)ˣ) : K_Cˣ) : K_C) = -1 := by
      change w.embedding_of_isReal (hTR_C.isReal w) (-1 : K_C) = -1
      rw [map_neg, map_one]
    rw [hneg1_val]
    exact ite_eq_right (by norm_num)
  have hcard_inf : Fintype.card (InfinitePlace K_C) = 3 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K_C, add_zero,
      ← NumberField.IsTotallyReal.finrank K_C, ← eK.toLinearEquiv.finrank_eq,
      finrank_cyclicCubicField p hp3]
  have hpar_all_one : ∀ w : InfinitePlace K_C, ψ.parity w = 1 := by
    let N_neg : Finset (InfinitePlace K_C) :=
      Finset.univ.filter fun w ↦ ψ.parity w = -1
    have hprod_split :
        (∏ w : InfinitePlace K_C, ψ.parity w) = (-1 : qbar) ^ N_neg.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w ↦ ψ.parity w = -1)]
      have h1 : (∏ w ∈ N_neg, ψ.parity w) = (-1 : qbar) ^ N_neg.card := by
        rw [Finset.prod_congr rfl (fun w hw ↦ (Finset.mem_filter.mp hw).2), Finset.prod_const]
      have h2 : (∏ w ∈ Finset.univ.filter (fun w ↦ ¬ ψ.parity w = -1), ψ.parity w) = 1 := by
        refine Finset.prod_eq_one fun w hw ↦ ?_
        have hnot := (Finset.mem_filter.mp hw).2
        exact (ψ.parity_eq_or w).resolve_right hnot
      change (∏ w ∈ N_neg, ψ.parity w) * _ = _
      rw [h1, h2, mul_one]
    rw [hpar_prod_one] at hprod_split
    have hcard_le : N_neg.card ≤ 3 :=
      (Finset.card_le_univ N_neg).trans (le_of_eq hcard_inf)
    have hcard_zero : N_neg.card = 0 := by
      interval_cases hN : N_neg.card
      · rfl
      · exfalso
        rw [pow_one] at hprod_split
        exact h1_ne_m1 hprod_split
      · exfalso
        let P_pos : Finset (InfinitePlace K_C) := Finset.univ.filter fun w ↦ ¬ ψ.parity w = -1
        have hP_card : P_pos.card = 1 := by
          have := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (InfinitePlace K_C)))
            (p := fun w ↦ ψ.parity w = -1)
          change N_neg.card + P_pos.card = (Finset.univ : Finset (InfinitePlace K_C)).card at this
          rw [hN, Finset.card_univ, hcard_inf] at this
          omega
        obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hP_card
        have hw₀_pos : ψ.parity w₀ = 1 := by
          have hmem : w₀ ∈ P_pos := by rw [hw₀_eq]; exact Finset.mem_singleton_self w₀
          exact (ψ.parity_eq_or w₀).resolve_right (Finset.mem_filter.mp hmem).2
        have hw_neg_iff : ∀ w : InfinitePlace K_C, ψ.parity w = -1 ↔ w ≠ w₀ := by
          intro w
          constructor
          · intro hneg hEq
            subst hEq
            exact h1_ne_m1 (hw₀_pos.symm.trans hneg)
          · intro hne
            by_contra hnot
            have : w ∈ P_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnot⟩
            rw [hw₀_eq, Finset.mem_singleton] at this
            exact hne this
        let τ : K_C ≃ₐ[ℚ] K_C := eK.symm.trans ((cyclicCubicGalGen p).trans eK)
        have hτ_ne1 : τ ≠ 1 := by
          intro h1
          apply cyclicCubicGalGen_ne_one p hp3
          ext x
          have hx := congrArg (fun ρ : K_C ≃ₐ[ℚ] K_C ↦ eK.symm (ρ (eK x))) h1
          simpa [τ] using hx
        have hτ_nofix : ∀ w : InfinitePlace K_C, w.comap τ.toRingHom ≠ w := by
          intro w hfix
          apply hτ_ne1
          have hmk : InfinitePlace.mk (w.embedding.comp τ.toRingHom) = InfinitePlace.mk w.embedding := by
            rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, hfix]
          have hreal_emb : ComplexEmbedding.conjugate w.embedding = w.embedding :=
            ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp (hTR_C.isReal w))
          have hemb_eq : w.embedding.comp τ.toRingHom = w.embedding := by
            rcases InfinitePlace.mk_eq_iff.mp hmk with h1 | h2
            · exact h1
            · have hconj_comp : ComplexEmbedding.conjugate (w.embedding.comp τ.toRingHom) =
                  (ComplexEmbedding.conjugate w.embedding).comp τ.toRingHom := rfl
              rw [hconj_comp, hreal_emb] at h2
              exact h2
          ext z
          have hz : τ z = z := w.embedding.injective (RingHom.congr_fun hemb_eq z)
          exact congrArg Subtype.val hz
        have hτ_inj : Function.Injective (fun w : InfinitePlace K_C ↦ w.comap τ.toRingHom) := by
          intro w₁ w₂ hEq
          have h1 := congrArg (fun w : InfinitePlace K_C ↦ w.comap τ.symm.toRingHom) hEq
          have hcomp : ∀ w : InfinitePlace K_C,
              (w.comap τ.toRingHom).comap τ.symm.toRingHom = w := by
            intro w
            ext z
            change w (τ (τ.symm z)) = w z
            rw [τ.apply_symm_apply]
          rwa [hcomp w₁, hcomp w₂] at h1
        let w₁ := w₀.comap τ.symm.toRingHom
        have hw₁_comap : w₁.comap τ.toRingHom = w₀ := by
          ext z
          change w₀ (τ.symm (τ z)) = w₀ z
          rw [τ.symm_apply_apply]
        have hw₁_ne_w₀ : w₁ ≠ w₀ := by
          intro hEq
          rw [hEq] at hw₁_comap
          exact hτ_nofix w₀ hw₁_comap
        let τ_int : 𝓞 K_C ≃+* 𝓞 K_C := ringOfIntegersRingEquiv τ.toRingEquiv
        let t_C : (𝓞 K_C)ˣ := Units.map τ_int.toMonoidHom u_C
        let t_K : K_Cˣ := Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t_C
        have ht_prod := hdiag_unit_prod t_C
        change (∏ w : InfinitePlace K_C, ψ.component (.inf w) (Idele.diag t_K (.inf w))) = 1 at ht_prod
        have ht_sign : ∀ w : InfinitePlace K_C,
            0 < w.embedding_of_isReal (hTR_C.isReal w) (t_K : K_C) ↔ w = w₁ := by
          intro w
          have hcomm : w.embedding_of_isReal (hTR_C.isReal w) (t_K : K_C) =
              (w.comap τ.toRingHom).embedding_of_isReal (hTR_C.isReal _) (u_K : K_C) := by
            apply Complex.ofReal_injective
            rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
            have hmk : InfinitePlace.mk (w.embedding.comp τ.toRingHom) = w.comap τ.toRingHom := by
              rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
            have hemb : w.embedding.comp τ.toRingHom = (w.comap τ.toRingHom).embedding := by
              rcases InfinitePlace.mk_eq_iff.mp (hmk.trans (InfinitePlace.mk_embedding _).symm) with h1 | h2
              · exact h1
              · have hconj_comp : ComplexEmbedding.conjugate (w.embedding.comp τ.toRingHom) =
                    (ComplexEmbedding.conjugate w.embedding).comp τ.toRingHom := rfl
                have hreal_w : ComplexEmbedding.conjugate w.embedding = w.embedding :=
                  ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp (hTR_C.isReal w))
                rw [hconj_comp, hreal_w] at h2
                exact h2
            exact RingHom.congr_fun hemb (u_K : K_C)
          rw [hcomm, ← (hecke_parity_kummer_two_iff_pos h_neg1 u_K hm (w.comap τ.toRingHom)).1]
          constructor
          · intro hp1
            have hnot_neg : ¬ ψ.parity (w.comap τ.toRingHom) = -1 := by
              rw [hp1]; exact h1_ne_m1
            have hEq0 : w.comap τ.toRingHom = w₀ :=
              not_not.mp ((hw_neg_iff _).not.mp hnot_neg)
            exact hτ_inj (hEq0.trans hw₁_comap.symm)
          · rintro rfl
            rw [hw₁_comap]
            exact hw₀_pos
        have hex_w₂ : ∃ w₂ : InfinitePlace K_C, w₂ ≠ w₀ ∧ w₂ ≠ w₁ := by
          by_contra hno
          push Not at hno
          have hsub : (Finset.univ : Finset (InfinitePlace K_C)) ⊆ {w₀, w₁} := by
            intro w _
            by_cases hw0 : w = w₀
            · simp [hw0]
            · simp [hno w hw0]
          have hle2 : (Finset.univ : Finset (InfinitePlace K_C)).card ≤ 2 :=
            (Finset.card_le_card hsub).trans Finset.card_le_two
          rw [Finset.card_univ, hcard_inf] at hle2
          omega
        obtain ⟨w₂, hw₂_ne0, hw₂_ne1⟩ := hex_w₂
        have hfac : ∀ w : InfinitePlace K_C,
            ψ.component (.inf w) (Idele.diag t_K (.inf w)) = if w = w₂ then -1 else 1 := by
          intro w
          rw [hinf_comp w t_K]
          by_cases hw1 : w = w₁
          · rw [ite_eq_left ((ht_sign w).mpr hw1), ite_eq_right (fun hEq2 ↦ hw₂_ne1 (hEq2.symm.trans hw1))]
          · rw [ite_eq_right (mt (ht_sign w).mp hw1)]
            by_cases hw0 : w = w₀
            · rw [hw0, hw₀_pos, ite_eq_right hw₂_ne0.symm]
            · have hw_eq2 : w = w₂ := by
                have huniv : (Finset.univ : Finset (InfinitePlace K_C)) = {w₀, w₁, w₂} := by
                  symm
                  refine Finset.eq_univ_of_card _ ?_
                  rw [hcard_inf, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_singleton]
                  · simp [hw₂_ne1.symm]
                  · simp [hw₁_ne_w₀.symm, hw₂_ne0.symm]
                have hmem : w ∈ ({w₀, w₁, w₂} : Finset (InfinitePlace K_C)) := by
                  rw [← huniv]; exact Finset.mem_univ w
                simpa [hw0, hw1] using hmem
              rw [hw_eq2, ite_eq_left rfl, (hw_neg_iff w₂).mpr hw₂_ne0]
        simp_rw [hfac] at ht_prod
        rw [Finset.prod_ite_eq'] at ht_prod
        simp only [Finset.mem_univ, ↓reduceIte] at ht_prod
        exact h1_ne_m1 ht_prod.symm
      · exfalso
        have hm1 : (-1 : qbar) ^ 3 = -1 := by norm_num
        rw [hm1] at hprod_split
        exact h1_ne_m1 hprod_split
    intro w
    by_contra hnot1
    have hm1 : ψ.parity w = -1 := (ψ.parity_eq_or w).resolve_left hnot1
    have hmem : w ∈ N_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hm1⟩
    have hpos_card : 0 < N_neg.card := Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  have hlevel_le : Idele.level (∅ : Set (Place K_C)) ≤ ψ.ker := by
    refine Idele.box_le (ψ.ker.isClosed_of_isOpen ψ.isOpen_ker) fun pl ↦ ?_
    intro y hy
    simp only [Set.mem_empty_iff_false, ↓reduceIte] at hy
    change ψ (Idele.single pl y) = 1
    rw [← Hecke.component_apply]
    cases pl with
    | fin v =>
      exact hψ_unram v y hy
    | inf w =>
      have hw_real := hTR_C.isReal w
      let eR : (Place.inf w).Completion ≃+* ℝ := Place.Infinity.ringEquivReal hw_real
      set y_R : ℝ := eR (y : (Place.inf w).Completion)
      have hy_R_ne : y_R ≠ 0 := (_root_.map_ne_zero eR).mpr y.ne_zero
      rcases lt_or_gt_of_ne hy_R_ne with hneg | hpos
      · let s_R : ℝ := Real.sqrt (-y_R)
        let z_u : (Place.inf w).Completionˣ :=
          Units.mk0 (eR.symm s_R) ((_root_.map_ne_zero eR.symm).mpr (Real.sqrt_ne_zero'.mpr (by linarith)))
        have hy_eq : y = (-1 : (Place.inf w).Completionˣ) * z_u ^ 2 := by
          apply Units.ext
          apply eR.injective
          rw [Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val,
            map_mul, map_neg, map_one, map_pow]
          dsimp [z_u]
          rw [RingEquiv.apply_symm_apply, Real.sq_sqrt (by linarith)]
          ring
        rw [hy_eq, map_mul, map_pow, ← Char.pow_apply]
        have hcomp2 : (ψ.component (.inf w)) ^ 2 = 1 := by
          rw [← Hecke.component_pow, hψ2, Hecke.component_one]
        rw [hcomp2, Char.one_apply, mul_one]
        exact hpar_all_one w
      · let s_R : ℝ := Real.sqrt y_R
        let z_u : (Place.inf w).Completionˣ :=
          Units.mk0 (eR.symm s_R) ((_root_.map_ne_zero eR.symm).mpr (Real.sqrt_ne_zero'.mpr hpos))
        have hy_eq : y = z_u ^ 2 := by
          apply Units.ext
          apply eR.injective
          rw [Units.val_pow_eq_pow_val, map_pow]
          dsimp [z_u]
          rw [RingEquiv.apply_symm_apply, Real.sq_sqrt hpos.le]
        rw [hy_eq, map_pow, ← Char.pow_apply]
        have hcomp2 : (ψ.component (.inf w)) ^ 2 = 1 := by
          rw [← Hecke.component_pow, hψ2, Hecke.component_one]
        rw [hcomp2, Char.one_apply]
  have hker_le : Idele.classMap.ker ≤ ψ.ker := by
    rw [Idele.ker_classMap]
    refine sup_le hlevel_le ?_
    rintro _ ⟨a, rfl⟩
    exact ψ.apply_diag a
  have hψ_eq_one : ψ = 1 := by
    refine Hecke.ext fun x ↦ ?_
    have hx2 : (ψ x) ^ 2 = 1 := by
      rw [← Hecke.pow_apply, hψ2, Hecke.one_apply]
    have hx_cl : (Idele.classMap x) ^ NumberField.classNumber K_C = 1 := by
      unfold NumberField.classNumber
      exact pow_card_eq_one
    have hx_pow_ker : x ^ NumberField.classNumber K_C ∈ Idele.classMap.ker := by
      change Idele.classMap (x ^ NumberField.classNumber K_C) = 1
      rw [map_pow, hx_cl]
    have hx_pow1 : (ψ x) ^ NumberField.classNumber K_C = 1 := by
      rw [← map_pow]
      exact hker_le hx_pow_ker
    have hh_C : ¬ (2 ∣ NumberField.classNumber K_C) := by
      rwa [classNumber_cyclicCubicComplexSubfield p]
    have hcop : Nat.Coprime 2 (NumberField.classNumber K_C) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hh_C
    have hgcd : (ψ x) ^ Nat.gcd 2 (NumberField.classNumber K_C) = 1 :=
      pow_gcd_eq_one.mpr ⟨hx2, hx_pow1⟩
    rw [hcop.gcd_eq_one, pow_one] at hgcd
    rw [Hecke.one_apply]
    exact hgcd
  have hχ_eq_one : χ = 1 :=
    GalChar.injective_hecke (hψ_eq_one.trans GalChar.hecke_one.symm)
  obtain ⟨y_C, hy_C⟩ := (Kummer.symbol_eq_one h_neg1 u_K).mp hχ_eq_one
  let y_K : K := eK.symm (y_C : K_C)
  have hy_K_sq : y_K ^ 2 = algebraMap (𝓞 K) K (u : 𝓞 K) := by
    apply eK.injective
    dsimp [y_K]
    rw [map_pow, AlgEquiv.apply_symm_apply]
    have := congrArg (fun w : K_Cˣ ↦ (w : K_C)) hy_C
    simpa [u_K, u_C, eInt, ringOfIntegersRingEquiv] using this
  have hy_K_ne : y_K ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hy_K_sq
    exact (Units.map (algebraMap (𝓞 K) K).toMonoidHom u).ne_zero hy_K_sq.symm
  have hy_K_int : IsIntegral ℤ y_K := by
    refine IsIntegral.of_pow (by decide : 0 < 2) ?_
    rw [hy_K_sq]
    exact (u : 𝓞 K).2
  have hy_K_inv_int : IsIntegral ℤ y_K⁻¹ := by
    refine IsIntegral.of_pow (by decide : 0 < 2) ?_
    rw [inv_pow, hy_K_sq]
    have : (algebraMap (𝓞 K) K (u : 𝓞 K))⁻¹ = algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
      have hmul : algebraMap (𝓞 K) K (u : 𝓞 K) * algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
        rw [← map_mul]
        exact congrArg (algebraMap (𝓞 K) K) u.mul_inv
      exact inv_eq_of_mul_eq_one_right hmul
    rw [this]
    exact ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2
  let v_unit : (𝓞 K)ˣ :=
    { val := ⟨y_K, hy_K_int⟩
      inv := ⟨y_K⁻¹, hy_K_inv_int⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hy_K_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ hy_K_ne) }
  refine ⟨v_unit, ?_⟩
  apply Units.ext
  apply Subtype.ext
  symm
  change y_K * y_K = algebraMap (𝓞 K) K (u : 𝓞 K)
  rwa [← sq]

end ComplexSubfieldAndOddClassNumberUnits

/-! ## Section 5: Everywhere-Locally-Square Non-Square Witness When `2 ∣ classNumber K_p` -/

section EvenClassNumberWitness

/-- In any finite commutative group `G` of even cardinality (`2 ∣ Fintype.card G`), there exists a
nontrivial quadratic character `φ : G →* qbar` with `φ ≠ 1` and `∀ c : G, φ c = 1 ∨ φ c = -1`. -/
theorem exists_quadratic_char_of_two_dvd_card {G : Type*} [CommGroup G] [Fintype G]
    (h2 : 2 ∣ Fintype.card G) :
    ∃ φ : G →* qbar, (∃ c : G, φ c = -1) ∧ ∀ c : G, φ c = 1 ∨ φ c = -1 := by
  let sqHom : G →* G := powMonoidHom 2
  have hnot_surj : ¬ Function.Surjective sqHom := by
    intro hsurj
    have hinj : Function.Injective sqHom := Finite.injective_iff_surjective.mpr hsurj
    have hfix_only_one : ∀ x : G, x = x⁻¹ → x = 1 := by
      intro x hx
      apply hinj
      change x ^ 2 = (1 : G) ^ 2
      rw [sq, one_pow, ← eq_inv_iff_mul_eq_one]
      exact hx
    let Move : Finset G := Finset.univ.filter fun x : G ↦ x ≠ x⁻¹
    have hMove_even : 2 ∣ Move.card := by
      suffices ∀ (n : ℕ) (S : Finset G), S.card = n →
          (∀ x ∈ S, x⁻¹ ∈ S ∧ x ≠ x⁻¹) → 2 ∣ S.card by
        refine this Move.card Move rfl fun x hx ↦ ?_
        have hne := (Finset.mem_filter.mp hx).2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq ↦ hne (by simpa using hEq.symm)⟩,
          hne⟩
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro S hn hS
        by_cases hemp : S = ∅
        · subst hemp; simp
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hx_inv : x⁻¹ ∈ S := (hS x hx).1
          have hx_ne : x ≠ x⁻¹ := (hS x hx).2
          let S' : Finset G := (S.erase x).erase x⁻¹
          have hx_inv_er : x⁻¹ ∈ S.erase x := Finset.mem_erase.mpr ⟨hx_ne.symm, hx_inv⟩
          have hcard' : S'.card + 2 = S.card := by
            dsimp [S']
            have h1 := Finset.card_erase_add_one hx_inv_er
            have h2 := Finset.card_erase_add_one hx
            omega
          have hlt : S'.card < n := by omega
          have hS' : ∀ y ∈ S', y⁻¹ ∈ S' ∧ y ≠ y⁻¹ := by
            intro y hy
            have hy1 : y ≠ x⁻¹ ∧ y ∈ S.erase x := Finset.mem_erase.mp hy
            have hy2 : y ≠ x ∧ y ∈ S := Finset.mem_erase.mp hy1.2
            refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hS y hy2.2).1⟩⟩,
              (hS y hy2.2).2⟩
            · intro hEq
              exact hy2.1 (by simpa using congrArg Inv.inv hEq)
            · intro hEq
              exact hy1.1 (by simpa using congrArg Inv.inv hEq)
          have hdvd' := ih S'.card hlt S' rfl hS'
          rw [← hcard']
          exact dvd_add hdvd' (dvd_refl 2)
    let Fix : Finset G := Finset.univ.filter fun x : G ↦ x = x⁻¹
    have hFix_eq : Fix = {1} := by
      ext x
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hfix_only_one x, fun h ↦ by simp [h]⟩
    have hsum : Fix.card + Move.card = Fintype.card G := by
      simpa [Fix, Move, ← Finset.card_univ] using
        Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset G)) (p := fun x : G ↦ x = x⁻¹)
    rw [hFix_eq, Finset.card_singleton] at hsum
    have hdvd1 : 2 ∣ 1 := by
      have : 1 = Fintype.card G - Move.card := by omega
      rw [this]
      exact Nat.dvd_sub h2 hMove_even
    omega
  have hex_c₁ : ∃ c₁ : G, ∀ y : G, sqHom y ≠ c₁ := by
    by_contra hall
    push Not at hall
    exact hnot_surj hall
  obtain ⟨c₁, hc₁⟩ := hex_c₁
  let Q := G ⧸ sqHom.range
  let q₁ : Q := QuotientGroup.mk c₁
  have hq₁_ne : q₁ ≠ 1 := by
    intro h1
    rw [QuotientGroup.eq_one_iff] at h1
    obtain ⟨y, hy⟩ := h1
    exact hc₁ y hy
  have hQ_sq : ∀ q : Q, q ^ 2 = 1 := by
    intro q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective sqHom.range q
    change QuotientGroup.mk (c ^ 2) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨c, rfl⟩
  have hQ_inv : ∀ q : Q, q⁻¹ = q := by
    intro q
    rw [inv_eq_iff_mul_eq_one, ← sq]
    exact hQ_sq q
  let PropSubs : Finset (Subgroup Q) :=
    Finset.univ.filter fun H : Subgroup Q ↦ H ≠ ⊤
  have hbot_mem : (⊥ : Subgroup Q) ∈ PropSubs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun htop ↦ hq₁_ne ?_⟩
    have : q₁ ∈ (⊥ : Subgroup Q) := by rw [htop]; trivial
    exact Subgroup.mem_bot.mp this
  obtain ⟨M, hM_mem, hM_max⟩ :=
    PropSubs.exists_max_image (fun H : Subgroup Q ↦ Nat.card H) ⟨⊥, hbot_mem⟩
  have hM_ne_top : M ≠ ⊤ := (Finset.mem_filter.mp hM_mem).2
  have hex_g₀ : ∃ g₀ : Q, g₀ ∉ M := by
    by_contra hall
    push Not at hall
    exact hM_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨g₀, hg₀_notMem⟩ := hex_g₀
  let M' : Subgroup Q :=
    { carrier := {x : Q | x ∈ M ∨ x * g₀ ∈ M}
      one_mem' := Or.inl M.one_mem
      mul_mem' := by
        rintro x y (hx | hxg) (hy | hyg)
        · exact Or.inl (M.mul_mem hx hy)
        · refine Or.inr ?_
          have : x * y * g₀ = x * (y * g₀) := mul_assoc x y g₀
          rw [this]
          exact M.mul_mem hx hyg
        · refine Or.inr ?_
          have : x * y * g₀ = (x * g₀) * y := by
            rw [mul_right_comm x g₀ y, mul_assoc]
          rw [this]
          exact M.mul_mem hxg hy
        · refine Or.inl ?_
          have : x * y = (x * g₀) * (y * g₀) := by
            calc x * y = x * y * 1 := (mul_one _).symm
              _ = x * y * (g₀ * g₀) := by rw [← sq, hQ_sq g₀]
              _ = (x * g₀) * (y * g₀) := by simp only [mul_left_comm, mul_comm]
          rw [this]
          exact M.mul_mem hxg hyg
      inv_mem' := by
        intro x hx
        rwa [hQ_inv x] }
  have hM_lt_M' : Nat.card M < Nat.card M' := by
    have hsub : (M : Set Q).toFinset ⊂ (M' : Set Q).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨g₀, ?_, by simpa using hg₀_notMem⟩
        simp only [Set.mem_toFinset, SetLike.mem_coe, M']
        refine Or.inr ?_
        rw [← sq, hQ_sq g₀]
        exact M.one_mem
      · intro x hx
        simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢
        exact Or.inl hx
    have hlt_fin := Finset.card_lt_card hsub
    rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at hlt_fin
    exact hlt_fin
  have hM'_top : M' = ⊤ := by
    by_contra hne_top
    have hmem : M' ∈ PropSubs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_top⟩
    exact not_le_of_gt hM_lt_M' (hM_max M' hmem)
  have hpart : ∀ x : Q, (x ∈ M ∨ x * g₀ ∈ M) ∧ ¬ (x ∈ M ∧ x * g₀ ∈ M) := by
    intro x
    refine ⟨?_, ?_⟩
    · have : x ∈ M' := by rw [hM'_top]; trivial
      exact this
    · rintro ⟨hxM, hxgM⟩
      apply hg₀_notMem
      have : g₀ = x⁻¹ * (x * g₀) := by group
      rw [this]
      exact M.mul_mem (M.inv_mem hxM) hxgM
  let ψQ : Q →* qbar :=
    { toFun := fun x ↦ if x ∈ M then 1 else -1
      map_one' := ite_eq_left M.one_mem
      map_mul' := fun x y ↦ by
        rcases (hpart x).1 with hx | hxg <;> rcases (hpart y).1 with hy | hyg
        · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (M.mul_mem hx hy), mul_one]
        · have hy_not : y ∉ M := fun h ↦ (hpart y).2 ⟨h, hyg⟩
          have hxyg : x * y * g₀ ∈ M := by
            rw [mul_assoc]; exact M.mul_mem hx hyg
          have hxy_not : x * y ∉ M := fun h ↦ (hpart (x * y)).2 ⟨h, hxyg⟩
          rw [ite_eq_left hx, ite_eq_right hy_not, ite_eq_right hxy_not, one_mul]
        · have hx_not : x ∉ M := fun h ↦ (hpart x).2 ⟨h, hxg⟩
          have hxyg : x * y * g₀ ∈ M := by
            rw [mul_right_comm x y g₀]; exact M.mul_mem hxg hy
          have hxy_not : x * y ∉ M := fun h ↦ (hpart (x * y)).2 ⟨h, hxyg⟩
          rw [ite_eq_right hx_not, ite_eq_left hy, ite_eq_right hxy_not, mul_one]
        · have hx_not : x ∉ M := fun h ↦ (hpart x).2 ⟨h, hxg⟩
          have hy_not : y ∉ M := fun h ↦ (hpart y).2 ⟨h, hyg⟩
          have hxy : x * y ∈ M := by
            have : x * y = (x * g₀) * (y * g₀) := by
              calc x * y = x * y * (g₀ * g₀) := by rw [← sq, hQ_sq g₀, mul_one]
                _ = (x * g₀) * (y * g₀) := by simp only [mul_left_comm, mul_comm]
            rw [this]
            exact M.mul_mem hxg hyg
          rw [ite_eq_right hx_not, ite_eq_right hy_not, ite_eq_left hxy]
          norm_num }
  obtain ⟨c₀, rfl⟩ := QuotientGroup.mk'_surjective sqHom.range g₀
  refine ⟨ψQ.comp (QuotientGroup.mk' sqHom.range), ⟨c₀, ite_eq_right hg₀_notMem⟩, fun c ↦ ?_⟩
  by_cases hcM : QuotientGroup.mk' sqHom.range c ∈ M
  · left; exact ite_eq_left hcM
  · right; exact ite_eq_right hcM

/-- **Even-Valuation Principal-Prime-Locally-Square Global Non-Square Witness When
`2 ∣ classNumber (CyclicCubicField p)`**:
Whenever `p` is prime (`p % 3 = 1`) and `2 ∣ NumberField.classNumber (CyclicCubicField p)`, there
exists `a : CyclicCubicField p` (`a ≠ 0`) that is not a global square in `CyclicCubicField p`, yet
has even `v`-adic valuation at every prime ideal `v` and becomes a square in every real completion
`w.Completion` and in every principal prime completion `v.adicCompletion (CyclicCubicField p)`. -/
theorem exists_even_val_principal_prime_local_square_nonSquare_of_even_classNumber
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (heven : letI : NeZero p := ⟨hp.out.ne_zero⟩
      2 ∣ NumberField.classNumber (CyclicCubicField p)) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let K := CyclicCubicField p
    ∃ a : K,
      a ≠ 0 ∧
      ¬ IsSquare a ∧
      (∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion a)) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal.IsPrincipal →
        IsSquare (algebraMap K (v.adicCompletion K) a)) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), ∃ k : ℤ, v.valuation K a = WithZero.exp (2 * k)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hCFT : CFT.Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have : Reciprocity := hCFT.toReciprocity
  have : Existence := hCFT.toExistence
  let K := CyclicCubicField p
  let K_C := cyclicCubicComplexSubfield p
  have hTR_C : NumberField.IsTotallyReal K_C := isTotallyReal_cyclicCubicComplexSubfield p hp3
  let eK := cyclicCubicComplexEquiv p
  let eInt : 𝓞 K ≃+* 𝓞 K_C := ringOfIntegersRingEquiv eK.toRingEquiv
  have heven_C : 2 ∣ Fintype.card (ClassGroup (𝓞 K_C)) := by
    change 2 ∣ NumberField.classNumber K_C
    rwa [classNumber_cyclicCubicComplexSubfield p]
  obtain ⟨φ, ⟨c₀, hc₀⟩, hφ_pm⟩ := exists_quadratic_char_of_two_dvd_card heven_C
  let ψ_hom : Idele K_C →* qbar := φ.comp Idele.classMap
  have hlevel_le_ker : Idele.level (∅ : Set (Place K_C)) ≤ ψ_hom.ker := by
    have h1 : Idele.level (∅ : Set (Place K_C)) ≤ Idele.classMap.ker := by
      rw [Idele.ker_classMap]
      exact le_sup_left
    exact h1.trans fun x hx ↦ by
      change φ (Idele.classMap x) = 1
      rw [show Idele.classMap x = 1 from hx, map_one]
  have hopen_ker : IsOpen (ψ_hom.ker : Set (Idele K_C)) := by
    refine ψ_hom.ker.isOpen_of_mem_nhds (g := 1) ?_
    exact mem_of_superset
      ((Idele.isOpen_level (∅ : Set (Place K_C))).mem_nhds (Idele.level ∅).one_mem)
      hlevel_le_ker
  let ψ : Hecke K_C :=
    { toChar := { toMonoidHom := ψ_hom, isOpen_ker := hopen_ker }
      principal := fun x ↦ by
        change φ (Idele.classMap (Idele.diag x)) = 1
        rw [Idele.classMap_diag, map_one] }
  have h1_ne_m1 : (1 : qbar) ≠ -1 := by
    intro hEq
    have h2 : (2 : qbar) = 0 := by linear_combination hEq
    exact two_ne_zero h2
  have hψ_ne1 : ψ ≠ 1 := by
    intro h1
    obtain ⟨x₀, hx₀⟩ := Idele.classMap_surjective c₀
    have hval : ψ x₀ = 1 := by rw [h1]; rfl
    change φ (Idele.classMap x₀) = 1 at hval
    rw [hx₀, hc₀] at hval
    exact h1_ne_m1 hval.symm
  have hψ2 : ψ ^ 2 = 1 := by
    refine Hecke.ext fun x ↦ ?_
    rw [Hecke.pow_apply, Hecke.one_apply]
    have hx_val : ψ x = φ (Idele.classMap x) := rfl
    rw [hx_val]
    rcases hφ_pm (Idele.classMap x) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hord_ψ : orderOf ψ = 2 :=
    orderOf_eq_prime hψ2 hψ_ne1
  let χ : GalChar K_C := ψ.galois
  have hm : Match χ ψ := Hecke.match_galois ψ
  have hord_χ : orderOf χ = 2 := by
    rw [← hm.orderOf, hord_ψ]
  have hfin_H : Module.finrank K_C χ.H = 2 := by
    rw [χ.finrank_H, hord_χ]
  have hcard_galH : Fintype.card Gal(χ.H/K_C) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfin_H]
  have hex_σ : ∃ σ : Gal(χ.H/K_C), σ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton Gal(χ.H/K_C) :=
      ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
    have : Fintype.card Gal(χ.H/K_C) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨σ, hσ_ne1⟩ := hex_σ
  have hσ2 : σ ^ 2 = 1 := by
    rw [← hcard_galH]
    exact pow_card_eq_one
  have huniv_galH : ∀ τ : Gal(χ.H/K_C), τ = 1 ∨ τ = σ := by
    intro τ
    have huniv_eq : (Finset.univ : Finset Gal(χ.H/K_C)) = {1, σ} := by
      symm
      refine Finset.eq_univ_of_card _ ?_
      rw [hcard_galH, Finset.card_insert_of_notMem (by simp [hσ_ne1.symm]), Finset.card_singleton]
    have hmem : τ ∈ ({1, σ} : Finset Gal(χ.H/K_C)) := by
      rw [← huniv_eq]; exact Finset.mem_univ τ
    simpa using hmem
  have hex_x : ∃ x : χ.H, σ x ≠ x := by
    by_contra hall
    push Not at hall
    exact hσ_ne1 (AlgEquiv.ext hall)
  obtain ⟨x_H, hx_H⟩ := hex_x
  let y_H : χ.H := x_H - σ x_H
  have hy_H_ne : y_H ≠ 0 := sub_ne_zero.mpr hx_H.symm
  have hσ_y : σ y_H = -y_H := by
    dsimp [y_H]
    rw [map_sub]
    have hσx : σ (σ x_H) = x_H := by
      change (σ ^ 2) x_H = x_H
      rw [hσ2]
      rfl
    rw [hσx]
    ring
  have hfix_y2 : ∀ τ : Gal(χ.H/K_C), τ (y_H ^ 2) = y_H ^ 2 := by
    intro τ
    rcases huniv_galH τ with rfl | rfl
    · rfl
    · rw [map_pow, hσ_y, neg_sq]
  have hy2_mem_bot : y_H ^ 2 ∈ (⊥ : IntermediateField K_C χ.H) := by
    rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
    intro τ _
    exact hfix_y2 τ
  obtain ⟨a₀_C, ha₀_C⟩ := IntermediateField.mem_bot.mp hy2_mem_bot
  have ha₀_ne : a₀_C ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha₀_C
    exact pow_ne_zero 2 hy_H_ne ha₀_C.symm
  let a_C : K_Cˣ := Units.mk0 a₀_C ha₀_ne
  have h_neg1 : IsPrimitiveRoot (-1 : K_C) 2 := isPrimitiveRoot_neg_one_two
  have hχ_eq_kummer : χ = Kummer.symbol h_neg1 a_C := by
    let y_q : qbar := inclQbar χ.H y_H
    have hy_q_ne : y_q ≠ 0 := (_root_.map_ne_zero (inclQbar χ.H)).mpr hy_H_ne
    have hy_q_sq : y_q ^ 2 = inclQbar K_C (a_C : K_C) := by
      apply Subtype.ext
      change ((y_H : ℂ)) ^ 2 = ((a_C : K_C) : ℂ)
      exact congrArg (fun z : χ.H ↦ (z : ℂ)) ha₀_C.symm
    have honH_σ : χ.onH σ = -1 := by
      have hne : χ.onH σ ≠ 1 := fun h1 ↦
        hσ_ne1 (χ.onH_injective (h1.trans (map_one χ.onH).symm))
      have hsq : (χ.onH σ) ^ 2 = 1 := by
        rw [← map_pow, hσ2, map_one]
      exact (sq_eq_one_iff.mp hsq).resolve_left hne
    refine CFT.Char.ext fun g ↦ ?_
    rw [← χ.onH_restrictRel g, Kummer.symbol_apply_of_pow h_neg1 a_C g hy_q_sq]
    have hact : g.val y_q = inclQbar χ.H (restrictRel χ.le_H g y_H) :=
      (inclAlg_restrictRel χ.le_H g y_H).symm
    rw [hact]
    rcases huniv_galH (restrictRel χ.le_H g) with h1 | hσ_eq
    · rw [h1, map_one]
      change (1 : qbar) = y_q / y_q
      exact (div_self hy_q_ne).symm
    · rw [hσ_eq, honH_σ, hσ_y, map_neg, neg_div, div_self hy_q_ne]
  have hm_kummer : Match (Kummer.symbol h_neg1 a_C) ψ := by
    rwa [← hχ_eq_kummer]
  let a : K := eK.symm (a_C : K_C)
  have ha_ne : a ≠ 0 := (_root_.map_ne_zero eK.symm).mpr a_C.ne_zero
  refine ⟨a, ha_ne, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r_K, hr_K⟩
    have hr_ne : r_K ≠ 0 := by
      rintro rfl; simp at hr_K; exact ha_ne hr_K
    let r_C : K_Cˣ := Units.mk0 (eK r_K) ((_root_.map_ne_zero eK).mpr hr_ne)
    have hr_sq : r_C ^ 2 = a_C := by
      apply Units.ext
      change (eK r_K) ^ 2 = (a_C : K_C)
      rw [sq, ← map_mul, ← hr_K]
      exact eK.apply_symm_apply (a_C : K_C)
    have hsym1 : Kummer.symbol h_neg1 a_C = 1 :=
      (Kummer.symbol_eq_one h_neg1 a_C).mpr ⟨r_C, hr_sq⟩
    rw [← hχ_eq_kummer] at hsym1
    rw [hsym1, orderOf_one] at hord_χ
    omega
  · intro w
    have hTR_K := isTotallyReal_cyclicCubicField p hp3
    have hw_real := hTR_K.isReal w
    let w_C : InfinitePlace K_C := w.comap eK.symm.toRingHom
    have hpar_wC : ψ.parity w_C = 1 := by
      change ψ (Idele.single (.inf w_C) (-1)) = 1
      apply hlevel_le_ker
      rw [Idele.single_mem_level]
      intro _
      simp
    have hpos_C : 0 < w_C.embedding_of_isReal (hTR_C.isReal w_C) (a_C : K_C) :=
      (hecke_parity_kummer_two_iff_pos h_neg1 a_C hm_kummer w_C).1.mp hpar_wC
    have heq_real : w.embedding_of_isReal hw_real a =
        w_C.embedding_of_isReal (hTR_C.isReal w_C) (a_C : K_C) := by
      apply Complex.ofReal_injective
      rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
      have hmk : InfinitePlace.mk (w.embedding.comp eK.symm.toRingHom) = w_C := by
        dsimp [w_C]
        rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      have hreal_w : ComplexEmbedding.conjugate w.embedding = w.embedding :=
        ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw_real)
      have hemb : w.embedding.comp eK.symm.toRingHom = w_C.embedding := by
        rcases InfinitePlace.mk_eq_iff.mp (hmk.trans (InfinitePlace.mk_embedding w_C).symm) with h1 | h2
        · exact h1
        · have hconj_comp : ComplexEmbedding.conjugate (w.embedding.comp eK.symm.toRingHom) =
              (ComplexEmbedding.conjugate w.embedding).comp eK.symm.toRingHom := rfl
          rw [hconj_comp, hreal_w] at h2
          exact h2
      exact RingHom.congr_fun hemb (a_C : K_C)
    have hpos_K : 0 < w.embedding_of_isReal hw_real a := by linarith
    let eR_P : (Place.inf w).Completion ≃+* ℝ := Place.Infinity.ringEquivReal hw_real
    have heR_a : eR_P (algebraMap K (Place.inf w).Completion a) = w.embedding_of_isReal hw_real a := by
      apply Complex.ofReal_injective
      rw [Place.Infinity.coe_ringEquivReal hw_real, Place.Infinity.embedding_algebraMap,
        InfinitePlace.embedding_of_isReal_apply hw_real]
    let eM : (Place.inf w).Completion ≃ₐ[K] w.Completion := Place.Infinity.equivMathlib w
    refine ⟨eM (eR_P.symm (Real.sqrt (w.embedding_of_isReal hw_real a))), ?_⟩
    rw [← map_mul]
    have hsq_P : eR_P.symm (Real.sqrt (w.embedding_of_isReal hw_real a)) *
        eR_P.symm (Real.sqrt (w.embedding_of_isReal hw_real a)) =
        algebraMap K (Place.inf w).Completion a := by
      apply eR_P.injective
      rw [map_mul, RingEquiv.apply_symm_apply, ← sq, Real.sq_sqrt hpos_K.le, heR_a]
    rw [hsq_P, AlgEquiv.commutes]
  · intro v hv_prin
    let vp : FinPlace K := v
    let v_C : FinPlace K_C := vp.comap eK.symm.toRingHom
    have hv_C_prin : v_C.asIdeal.IsPrincipal := by
      obtain ⟨gen, hgen⟩ := hv_prin.principal
      refine ⟨⟨eInt gen, ?_⟩⟩
      ext z
      rw [FinPlace.mem_comap_asIdeal, hgen, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨eInt q, ?_⟩
        have h1 := congrArg eInt hq
        rw [map_mul] at h1
        have h2 : eInt (RingOfIntegers.mapRingHom eK.symm.toRingHom z) = z :=
          eInt.apply_symm_apply z
        rwa [h2] at h1
      · rintro ⟨q_C, hq_C⟩
        refine ⟨eInt.symm q_C, ?_⟩
        apply eInt.injective
        rw [map_mul, RingEquiv.apply_symm_apply]
        have h2 : eInt (RingOfIntegers.mapRingHom eK.symm.toRingHom z) = z :=
          eInt.apply_symm_apply z
        rw [h2]
        exact hq_C
    have hcomp_one : ∀ y : (Place.fin v_C).Completionˣ, ψ.component (.fin v_C) y = 1 := by
      intro y
      change φ (Idele.classMap (Idele.single (.fin v_C) y)) = 1
      rw [Idele.classMap_single]
      have hmk0_one : ClassGroup.mk0 ⟨v_C.asIdeal, mem_nonZeroDivisors_of_ne_zero v_C.ne_bot⟩ = 1 :=
        (ClassGroup.mk0_eq_one_iff _).mpr hv_C_prin
      rw [hmk0_one, one_zpow, map_one]
    obtain ⟨ι, hι⟩ := exists_finPlace K_C v_C
    have hdec := (hm_kummer.localInfo ι).decomposition
    rw [hι] at hdec
    have hsym_local_one : ∀ g : localGal K_C ι,
        Kummer.symbol h_neg1 a_C (resK K_C ι g) = 1 := by
      intro g
      have hmem : Kummer.symbol h_neg1 a_C (resK K_C ι g) ∈
          Set.range (ψ.component (Place.fin v_C)) := by
        rw [← hdec]
        exact ⟨g, rfl⟩
      obtain ⟨y, hy⟩ := hmem
      rw [← hy, hcomp_one y]
    let r : qbar := Kummer.root 2 a_C
    have hr_ne : r ≠ 0 := Kummer.root_ne a_C
    have hr_mem_loc : ι r ∈ localField K_C ι := by
      rw [mem_localField]
      intro g hg
      have h1 := hsym_local_one ⟨g, hg⟩
      rw [Kummer.symbol_apply, div_eq_one_iff_eq hr_ne] at h1
      change resQ ι g r = r at h1
      rw [← resQ_apply, h1]
    let y_pplace : (pPlace K_C ι).place.Completion :=
      (Local.completionEquiv K_C ι).symm ⟨ι r, hr_mem_loc⟩
    have hy_pplace_sq : y_pplace ^ 2 = algebraMap K_C _ (a_C : K_C) := by
      apply (Local.completionEquiv K_C ι).injective
      dsimp [y_pplace]
      rw [map_pow, AlgEquiv.apply_symm_apply, Local.completionEquiv_apply]
      apply Subtype.ext
      change (ι r) ^ 2 = ι (inclQbar K_C (a_C : K_C))
      rw [← map_pow, Kummer.root_pow]
    have hpl_comap : (Place.fin vp).comap eK.symm.toRingHom = (pPlace K_C ι).place := by
      change Place.fin v_C = Place.fin (finPlace K_C ι)
      exact congrArg Place.fin hι.symm
    let φ_loc : (pPlace K_C ι).place.Completion →+* (Place.fin vp).Completion :=
      Place.map eK.symm.toRingHom hpl_comap
    let e_adic := adicCompletionAlgEquivPlaceCompletion v
    refine ⟨e_adic (φ_loc y_pplace), ?_⟩
    rw [← map_mul, ← map_mul, ← sq, hy_pplace_sq]
    have hmap_a : φ_loc (algebraMap K_C (pPlace K_C ι).place.Completion (a_C : K_C)) =
        algebraMap K (Place.fin vp).Completion a :=
      Place.map_algebraMap eK.symm.toRingHom hpl_comap (a_C : K_C)
    rw [hmap_a, AlgEquiv.commutes]
  · intro v
    let vp : FinPlace K := v
    let v_C : FinPlace K_C := vp.comap eK.symm.toRingHom
    have hψ_unram : ψ.Unramified v_C := by
      intro y hy
      change ψ (Idele.single (.fin v_C) y) = 1
      apply hlevel_le_ker
      rw [Idele.single_mem_level]
      intro _; exact hy
    have hχ_unram : χ.IsUnramified v_C :=
      (hm.isUnramified_iff v_C).mpr hψ_unram
    let w_above : Place.Above (algebraMap K_C χ.H) (Place.fin v_C) := Classical.arbitrary _
    obtain ⟨w_H, hw_H_eq⟩ : ∃ w_H : FinPlace χ.H, w_above.1 = Place.fin w_H := by
      rcases hpl : w_above.1 with z_inf | w_H
      · exfalso
        have := w_above.2
        rw [hpl, Place.comap_inf] at this
        cases this
      · exact ⟨w_H, rfl⟩
    have hw_comap : w_H.comap (algebraMap K_C χ.H) = v_C := by
      have := w_above.2
      rw [hw_H_eq, Place.comap_fin] at this
      exact Place.fin.inj this
    have hrelE : w_H.relE (algebraMap K_C χ.H) = 1 :=
      hχ_unram.relE hw_comap
    let y_Hu : (χ.H)ˣ := Units.mk0 y_H hy_H_ne
    have hy_Hu_sq : y_Hu ^ 2 = Units.map (algebraMap K_C χ.H).toMonoidHom a_C := by
      apply Units.ext
      exact ha₀_C.symm
    have hord_eq : 2 * w_H.ord ((Place.fin w_H).algebraUnits y_Hu) =
        v_C.ord ((Place.fin v_C).algebraUnits a_C) := by
      have h1 := FinPlace.ord_mapUnits (FinPlace.over hw_comap) ((Place.fin v_C).algebraUnits a_C)
      rw [Place.mapUnits_algebraUnits, ← hy_Hu_sq, map_pow, hrelE, Nat.cast_one, one_mul] at h1
      have hpow : w_H.ord (((Place.fin w_H).algebraUnits y_Hu) ^ 2) =
          2 * w_H.ord ((Place.fin w_H).algebraUnits y_Hu) := by
        rw [sq, FinPlace.ord_mul, two_mul]
      rw [hpow] at h1
      exact h1
    have hord_K_eq : vp.ord ((Place.fin vp).algebraUnits (Units.mk0 a ha_ne)) =
        v_C.ord ((Place.fin v_C).algebraUnits a_C) := by
      have hcomap_symm : (Place.fin vp).comap eK.symm.toRingHom = Place.fin v_C := rfl
      have h1 := FinPlace.ord_mapUnits hcomap_symm ((Place.fin v_C).algebraUnits a_C)
      rw [FinPlace.relE_equiv eK.symm.toRingEquiv vp, Nat.cast_one, one_mul,
        Place.mapUnits_algebraUnits] at h1
      have hu_eq : Units.map eK.symm.toRingHom.toMonoidHom a_C = Units.mk0 a ha_ne := by
        ext; rfl
      rw [hu_eq] at h1
      exact h1
    refine ⟨-w_H.ord ((Place.fin w_H).algebraUnits y_Hu), ?_⟩
    rw [valuation_eq_exp_neg_ord vp ha_ne, hord_K_eq, ← hord_eq]
    ring_nf

end EvenClassNumberWitness

end TruthMines.CyclicCubicTwoPartBsd

end
