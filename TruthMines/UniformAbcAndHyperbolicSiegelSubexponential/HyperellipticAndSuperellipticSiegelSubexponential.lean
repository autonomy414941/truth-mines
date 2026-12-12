import Mathlib.RingTheory.FractionalIdeal.Operations
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.BaseChangeAndThueMahlerDiscriminant

/-!
# Fixed-Kummer Descent, Hyperelliptic & Superelliptic Sub-Exponential Siegel Bounds, and Parshin Reduction

This module builds the crowning geometric pillar of
`TruthMines.UniformAbcAndHyperbolicSiegelSubexponential`, combining our field-uniform
sub-exponential `abc` theorem (`FieldUniformSubexponentialAbc`) and two-sided height/conductor
base change (`BaseChangeAndThueMahlerDiscriminant`) with an `S`-independent fixed Kummer extension
to prove unconditional sub-exponential Siegel height bounds across all hyperbolic hyperelliptic and
superelliptic curves over arbitrary algebraic number fields `K`:

1. **`S`-Independent Fixed Kummer Extension (`KummerMaxField`, `exists_fixed_kummer_extension_of_divisible_valuations`)**:
   For any number field `L`, any exponent `N ≥ 2`, and any fixed finite set of bad places
   `S_bad : Finset (FinitePlace L)`, uses the finiteness of `ClassGroup (𝓞 L)`,
   `NumberField.Units.torsion L`, and `Fin (NumberField.Units.rank L) → Fin N` to construct a
   **single fixed number field** `M = KummerMaxField N S_bad` (completely independent of `S`!)
   containing all `N`-th roots of unity and an `N`-th root of every `γ ∈ Lˣ` whose finite
   valuations outside `S_bad` are divisible by `N`.
2. **Hyperelliptic Siegel Sub-Exponential Height Theorem (`weierstrass_hyperelliptic_siegel_subexponential`)**:
   Covers **all** general Weierstrass hyperelliptic equations `y^2 + P(x) y = Q(x)` over any
   number field `K` with `P^2 + 4 Q` separable of degree `≥ 3` (all genera `g ≥ 1`, both cubic
   degree `3` and all degrees `≥ 4`, odd or even), bounding `max (absoluteLogHeight x) (absoluteLogHeight y)`
   sub-exponentially in `siegelLogConductor S` via cubic `2`-adic parity descent and the 4-sign
   Plücker cross-ratio identity `(w_{++} * w_{+-}) / (w_{-+} * w_{--}) = ((η₂ - 1) / (η₂ + 1)) ^ 2`.
3. **Superelliptic Siegel Sub-Exponential Height Theorem (`superelliptic_siegel_subexponential`)**:
   Covers **all** superelliptic equations `y^N = f(x)` (`N ≥ 3`, `f ∈ K[X]` separable with
   `2 ≤ f.natDegree`) over any number field `K`, exponentially improving the `r_K(S)` dependence
   of Baker–Coates (1970), Bugeaud (1997/1998), and Bérczes–Bugeaud–Győry–Sha (2024) via Möbius
   cross-ratios of `N`-th roots of `(x - α₂) / (x - α₁)` against distinct `N`-th roots of unity.
4. **Conditional Arithmetic Plug-In for Uniformly Bounded Cover Families (`parshin_cover_height_reduction_from_uniform_abc`)**:
   Records the direct arithmetic plug-in of `uniform_number_field_abc_discriminant_polynomial` for a
   hypothesized family of fiber points `ParshinUnramifiedCoverFamily` carrying assumed uniform
   bounds on degree (`d_max`), discriminant (`|discr M_p| ≤ D_max`), and logarithmic radical
   (`R_max`) together with an assumed affine height-recovery inequality (`hrec`). No geometric
   construction of Parshin covers is formalized in this module, and for ramified covers whose
   log-discriminant grows linearly with point height, a polynomial discriminant factor does not
   yield height contraction.
-/

set_option autoImplicit false

namespace TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: `S`-Independent Fixed Kummer Extension for `N`-Divisible Valuations -/

/-- Exact integer prime-ideal order `ord_v(γ) ∈ ℤ` of `γ : L` at a finite place `v : FinitePlace L`. -/
noncomputable def ordPlace {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (γ : L) : ℤ :=
  FractionalIdeal.count L v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 L)⁰ γ)

lemma finitePlace_eq_absNorm_zpow_neg_ordPlace {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {γ : L} (hγ : γ ≠ 0) :
    v γ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace v γ) :=
  finitePlace_eq_absNorm_zpow_neg_count v hγ

lemma ordPlace_eq_zero_of_notMem_sUnitSupport {L : Type*} [Field L] [NumberField L]
    {γ : L} (hγ : γ ≠ 0) {v : FinitePlace L} (hv : v ∉ sUnitSupport γ hγ) :
    ordPlace v γ = 0 := by
  have hv1 : v γ = 1 := by_contra fun hne => hv ((mem_sUnitSupport_iff hγ v).mpr hne)
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hγ] at hv1
  have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  exact neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp hv1)

lemma ordPlace_mul {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordPlace v (x * y) = ordPlace v x + ordPlace v y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have h1 := finitePlace_eq_absNorm_zpow_neg_ordPlace v hxy
  rw [map_mul, finitePlace_eq_absNorm_zpow_neg_ordPlace v hx,
    finitePlace_eq_absNorm_zpow_neg_ordPlace v hy,
    ← zpow_add₀ (zero_lt_one.trans hgt).ne'] at h1
  have hinj := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp h1.symm
  omega

lemma ordPlace_div {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordPlace v (x / y) = ordPlace v x - ordPlace v y := by
  have h := ordPlace_mul v (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  omega

lemma ordPlace_pow {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {x : L} (hx : x ≠ 0) (n : ℕ) :
    ordPlace v (x ^ n) = (n : ℤ) * ordPlace v x := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero
      (by simp [mem_sUnitSupport_iff])
  | succ k ih =>
    rw [pow_succ, ordPlace_mul v (pow_ne_zero k hx) hx, ih]
    push_cast; ring

/-- Predicate asserting that `γ ≠ 0` and all finite-place valuations of `γ` outside `S_bad` are
multiples of `N`. -/
def IsDivisibleOutside {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (S_bad : Finset (FinitePlace L)) (γ : L) : Prop :=
  γ ≠ 0 ∧ ∀ v : FinitePlace L, v ∉ S_bad → (N : ℤ) ∣ ordPlace v γ

private lemma coeIdeal_finset_prod {L ι : Type*} [Field L] [NumberField L]
    (A : Finset ι) (f : ι → Ideal (𝓞 L)) :
    (((∏ i ∈ A, f i : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)) =
      ∏ i ∈ A, ((f i : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a B ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, FractionalIdeal.coeIdeal_mul, ih]

/-- Prime-ideal unit factorization of `FractionalIdeal.spanSingleton (𝓞 L)⁰ γ` over any finite
set `T` containing `sUnitSupport γ hγ`. -/
lemma spanSingleton_eq_prod_primeUnitIdeal {L : Type*} [Field L] [NumberField L]
    {γ : L} (hγ : γ ≠ 0) {T : Finset (FinitePlace L)} (hT : sUnitSupport γ hγ ⊆ T) :
    FractionalIdeal.spanSingleton (𝓞 L)⁰ γ =
      (((∏ v ∈ T, (primeUnitIdeal v) ^ (ordPlace v γ) :
        (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L)) := by
  obtain ⟨a, b, hb_mem, hγ_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 L) γ
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hγ_div : γ = (a : L) / (b : L) := by
    simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hγ_eq.symm
  have ha_ne : a ≠ 0 := by
    intro ha0; apply hγ; rw [hγ_div, ha0]; simp
  have hb_coe_ne : (b : L) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hb_ne
  let S_ab : Finset (FinitePlace L) :=
    T ∪ ((FinitePlace.hasFiniteMulSupport_int ha_ne).union
      (FinitePlace.hasFiniteMulSupport_int hb_ne)).toFinset
  have hcoe_fact :
      ∀ (c : 𝓞 L) (hc : c ≠ 0),
        (∀ v : FinitePlace L, v (c : L) ≠ 1 → v ∈ S_ab) →
        FractionalIdeal.spanSingleton (𝓞 L)⁰ (c : L) =
          (((∏ v ∈ S_ab,
              (primeUnitIdeal v) ^
                ((multiplicity v.maximalIdeal.asIdeal (Ideal.span {c}) : ℕ) : ℤ) :
            (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L)) := by
    intro c hc hSc
    have hspan_ne : Ideal.span {c} ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hc
    have hfact := FinitePlace.finprod_finitePlace_pow_multiplicity (K := L) hspan_ne
    have hsupp_sub :
        Function.mulSupport
            (fun v : FinitePlace L =>
              v.maximalIdeal.asIdeal ^ multiplicity v.maximalIdeal.asIdeal (Ideal.span {c})) ⊆
          (S_ab : Set (FinitePlace L)) := by
      intro v hv
      rw [Function.mem_mulSupport] at hv
      have hm_ne : multiplicity v.maximalIdeal.asIdeal (Ideal.span {c}) ≠ 0 := by
        intro hm0; apply hv; rw [hm0, pow_zero]
      refine Finset.mem_coe.mpr (hSc v ?_)
      intro hvc1
      have hmul1 := FinitePlace.apply_mul_absNorm_pow_eq_one v hc
      rw [hvc1, one_mul] at hmul1
      have hgt : 1 < Ideal.absNorm v.maximalIdeal.asIdeal :=
        NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      have hpow_gt : (1 : ℝ) < ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
          (multiplicity v.maximalIdeal.asIdeal (Ideal.span {c})) := by
        exact_mod_cast Nat.one_lt_pow hm_ne hgt
      linarith
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_sub] at hfact
    have hcoe := congrArg (fun I : Ideal (𝓞 L) => (I : FractionalIdeal (𝓞 L)⁰ L)) hfact.symm
    rw [FractionalIdeal.coeIdeal_span_singleton,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, coeIdeal_finset_prod] at hcoe
    rw [hcoe, Units.coe_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, primeUnitIdeal_coe, FractionalIdeal.coeIdeal_pow]
  have hSa : ∀ v : FinitePlace L, v (a : L) ≠ 1 → v ∈ S_ab := by
    intro v hva
    refine Finset.mem_union_right T ?_
    rw [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport]
    exact Or.inl hva
  have hSb : ∀ v : FinitePlace L, v (b : L) ≠ 1 → v ∈ S_ab := by
    intro v hvb
    refine Finset.mem_union_right T ?_
    rw [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport]
    exact Or.inr hvb
  let U_a : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    ∏ v ∈ S_ab, (primeUnitIdeal v) ^
      ((multiplicity v.maximalIdeal.asIdeal (Ideal.span {a}) : ℕ) : ℤ)
  let U_b : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    ∏ v ∈ S_ab, (primeUnitIdeal v) ^
      ((multiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) : ℕ) : ℤ)
  have hmul_b :
      FractionalIdeal.spanSingleton (𝓞 L)⁰ γ * (U_b : FractionalIdeal (𝓞 L)⁰ L) =
        (U_a : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [← hcoe_fact b hb_ne hSb, ← hcoe_fact a ha_ne hSa,
      ← map_mul, hγ_div, div_mul_cancel₀ _ hb_coe_ne]
  have hspan_Sab :
      FractionalIdeal.spanSingleton (𝓞 L)⁰ γ =
        (((U_a * U_b⁻¹ : (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L)) := by
    have h1 := congrArg (· * ((U_b⁻¹ : (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L)) hmul_b
    have hinv : (U_b : FractionalIdeal (𝓞 L)⁰ L) *
        ((U_b⁻¹ : (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L) = 1 := by
      change (((U_b * U_b⁻¹ : (FractionalIdeal (𝓞 L)⁰ L)ˣ)) : FractionalIdeal (𝓞 L)⁰ L) = 1
      rw [mul_inv_cancel, Units.val_one]
    rw [mul_assoc, hinv, mul_one] at h1
    exact h1
  have hUa_Ub :
      U_a * U_b⁻¹ =
        ∏ v ∈ S_ab, (primeUnitIdeal v) ^
          (((multiplicity v.maximalIdeal.asIdeal (Ideal.span {a}) : ℕ) : ℤ) -
            ((multiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) : ℕ) : ℤ)) := by
    dsimp only [U_a, U_b]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => (zpow_sub _ _ _).symm
  rw [hUa_Ub] at hspan_Sab
  have hord_eq :
      ∀ v ∈ S_ab,
        (((multiplicity v.maximalIdeal.asIdeal (Ideal.span {a}) : ℕ) : ℤ) -
          ((multiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) : ℕ) : ℤ)) =
          ordPlace v γ := by
    intro v hv
    have hc := congrArg (FractionalIdeal.count L v.maximalIdeal) hspan_Sab
    rw [count_prod_primeUnitIdeal_zpow] at hc
    simp only [hv, ↓reduceIte] at hc
    exact hc.symm
  have hprod_eq :
      (∏ v ∈ S_ab, (primeUnitIdeal v) ^
          (((multiplicity v.maximalIdeal.asIdeal (Ideal.span {a}) : ℕ) : ℤ) -
            ((multiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) : ℕ) : ℤ))) =
        ∏ v ∈ T, (primeUnitIdeal v) ^ (ordPlace v γ) := by
    have h1 :
        (∏ v ∈ S_ab, (primeUnitIdeal v) ^
            (((multiplicity v.maximalIdeal.asIdeal (Ideal.span {a}) : ℕ) : ℤ) -
              ((multiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) : ℕ) : ℤ))) =
          ∏ v ∈ S_ab, (primeUnitIdeal v) ^ (ordPlace v γ) :=
      Finset.prod_congr rfl fun v hv => by rw [hord_eq v hv]
    rw [h1]
    symm
    refine Finset.prod_subset Finset.subset_union_left fun v _ hvT => ?_
    have hv_not_supp : v ∉ sUnitSupport γ hγ := fun hs => hvT (hT hs)
    rw [ordPlace_eq_zero_of_notMem_sUnitSupport hγ hv_not_supp, zpow_zero]
  rw [hspan_Sab, hprod_eq]

/-- Any element `z : L` generating the unit fractional ideal `(1)` lies in `(𝓞 L)ˣ`. -/
lemma exists_ringOfIntegers_unit_of_spanSingleton_eq_one {L : Type*} [Field L] [NumberField L]
    {z : L} (hspan : FractionalIdeal.spanSingleton (𝓞 L)⁰ z = 1) :
    ∃ u : (𝓞 L)ˣ, ((u : 𝓞 L) : L) = z := by
  have h1_eq : (1 : FractionalIdeal (𝓞 L)⁰ L) = FractionalIdeal.spanSingleton (𝓞 L)⁰ (1 : L) :=
    (map_one (FractionalIdeal.spanSingleton (𝓞 L)⁰)).symm
  have hz_mem : z ∈ FractionalIdeal.spanSingleton (𝓞 L)⁰ (1 : L) := by
    rw [← h1_eq, ← hspan]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ z
  have h1_mem : (1 : L) ∈ FractionalIdeal.spanSingleton (𝓞 L)⁰ z := by
    rw [hspan, h1_eq]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ (1 : L)
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 L)⁰).mp hz_mem
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 L)⁰).mp h1_mem
  rw [Algebra.smul_def, ← NumberField.RingOfIntegers.coe_eq_algebraMap, mul_one] at ha
  rw [Algebra.smul_def, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← ha] at hb
  have hab : a * b = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    push_cast
    rw [mul_comm, hb]
  have hba : b * a = 1 := by rw [mul_comm, hab]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩


/-- Remainder-and-ideal-class signature `(ord_v γ mod N)_{v ∈ S_bad} × [∏ v, P_v^{⌊ord_v γ / N⌋}]`
of a nonzero element `γ ∈ Lˣ` (`0 < N`). -/
noncomputable def kummerRemClassSig {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (hN : 0 < N) (S_bad : Finset (FinitePlace L)) {γ : L} (hγ : γ ≠ 0) :
    (S_bad → Fin N) × ClassGroup (𝓞 L) :=
  (fun v =>
    ⟨(ordPlace v.1 γ % (N : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (ordPlace v.1 γ) (by omega : (N : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (ordPlace v.1 γ) (by omega : (0 : ℤ) < (N : ℤ))
      omega⟩,
   ClassGroup.mk L
     (∏ v ∈ sUnitSupport γ hγ, (primeUnitIdeal v) ^ (ordPlace v γ / (N : ℤ))))

/-- Chosen fiber representative `γ_p ∈ L` (`γ_p ≠ 0`) for each signature
`p : (S_bad → Fin N) × ClassGroup (𝓞 L)` (`1` if the fiber is empty). -/
noncomputable def kummerBaseRep {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (hN : 0 < N) (S_bad : Finset (FinitePlace L))
    (p : (S_bad → Fin N) × ClassGroup (𝓞 L)) : L :=
  if h : ∃ γ : L, ∃ hdiv : IsDivisibleOutside N S_bad γ,
      kummerRemClassSig N hN S_bad hdiv.1 = p then
    Classical.choose h
  else
    1

/-- Finite `Finset L` of Kummer coset representatives modulo `(Lˣ)^N` covering all `γ ∈ Lˣ`
whose finite valuations outside `S_bad` are multiples of `N`. Depends **only on `(L, N, S_bad)`**. -/
noncomputable def kummerRepFinset {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (S_bad : Finset (FinitePlace L)) : Finset L :=
  if hN : 0 < N then
    let Idx := ((S_bad → Fin N) × ClassGroup (𝓞 L)) ×
      NumberField.Units.torsion L × (Fin (NumberField.Units.rank L) → Fin N)
    let instFin : Fintype Idx := Fintype.ofFinite Idx
    (@Finset.univ Idx instFin).image fun ⟨p, ζ, e⟩ =>
      kummerBaseRep N hN S_bad p * ((ζ.1 : 𝓞 L) : L) *
        ∏ t : Fin (NumberField.Units.rank L),
          ((NumberField.Units.fundSystem L t : 𝓞 L) : L) ^ (e t : ℕ)
  else
    {1}

/-- Explicit `S`-independent Kummer splitting polynomial
`(X^N - 1) * ∏ κ ∈ kummerRepFinset N S_bad, (X^N - C κ)` over `L`. -/
noncomputable def kummerMaxPoly {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (S_bad : Finset (FinitePlace L)) : L[X] :=
  (X ^ N - 1) * ∏ κ ∈ kummerRepFinset N S_bad, (X ^ N - C κ)

/-- **Fixed `S`-Independent Kummer Extension Field `KummerMaxField N S_bad`**:
Splitting field of `kummerMaxPoly N S_bad` over `L`, depending **only on `L`, `N`, and `S_bad`**
(completely independent of the varying finite place set `S` and of any Diophantine solution). -/
abbrev KummerMaxField {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (S_bad : Finset (FinitePlace L)) : Type _ :=
  (kummerMaxPoly N S_bad).SplittingField

instance instCharZeroKummerMaxField {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (S_bad : Finset (FinitePlace L)) :
    CharZero (KummerMaxField N S_bad) :=
  charZero_of_ringHom (algebraMap L (KummerMaxField N S_bad))

instance instNumberFieldKummerMaxField {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (S_bad : Finset (FinitePlace L)) :
    NumberField (KummerMaxField N S_bad) := by
  have : IsScalarTower ℚ L (KummerMaxField N S_bad) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ (KummerMaxField N S_bad) :=
    Module.Finite.trans L (KummerMaxField N S_bad)
  exact {}

/-- Every `γ ∈ Lˣ` with `IsDivisibleOutside N S_bad γ` (`2 ≤ N`) factors as `γ = κ * β ^ N` for
some representative `κ ∈ kummerRepFinset N S_bad` and `β ∈ L`. -/
lemma exists_kummerRep_mul_pow {L : Type*} [Field L] [NumberField L]
    {N : ℕ} (hN2 : 2 ≤ N) (S_bad : Finset (FinitePlace L))
    {γ : L} (hdiv : IsDivisibleOutside N S_bad γ) :
    ∃ κ ∈ kummerRepFinset N S_bad, ∃ β : L, γ = κ * β ^ N := by
  have hN_pos : 0 < N := by omega
  let p := kummerRemClassSig N hN_pos S_bad hdiv.1
  have hex_p : ∃ γ' : L, ∃ hdiv' : IsDivisibleOutside N S_bad γ',
      kummerRemClassSig N hN_pos S_bad hdiv'.1 = p := ⟨γ, hdiv, rfl⟩
  let γ₀ : L := kummerBaseRep N hN_pos S_bad p
  have hγ₀_def : γ₀ = Classical.choose hex_p := by
    dsimp only [γ₀, kummerBaseRep]
    simp only [hex_p, ↓reduceDIte]
  obtain ⟨hdiv₀, hsig₀⟩ := Classical.choose_spec hex_p
  have hγ₀_ne : γ₀ ≠ 0 := hγ₀_def ▸ hdiv₀.1
  have hγ₀_div_out : ∀ v : FinitePlace L, v ∉ S_bad → (N : ℤ) ∣ ordPlace v γ₀ := by
    intro v hv; rw [hγ₀_def]; exact hdiv₀.2 v hv
  have hsig_eq : kummerRemClassSig N hN_pos S_bad hdiv.1 =
      kummerRemClassSig N hN_pos S_bad hγ₀_ne := by
    change p = kummerRemClassSig N hN_pos S_bad hγ₀_ne
    have hcongr : ∀ (x y : L) (hx : x ≠ 0) (hy : y ≠ 0), x = y →
        kummerRemClassSig N hN_pos S_bad hx = kummerRemClassSig N hN_pos S_bad hy := by
      rintro x _ hx hy rfl; rfl
    rw [← hsig₀, ← hcongr γ₀ _ hγ₀_ne hdiv₀.1 hγ₀_def]
  have hrem_eq : ∀ v : FinitePlace L, ordPlace v γ % (N : ℤ) = ordPlace v γ₀ % (N : ℤ) := by
    intro v
    by_cases hv : v ∈ S_bad
    · have hf := congr_fun (congrArg Prod.fst hsig_eq) ⟨v, hv⟩
      have hval := congrArg Fin.val hf
      dsimp only [kummerRemClassSig] at hval
      have h1 := Int.toNat_of_nonneg
        (Int.emod_nonneg (ordPlace v γ) (by omega : (N : ℤ) ≠ 0))
      have h2 := Int.toNat_of_nonneg
        (Int.emod_nonneg (ordPlace v γ₀) (by omega : (N : ℤ) ≠ 0))
      omega
    · rw [Int.emod_eq_zero_of_dvd (hdiv.2 v hv),
        Int.emod_eq_zero_of_dvd (hγ₀_div_out v hv)]
  let hrat_ne : γ / γ₀ ≠ 0 := div_ne_zero hdiv.1 hγ₀_ne
  let T : Finset (FinitePlace L) :=
    sUnitSupport (γ / γ₀) hrat_ne ∪ (sUnitSupport γ hdiv.1 ∪ sUnitSupport γ₀ hγ₀_ne)
  let J₁ : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    ∏ v ∈ sUnitSupport γ hdiv.1, (primeUnitIdeal v) ^ (ordPlace v γ / (N : ℤ))
  let J₀ : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    ∏ v ∈ sUnitSupport γ₀ hγ₀_ne, (primeUnitIdeal v) ^ (ordPlace v γ₀ / (N : ℤ))
  have hJ₁_T : J₁ = ∏ v ∈ T, (primeUnitIdeal v) ^ (ordPlace v γ / (N : ℤ)) := by
    refine Finset.prod_subset
      (Finset.subset_union_left.trans Finset.subset_union_right) fun v _ hv1 => ?_
    rw [ordPlace_eq_zero_of_notMem_sUnitSupport hdiv.1 hv1, Int.zero_ediv, zpow_zero]
  have hJ₀_T : J₀ = ∏ v ∈ T, (primeUnitIdeal v) ^ (ordPlace v γ₀ / (N : ℤ)) := by
    refine Finset.prod_subset
      (Finset.subset_union_right.trans Finset.subset_union_right) fun v _ hv0 => ?_
    rw [ordPlace_eq_zero_of_notMem_sUnitSupport hγ₀_ne hv0, Int.zero_ediv, zpow_zero]
  have hspan_rat :
      FractionalIdeal.spanSingleton (𝓞 L)⁰ (γ / γ₀) =
        ((((J₁ * J₀⁻¹) ^ N : (FractionalIdeal (𝓞 L)⁰ L)ˣ)) : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [spanSingleton_eq_prod_primeUnitIdeal hrat_ne Finset.subset_union_left]
    congr 1
    rw [hJ₁_T, hJ₀_T, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_sub, ← zpow_natCast, ← zpow_mul]
    congr 1
    rw [ordPlace_div v hdiv.1 hγ₀_ne]
    have he1 := (Int.ediv_mul_add_emod (ordPlace v γ) (N : ℤ)).symm
    have he0 := (Int.ediv_mul_add_emod (ordPlace v γ₀) (N : ℤ)).symm
    have hr := hrem_eq v
    linarith
  have hcl_eq : ClassGroup.mk L J₁ = ClassGroup.mk L J₀ := congrArg Prod.snd hsig_eq
  have hcl_one : ClassGroup.mk L (J₁ * J₀⁻¹) = 1 := by
    rw [map_mul, map_inv, hcl_eq, mul_inv_cancel]
  have hprinc := (ClassGroup.mk_eq_one_iff).mp hcl_one
  obtain ⟨β₀, hβ₀_sub⟩ := @Submodule.IsPrincipal.principal _ _ _ _ _ _ hprinc
  have hJ_span :
      (((J₁ * J₀⁻¹ : (FractionalIdeal (𝓞 L)⁰ L)ˣ)) : FractionalIdeal (𝓞 L)⁰ L) =
        FractionalIdeal.spanSingleton (𝓞 L)⁰ β₀ := by
    apply Subtype.coe_injective
    simp only [FractionalIdeal.val_eq_coe, hβ₀_sub, FractionalIdeal.coe_spanSingleton]
  have hβ₀_ne : β₀ ≠ 0 := by
    intro h0
    apply Units.ne_zero (J₁ * J₀⁻¹)
    rw [hJ_span, h0, map_zero]
  have hpow_span :
      ((((J₁ * J₀⁻¹) ^ N : (FractionalIdeal (𝓞 L)⁰ L)ˣ)) : FractionalIdeal (𝓞 L)⁰ L) =
        FractionalIdeal.spanSingleton (𝓞 L)⁰ (β₀ ^ N) := by
    rw [Units.val_pow_eq_pow_val, hJ_span, ← map_pow]
  have hspan_one :
      FractionalIdeal.spanSingleton (𝓞 L)⁰ ((γ / γ₀) / β₀ ^ N) = 1 := by
    let U_N : (FractionalIdeal (𝓞 L)⁰ L)ˣ := (J₁ * J₀⁻¹) ^ N
    have hmul :
        FractionalIdeal.spanSingleton (𝓞 L)⁰ ((γ / γ₀) / β₀ ^ N) *
          (U_N : FractionalIdeal (𝓞 L)⁰ L) =
          (U_N : FractionalIdeal (𝓞 L)⁰ L) := by
      change FractionalIdeal.spanSingleton (𝓞 L)⁰ ((γ / γ₀) / β₀ ^ N) *
        ((((J₁ * J₀⁻¹) ^ N : (FractionalIdeal (𝓞 L)⁰ L)ˣ)) : FractionalIdeal (𝓞 L)⁰ L) = _
      rw [hpow_span, ← map_mul,
        div_mul_cancel₀ _ (pow_ne_zero N hβ₀_ne), ← hpow_span, ← hspan_rat]
    have h1 := congrArg
      (· * ((U_N⁻¹ : (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L)) hmul
    have hinv : (U_N : FractionalIdeal (𝓞 L)⁰ L) *
        ((U_N⁻¹ : (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L) = 1 := by
      change (((U_N * U_N⁻¹ : (FractionalIdeal (𝓞 L)⁰ L)ˣ)) : FractionalIdeal (𝓞 L)⁰ L) = 1
      rw [mul_inv_cancel, Units.val_one]
    rw [mul_assoc, hinv, mul_one] at h1
    exact h1
  obtain ⟨u, hu_coe⟩ := exists_ringOfIntegers_unit_of_spanSingleton_eq_one hspan_one
  obtain ⟨⟨ζ_sub, c⟩, hu_eq⟩ := (NumberField.Units.exist_unique_eq_mul_prod L u).exists
  dsimp only at hu_eq
  let e : Fin (NumberField.Units.rank L) → Fin N :=
    fun t => ⟨(c t % (N : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (c t) (by omega : (N : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (c t) (by omega : (0 : ℤ) < (N : ℤ))
      omega⟩
  let unitToL : (𝓞 L)ˣ →* Lˣ := Units.map (algebraMap (𝓞 L) L).toMonoidHom
  have hunitToL_coe : ∀ v : (𝓞 L)ˣ, ((unitToL v : Lˣ) : L) = ((v : 𝓞 L) : L) :=
    fun _ => (NumberField.RingOfIntegers.coe_eq_algebraMap _).symm
  have hu_L :
      ((u : 𝓞 L) : L) =
        ((ζ_sub.1 : 𝓞 L) : L) *
          ∏ t : Fin (NumberField.Units.rank L),
            ((NumberField.Units.fundSystem L t : 𝓞 L) : L) ^ (c t) := by
    rw [← hunitToL_coe u, hu_eq, map_mul, Units.val_mul, hunitToL_coe, map_prod, Units.coe_prod]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val, hunitToL_coe]
  let κ : L :=
    γ₀ * ((ζ_sub.1 : 𝓞 L) : L) *
      ∏ t : Fin (NumberField.Units.rank L),
        ((NumberField.Units.fundSystem L t : 𝓞 L) : L) ^ (e t : ℕ)
  let β : L :=
    β₀ * ∏ t : Fin (NumberField.Units.rank L),
      ((NumberField.Units.fundSystem L t : 𝓞 L) : L) ^ (c t / (N : ℤ))
  have hκ_mem : κ ∈ kummerRepFinset N S_bad := by
    unfold kummerRepFinset
    simp only [hN_pos, ↓reduceDIte]
    let Idx := ((S_bad → Fin N) × ClassGroup (𝓞 L)) ×
      NumberField.Units.torsion L × (Fin (NumberField.Units.rank L) → Fin N)
    let instFin : Fintype Idx := Fintype.ofFinite Idx
    exact Finset.mem_image.mpr ⟨⟨p, ζ_sub, e⟩, @Finset.mem_univ Idx instFin _, rfl⟩
  refine ⟨κ, hκ_mem, β, ?_⟩
  have hfund_split :
      (∏ t : Fin (NumberField.Units.rank L),
          ((NumberField.Units.fundSystem L t : 𝓞 L) : L) ^ (c t)) =
        (∏ t : Fin (NumberField.Units.rank L),
          ((NumberField.Units.fundSystem L t : 𝓞 L) : L) ^ (e t : ℕ)) *
        (∏ t : Fin (NumberField.Units.rank L),
          ((NumberField.Units.fundSystem L t : 𝓞 L) : L) ^ (c t / (N : ℤ))) ^ N := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hf_ne : ((NumberField.Units.fundSystem L t : 𝓞 L) : L) ≠ 0 :=
      NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero _)
    rw [← zpow_natCast ((NumberField.Units.fundSystem L t : 𝓞 L) : L) (e t : ℕ),
      ← zpow_natCast _ N, ← zpow_mul, ← zpow_add₀ hf_ne]
    congr 1
    dsimp only [e]
    have hto := Int.toNat_of_nonneg (Int.emod_nonneg (c t) (by omega : (N : ℤ) ≠ 0))
    have hed := (Int.ediv_mul_add_emod (c t) (N : ℤ)).symm
    linarith
  have hγ_from_u : γ = γ₀ * ((u : 𝓞 L) : L) * β₀ ^ N := by
    have h1 : (γ / γ₀) / β₀ ^ N = ((u : 𝓞 L) : L) := hu_coe.symm
    rw [div_eq_iff (pow_ne_zero N hβ₀_ne), div_eq_iff hγ₀_ne] at h1
    rw [h1]; ring
  rw [hγ_from_u, hu_L, hfund_split]
  dsimp only [κ, β]
  rw [mul_pow]
  ring

/-- `X ^ N - 1` is monic and separable over any characteristic-zero field (`1 ≤ N`). -/
lemma X_pow_sub_one_monic_and_separable {M : Type*} [Field M] [CharZero M]
    {N : ℕ} (hN1 : 1 ≤ N) :
    (X ^ N - 1 : M[X]).Monic ∧ (X ^ N - 1 : M[X]).Separable := by
  have hmon : (X ^ N - 1 : M[X]).Monic :=
    Polynomial.monic_X_pow_sub_C (1 : M) (by omega : N ≠ 0)
  refine ⟨hmon, ?_⟩
  change IsCoprime (X ^ N - 1 : M[X]) (X ^ N - 1 : M[X]).derivative
  have hderiv : (X ^ N - 1 : M[X]).derivative = C (N : M) * X ^ (N - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero]
  rw [hderiv]
  have hN_ne : (N : M) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨(-1 : M[X]), C ((N : M)⁻¹) * X, ?_⟩
  have hpow : (X : M[X]) * X ^ (N - 1) = X ^ N := by
    conv_rhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
  calc
    (-1 : M[X]) * (X ^ N - 1) + (C ((N : M)⁻¹) * X) * (C (N : M) * X ^ (N - 1))
      = 1 - X ^ N + (C ((N : M)⁻¹) * C (N : M)) * (X * X ^ (N - 1)) := by ring
    _ = 1 - X ^ N + 1 * X ^ N := by
        rw [← C_mul, inv_mul_cancel₀ hN_ne, C_1, hpow]
    _ = 1 := by ring

/-- **Fixed-Kummer `N`-th Root Extraction Theorem**:
In the fixed number field `M = KummerMaxField N S_bad` (`2 ≤ N`),
1. `(X ^ N - 1 : M[X])` splits into `N` distinct `N`-th roots of unity `U_N : Finset M`
   (`1 ∈ U_N`, `U_N.card = N`, `∀ ζ ∈ U_N, ζ ^ N = 1`, and
   `∀ η : M, η ^ N - 1 = ∏ ζ ∈ U_N, (η - ζ)`).
2. Every `γ ∈ L` with `IsDivisibleOutside N S_bad γ` admits an `N`-th root `η ∈ M`
   satisfying `η ^ N = algebraMap L M γ`. -/
theorem kummerMaxField_roots_and_nth_root {L : Type*} [Field L] [NumberField L]
    {N : ℕ} (hN2 : 2 ≤ N) (S_bad : Finset (FinitePlace L)) :
    let M := KummerMaxField N S_bad
    let U_N : Finset M := (X ^ N - 1 : M[X]).roots.toFinset
    U_N.card = N ∧
    (1 : M) ∈ U_N ∧
    (∀ ζ ∈ U_N, ζ ^ N = 1) ∧
    (∀ η : M, η ^ N - 1 = ∏ ζ ∈ U_N, (η - ζ)) ∧
    (∀ γ : L, IsDivisibleOutside N S_bad γ →
      ∃ η : M, η ^ N = algebraMap L M γ) := by
  intro M U_N
  let φ : L →+* M := algebraMap L M
  let P_M : M[X] := (kummerMaxPoly N S_bad).map φ
  have hsp_P : P_M.Splits := Polynomial.SplittingField.splits (kummerMaxPoly N S_bad)
  have hPM_eq :
      P_M = (X ^ N - 1 : M[X]) *
        ∏ κ ∈ kummerRepFinset N S_bad, (X ^ N - C (φ κ)) := by
    dsimp only [P_M, kummerMaxPoly]
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_prod]
    congr 1
    refine Finset.prod_congr rfl fun κ _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hmon_1_sep := X_pow_sub_one_monic_and_separable (M := M) (N := N) (by omega)
  have hPM_monic : P_M.Monic := by
    rw [hPM_eq]
    exact hmon_1_sep.1.mul (Polynomial.monic_prod_of_monic _ _ fun κ _ =>
      Polynomial.monic_X_pow_sub_C (φ κ) (by omega))
  have hPM_ne : P_M ≠ 0 := hPM_monic.ne_zero
  have hsp_1 : (X ^ N - 1 : M[X]).Splits :=
    hsp_P.of_dvd hPM_ne ⟨∏ κ ∈ kummerRepFinset N S_bad, (X ^ N - C (φ κ)), hPM_eq⟩
  have hnodup_1 : (X ^ N - 1 : M[X]).roots.Nodup := Polynomial.nodup_roots hmon_1_sep.2
  have hdeg_1 : (X ^ N - 1 : M[X]).natDegree = N :=
    Polynomial.natDegree_X_pow_sub_C (n := N) (r := (1 : M))
  have hcard_U : U_N.card = N := by
    dsimp only [U_N]
    rw [multiset_toFinset_card_of_nodup hnodup_1, ← hsp_1.natDegree_eq_card_roots, hdeg_1]
  have h1_mem : (1 : M) ∈ U_N := by
    dsimp only [U_N]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmon_1_sep.1.ne_zero]
    simp
  have hpow_U : ∀ ζ ∈ U_N, ζ ^ N = 1 := by
    intro ζ hζ
    dsimp only [U_N] at hζ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmon_1_sep.1.ne_zero] at hζ
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero] at hζ
    exact hζ
  have heval_U : ∀ η : M, η ^ N - 1 = ∏ ζ ∈ U_N, (η - ζ) := by
    intro η
    have h := hsp_1.eval_eq_prod_roots_of_monic hmon_1_sep.1 η
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at h
    rw [h, multiset_map_prod_eq_finset_prod hnodup_1]
  refine ⟨hcard_U, h1_mem, hpow_U, heval_U, fun γ hdiv => ?_⟩
  obtain ⟨κ, hκ, β, rfl⟩ := exists_kummerRep_mul_pow hN2 S_bad hdiv
  have hdvd_κ : (X ^ N - C (φ κ) : M[X]) ∣ P_M := by
    rw [hPM_eq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hκ) _
  have hsp_κ : (X ^ N - C (φ κ) : M[X]).Splits := hsp_P.of_dvd hPM_ne hdvd_κ
  have hdeg_κ : (X ^ N - C (φ κ) : M[X]).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < N)]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨ρ, hρ⟩ := hsp_κ.exists_eval_eq_zero hdeg_κ
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hρ
  refine ⟨ρ * φ β, ?_⟩
  rw [mul_pow, hρ, map_mul, map_pow]

attribute [irreducible] kummerMaxPoly

/-- Existential packaging of the `S`-independent fixed Kummer extension theorem. -/
theorem exists_fixed_kummer_extension_of_divisible_valuations.{u}
    {L : Type u} [Field L] [NumberField L]
    {N : ℕ} (hN2 : 2 ≤ N) (S_bad : Finset (FinitePlace L)) :
    ∃ (M : Type u) (_ : Field M) (_ : NumberField M) (_ : Algebra L M),
      ∀ γ : L, IsDivisibleOutside N S_bad γ →
        ∃ η : M, η ^ N = algebraMap L M γ := by
  let M := KummerMaxField N S_bad
  let instF : Field M := inferInstance
  let instNF : @NumberField M instF := inferInstance
  let φ : @RingHom L M _ instF.toNonAssocSemiring :=
    { toFun := fun x => algebraMap L M x
      map_one' := map_one (algebraMap L M)
      map_mul' := map_mul (algebraMap L M)
      map_zero' := map_zero (algebraMap L M)
      map_add' := map_add (algebraMap L M) }
  exact ⟨M, instF, instNF, @RingHom.toAlgebra L M _ instF.toCommSemiring φ,
    (kummerMaxField_roots_and_nth_root hN2 S_bad).2.2.2.2⟩


/-! ## Section 2: Ultrametric Valuation Divisibility & Superelliptic Siegel Sub-Exponential Bound -/

lemma finitePlace_sub_eq_left_of_gt {M : Type*} [Field M] [NumberField M]
    (𝔲 : FinitePlace M) {a b : M} (hgt : 𝔲 b < 𝔲 a) :
    𝔲 (a - b) = 𝔲 a := by
  have h1 : 𝔲 (a - b) ≤ 𝔲 a := by
    have h := FinitePlace.add_le 𝔲 a (-b)
    rw [← sub_eq_add_neg, map_neg_eq_map] at h
    exact h.trans (max_eq_left hgt.le).le
  have h2 : 𝔲 a ≤ 𝔲 (a - b) := by
    have h := FinitePlace.add_le 𝔲 (a - b) b
    rw [sub_add_cancel] at h
    rcases le_max_iff.mp h with hab | hb
    · exact hab
    · linarith
  exact le_antisymm h1 h2

lemma finitePlace_sub_eq_right_of_lt {M : Type*} [Field M] [NumberField M]
    (𝔲 : FinitePlace M) {a b : M} (hlt : 𝔲 a < 𝔲 b) :
    𝔲 (a - b) = 𝔲 b := by
  rw [← map_neg_eq_map, neg_sub]
  exact finitePlace_sub_eq_left_of_gt 𝔲 hlt

lemma real_prod_le_pow_card {ι : Type*} (A : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ r) :
    (∏ i ∈ A, f i) ≤ r ^ A.card := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a B ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    have ha_b := hf a (Finset.mem_cons_self a B)
    have hB_nn : 0 ≤ ∏ j ∈ B, f j :=
      Finset.prod_nonneg fun j hj => (hf j (Finset.mem_cons_of_mem hj)).1
    exact mul_le_mul ha_b.2 (ih fun j hj => hf j (Finset.mem_cons_of_mem hj)) hB_nn hr

lemma real_eq_of_prod_eq_pow_card {ι : Type*} (A : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ r)
    (hprod : (∏ i ∈ A, f i) = r ^ A.card) :
    ∀ i ∈ A, f i = r := by
  intro i₀ hi₀
  by_contra hne
  have hlt : f i₀ < r := lt_of_le_of_ne (hf i₀ hi₀).2 hne
  have hsplit := (Finset.mul_prod_erase A f hi₀).symm
  rw [hprod] at hsplit
  have hrest_le : (∏ j ∈ A.erase i₀, f j) ≤ r ^ (A.erase i₀).card :=
    real_prod_le_pow_card (A.erase i₀) f hr.le fun j hj => hf j (Finset.mem_of_mem_erase hj)
  have hrest_pos : 0 < ∏ j ∈ A.erase i₀, f j := by
    have hrest_nn : 0 ≤ ∏ j ∈ A.erase i₀, f j :=
      Finset.prod_nonneg fun j hj => (hf j (Finset.mem_of_mem_erase hj)).1
    rcases eq_or_lt_of_le hrest_nn with h0 | hpos
    · rw [← h0, mul_zero] at hsplit
      exact False.elim ((pow_pos hr A.card).ne' hsplit)
    · exact hpos
  have hcard_eq : A.card = (A.erase i₀).card + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i₀, hi₀⟩)).symm.trans
      (by rw [Finset.card_erase_of_mem hi₀])
  have hmul_lt : f i₀ * (∏ j ∈ A.erase i₀, f j) < r ^ A.card := by
    calc
      f i₀ * (∏ j ∈ A.erase i₀, f j)
        < r * (∏ j ∈ A.erase i₀, f j) := mul_lt_mul_of_pos_right hlt hrest_pos
      _ ≤ r * r ^ (A.erase i₀).card := mul_le_mul_of_nonneg_left hrest_le hr.le
      _ = r ^ A.card := by rw [hcard_eq, pow_succ']
  linarith

/-- Fixed bad-place set of a split polynomial `f_L : L[X]`: union of `polyCoeffBadPlaces f_L` and
the unit supports of all nonzero root differences `α - β` (`α, β ∈ f_L.roots.toFinset`). -/
noncomputable def splitPolyBadPlaces {L : Type*} [Field L] [NumberField L]
    (f_L : L[X]) : Finset (FinitePlace L) :=
  let R := f_L.roots.toFinset
  polyCoeffBadPlaces f_L ∪
    (R.biUnion fun α => (R.erase α).biUnion fun β =>
      if h : α - β = 0 then ∅ else sUnitSupport (α - β) h)

lemma isSUnit_leadingCoeff_splitPolyBadPlaces {L : Type*} [Field L] [NumberField L]
    {f_L : L[X]} (hf0 : f_L ≠ 0) :
    IsSUnit (splitPolyBadPlaces f_L) f_L.leadingCoeff :=
  (isSUnit_leadingCoeff_polyCoeffBadPlaces hf0).mono Finset.subset_union_left

lemma isSIntegral_root_splitPolyBadPlaces {L : Type*} [Field L] [NumberField L]
    {f_L : L[X]} (hm : 1 ≤ f_L.natDegree) {α : L} (hα : α ∈ f_L.roots.toFinset) :
    IsSIntegral (splitPolyBadPlaces f_L) α := by
  have hf0 : f_L ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hm; omega
  have hroot : f_L.eval α = 0 :=
    (Polynomial.mem_roots hf0).mp (Multiset.mem_toFinset.mp hα)
  exact isSIntegral_root_of_leadingCoeff_unit hm
    (isSUnit_leadingCoeff_splitPolyBadPlaces hf0)
    (fun i _ => (isSIntegral_coeff_polyCoeffBadPlaces f_L i).mono Finset.subset_union_left)
    hroot

lemma isSUnit_root_diff_splitPolyBadPlaces {L : Type*} [Field L] [NumberField L]
    {f_L : L[X]} {α β : L}
    (hα : α ∈ f_L.roots.toFinset) (hβ : β ∈ f_L.roots.toFinset) (hne : α ≠ β) :
    IsSUnit (splitPolyBadPlaces f_L) (α - β) := by
  have hsub_ne : α - β ≠ 0 := sub_ne_zero.mpr hne
  refine (isSUnit_sUnitSupport hsub_ne).mono fun v hv => ?_
  unfold splitPolyBadPlaces
  refine Finset.mem_union_right _ ?_
  refine Finset.mem_biUnion.mpr ⟨α, hα, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨β, Finset.mem_erase.mpr ⟨hne.symm, hβ⟩, ?_⟩
  simp only [hsub_ne, ↓reduceDIte]
  exact hv

/-- **Universal Root-Ratio `N`-Divisibility on `y_L ^ N = f_L.eval x_L ≠ 0`**:
For **every** `N ≥ 1`, every separable splitting polynomial `f_L : L[X]` (`1 ≤ f_L.natDegree`),
every `(x_L, y_L) ∈ L × L` with `y_L ≠ 0` and `y_L ^ N = f_L.eval x_L`, and every pair of roots
`α, β ∈ f_L.roots.toFinset`:
1. `x_L - α ≠ 0` and `x_L - β ≠ 0`;
2. `IsDivisibleOutside N (splitPolyBadPlaces f_L) ((x_L - α) / (x_L - β))` holds at **all**
   finite places `v ∉ splitPolyBadPlaces f_L` (both when `v x_L ≤ 1` and when `1 < v x_L`!). -/
lemma isDivisibleOutside_root_ratio_of_pow_eq_eval {L : Type*} [Field L] [NumberField L]
    {N : ℕ} (_hN1 : 1 ≤ N) {f_L : L[X]} (hm : 1 ≤ f_L.natDegree)
    (hsep : f_L.Separable) (hsp : f_L.Splits)
    {x_L y_L : L} (hy0 : y_L ≠ 0) (heq : y_L ^ N = f_L.eval x_L)
    {α β : L} (hα : α ∈ f_L.roots.toFinset) (hβ : β ∈ f_L.roots.toFinset) :
    x_L - α ≠ 0 ∧ x_L - β ≠ 0 ∧
      IsDivisibleOutside N (splitPolyBadPlaces f_L) ((x_L - α) / (x_L - β)) := by
  have hf0 : f_L ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hm; omega
  have hnodup : f_L.roots.Nodup := Polynomial.nodup_roots hsep
  let R : Finset L := f_L.roots.toFinset
  have heval : f_L.eval x_L = f_L.leadingCoeff * ∏ γ ∈ R, (x_L - γ) := by
    rw [hsp.eval_eq_prod_roots x_L, multiset_map_prod_eq_finset_prod hnodup]
  have hne_all : ∀ γ ∈ R, x_L - γ ≠ 0 := by
    intro γ hγ h0
    apply pow_ne_zero N hy0
    rw [heq, heval, Finset.prod_eq_zero hγ h0, mul_zero]
  have hxa : x_L - α ≠ 0 := hne_all α hα
  have hxb : x_L - β ≠ 0 := hne_all β hβ
  refine ⟨hxa, hxb, ⟨div_ne_zero hxa hxb, fun v hv => ?_⟩⟩
  have hlc_v : v f_L.leadingCoeff = 1 :=
    (isSUnit_leadingCoeff_splitPolyBadPlaces hf0).2 v hv
  have hroot_v : ∀ γ ∈ R, v γ ≤ 1 :=
    fun γ hγ => isSIntegral_root_splitPolyBadPlaces hm hγ v hv
  have hdiff_v : ∀ γ ∈ R, ∀ δ ∈ R, γ ≠ δ → v (γ - δ) = 1 :=
    fun γ hγ δ hδ hne => (isSUnit_root_diff_splitPolyBadPlaces hγ hδ hne).2 v hv
  by_cases hvx : 1 < v x_L
  · -- At poles `1 < v x_L`: `v (x_L - γ) = v x_L` for all `γ ∈ R`, so ratio has `v = 1`!
    have hv_eq_x : ∀ γ ∈ R, v (x_L - γ) = v x_L := fun γ hγ =>
      finitePlace_sub_eq_left_of_gt v ((hroot_v γ hγ).trans_lt hvx)
    have hrat_v1 : v ((x_L - α) / (x_L - β)) = 1 := by
      rw [map_div₀, hv_eq_x α hα, hv_eq_x β hβ, div_self (zero_lt_one.trans hvx).ne']
    have hnot : v ∉ sUnitSupport ((x_L - α) / (x_L - β)) (div_ne_zero hxa hxb) := by
      rw [mem_sUnitSupport_iff]; exact not_not.mpr hrat_v1
    rw [ordPlace_eq_zero_of_notMem_sUnitSupport (div_ne_zero hxa hxb) hnot]
    exact dvd_zero (N : ℤ)
  · push Not at hvx
    -- When `v x_L ≤ 1`: `(N : ℤ) ∣ ordPlace v (x_L - γ)` for EVERY `γ ∈ R`!
    have hdvd_each : ∀ γ ∈ R, (N : ℤ) ∣ ordPlace v (x_L - γ) := by
      intro γ hγ
      have hle1_all : ∀ δ ∈ R, v (x_L - δ) ≤ 1 := by
        intro δ hδ
        have h := FinitePlace.add_le v x_L (-δ)
        rw [← sub_eq_add_neg, map_neg_eq_map] at h
        exact h.trans (max_le hvx (hroot_v δ hδ))
      have hγ_le1 : v (x_L - γ) ≤ 1 := hle1_all γ hγ
      rcases eq_or_lt_of_le hγ_le1 with hγ_eq1 | hγ_lt1
      · have hnot : v ∉ sUnitSupport (x_L - γ) (hne_all γ hγ) := by
          rw [mem_sUnitSupport_iff]; exact not_not.mpr hγ_eq1
        rw [ordPlace_eq_zero_of_notMem_sUnitSupport (hne_all γ hγ) hnot]
        exact dvd_zero (N : ℤ)
      · have hother_eq1 : ∀ δ ∈ R.erase γ, v (x_L - δ) = 1 := by
          intro δ hδ_er
          have hδ_ne : δ ≠ γ := (Finset.mem_erase.mp hδ_er).1
          have hδ_R : δ ∈ R := (Finset.mem_erase.mp hδ_er).2
          have h1 : x_L - δ = (x_L - γ) - (δ - γ) := by ring
          rw [h1, finitePlace_sub_eq_right_of_lt v (by rw [hdiff_v δ hδ_R γ hγ hδ_ne]; exact hγ_lt1)]
          exact hdiff_v δ hδ_R γ hγ hδ_ne
        have hvy_pow : v (y_L ^ N) = v (x_L - γ) := by
          rw [heq, heval, map_mul, hlc_v, one_mul, map_prod,
            ← Finset.mul_prod_erase R (fun δ => v (x_L - δ)) hγ]
          have hprod1 : (∏ δ ∈ R.erase γ, v (x_L - δ)) = 1 :=
            Finset.prod_eq_one fun δ hδ => hother_eq1 δ hδ
          rw [hprod1, mul_one]
        have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v (pow_ne_zero N hy0),
          finitePlace_eq_absNorm_zpow_neg_ordPlace v (hne_all γ hγ)] at hvy_pow
        have hord_eq : ordPlace v (x_L - γ) = ordPlace v (y_L ^ N) := by
          have hinj := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp hvy_pow
          omega
        rw [hord_eq, ordPlace_pow v hy0 N]
        exact dvd_mul_right (N : ℤ) (ordPlace v y_L)
    rw [ordPlace_div v hxa hxb]
    exact dvd_sub (hdvd_each α hα) (hdvd_each β hβ)

/-- **Cubic Factor `2`-Divisibility on `y_L ^ 2 = f_L.eval x_L ≠ 0` (`f_L.natDegree = 3`)**:
When `f_L` is a separable splitting cubic, `(2 : ℤ) ∣ ordPlace v (x_L - α)` holds for every root
`α ∈ f_L.roots.toFinset` and **every** `v ∉ splitPolyBadPlaces f_L` (at poles `1 < v x_L`,
`2 * ordPlace v y_L = 3 * ordPlace v (x_L - α)` forces
`ordPlace v (x_L - α) = 2 * (ordPlace v y_L - ordPlace v (x_L - α))`). -/
lemma isDivisibleOutside_cubic_factor_of_sq_eq_eval {L : Type*} [Field L] [NumberField L]
    {f_L : L[X]} (hdeg3 : f_L.natDegree = 3)
    (hsep : f_L.Separable) (hsp : f_L.Splits)
    {x_L y_L : L} (hy0 : y_L ≠ 0) (heq : y_L ^ 2 = f_L.eval x_L)
    {α : L} (hα : α ∈ f_L.roots.toFinset) :
    x_L - α ≠ 0 ∧ IsDivisibleOutside 2 (splitPolyBadPlaces f_L) (x_L - α) := by
  have hm : 1 ≤ f_L.natDegree := by omega
  have hf0 : f_L ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg3; omega
  have hnodup : f_L.roots.Nodup := Polynomial.nodup_roots hsep
  let R : Finset L := f_L.roots.toFinset
  have hcard_R : R.card = 3 := by
    dsimp only [R]
    rw [multiset_toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg3]
  have heval : f_L.eval x_L = f_L.leadingCoeff * ∏ γ ∈ R, (x_L - γ) := by
    rw [hsp.eval_eq_prod_roots x_L, multiset_map_prod_eq_finset_prod hnodup]
  obtain ⟨hxa, _, _⟩ :=
    isDivisibleOutside_root_ratio_of_pow_eq_eval (by omega : 1 ≤ 2) hm hsep hsp hy0 heq hα hα
  refine ⟨hxa, ⟨hxa, fun v hv => ?_⟩⟩
  have hlc_v : v f_L.leadingCoeff = 1 :=
    (isSUnit_leadingCoeff_splitPolyBadPlaces hf0).2 v hv
  have hroot_v : ∀ γ ∈ R, v γ ≤ 1 :=
    fun γ hγ => isSIntegral_root_splitPolyBadPlaces hm hγ v hv
  have hdiff_v : ∀ γ ∈ R, ∀ δ ∈ R, γ ≠ δ → v (γ - δ) = 1 :=
    fun γ hγ δ hδ hne => (isSUnit_root_diff_splitPolyBadPlaces hγ hδ hne).2 v hv
  by_cases hvx : 1 < v x_L
  · have hv_eq_x : ∀ γ ∈ R, v (x_L - γ) = v x_L := fun γ hγ =>
      finitePlace_sub_eq_left_of_gt v ((hroot_v γ hγ).trans_lt hvx)
    have hvy_sq : v (y_L ^ 2) = (v (x_L - α)) ^ 3 := by
      rw [heq, heval, map_mul, hlc_v, one_mul, map_prod]
      have hconst : (∏ γ ∈ R, v (x_L - γ)) = ∏ _γ ∈ R, v (x_L - α) :=
        Finset.prod_congr rfl fun γ hγ => by rw [hv_eq_x γ hγ, hv_eq_x α hα]
      rw [hconst, Finset.prod_const, hcard_R]
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hxa_pow : (v (x_L - α)) ^ 3 = v ((x_L - α) ^ 3) := (map_pow v _ 3).symm
    rw [hxa_pow, finitePlace_eq_absNorm_zpow_neg_ordPlace v (pow_ne_zero 2 hy0),
      finitePlace_eq_absNorm_zpow_neg_ordPlace v (pow_ne_zero 3 hxa)] at hvy_sq
    have hord_23 : 2 * ordPlace v y_L = 3 * ordPlace v (x_L - α) := by
      have hinj := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp hvy_sq
      have hp2 := ordPlace_pow v hy0 2
      have hp3 := ordPlace_pow v hxa 3
      omega
    refine ⟨ordPlace v y_L - ordPlace v (x_L - α), ?_⟩
    omega
  · push Not at hvx
    have hα_le1 : v (x_L - α) ≤ 1 := by
      have h := FinitePlace.add_le v x_L (-α)
      rw [← sub_eq_add_neg, map_neg_eq_map] at h
      exact h.trans (max_le hvx (hroot_v α hα))
    rcases eq_or_lt_of_le hα_le1 with hα_eq1 | hα_lt1
    · have hnot : v ∉ sUnitSupport (x_L - α) hxa := by
        rw [mem_sUnitSupport_iff]; exact not_not.mpr hα_eq1
      rw [ordPlace_eq_zero_of_notMem_sUnitSupport hxa hnot]
      exact dvd_zero 2
    · have hother_eq1 : ∀ δ ∈ R.erase α, v (x_L - δ) = 1 := by
        intro δ hδ_er
        have hδ_ne : δ ≠ α := (Finset.mem_erase.mp hδ_er).1
        have hδ_R : δ ∈ R := (Finset.mem_erase.mp hδ_er).2
        have h1 : x_L - δ = (x_L - α) - (δ - α) := by ring
        rw [h1, finitePlace_sub_eq_right_of_lt v (by rw [hdiff_v δ hδ_R α hα hδ_ne]; exact hα_lt1)]
        exact hdiff_v δ hδ_R α hα hδ_ne
      have hvy_pow : v (y_L ^ 2) = v (x_L - α) := by
        rw [heq, heval, map_mul, hlc_v, one_mul, map_prod,
          ← Finset.mul_prod_erase R (fun δ => v (x_L - δ)) hα]
        rw [Finset.prod_eq_one (fun δ hδ => hother_eq1 δ hδ), mul_one]
      have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v (pow_ne_zero 2 hy0),
        finitePlace_eq_absNorm_zpow_neg_ordPlace v hxa] at hvy_pow
      have hord_eq : ordPlace v (x_L - α) = ordPlace v (y_L ^ 2) := by
        have hinj := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp hvy_pow
        omega
      rw [hord_eq, ordPlace_pow v hy0 2]
      exact dvd_mul_right (2 : ℤ) (ordPlace v y_L)

/-- Explicit linear bound on `absoluteLogHeight (P.eval x)` in terms of `absoluteLogHeight x`. -/
lemma absoluteLogHeight_poly_eval_le {K : Type*} [Field K] [NumberField K] (P : K[X]) :
    let C_P := Real.log ((P.natDegree + 1 : ℕ) : ℝ) +
      ∑ i ∈ Finset.range (P.natDegree + 1), absoluteLogHeight (P.coeff i)
    0 ≤ C_P ∧
    ∀ x : K,
      absoluteLogHeight (P.eval x) ≤
        C_P + ((P.natDegree + 1 : ℕ) : ℝ) ^ 2 * absoluteLogHeight x := by
  intro C_P
  have hlog_nn : 0 ≤ Real.log ((P.natDegree + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.succ_pos P.natDegree))
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), absoluteLogHeight (P.coeff i) :=
    Finset.sum_nonneg fun i _ => absoluteLogHeight_nonneg _
  refine ⟨add_nonneg hlog_nn hsum_nn, fun x => ?_⟩
  rw [P.eval_eq_sum_range x]
  have h1 := absoluteLogHeight_finset_sum_le (Finset.range (P.natDegree + 1))
    (fun i => P.coeff i * x ^ i)
  rw [Finset.card_range] at h1
  have hpt :
      ∀ i ∈ Finset.range (P.natDegree + 1),
        absoluteLogHeight (P.coeff i * x ^ i) ≤
          absoluteLogHeight (P.coeff i) + ((P.natDegree + 1 : ℕ) : ℝ) * absoluteLogHeight x := by
    intro i hi
    have hi_le : (i : ℝ) ≤ ((P.natDegree + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
    have hm := absoluteLogHeight_mul_le (P.coeff i) (x ^ i)
    rw [absoluteLogHeight_pow] at hm
    have hx_nn := absoluteLogHeight_nonneg x
    nlinarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  dsimp only [C_P]
  linarith

/-- **Superelliptic Curve Sub-Exponential Siegel Height Theorem (`y^N = f(x)`, `N ≥ 3`,
`2 ≤ f.natDegree`)**:
For every algebraic number field `K`, every exponent `N ≥ 3`, and every separable polynomial
`f : K[X]` with `2 ≤ f.natDegree`, there exist positive constants `C₀, C₁ > 0` (depending only
on `K`, `N`, and `f`, completely independent of `S`, `x`, and `y`) such that for every finite set
`S : Finset (FinitePlace K)` and every `S`-integral solution `(x, y) ∈ K × K` to `y ^ N = f.eval x`
(with `IsSIntegral S x` — note `IsSIntegral S y` is not even needed on `y^N = f(x)`!),
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`.

Exponentially improves the dependence on `siegelLogConductor S` in Baker–Coates (1970),
Bugeaud (1997/1998), and Bérczes–Bugeaud–Győry–Sha (2024). -/
theorem superelliptic_siegel_subexponential
    {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hN3 : 3 ≤ N)
    (f : K[X]) (hsep : f.Separable) (hdeg2 : 2 ≤ f.natDegree) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        y ^ N = f.eval x →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  let L := f.SplittingField
  have : CharZero L := charZero_of_ringHom (algebraMap K L)
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := {}
  let φ_L : K →+* L := algebraMap K L
  let f_L : L[X] := f.map φ_L
  have hdeg_L : f_L.natDegree = f.natDegree := f.natDegree_map_eq_of_injective φ_L.injective
  have hfL0 : f_L ≠ 0 := by
    intro h; have := congrArg Polynomial.natDegree h
    rw [hdeg_L, Polynomial.natDegree_zero] at this; omega
  have hsp_L : f_L.Splits := Polynomial.SplittingField.splits f
  have hsep_L : f_L.Separable := hsep.map
  have hnodup_L : f_L.roots.Nodup := Polynomial.nodup_roots hsep_L
  let R : Finset L := f_L.roots.toFinset
  have hcard_R : R.card = f.natDegree := by
    rw [multiset_toFinset_card_of_nodup hnodup_L, ← hsp_L.natDegree_eq_card_roots, hdeg_L]
  obtain ⟨T₂, hT₂R, hT₂_card⟩ :=
    Finset.le_card_iff_exists_subset_card.mp (show 2 ≤ R.card by omega)
  obtain ⟨α₁, α₂, hα12, hT₂_eq⟩ := Finset.card_eq_two.mp hT₂_card
  have hα₁_R : α₁ ∈ R := hT₂R (by rw [hT₂_eq]; simp)
  have hα₂_R : α₂ ∈ R := hT₂R (by rw [hT₂_eq]; simp)
  let S_bad : Finset (FinitePlace L) := splitPolyBadPlaces f_L
  let M := KummerMaxField N S_bad
  let φ_M : L →+* M := algebraMap L M
  obtain ⟨hU_card, h1_U, hU_pow, hU_prod, hkum_root⟩ :=
    kummerMaxField_roots_and_nth_root (by omega : 2 ≤ N) S_bad
  let U_N : Finset M := (X ^ N - 1 : M[X]).roots.toFinset
  have hU_er_card : 2 ≤ (U_N.erase 1).card := by
    rw [Finset.card_erase_of_mem h1_U, hU_card]; omega
  obtain ⟨V₂, hV₂U, hV₂_card⟩ := Finset.le_card_iff_exists_subset_card.mp hU_er_card
  obtain ⟨ζ₁, ζ₂, hζ12, hV₂_eq⟩ := Finset.card_eq_two.mp hV₂_card
  have hζ₁_er : ζ₁ ∈ U_N.erase 1 := hV₂U (by rw [hV₂_eq]; simp)
  have hζ₂_er : ζ₂ ∈ U_N.erase 1 := hV₂U (by rw [hV₂_eq]; simp)
  have hζ₁_ne1 : ζ₁ ≠ 1 := (Finset.mem_erase.mp hζ₁_er).1
  have hζ₂_ne1 : ζ₂ ≠ 1 := (Finset.mem_erase.mp hζ₂_er).1
  have hζ₁_U : ζ₁ ∈ U_N := (Finset.mem_erase.mp hζ₁_er).2
  have hζ₂_U : ζ₂ ∈ U_N := (Finset.mem_erase.mp hζ₂_er).2
  have hd_ζ12 : ζ₁ - ζ₂ ≠ 0 := sub_ne_zero.mpr hζ12
  have hd_ζ1_1 : ζ₁ - 1 ≠ 0 := sub_ne_zero.mpr hζ₁_ne1
  have hd_1_ζ1 : 1 - ζ₁ ≠ 0 := sub_ne_zero.mpr hζ₁_ne1.symm
  have hd_1_ζ2 : 1 - ζ₂ ≠ 0 := sub_ne_zero.mpr hζ₂_ne1.symm
  let S_unity : Finset (FinitePlace M) :=
    sUnitSupport (ζ₁ - ζ₂) hd_ζ12 ∪
      (sUnitSupport (ζ₁ - 1) hd_ζ1_1 ∪
        (sUnitSupport (1 - ζ₁) hd_1_ζ1 ∪ sUnitSupport (1 - ζ₂) hd_1_ζ2))
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_L : ℝ := (Module.finrank ℚ L : ℝ)
  let n_M : ℝ := (Module.finrank ℚ M : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnL_pos : 0 < n_L := finrank_rat_cast_pos L
  have hnM_pos : 0 < n_M := finrank_rat_cast_pos M
  let A_aff : ℝ := n_L * n_K
  let B_aff : ℝ := n_L * siegelLogConductor S_bad + siegelLogConductor S_unity
  have hAaff_nn : 0 ≤ A_aff := mul_nonneg hnL_pos.le hnK_pos.le
  have hBaff_nn : 0 ≤ B_aff :=
    add_nonneg (mul_nonneg hnL_pos.le (siegelLogConductor_nonneg S_bad))
      (siegelLogConductor_nonneg S_unity)
  let M_aff : ℝ := (A_aff + B_aff + 1) * (2 * (A_aff + B_aff + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hAaff_nn, hBaff_nn]
  let C_M : ℝ := uniformAbcConst (Module.finrank ℚ M)
  have hCM_pos : 0 < C_M := uniformAbcConst_pos (Module.finrank ℚ M)
  let D_M : ℝ := |(NumberField.discr M : ℝ)| ^ (C_M / n_M)
  have hdiscrM_ge1 : (1 : ℝ) ≤ |(NumberField.discr M : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr M| := Int.one_le_abs (NumberField.discr_ne_zero M)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDM_pos : 0 < D_M := Real.rpow_pos_of_pos (zero_lt_one.trans_le hdiscrM_ge1) _
  let H_const_M : ℝ :=
    absoluteLogHeight (φ_M α₁) + absoluteLogHeight (φ_M (α₁ - α₂)) +
      absoluteLogHeight ζ₁ + absoluteLogHeight ζ₂ +
      absoluteLogHeight ((ζ₁ - 1) / (ζ₁ - ζ₂))
  have hHconstM_nn : 0 ≤ H_const_M := by
    dsimp only [H_const_M]
    linarith [absoluteLogHeight_nonneg (φ_M α₁), absoluteLogHeight_nonneg (φ_M (α₁ - α₂)),
      absoluteLogHeight_nonneg ζ₁, absoluteLogHeight_nonneg ζ₂,
      absoluteLogHeight_nonneg ((ζ₁ - 1) / (ζ₁ - ζ₂))]
  let H_roots_L : ℝ := ∑ α ∈ R, absoluteLogHeight α
  have hHrootsL_nn : 0 ≤ H_roots_L := Finset.sum_nonneg fun α _ => absoluteLogHeight_nonneg α
  obtain ⟨hCf_nn, hf_eval_h⟩ := absoluteLogHeight_poly_eval_le f
  set C_f : ℝ := Real.log ((f.natDegree + 1 : ℕ) : ℝ) +
    ∑ i ∈ Finset.range (f.natDegree + 1), absoluteLogHeight (f.coeff i)
  let deg_sq : ℝ := ((f.natDegree + 1 : ℕ) : ℝ) ^ 2
  have hdegsq_pos : 0 < deg_sq := by dsimp only [deg_sq]; positivity
  let B_x_base : ℝ :=
    2 * n_L * H_roots_L +
      4 * n_L * n_M * ((N : ℝ) * (10 + 4 * H_const_M + D_M))
  let C₀ : ℝ := C_f + (1 + deg_sq) * (1 + B_x_base)
  let C₁ : ℝ := C_M * M_aff
  have hC₀_pos : 0 < C₀ := by
    have hBx_nn : 0 ≤ B_x_base := by
      dsimp only [B_x_base]
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      positivity
    dsimp only [C₀]
    nlinarith only [hCf_nn, hdegsq_pos, hBx_nn]
  have hC₁_pos : 0 < C₁ := mul_pos hCM_pos hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S x y hx_int heq => ?_⟩
  intro W₀
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi2 := two_le_subexpPsi (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  -- First bound `absoluteLogHeight x ≤ B_x_base * exp (C₁ * subexpPsi W₀)`
  have hx_bound :
      absoluteLogHeight x ≤ B_x_base * Real.exp (C₁ * subexpPsi W₀) := by
    by_cases hy0 : y = 0
    · -- Branch point `f.eval x = 0`: `φ_L x ∈ R`
      have hfeval0 : f.eval x = 0 := by
        rw [← heq, hy0, zero_pow (by omega)]
      have hfL_eval0 : f_L.eval (φ_L x) = 0 := by
        dsimp only [f_L]
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
          ← map_zero φ_L, ← hfeval0, f.eval_eq_sum_range x, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
      have hx_mem_R : φ_L x ∈ R := by
        dsimp only [R]
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hfL0]
        exact hfL_eval0
      have hxL_le : absoluteLogHeight (φ_L x) ≤ H_roots_L :=
        Finset.single_le_sum (fun α _ => absoluteLogHeight_nonneg α) hx_mem_R
      have hx_le : absoluteLogHeight x ≤ 2 * n_L * H_roots_L :=
        (absoluteLogHeight_le_baseChange x).trans
          (mul_le_mul_of_nonneg_left hxL_le (by positivity))
      have hle_base : 2 * n_L * H_roots_L ≤ B_x_base := by
        dsimp only [B_x_base]
        have : 0 ≤ 4 * n_L * n_M * ((N : ℝ) * (10 + 4 * H_const_M + D_M)) := by positivity
        linarith
      exact (hx_le.trans hle_base).trans
        (le_mul_of_one_le_right (by linarith [absoluteLogHeight_nonneg x, hx_le, hle_base]) hexp_ge1)
    · -- Non-branch point `y ≠ 0`
      let x_L : L := φ_L x
      let y_L : L := φ_L y
      have hyL0 : y_L ≠ 0 := (map_ne_zero φ_L).mpr hy0
      have heq_L : y_L ^ N = f_L.eval x_L := by
        have h1 := congrArg φ_L heq
        rw [map_pow] at h1
        rw [h1]
        dsimp only [f_L, x_L]
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
      obtain ⟨hxa2, hxa1, hdiv_rat⟩ :=
        isDivisibleOutside_root_ratio_of_pow_eq_eval (by omega) (by omega) hsep_L hsp_L
          hyL0 heq_L hα₂_R hα₁_R
      obtain ⟨η, hη_pow⟩ := hkum_root ((x_L - α₂) / (x_L - α₁)) hdiv_rat
      let x_M : M := φ_M x_L
      have hxa1_M : x_M - φ_M α₁ ≠ 0 := by
        have : x_M - φ_M α₁ = φ_M (x_L - α₁) := (map_sub φ_M x_L α₁).symm
        rw [this]; exact (map_ne_zero φ_M).mpr hxa1
      have hxa2_M : x_M - φ_M α₂ ≠ 0 := by
        have : x_M - φ_M α₂ = φ_M (x_L - α₂) := (map_sub φ_M x_L α₂).symm
        rw [this]; exact (map_ne_zero φ_M).mpr hxa2
      have hη_pow_M : η ^ N = (x_M - φ_M α₂) / (x_M - φ_M α₁) := by
        rw [hη_pow, map_div₀, map_sub, map_sub]
      have hη0 : η ≠ 0 := by
        intro h0; rw [h0, zero_pow (by omega)] at hη_pow_M
        exact div_ne_zero hxa2_M hxa1_M hη_pow_M.symm
      have hηN_sub1 : η ^ N - 1 = φ_M (α₁ - α₂) / (x_M - φ_M α₁) := by
        rw [hη_pow_M, map_sub, div_sub_one hxa1_M]
        congr 1; ring
      have hηN_sub1_ne : η ^ N - 1 ≠ 0 := by
        rw [hηN_sub1]
        exact div_ne_zero ((map_ne_zero φ_M).mpr (sub_ne_zero.mpr hα12)) hxa1_M
      have hη_sub_ζ_ne : ∀ ζ ∈ U_N, η - ζ ≠ 0 := by
        intro ζ hζ h0
        apply hηN_sub1_ne
        rw [hU_prod η, Finset.prod_eq_zero hζ h0]
      let S_L' : Finset (FinitePlace L) := liftFinitePlaceSet L S ∪ S_bad
      let S_M : Finset (FinitePlace M) := liftFinitePlaceSet M S_L' ∪ S_unity
      let w : M := ((η - 1) / (η - ζ₂)) * ((ζ₁ - ζ₂) / (ζ₁ - 1))
      have hw0 : w ≠ 0 :=
        mul_ne_zero (div_ne_zero (hη_sub_ζ_ne 1 h1_U) (hη_sub_ζ_ne ζ₂ hζ₂_U))
          (div_ne_zero hd_ζ12 hd_ζ1_1)
      have h1_sub_w : 1 - w = ((η - ζ₁) / (η - ζ₂)) * ((1 - ζ₂) / (1 - ζ₁)) := by
        dsimp only [w]
        have hne_η2 : η - ζ₂ ≠ 0 := hη_sub_ζ_ne ζ₂ hζ₂_U
        rw [div_mul_div_comm, one_sub_div (mul_ne_zero hne_η2 hd_ζ1_1), div_mul_div_comm]
        rw [div_eq_div_iff (mul_ne_zero hne_η2 hd_ζ1_1) (mul_ne_zero hne_η2 hd_1_ζ1)]
        ring
      have h1w_ne : 1 - w ≠ 0 := by
        rw [h1_sub_w]
        exact mul_ne_zero (div_ne_zero (hη_sub_ζ_ne ζ₁ hζ₁_U) (hη_sub_ζ_ne ζ₂ hζ₂_U))
          (div_ne_zero hd_1_ζ2 hd_1_ζ1)
      have hw1 : w ≠ 1 := fun h => h1w_ne (by rw [h, sub_self])
      -- Verify `IsSUnit S_M w` and `IsSUnit S_M (1 - w)`
      have hrat_unit :
          ∀ 𝔲 : FinitePlace M, 𝔲 ∉ S_M →
            𝔲 ((η - 1) / (η - ζ₂)) = 1 ∧ 𝔲 ((η - ζ₁) / (η - ζ₂)) = 1 := by
        intro 𝔲 h𝔲
        have h𝔲_lift : 𝔲 ∉ liftFinitePlaceSet M S_L' :=
          fun h => h𝔲 (Finset.mem_union_left _ h)
        have h𝔲_ζ : ∀ ζ ∈ U_N, 𝔲 ζ = 1 := by
          intro ζ hζ
          have hp : (𝔲 ζ) ^ N = 1 := by rw [← map_pow, hU_pow ζ hζ, map_one]
          have hnn : 0 ≤ 𝔲 ζ := apply_nonneg 𝔲 ζ
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_pow : (𝔲 ζ) ^ N < (1 : ℝ) ^ N := pow_lt_pow_left₀ hlt hnn (by omega)
            rw [one_pow] at hlt_pow
            linarith
          · have hgt_pow : (1 : ℝ) ^ N < (𝔲 ζ) ^ N := pow_lt_pow_left₀ hgt zero_le_one (by omega)
            rw [one_pow] at hgt_pow
            linarith
        have hxM_le1 : 𝔲 x_M ≤ 1 := by
          have hxL_int : IsSIntegral S_L' x_L :=
            (hx_int.baseChange L).mono Finset.subset_union_left
          exact (hxL_int.baseChange M) 𝔲 h𝔲_lift
        have hα1M_le1 : 𝔲 (φ_M α₁) ≤ 1 := by
          have h1 : IsSIntegral S_L' α₁ :=
            (isSIntegral_root_splitPolyBadPlaces (by omega) hα₁_R).mono Finset.subset_union_right
          exact (h1.baseChange M) 𝔲 h𝔲_lift
        have hα12M_eq1 : 𝔲 (φ_M (α₁ - α₂)) = 1 := by
          have h1 : IsSUnit S_L' (α₁ - α₂) :=
            (isSUnit_root_diff_splitPolyBadPlaces hα₁_R hα₂_R hα12).mono Finset.subset_union_right
          exact ((h1.baseChange M).2) 𝔲 h𝔲_lift
        have hxa1M_le1 : 𝔲 (x_M - φ_M α₁) ≤ 1 := by
          have h := FinitePlace.add_le 𝔲 x_M (-φ_M α₁)
          rw [← sub_eq_add_neg, map_neg_eq_map] at h
          exact h.trans (max_le hxM_le1 hα1M_le1)
        rcases lt_trichotomy (𝔲 η) 1 with hlt | heq1 | hgt
        · have h1 := finitePlace_sub_eq_right_of_lt 𝔲
            (show 𝔲 η < 𝔲 (1 : M) by rwa [h𝔲_ζ 1 h1_U])
          have h2 := finitePlace_sub_eq_right_of_lt 𝔲
            (show 𝔲 η < 𝔲 ζ₁ by rwa [h𝔲_ζ ζ₁ hζ₁_U])
          have h3 := finitePlace_sub_eq_right_of_lt 𝔲
            (show 𝔲 η < 𝔲 ζ₂ by rwa [h𝔲_ζ ζ₂ hζ₂_U])
          rw [h𝔲_ζ 1 h1_U] at h1
          rw [h𝔲_ζ ζ₁ hζ₁_U] at h2
          rw [h𝔲_ζ ζ₂ hζ₂_U] at h3
          rw [map_div₀, map_div₀, h1, h2, h3, div_one]
          exact ⟨rfl, rfl⟩
        · -- `𝔲 η = 1`: show `𝔲 (x_M - φ_M α₁) = 1`, hence `∏ ζ ∈ U_N, 𝔲 (η - ζ) = 1`!
          have hxa1M_eq1 : 𝔲 (x_M - φ_M α₁) = 1 := by
            have hpow1 : 𝔲 (x_M - φ_M α₂) / 𝔲 (x_M - φ_M α₁) = 1 := by
              rw [← map_div₀, ← hη_pow_M, map_pow, heq1, one_pow]
            have hxa1_pos : 0 < 𝔲 (x_M - φ_M α₁) := FinitePlace.pos_iff.mpr hxa1_M
            have hsame : 𝔲 (x_M - φ_M α₂) = 𝔲 (x_M - φ_M α₁) :=
              (div_eq_one_iff_eq hxa1_pos.ne').mp hpow1
            have hdiff_id : φ_M (α₁ - α₂) = (x_M - φ_M α₂) - (x_M - φ_M α₁) := by
              rw [map_sub]; ring
            have hge1 : 1 ≤ 𝔲 (x_M - φ_M α₁) := by
              have h := FinitePlace.add_le 𝔲 (x_M - φ_M α₂) (-(x_M - φ_M α₁))
              rw [← sub_eq_add_neg, ← hdiff_id, hα12M_eq1, map_neg_eq_map, hsame, max_self] at h
              exact h
            exact le_antisymm hxa1M_le1 hge1
          have hprod_eq1 : (∏ ζ ∈ U_N, 𝔲 (η - ζ)) = (1 : ℝ) ^ U_N.card := by
            rw [one_pow, ← map_prod, ← hU_prod η, hηN_sub1, map_div₀, hα12M_eq1, hxa1M_eq1,
              div_one]
          have hle1_U : ∀ ζ ∈ U_N, 0 ≤ 𝔲 (η - ζ) ∧ 𝔲 (η - ζ) ≤ 1 := by
            intro ζ hζ
            refine ⟨apply_nonneg 𝔲 _, ?_⟩
            have h := FinitePlace.add_le 𝔲 η (-ζ)
            rw [← sub_eq_add_neg, map_neg_eq_map, heq1, h𝔲_ζ ζ hζ, max_self] at h
            exact h
          have hall1 := real_eq_of_prod_eq_pow_card U_N (fun ζ => 𝔲 (η - ζ)) zero_lt_one
            hle1_U hprod_eq1
          rw [map_div₀, map_div₀, hall1 1 h1_U, hall1 ζ₁ hζ₁_U, hall1 ζ₂ hζ₂_U, div_one]
          exact ⟨rfl, rfl⟩
        · have hpos_r : 0 < 𝔲 η := zero_lt_one.trans hgt
          have h1 := finitePlace_sub_eq_left_of_gt 𝔲
            (show 𝔲 (1 : M) < 𝔲 η by rwa [h𝔲_ζ 1 h1_U])
          have h2 := finitePlace_sub_eq_left_of_gt 𝔲
            (show 𝔲 ζ₁ < 𝔲 η by rwa [h𝔲_ζ ζ₁ hζ₁_U])
          have h3 := finitePlace_sub_eq_left_of_gt 𝔲
            (show 𝔲 ζ₂ < 𝔲 η by rwa [h𝔲_ζ ζ₂ hζ₂_U])
          rw [map_div₀, map_div₀, h1, h2, h3, div_self hpos_r.ne']
          exact ⟨rfl, rfl⟩
      have hw_unit : IsSUnit S_M w := by
        refine ⟨hw0, fun 𝔲 h𝔲 => ?_⟩
        have h𝔲_u : 𝔲 ∉ S_unity := fun h => h𝔲 (Finset.mem_union_right _ h)
        have hu12 : 𝔲 (ζ₁ - ζ₂) = 1 :=
          ((isSUnit_sUnitSupport hd_ζ12).mono Finset.subset_union_left).2 𝔲 h𝔲_u
        have hu1_1 : 𝔲 (ζ₁ - 1) = 1 :=
          ((isSUnit_sUnitSupport hd_ζ1_1).mono
            (Finset.subset_union_left.trans Finset.subset_union_right)).2 𝔲 h𝔲_u
        dsimp only [w]
        rw [map_mul, (hrat_unit 𝔲 h𝔲).1, map_div₀, hu12, hu1_1, div_one, mul_one]
      have h1w_unit : IsSUnit S_M (1 - w) := by
        refine ⟨h1w_ne, fun 𝔲 h𝔲 => ?_⟩
        have h𝔲_u : 𝔲 ∉ S_unity := fun h => h𝔲 (Finset.mem_union_right _ h)
        have hu1_ζ1 : 𝔲 (1 - ζ₁) = 1 :=
          ((isSUnit_sUnitSupport hd_1_ζ1).mono
            ((Finset.subset_union_left.trans Finset.subset_union_right).trans
              Finset.subset_union_right)).2 𝔲 h𝔲_u
        have hu1_ζ2 : 𝔲 (1 - ζ₂) = 1 :=
          ((isSUnit_sUnitSupport hd_1_ζ2).mono
            ((Finset.subset_union_right.trans Finset.subset_union_right).trans
              Finset.subset_union_right)).2 𝔲 h𝔲_u
        rw [h1_sub_w, map_mul, (hrat_unit 𝔲 h𝔲).2, map_div₀, hu1_ζ2, hu1_ζ1, div_one, mul_one]
      have hrad_w : logarithmicRadical w ≤ siegelLogConductor S_M :=
        logarithmicRadical_le_siegelLogConductor hw0 hw1 hw_unit h1w_unit
      have hcond_SM : siegelLogConductor S_M ≤ A_aff * siegelLogConductor S + B_aff := by
        have h1 := siegelLogConductor_union_le (liftFinitePlaceSet M S_L') S_unity
        have h2 := siegelLogConductor_liftFinitePlaceSet_le M S_L'
        have h3 := siegelLogConductor_union_le (liftFinitePlaceSet L S) S_bad
        have h4 := siegelLogConductor_liftFinitePlaceSet_le L S
        have hm3 := mul_le_mul_of_nonneg_left h3 hnL_pos.le
        have hm4 := mul_le_mul_of_nonneg_left h4 hnL_pos.le
        dsimp only [A_aff, B_aff, n_L, n_K] at *
        linarith
      have hpsi_w : subexpPsi (max (logarithmicRadical w) 16) ≤ M_aff * subexpPsi W₀ :=
        subexpPsi_affine_le hAaff_nn hBaff_nn (hrad_w.trans hcond_SM)
      have habc := uniform_number_field_abc_discriminant_polynomial
        (Module.finrank ℚ M) le_rfl hw0 hw1
      dsimp only at habc
      have hw_h : absoluteLogHeight w ≤ D_M * Real.exp (C₁ * subexpPsi W₀) := by
        have hexp_le :
            Real.exp (C_M * (max (logarithmicRadical w) 16 *
                Real.log (Real.log (max (logarithmicRadical w) 16)) /
                Real.log (max (logarithmicRadical w) 16))) ≤
              Real.exp (C₁ * subexpPsi W₀) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_left hpsi_w hCM_pos.le
          dsimp only [C₁]
          have hrw : C_M * (M_aff * subexpPsi W₀) = C_M * M_aff * subexpPsi W₀ := by ring
          rw [hrw] at hm
          exact hm
        exact habc.trans (mul_le_mul_of_nonneg_left hexp_le hDM_pos.le)
      -- Recover `η` from `w`, then `x_M` from `η ^ N`
      let t_η : M := (η - 1) / (η - ζ₂)
      have ht_eq : t_η = w * ((ζ₁ - 1) / (ζ₁ - ζ₂)) := by
        dsimp only [w]
        rw [mul_assoc, div_mul_div_comm, mul_comm (ζ₁ - ζ₂),
          div_self (mul_ne_zero hd_ζ1_1 hd_ζ12), mul_one]
      have ht_sub1 : t_η - 1 = (ζ₂ - 1) / (η - ζ₂) := by
        dsimp only [t_η]
        rw [div_sub_one (hη_sub_ζ_ne ζ₂ hζ₂_U)]
        congr 1; ring
      have ht_sub1_ne : t_η - 1 ≠ 0 := by
        rw [ht_sub1]
        exact div_ne_zero (sub_ne_zero.mpr hζ₂_ne1) (hη_sub_ζ_ne ζ₂ hζ₂_U)
      have hη_rec : η = ζ₂ + (ζ₂ - 1) / (t_η - 1) := by
        rw [ht_sub1, div_div_eq_mul_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hζ₂_ne1)]
        ring
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hη_h : absoluteLogHeight η ≤ 5 + 3 * H_const_M + absoluteLogHeight w := by
        have h1 : absoluteLogHeight η ≤
            Real.log 2 + absoluteLogHeight ζ₂ + absoluteLogHeight ((ζ₂ - 1) / (t_η - 1)) := by
          conv_lhs => rw [hη_rec]
          exact absoluteLogHeight_add_le _ _
        have h2 := absoluteLogHeight_div_le (ζ₂ - 1) (t_η - 1)
        have h3 : absoluteLogHeight (ζ₂ - 1) ≤ Real.log 2 + absoluteLogHeight ζ₂ := by
          have hs := absoluteLogHeight_sub_le ζ₂ 1
          rwa [absoluteLogHeight_one, add_zero] at hs
        have h4 : absoluteLogHeight (t_η - 1) ≤ Real.log 2 + absoluteLogHeight t_η := by
          have hs := absoluteLogHeight_sub_le t_η 1
          rwa [absoluteLogHeight_one, add_zero] at hs
        have h5 : absoluteLogHeight t_η ≤
            absoluteLogHeight w + absoluteLogHeight ((ζ₁ - 1) / (ζ₁ - ζ₂)) := by
          rw [ht_eq]; exact absoluteLogHeight_mul_le _ _
        dsimp only [H_const_M]
        linarith [h1, h2, h3, h4, h5, hlog2_le1,
          absoluteLogHeight_nonneg (φ_M α₁), absoluteLogHeight_nonneg (φ_M (α₁ - α₂)),
          absoluteLogHeight_nonneg ζ₁, absoluteLogHeight_nonneg ζ₂,
          absoluteLogHeight_nonneg ((ζ₁ - 1) / (ζ₁ - ζ₂))]
      have hxM_rec : x_M = φ_M α₁ + φ_M (α₁ - α₂) / (η ^ N - 1) := by
        have ha12_ne : φ_M (α₁ - α₂) ≠ 0 := (map_ne_zero φ_M).mpr (sub_ne_zero.mpr hα12)
        rw [hηN_sub1, div_div_eq_mul_div, mul_div_cancel_left₀ _ ha12_ne]
        ring
      have hxM_h :
          absoluteLogHeight x_M ≤
            (N : ℝ) * (10 + 4 * H_const_M + D_M) * Real.exp (C₁ * subexpPsi W₀) := by
        have h1 : absoluteLogHeight x_M ≤
            Real.log 2 + absoluteLogHeight (φ_M α₁) +
              absoluteLogHeight (φ_M (α₁ - α₂) / (η ^ N - 1)) := by
          conv_lhs => rw [hxM_rec]
          exact absoluteLogHeight_add_le _ _
        have h2 := absoluteLogHeight_div_le (φ_M (α₁ - α₂)) (η ^ N - 1)
        have h3 : absoluteLogHeight (η ^ N - 1) ≤ Real.log 2 + (N : ℝ) * absoluteLogHeight η := by
          have hs := absoluteLogHeight_sub_le (η ^ N) 1
          rw [absoluteLogHeight_one, add_zero, absoluteLogHeight_pow] at hs
          exact hs
        have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        have hraw :
            absoluteLogHeight x_M ≤
              2 + H_const_M + (N : ℝ) * (5 + 3 * H_const_M + absoluteLogHeight w) := by
          have hN_mul : (0 : ℝ) ≤ (N : ℝ) := by linarith
          have hm_η := mul_le_mul_of_nonneg_left hη_h hN_mul
          dsimp only [H_const_M] at *
          linarith [h1, h2, h3, hlog2_le1, hm_η,
            absoluteLogHeight_nonneg ζ₁, absoluteLogHeight_nonneg ζ₂,
            absoluteLogHeight_nonneg ((ζ₁ - 1) / (ζ₁ - ζ₂))]
        have hraw2 :
            absoluteLogHeight x_M ≤
              (N : ℝ) * (10 + 4 * H_const_M) + (N : ℝ) * absoluteLogHeight w := by
          nlinarith only [hraw, hN_ge3, hHconstM_nn]
        have ht1 :
            (N : ℝ) * (10 + 4 * H_const_M) ≤
              (N : ℝ) * (10 + 4 * H_const_M) * Real.exp (C₁ * subexpPsi W₀) :=
          le_mul_of_one_le_right (by positivity) hexp_ge1
        have ht2 :
            (N : ℝ) * absoluteLogHeight w ≤
              ((N : ℝ) * D_M) * Real.exp (C₁ * subexpPsi W₀) := by
          have hm := mul_le_mul_of_nonneg_left hw_h (by positivity : (0 : ℝ) ≤ (N : ℝ))
          linarith
        linarith
      have hx_desc :
          absoluteLogHeight x ≤ 4 * n_L * n_M * absoluteLogHeight x_M := by
        calc
          absoluteLogHeight x
            ≤ 2 * n_L * absoluteLogHeight x_L := absoluteLogHeight_le_baseChange x
          _ ≤ 2 * n_L * (2 * n_M * absoluteLogHeight x_M) :=
              mul_le_mul_of_nonneg_left (absoluteLogHeight_le_baseChange x_L) (by positivity)
          _ = 4 * n_L * n_M * absoluteLogHeight x_M := by ring
      calc
        absoluteLogHeight x
          ≤ 4 * n_L * n_M * ((N : ℝ) * (10 + 4 * H_const_M + D_M) *
              Real.exp (C₁ * subexpPsi W₀)) :=
            hx_desc.trans (mul_le_mul_of_nonneg_left hxM_h (by positivity))
        _ ≤ B_x_base * Real.exp (C₁ * subexpPsi W₀) := by
            have h2n : 0 ≤ (2 * n_L * H_roots_L) * Real.exp (C₁ * subexpPsi W₀) := by positivity
            dsimp only [B_x_base]
            linarith
  -- Recover `absoluteLogHeight y` from `y ^ N = f.eval x` (`N ≥ 3 ≥ 1`)
  have hy_bound :
      absoluteLogHeight y ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hp : (N : ℝ) * absoluteLogHeight y = absoluteLogHeight (f.eval x) := by
      rw [← absoluteLogHeight_pow, heq]
    have hy_le_fx : absoluteLogHeight y ≤ absoluteLogHeight (f.eval x) := by
      have hy_nn := absoluteLogHeight_nonneg y
      nlinarith only [hp, hN_ge1, hy_nn]
    have hfx := hf_eval_h x
    have hCf_exp : C_f ≤ C_f * Real.exp (C₁ * subexpPsi W₀) :=
      le_mul_of_one_le_right hCf_nn hexp_ge1
    have hdeg_x :
        deg_sq * absoluteLogHeight x ≤
          (deg_sq * B_x_base) * Real.exp (C₁ * subexpPsi W₀) := by
      have hm := mul_le_mul_of_nonneg_left hx_bound hdegsq_pos.le
      linarith
    have hextra : 0 ≤ (1 + B_x_base + deg_sq) * Real.exp (C₁ * subexpPsi W₀) := by
      have hBx_nn : 0 ≤ B_x_base := by
        have := absoluteLogHeight_nonneg x
        have hexp_pos := Real.exp_pos (C₁ * subexpPsi W₀)
        exact nonneg_of_mul_nonneg_left (this.trans hx_bound) hexp_pos
      positivity
    dsimp only [C₀]
    linarith [hy_le_fx, hfx, hCf_exp, hdeg_x, hextra]
  have hx_C0 : absoluteLogHeight x ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
    have hextra : 0 ≤ (C_f + 1 + deg_sq * (1 + B_x_base)) * Real.exp (C₁ * subexpPsi W₀) := by
      have hBx_nn : 0 ≤ B_x_base := by
        have := absoluteLogHeight_nonneg x
        exact nonneg_of_mul_nonneg_left (this.trans hx_bound) (Real.exp_pos _)
      positivity
    dsimp only [C₀]
    linarith [hx_bound, hextra]
  exact max_le hx_C0 hy_bound


/-! ## Section 3: Hyperelliptic Curves (`y^2 + P(x)y = Q(x)`, All Genera `g ≥ 1`) -/

/-- **Plücker Cross-Ratio `S`-Unit Height Lemma (Degree `≥ 4` Hyperelliptic Descent)**:
Given four pairwise distinct roots `a₁, a₂, a₃, a₄ ∈ M` and square roots `η₂, η₃, η₄ ∈ M` of
`(x_M - a_i) / (x_M - a₁)` (`i = 2, 3, 4`), the signed Plücker cross-ratio
`w = ((η₂ - 1) * (η₃ - η₄)) / ((η₃ - 1) * (η₂ - η₄))` satisfies `w ≠ 0`, `w ≠ 1`,
`IsSUnit S_M w`, and `IsSUnit S_M (1 - w)` (cancelling any `𝔲 ∉ S_M` poles at `x_M - a₁`
simultaneously in numerator and denominator!), yielding a field-uniform sub-exponential height
bound on `w`. -/
private lemma eq_of_mul_eq_sq_of_le {a b r : ℝ} (hr : 0 < r) (hb0 : 0 ≤ b)
    (ha : a ≤ r) (hb : b ≤ r) (hprod : a * b = r ^ 2) : a = r := by
  have hpos_b : 0 < b := by
    rcases eq_or_lt_of_le hb0 with rfl | hpos
    · exfalso; rw [mul_zero] at hprod; exact (pow_pos hr 2).ne hprod
    · exact hpos
  by_contra hne
  have hlt : a < r := lt_of_le_of_ne ha hne
  have h1 : a * b < r * b := mul_lt_mul_of_pos_right hlt hpos_b
  have h2 : r * b ≤ r ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hb hr.le
  linarith only [h1, h2, hprod]

lemma plucker_cross_ratio_sunit_height_bound {M : Type*} [Field M] [NumberField M]
    (S_M : Finset (FinitePlace M))
    {x_M a₁ a₂ a₃ a₄ η₂ η₃ η₄ : M}
    (hx1 : x_M - a₁ ≠ 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄)
    (hx_int : IsSIntegral S_M x_M)
    (ha1_int : IsSIntegral S_M a₁) (ha2_int : IsSIntegral S_M a₂)
    (ha3_int : IsSIntegral S_M a₃) (ha4_int : IsSIntegral S_M a₄)
    (hu12 : IsSUnit S_M (a₁ - a₂)) (hu13 : IsSUnit S_M (a₁ - a₃))
    (hu14 : IsSUnit S_M (a₁ - a₄)) (hu23 : IsSUnit S_M (a₂ - a₃))
    (hu24 : IsSUnit S_M (a₂ - a₄)) (hu34 : IsSUnit S_M (a₃ - a₄))
    (hsq2 : η₂ ^ 2 = (x_M - a₂) / (x_M - a₁))
    (hsq3 : η₃ ^ 2 = (x_M - a₃) / (x_M - a₁))
    (hsq4 : η₄ ^ 2 = (x_M - a₄) / (x_M - a₁)) :
    let w := ((η₂ - 1) * (η₃ - η₄)) / ((η₃ - 1) * (η₂ - η₄))
    let C_M := uniformAbcConst (Module.finrank ℚ M)
    w ≠ 0 ∧ w ≠ 1 ∧
    absoluteLogHeight w ≤
      |(NumberField.discr M : ℝ)| ^ (C_M / (Module.finrank ℚ M : ℝ)) *
        Real.exp (C_M * subexpPsi (max (siegelLogConductor S_M) 16)) := by
  intro w C_M
  have hdiff1 : ∀ {η a : M}, η ^ 2 = (x_M - a) / (x_M - a₁) →
      (η - 1) * (η + 1) = (a₁ - a) / (x_M - a₁) := by
    intro η a hsq
    calc
      (η - 1) * (η + 1) = η ^ 2 - 1 := by ring
      _ = (x_M - a) / (x_M - a₁) - 1 := by rw [hsq]
      _ = (a₁ - a) / (x_M - a₁) := by rw [div_sub_one hx1]; congr 1; ring
  have hdiff2 : ∀ {ξ ζ b c : M},
      ξ ^ 2 = (x_M - b) / (x_M - a₁) → ζ ^ 2 = (x_M - c) / (x_M - a₁) →
      (ξ - ζ) * (ξ + ζ) = (c - b) / (x_M - a₁) := by
    intro ξ ζ b c h1 h2
    calc
      (ξ - ζ) * (ξ + ζ) = ξ ^ 2 - ζ ^ 2 := by ring
      _ = (x_M - b) / (x_M - a₁) - (x_M - c) / (x_M - a₁) := by rw [h1, h2]
      _ = (c - b) / (x_M - a₁) := by rw [← sub_div]; congr 1; ring
  have hid_21 := hdiff1 hsq2
  have hid_31 := hdiff1 hsq3
  have hid_41 := hdiff1 hsq4
  have hid_23 := hdiff2 hsq2 hsq3
  have hid_24 := hdiff2 hsq2 hsq4
  have hid_34 := hdiff2 hsq3 hsq4
  have hη2_m1 : η₂ - 1 ≠ 0 := left_ne_zero_of_mul (by rw [hid_21]; exact div_ne_zero (sub_ne_zero.mpr h12) hx1)
  have hη3_m1 : η₃ - 1 ≠ 0 := left_ne_zero_of_mul (by rw [hid_31]; exact div_ne_zero (sub_ne_zero.mpr h13) hx1)
  have hη4_m1 : η₄ - 1 ≠ 0 := left_ne_zero_of_mul (by rw [hid_41]; exact div_ne_zero (sub_ne_zero.mpr h14) hx1)
  have hη2_3 : η₂ - η₃ ≠ 0 := left_ne_zero_of_mul (by rw [hid_23]; exact div_ne_zero (sub_ne_zero.mpr h23.symm) hx1)
  have hη2_4 : η₂ - η₄ ≠ 0 := left_ne_zero_of_mul (by rw [hid_24]; exact div_ne_zero (sub_ne_zero.mpr h24.symm) hx1)
  have hη3_4 : η₃ - η₄ ≠ 0 := left_ne_zero_of_mul (by rw [hid_34]; exact div_ne_zero (sub_ne_zero.mpr h34.symm) hx1)
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero hη2_m1 hη3_4) (mul_ne_zero hη3_m1 hη2_4)
  have h1_sub_w : 1 - w = ((η₂ - η₃) * (η₄ - 1)) / ((η₃ - 1) * (η₂ - η₄)) := by
    dsimp only [w]
    rw [one_sub_div (mul_ne_zero hη3_m1 hη2_4)]
    congr 1; ring
  have h1w_ne : 1 - w ≠ 0 := by
    rw [h1_sub_w]
    exact div_ne_zero (mul_ne_zero hη2_3 hη4_m1) (mul_ne_zero hη3_m1 hη2_4)
  have hw1 : w ≠ 1 := fun h => h1w_ne (by rw [h, sub_self])
  -- Prove `𝔲 w = 1` and `𝔲 (1 - w) = 1` at every `𝔲 ∉ S_M`
  have hlocal : ∀ 𝔲 : FinitePlace M, 𝔲 ∉ S_M → 𝔲 w = 1 ∧ 𝔲 (1 - w) = 1 := by
    intro 𝔲 h𝔲
    have hxa1_le1 : 𝔲 (x_M - a₁) ≤ 1 := (hx_int.sub ha1_int) 𝔲 h𝔲
    have hxa2_le1 : 𝔲 (x_M - a₂) ≤ 1 := (hx_int.sub ha2_int) 𝔲 h𝔲
    have hxa3_le1 : 𝔲 (x_M - a₃) ≤ 1 := (hx_int.sub ha3_int) 𝔲 h𝔲
    have hxa4_le1 : 𝔲 (x_M - a₄) ≤ 1 := (hx_int.sub ha4_int) 𝔲 h𝔲
    have hv12 : 𝔲 (a₁ - a₂) = 1 := hu12.2 𝔲 h𝔲
    have hv13 : 𝔲 (a₁ - a₃) = 1 := hu13.2 𝔲 h𝔲
    have hv14 : 𝔲 (a₁ - a₄) = 1 := hu14.2 𝔲 h𝔲
    have hv32 : 𝔲 (a₃ - a₂) = 1 := (hu23.neg.2 𝔲 h𝔲).symm ▸ by rw [neg_sub]
    have hv42 : 𝔲 (a₄ - a₂) = 1 := (hu24.neg.2 𝔲 h𝔲).symm ▸ by rw [neg_sub]
    have hv43 : 𝔲 (a₄ - a₃) = 1 := (hu34.neg.2 𝔲 h𝔲).symm ▸ by rw [neg_sub]
    rcases eq_or_lt_of_le hxa1_le1 with hxa1_eq1 | hxa1_lt1
    · -- Subcase 1: `𝔲 (x_M - a₁) = 1` — all 6 factors have `𝔲 = 1`!
      have hη_le1 : ∀ {η a : M}, η ^ 2 = (x_M - a) / (x_M - a₁) → 𝔲 (x_M - a) ≤ 1 → 𝔲 η ≤ 1 := by
        intro η a hsq hle
        have hsq_u : (𝔲 η) ^ 2 ≤ 1 := by
          rw [← map_pow, hsq, map_div₀, hxa1_eq1, div_one]; exact hle
        by_contra hgt; push Not at hgt
        nlinarith [apply_nonneg 𝔲 η]
      have hfac1 : ∀ {η a : M}, η ^ 2 = (x_M - a) / (x_M - a₁) →
          𝔲 (x_M - a) ≤ 1 → 𝔲 (a₁ - a) = 1 → 𝔲 (η - 1) = 1 := by
        intro η a hsq hle hva
        have hle1 := hη_le1 hsq hle
        rcases eq_or_lt_of_le hle1 with heq | hlt
        · have hprod : 𝔲 (η - 1) * 𝔲 (η + 1) = 1 := by
            rw [← map_mul, hdiff1 hsq, map_div₀, hva, hxa1_eq1, div_one]
          have hm_le : 𝔲 (η - 1) ≤ 1 := by
            have h := FinitePlace.add_le 𝔲 η (-1)
            rw [← sub_eq_add_neg, map_neg_eq_map, map_one, heq, max_self] at h; exact h
          have hp_le : 𝔲 (η + 1) ≤ 1 := by
            have h := FinitePlace.add_le 𝔲 η 1
            rw [map_one, heq, max_self] at h; exact h
          exact eq_of_mul_eq_sq_of_le zero_lt_one (apply_nonneg 𝔲 _) hm_le hp_le
            (by rw [one_pow]; exact hprod)
        · have h := finitePlace_sub_eq_right_of_lt 𝔲 (show 𝔲 η < 𝔲 (1 : M) by rwa [map_one])
          rwa [map_one] at h
      have hfac2 : ∀ {ξ ζ b c : M},
          ξ ^ 2 = (x_M - b) / (x_M - a₁) → ζ ^ 2 = (x_M - c) / (x_M - a₁) →
          𝔲 (x_M - b) ≤ 1 → 𝔲 (x_M - c) ≤ 1 → 𝔲 (c - b) = 1 → 𝔲 (ξ - ζ) = 1 := by
        intro ξ ζ b c hsq_b hsq_c hleb hlec hvcb
        have hξ_le := hη_le1 hsq_b hleb
        have hζ_le := hη_le1 hsq_c hlec
        rcases eq_or_lt_of_le hξ_le with hξ1 | hξ_lt
        · rcases eq_or_lt_of_le hζ_le with hζ1 | hζ_lt
          · have hprod : 𝔲 (ξ - ζ) * 𝔲 (ξ + ζ) = 1 := by
              rw [← map_mul, hdiff2 hsq_b hsq_c, map_div₀, hvcb, hxa1_eq1, div_one]
            have hm_le : 𝔲 (ξ - ζ) ≤ 1 := by
              have h := FinitePlace.add_le 𝔲 ξ (-ζ)
              rw [← sub_eq_add_neg, map_neg_eq_map, hξ1, hζ1, max_self] at h; exact h
            have hp_le : 𝔲 (ξ + ζ) ≤ 1 := by
              have h := FinitePlace.add_le 𝔲 ξ ζ
              rw [hξ1, hζ1, max_self] at h; exact h
            exact eq_of_mul_eq_sq_of_le zero_lt_one (apply_nonneg 𝔲 _) hm_le hp_le
              (by rw [one_pow]; exact hprod)
          · have h := finitePlace_sub_eq_left_of_gt 𝔲 (show 𝔲 ζ < 𝔲 ξ by rwa [hξ1])
            rwa [hξ1] at h
        · rcases eq_or_lt_of_le hζ_le with hζ1 | hζ_lt
          · have h := finitePlace_sub_eq_right_of_lt 𝔲 (show 𝔲 ξ < 𝔲 ζ by rwa [hζ1])
            rwa [hζ1] at h
          · -- Impossible: both `𝔲 (x_M - b) < 1` and `𝔲 (x_M - c) < 1` contradict `𝔲 (c - b) = 1`
            have hxb_lt : 𝔲 (x_M - b) < 1 := by
              have hsq_xb : (𝔲 ξ) ^ 2 = 𝔲 (x_M - b) := by
                rw [← map_pow, hsq_b, map_div₀, hxa1_eq1, div_one]
              have hnn_ξ : 0 ≤ 𝔲 ξ := apply_nonneg 𝔲 ξ
              nlinarith only [hsq_xb, hξ_lt, hnn_ξ]
            have hxc_lt : 𝔲 (x_M - c) < 1 := by
              have hsq_xc : (𝔲 ζ) ^ 2 = 𝔲 (x_M - c) := by
                rw [← map_pow, hsq_c, map_div₀, hxa1_eq1, div_one]
              have hnn_ζ : 0 ≤ 𝔲 ζ := apply_nonneg 𝔲 ζ
              nlinarith only [hsq_xc, hζ_lt, hnn_ζ]
            have hcb_id : c - b = (x_M - b) - (x_M - c) := by ring
            have hle_max := FinitePlace.add_le 𝔲 (x_M - b) (-(x_M - c))
            rw [← sub_eq_add_neg, ← hcb_id, hvcb, map_neg_eq_map] at hle_max
            rcases le_max_iff.mp hle_max with h1 | h2
            · linarith only [h1, hxb_lt]
            · linarith only [h2, hxc_lt]
      have u_21 := hfac1 hsq2 hxa2_le1 hv12
      have u_31 := hfac1 hsq3 hxa3_le1 hv13
      have u_41 := hfac1 hsq4 hxa4_le1 hv14
      have u_23 := hfac2 hsq2 hsq3 hxa2_le1 hxa3_le1 hv32
      have u_24 := hfac2 hsq2 hsq4 hxa2_le1 hxa4_le1 hv42
      have u_34 := hfac2 hsq3 hsq4 hxa3_le1 hxa4_le1 hv43
      refine ⟨?_, ?_⟩
      · dsimp only [w]; rw [map_div₀, map_mul, map_mul, u_21, u_34, u_31, u_24]; norm_num
      · rw [h1_sub_w, map_div₀, map_mul, map_mul, u_23, u_41, u_31, u_24]; norm_num
    · -- Subcase 2: `𝔲 (x_M - a₁) < 1` — all 6 factors have `𝔲 = r > 1`, so `r^2 / r^2 = 1`!
      have hxa1_pos : 0 < 𝔲 (x_M - a₁) := FinitePlace.pos_iff.mpr hx1
      have hxa_other_eq1 : ∀ {a : M}, 𝔲 (a₁ - a) = 1 → 𝔲 (x_M - a) = 1 := by
        intro a hva
        have hsub : x_M - a = (x_M - a₁) - (a - a₁) := by ring
        have hna : 𝔲 (a - a₁) = 1 := by
          have : a - a₁ = -(a₁ - a) := by ring
          rw [this, map_neg_eq_map, hva]
        rw [hsub, finitePlace_sub_eq_right_of_lt 𝔲
          (show 𝔲 (x_M - a₁) < 𝔲 (a - a₁) by rwa [hna]), hna]
      let r : ℝ := 𝔲 η₂
      have hr_sq : r ^ 2 = (𝔲 (x_M - a₁))⁻¹ := by
        dsimp only [r]
        rw [← map_pow, hsq2, map_div₀, hxa_other_eq1 hv12, one_div]
      have hr_gt1 : 1 < r := by
        have hinv_gt1 : 1 < (𝔲 (x_M - a₁))⁻¹ := (one_lt_inv₀ hxa1_pos).mpr hxa1_lt1
        rw [← hr_sq] at hinv_gt1
        have hnn_r : 0 ≤ r := apply_nonneg 𝔲 η₂
        nlinarith only [hinv_gt1, hnn_r]
      have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
      have hη_eq_r : ∀ {η a : M}, η ^ 2 = (x_M - a) / (x_M - a₁) → 𝔲 (a₁ - a) = 1 → 𝔲 η = r := by
        intro η a hsq hva
        have hsq_eq : (𝔲 η) ^ 2 = r ^ 2 := by
          rw [← map_pow, hsq, map_div₀, hxa_other_eq1 hva, one_div, hr_sq]
        have hnn1 : 0 ≤ 𝔲 η := apply_nonneg 𝔲 η
        nlinarith only [hsq_eq, hnn1, hr_pos]
      have hr3 : 𝔲 η₃ = r := hη_eq_r hsq3 hv13
      have hr4 : 𝔲 η₄ = r := hη_eq_r hsq4 hv14
      have u_21 : 𝔲 (η₂ - 1) = r :=
        finitePlace_sub_eq_left_of_gt 𝔲 (show 𝔲 (1 : M) < 𝔲 η₂ by rw [map_one]; exact hr_gt1)
      have u_31 : 𝔲 (η₃ - 1) = r := by
        rw [finitePlace_sub_eq_left_of_gt 𝔲
          (show 𝔲 (1 : M) < 𝔲 η₃ by rw [map_one, hr3]; exact hr_gt1), hr3]
      have u_41 : 𝔲 (η₄ - 1) = r := by
        rw [finitePlace_sub_eq_left_of_gt 𝔲
          (show 𝔲 (1 : M) < 𝔲 η₄ by rw [map_one, hr4]; exact hr_gt1), hr4]
      have hpair_r : ∀ {ξ ζ b c : M},
          ξ ^ 2 = (x_M - b) / (x_M - a₁) → ζ ^ 2 = (x_M - c) / (x_M - a₁) →
          𝔲 ξ = r → 𝔲 ζ = r → 𝔲 (c - b) = 1 → 𝔲 (ξ - ζ) = r := by
        intro ξ ζ b c hsq_b hsq_c hξr hζr hvcb
        have hprod : 𝔲 (ξ - ζ) * 𝔲 (ξ + ζ) = r ^ 2 := by
          rw [← map_mul, hdiff2 hsq_b hsq_c, map_div₀, hvcb, one_div, ← hr_sq]
        have hm_le : 𝔲 (ξ - ζ) ≤ r := by
          have h := FinitePlace.add_le 𝔲 ξ (-ζ)
          rw [← sub_eq_add_neg, map_neg_eq_map, hξr, hζr, max_self] at h; exact h
        have hp_le : 𝔲 (ξ + ζ) ≤ r := by
          have h := FinitePlace.add_le 𝔲 ξ ζ
          rw [hξr, hζr, max_self] at h; exact h
        exact eq_of_mul_eq_sq_of_le hr_pos (apply_nonneg 𝔲 _) hm_le hp_le hprod
      have u_23 := hpair_r hsq2 hsq3 rfl hr3 hv32
      have u_24 := hpair_r hsq2 hsq4 rfl hr4 hv42
      have u_34 := hpair_r hsq3 hsq4 hr3 hr4 hv43
      have hrr : (r * r) / (r * r) = 1 := div_self (mul_ne_zero hr_pos.ne' hr_pos.ne')
      refine ⟨?_, ?_⟩
      · dsimp only [w]; rw [map_div₀, map_mul, map_mul, u_21, u_34, u_31, u_24, hrr]
      · rw [h1_sub_w, map_div₀, map_mul, map_mul, u_23, u_41, u_31, u_24, hrr]
  have hw_unit : IsSUnit S_M w := ⟨hw0, fun 𝔲 h𝔲 => (hlocal 𝔲 h𝔲).1⟩
  have h1w_unit : IsSUnit S_M (1 - w) := ⟨h1w_ne, fun 𝔲 h𝔲 => (hlocal 𝔲 h𝔲).2⟩
  have hrad := logarithmicRadical_le_siegelLogConductor hw0 hw1 hw_unit h1w_unit
  have hpsi_le :
      subexpPsi (max (logarithmicRadical w) 16) ≤ subexpPsi (max (siegelLogConductor S_M) 16) :=
    subexpPsi_mono (le_max_right _ _) (max_le_max_right 16 hrad)
  have habc := uniform_number_field_abc_discriminant_polynomial
    (Module.finrank ℚ M) le_rfl hw0 hw1
  dsimp only at habc
  have hCM_pos : 0 < C_M := uniformAbcConst_pos (Module.finrank ℚ M)
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr M : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr M| := Int.one_le_abs (NumberField.discr_ne_zero M)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hexp_le :
      Real.exp (C_M * (max (logarithmicRadical w) 16 *
          Real.log (Real.log (max (logarithmicRadical w) 16)) /
          Real.log (max (logarithmicRadical w) 16))) ≤
        Real.exp (C_M * subexpPsi (max (siegelLogConductor S_M) 16)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hpsi_le hCM_pos.le
  exact ⟨hw0, hw1, habc.trans (mul_le_mul_of_nonneg_left hexp_le
    (Real.rpow_nonneg (zero_le_one.trans hdiscr_ge1) _))⟩

/-- **Short Weierstrass Hyperelliptic Sub-Exponential Siegel Theorem (`y^2 = f(x)`,
`3 ≤ f.natDegree`)**:
Covers both cubic degree `f.natDegree = 3` (via `isDivisibleOutside_cubic_factor_of_sq_eq_eval`)
and all degrees `4 ≤ f.natDegree` (via the 4-sign Plücker identity
`(w_{++} * w_{+-}) / (w_{-+} * w_{--}) = ((η₂ - 1) / (η₂ + 1)) ^ 2`). -/
theorem short_hyperelliptic_siegel_subexponential
    {K : Type*} [Field K] [NumberField K]
    (f : K[X]) (hsep : f.Separable) (hdeg3 : 3 ≤ f.natDegree) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        y ^ 2 = f.eval x →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  let L := f.SplittingField
  have : CharZero L := charZero_of_ringHom (algebraMap K L)
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := {}
  let φ_L : K →+* L := algebraMap K L
  let f_L : L[X] := f.map φ_L
  have hdeg_L : f_L.natDegree = f.natDegree := f.natDegree_map_eq_of_injective φ_L.injective
  have hfL0 : f_L ≠ 0 := by
    intro h; have := congrArg Polynomial.natDegree h
    rw [hdeg_L, Polynomial.natDegree_zero] at this; omega
  have hsp_L : f_L.Splits := Polynomial.SplittingField.splits f
  have hsep_L : f_L.Separable := hsep.map
  have hnodup_L : f_L.roots.Nodup := Polynomial.nodup_roots hsep_L
  let R : Finset L := f_L.roots.toFinset
  have hcard_R : R.card = f.natDegree := by
    rw [multiset_toFinset_card_of_nodup hnodup_L, ← hsp_L.natDegree_eq_card_roots, hdeg_L]
  let S_bad : Finset (FinitePlace L) := splitPolyBadPlaces f_L
  let M := KummerMaxField 2 S_bad
  let φ_M : L →+* M := algebraMap L M
  have hkum_root := (kummerMaxField_roots_and_nth_root (by omega : 2 ≤ 2) S_bad).2.2.2.2
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_L : ℝ := (Module.finrank ℚ L : ℝ)
  let n_M : ℝ := (Module.finrank ℚ M : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnL_pos : 0 < n_L := finrank_rat_cast_pos L
  have hnM_pos : 0 < n_M := finrank_rat_cast_pos M
  let A_aff : ℝ := n_L * n_K
  let B_aff : ℝ := n_L * siegelLogConductor S_bad
  have hAaff_nn : 0 ≤ A_aff := mul_nonneg hnL_pos.le hnK_pos.le
  have hBaff_nn : 0 ≤ B_aff := mul_nonneg hnL_pos.le (siegelLogConductor_nonneg S_bad)
  let M_aff : ℝ := (A_aff + B_aff + 1) * (2 * (A_aff + B_aff + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hAaff_nn, hBaff_nn]
  let C_M : ℝ := uniformAbcConst (Module.finrank ℚ M)
  have hCM_pos : 0 < C_M := uniformAbcConst_pos (Module.finrank ℚ M)
  let D_M : ℝ := |(NumberField.discr M : ℝ)| ^ (C_M / n_M)
  have hdiscrM_ge1 : (1 : ℝ) ≤ |(NumberField.discr M : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr M| := Int.one_le_abs (NumberField.discr_ne_zero M)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDM_pos : 0 < D_M := Real.rpow_pos_of_pos (zero_lt_one.trans_le hdiscrM_ge1) _
  let H_roots_L : ℝ := ∑ α ∈ R, absoluteLogHeight α
  have hHrootsL_nn : 0 ≤ H_roots_L := Finset.sum_nonneg fun α _ => absoluteLogHeight_nonneg α
  let H_roots_M : ℝ := ∑ α ∈ R, absoluteLogHeight (φ_M α)
  have hHrootsM_nn : 0 ≤ H_roots_M := Finset.sum_nonneg fun α _ => absoluteLogHeight_nonneg _
  obtain ⟨hCf_nn, hf_eval_h⟩ := absoluteLogHeight_poly_eval_le f
  set C_f : ℝ := Real.log ((f.natDegree + 1 : ℕ) : ℝ) +
    ∑ i ∈ Finset.range (f.natDegree + 1), absoluteLogHeight (f.coeff i)
  let deg_sq : ℝ := ((f.natDegree + 1 : ℕ) : ℝ) ^ 2
  have hdegsq_pos : 0 < deg_sq := by dsimp only [deg_sq]; positivity
  let B_x_base : ℝ :=
    2 * n_L * H_roots_L + 4 * n_L * n_M * (20 + 8 * H_roots_M + 10 * D_M)
  let C₀ : ℝ := C_f + (1 + deg_sq) * (1 + B_x_base)
  let C₁ : ℝ := C_M * M_aff
  have hC₀_pos : 0 < C₀ := by
    have hBx_nn : 0 ≤ B_x_base := by dsimp only [B_x_base]; positivity
    dsimp only [C₀]; nlinarith only [hCf_nn, hdegsq_pos, hBx_nn]
  have hC₁_pos : 0 < C₁ := mul_pos hCM_pos hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S x y hx_int heq => ?_⟩
  intro W₀
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi2 := two_le_subexpPsi (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx_bound :
      absoluteLogHeight x ≤ B_x_base * Real.exp (C₁ * subexpPsi W₀) := by
    by_cases hy0 : y = 0
    · have hfeval0 : f.eval x = 0 := by rw [← heq, hy0, zero_pow (by omega)]
      have hfL_eval0 : f_L.eval (φ_L x) = 0 := by
        dsimp only [f_L]
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
          ← map_zero φ_L, ← hfeval0, f.eval_eq_sum_range x, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
      have hx_mem_R : φ_L x ∈ R := by
        dsimp only [R]; rw [Multiset.mem_toFinset, Polynomial.mem_roots hfL0]; exact hfL_eval0
      have hxL_le : absoluteLogHeight (φ_L x) ≤ H_roots_L :=
        Finset.single_le_sum (fun α _ => absoluteLogHeight_nonneg α) hx_mem_R
      have hx_le : absoluteLogHeight x ≤ 2 * n_L * H_roots_L :=
        (absoluteLogHeight_le_baseChange x).trans
          (mul_le_mul_of_nonneg_left hxL_le (by positivity))
      have hle_base : 2 * n_L * H_roots_L ≤ B_x_base := by
        dsimp only [B_x_base]
        have : 0 ≤ 4 * n_L * n_M * (20 + 8 * H_roots_M + 10 * D_M) := by positivity
        linarith
      exact (hx_le.trans hle_base).trans
        (le_mul_of_one_le_right (by linarith [absoluteLogHeight_nonneg x, hx_le, hle_base]) hexp_ge1)
    · let x_L : L := φ_L x
      let y_L : L := φ_L y
      have hyL0 : y_L ≠ 0 := (map_ne_zero φ_L).mpr hy0
      have heq_L : y_L ^ 2 = f_L.eval x_L := by
        have h1 := congrArg φ_L heq
        rw [map_pow] at h1; rw [h1]
        dsimp only [f_L, x_L]
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
      let S_L' : Finset (FinitePlace L) := liftFinitePlaceSet L S ∪ S_bad
      let S_M : Finset (FinitePlace M) := liftFinitePlaceSet M S_L'
      have hcond_SM : siegelLogConductor S_M ≤ A_aff * siegelLogConductor S + B_aff := by
        have h1 := siegelLogConductor_liftFinitePlaceSet_le M S_L'
        have h2 := siegelLogConductor_union_le (liftFinitePlaceSet L S) S_bad
        have h3 := siegelLogConductor_liftFinitePlaceSet_le L S
        have hm2 := mul_le_mul_of_nonneg_left h2 hnL_pos.le
        have hm3 := mul_le_mul_of_nonneg_left h3 hnL_pos.le
        dsimp only [A_aff, B_aff, n_L, n_K] at *
        linarith
      have hpsi_SM : subexpPsi (max (siegelLogConductor S_M) 16) ≤ M_aff * subexpPsi W₀ :=
        subexpPsi_affine_le hAaff_nn hBaff_nn hcond_SM
      have hexp_SM :
          Real.exp (C_M * subexpPsi (max (siegelLogConductor S_M) 16)) ≤
            Real.exp (C₁ * subexpPsi W₀) := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left hpsi_SM hCM_pos.le
        dsimp only [C₁]
        have hrw : C_M * (M_aff * subexpPsi W₀) = C_M * M_aff * subexpPsi W₀ := by ring
        rw [hrw] at hm; exact hm
      let x_M : M := φ_M x_L
      have hxM_int : IsSIntegral S_M x_M :=
        ((hx_int.baseChange L).mono Finset.subset_union_left).baseChange M
      have hrootM_int : ∀ α ∈ R, IsSIntegral S_M (φ_M α) := fun α hα =>
        ((isSIntegral_root_splitPolyBadPlaces (by omega) hα).mono
          Finset.subset_union_right).baseChange M
      have hdiffM_unit : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → IsSUnit S_M (φ_M α - φ_M β) := by
        intro α hα β hβ hne
        have heq_sub : φ_M α - φ_M β = φ_M (α - β) := (map_sub φ_M α β).symm
        rw [heq_sub]
        exact ((isSUnit_root_diff_splitPolyBadPlaces hα hβ hne).mono
          Finset.subset_union_right).baseChange M
      have hx_desc : absoluteLogHeight x ≤ 4 * n_L * n_M * absoluteLogHeight x_M := by
        calc
          absoluteLogHeight x
            ≤ 2 * n_L * absoluteLogHeight x_L := absoluteLogHeight_le_baseChange x
          _ ≤ 2 * n_L * (2 * n_M * absoluteLogHeight x_M) :=
              mul_le_mul_of_nonneg_left (absoluteLogHeight_le_baseChange x_L) (by positivity)
          _ = 4 * n_L * n_M * absoluteLogHeight x_M := by ring
      -- Split on `f.natDegree = 3` vs `4 ≤ f.natDegree`
      suffices hxM_h :
          absoluteLogHeight x_M ≤
            (20 + 8 * H_roots_M + 10 * D_M) * Real.exp (C₁ * subexpPsi W₀) by
        calc
          absoluteLogHeight x
            ≤ 4 * n_L * n_M * ((20 + 8 * H_roots_M + 10 * D_M) *
                Real.exp (C₁ * subexpPsi W₀)) :=
              hx_desc.trans (mul_le_mul_of_nonneg_left hxM_h (by positivity))
          _ ≤ B_x_base * Real.exp (C₁ * subexpPsi W₀) := by
              have hextra : 0 ≤ (2 * n_L * H_roots_L) * Real.exp (C₁ * subexpPsi W₀) := by positivity
              dsimp only [B_x_base]; linarith
      rcases eq_or_lt_of_le hdeg3 with hdeg_eq3 | hdeg_gt3
      · -- Branch A: Cubic `f.natDegree = 3`
        have hcard3 : R.card = 3 := hcard_R.trans hdeg_eq3.symm
        obtain ⟨α₁, α₂, α₃, h12, h13, h23, hR_eq⟩ := Finset.card_eq_three.mp hcard3
        have hα₁_R : α₁ ∈ R := by rw [hR_eq]; simp
        have hα₂_R : α₂ ∈ R := by rw [hR_eq]; simp
        have hα₃_R : α₃ ∈ R := by rw [hR_eq]; simp
        have hfL_deg3 : f_L.natDegree = 3 := hdeg_L.trans hdeg_eq3.symm
        obtain ⟨_, hdiv1⟩ :=
          isDivisibleOutside_cubic_factor_of_sq_eq_eval hfL_deg3 hsep_L hsp_L hyL0 heq_L hα₁_R
        obtain ⟨_, hdiv2⟩ :=
          isDivisibleOutside_cubic_factor_of_sq_eq_eval hfL_deg3 hsep_L hsp_L hyL0 heq_L hα₂_R
        obtain ⟨_, hdiv3⟩ :=
          isDivisibleOutside_cubic_factor_of_sq_eq_eval hfL_deg3 hsep_L hsp_L hyL0 heq_L hα₃_R
        obtain ⟨ξ₁, hξ₁⟩ := hkum_root (x_L - α₁) hdiv1
        obtain ⟨ξ₂, hξ₂⟩ := hkum_root (x_L - α₂) hdiv2
        obtain ⟨ξ₃, hξ₃⟩ := hkum_root (x_L - α₃) hdiv3
        rw [map_sub] at hξ₁ hξ₂ hξ₃
        have hξ_int : ∀ {ξ : M} {α : L}, α ∈ R → ξ ^ 2 = x_M - φ_M α → IsSIntegral S_M ξ := by
          intro ξ α hα hsq 𝔲 h𝔲
          have hle : (𝔲 ξ) ^ 2 ≤ 1 := by
            rw [← map_pow, hsq]; exact (hxM_int.sub (hrootM_int α hα)) 𝔲 h𝔲
          by_contra hgt; push Not at hgt
          nlinarith [apply_nonneg 𝔲 ξ]
        have hξ1_int := hξ_int hα₁_R hξ₁
        have hξ2_int := hξ_int hα₂_R hξ₂
        have hξ3_int := hξ_int hα₃_R hξ₃
        have hprod12 : (ξ₁ - ξ₂) * (ξ₁ + ξ₂) = φ_M α₂ - φ_M α₁ := by
          calc (ξ₁ - ξ₂) * (ξ₁ + ξ₂) = ξ₁ ^ 2 - ξ₂ ^ 2 := by ring
            _ = φ_M α₂ - φ_M α₁ := by rw [hξ₁, hξ₂]; ring
        have hprod13 : (ξ₁ - ξ₃) * (ξ₁ + ξ₃) = φ_M α₃ - φ_M α₁ := by
          calc (ξ₁ - ξ₃) * (ξ₁ + ξ₃) = ξ₁ ^ 2 - ξ₃ ^ 2 := by ring
            _ = φ_M α₃ - φ_M α₁ := by rw [hξ₁, hξ₃]; ring
        have hprod23 : (ξ₂ - ξ₃) * (ξ₂ + ξ₃) = φ_M α₃ - φ_M α₂ := by
          calc (ξ₂ - ξ₃) * (ξ₂ + ξ₃) = ξ₂ ^ 2 - ξ₃ ^ 2 := by ring
            _ = φ_M α₃ - φ_M α₂ := by rw [hξ₂, hξ₃]; ring
        obtain ⟨hu12_m, hu12_p⟩ := IsSUnit.of_mul_isSUnit
          (hξ1_int.sub hξ2_int) (hξ1_int.add hξ2_int)
          (hprod12.symm ▸ hdiffM_unit α₂ hα₂_R α₁ hα₁_R h12.symm)
        obtain ⟨hu13_m, _⟩ := IsSUnit.of_mul_isSUnit
          (hξ1_int.sub hξ3_int) (hξ1_int.add hξ3_int)
          (hprod13.symm ▸ hdiffM_unit α₃ hα₃_R α₁ hα₁_R h13.symm)
        obtain ⟨hu23_m, hu23_p⟩ := IsSUnit.of_mul_isSUnit
          (hξ2_int.sub hξ3_int) (hξ2_int.add hξ3_int)
          (hprod23.symm ▸ hdiffM_unit α₃ hα₃_R α₂ hα₂_R h23.symm)
        let w_p : M := (ξ₁ - ξ₂) / (ξ₁ - ξ₃)
        let w_m : M := (ξ₁ + ξ₂) / (ξ₁ - ξ₃)
        have h1_wp : 1 - w_p = (ξ₂ - ξ₃) / (ξ₁ - ξ₃) := by
          dsimp only [w_p]; rw [one_sub_div hu13_m.1]; congr 1; ring
        have h1_wm : 1 - w_m = -((ξ₂ + ξ₃) / (ξ₁ - ξ₃)) := by
          dsimp only [w_m]; rw [one_sub_div hu13_m.1, ← neg_div]; congr 1; ring
        have hwp_u : IsSUnit S_M w_p := hu12_m.div hu13_m
        have h1wp_u : IsSUnit S_M (1 - w_p) := h1_wp ▸ (hu23_m.div hu13_m)
        have hwm_u : IsSUnit S_M w_m := hu12_p.div hu13_m
        have h1wm_u : IsSUnit S_M (1 - w_m) := h1_wm ▸ ((hu23_p.div hu13_m).neg)
        have hub_abc : ∀ {w : M}, IsSUnit S_M w → IsSUnit S_M (1 - w) →
            absoluteLogHeight w ≤ D_M * Real.exp (C₁ * subexpPsi W₀) := by
          intro w hwu h1wu
          have hw0 : w ≠ 0 := hwu.1
          have hw1 : w ≠ 1 := fun h => h1wu.1 (by rw [h, sub_self])
          have hrad := logarithmicRadical_le_siegelLogConductor hw0 hw1 hwu h1wu
          have hpsi_le :
              subexpPsi (max (logarithmicRadical w) 16) ≤
                subexpPsi (max (siegelLogConductor S_M) 16) :=
            subexpPsi_mono (le_max_right _ _) (max_le_max_right 16 hrad)
          have habc := uniform_number_field_abc_discriminant_polynomial
            (Module.finrank ℚ M) le_rfl hw0 hw1
          dsimp only at habc
          have hexp_w :
              Real.exp (C_M * (max (logarithmicRadical w) 16 *
                  Real.log (Real.log (max (logarithmicRadical w) 16)) /
                  Real.log (max (logarithmicRadical w) 16))) ≤
                Real.exp (C₁ * subexpPsi W₀) :=
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpsi_le hCM_pos.le)).trans hexp_SM
          exact habc.trans (mul_le_mul_of_nonneg_left hexp_w hDM_pos.le)
        have hwp_h := hub_abc hwp_u h1wp_u
        have hwm_h := hub_abc hwm_u h1wm_u
        have hsq_13 : (ξ₁ - ξ₃) ^ 2 = (φ_M α₂ - φ_M α₁) / (w_p * w_m) := by
          dsimp only [w_p, w_m]
          rw [div_mul_div_comm, ← hprod12, ← sq, div_div_eq_mul_div,
            mul_div_cancel_left₀ _ (mul_ne_zero hu12_m.1 hu12_p.1)]
        have h13_h :
            2 * absoluteLogHeight (ξ₁ - ξ₃) ≤
              1 + 2 * H_roots_M + 2 * (D_M * Real.exp (C₁ * subexpPsi W₀)) := by
          have hp := absoluteLogHeight_pow (ξ₁ - ξ₃) 2
          rw [hsq_13] at hp
          have hd := absoluteLogHeight_div_le (φ_M α₂ - φ_M α₁) (w_p * w_m)
          have hs := absoluteLogHeight_sub_le (φ_M α₂) (φ_M α₁)
          have hm := absoluteLogHeight_mul_le w_p w_m
          have ha1 : absoluteLogHeight (φ_M α₁) ≤ H_roots_M :=
            Finset.single_le_sum (fun α _ => absoluteLogHeight_nonneg (φ_M α)) hα₁_R
          have ha2 : absoluteLogHeight (φ_M α₂) ≤ H_roots_M :=
            Finset.single_le_sum (fun α _ => absoluteLogHeight_nonneg (φ_M α)) hα₂_R
          linarith [hp, hd, hs, hm, ha1, ha2, hwp_h, hwm_h, hlog2_le1]
        have hξ1_rec : ξ₁ = ((w_p + w_m) * (ξ₁ - ξ₃)) / (2 : M) := by
          dsimp only [w_p, w_m]
          have h2_ne : (2 : M) ≠ 0 := by norm_num
          rw [← add_div, div_mul_cancel₀ _ hu13_m.1, eq_div_iff h2_ne]
          ring
        have hξ1_h :
            2 * absoluteLogHeight ξ₁ ≤
              5 + 2 * H_roots_M + 6 * (D_M * Real.exp (C₁ * subexpPsi W₀)) := by
          have h1 : absoluteLogHeight ξ₁ ≤
              absoluteLogHeight ((w_p + w_m) * (ξ₁ - ξ₃)) + absoluteLogHeight (2 : M) := by
            conv_lhs => rw [hξ1_rec]
            exact absoluteLogHeight_div_le _ _
          have h2 := absoluteLogHeight_mul_le (w_p + w_m) (ξ₁ - ξ₃)
          have h3 := absoluteLogHeight_add_le w_p w_m
          have h4 : absoluteLogHeight (2 : M) ≤ 1 := by
            have hc : ((2 : ℕ) : M) = (2 : M) := by norm_num
            rw [← hc]
            exact (absoluteLogHeight_natCast_le (K := M) 2).trans (by norm_num [hlog2_le1])
          linarith [h1, h2, h3, h4, h13_h, hwp_h, hwm_h, hlog2_le1]
        have hxM_rec : x_M = φ_M α₁ + ξ₁ ^ 2 := by rw [hξ₁]; ring
        have hxM_1 := absoluteLogHeight_add_le (φ_M α₁) (ξ₁ ^ 2)
        rw [← hxM_rec, absoluteLogHeight_pow] at hxM_1
        push_cast at hxM_1
        have ha1 : absoluteLogHeight (φ_M α₁) ≤ H_roots_M :=
          Finset.single_le_sum (fun α _ => absoluteLogHeight_nonneg (φ_M α)) hα₁_R
        have hconst_exp :
            20 + 8 * H_roots_M ≤ (20 + 8 * H_roots_M) * Real.exp (C₁ * subexpPsi W₀) :=
          le_mul_of_one_le_right (by linarith) hexp_ge1
        have hDM_nn : 0 ≤ D_M * Real.exp (C₁ * subexpPsi W₀) := by positivity
        linarith [hxM_1, hξ1_h, ha1, hlog2_le1, hHrootsM_nn, hconst_exp, hDM_nn]
      · -- Branch B: Degree `≥ 4` (`4 ≤ f.natDegree`) via 4-sign Plücker identity!
        have hcard4 : 4 ≤ R.card := by omega
        obtain ⟨T₃, hT₃R, hT₃_card⟩ :=
          Finset.le_card_iff_exists_subset_card.mp (show 3 ≤ R.card by omega)
        obtain ⟨α₁, α₂, α₃, h12, h13, h23, hT₃_eq⟩ := Finset.card_eq_three.mp hT₃_card
        have hα₁_R : α₁ ∈ R := hT₃R (by rw [hT₃_eq]; simp)
        have hα₂_R : α₂ ∈ R := hT₃R (by rw [hT₃_eq]; simp)
        have hα₃_R : α₃ ∈ R := hT₃R (by rw [hT₃_eq]; simp)
        obtain ⟨α₄, hα₄_R, hα₄_not⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card (s := T₃) (t := R) (by omega)
        rw [hT₃_eq] at hα₄_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα₄_not
        obtain ⟨h41, h42, h43⟩ := hα₄_not
        have h14 : α₁ ≠ α₄ := Ne.symm h41
        have h24 : α₂ ≠ α₄ := Ne.symm h42
        have h34 : α₃ ≠ α₄ := Ne.symm h43
        obtain ⟨_, hxa1, hdiv2⟩ :=
          isDivisibleOutside_root_ratio_of_pow_eq_eval (by omega) (by omega) hsep_L hsp_L
            hyL0 heq_L hα₂_R hα₁_R
        obtain ⟨_, _, hdiv3⟩ :=
          isDivisibleOutside_root_ratio_of_pow_eq_eval (by omega) (by omega) hsep_L hsp_L
            hyL0 heq_L hα₃_R hα₁_R
        obtain ⟨_, _, hdiv4⟩ :=
          isDivisibleOutside_root_ratio_of_pow_eq_eval (by omega) (by omega) hsep_L hsp_L
            hyL0 heq_L hα₄_R hα₁_R
        obtain ⟨η₂, hsq2⟩ := hkum_root ((x_L - α₂) / (x_L - α₁)) hdiv2
        obtain ⟨η₃, hsq3⟩ := hkum_root ((x_L - α₃) / (x_L - α₁)) hdiv3
        obtain ⟨η₄, hsq4⟩ := hkum_root ((x_L - α₄) / (x_L - α₁)) hdiv4
        rw [map_div₀, map_sub, map_sub] at hsq2 hsq3 hsq4
        have hx1_M : x_M - φ_M α₁ ≠ 0 := by
          have : x_M - φ_M α₁ = φ_M (x_L - α₁) := (map_sub φ_M x_L α₁).symm
          rw [this]; exact (map_ne_zero φ_M).mpr hxa1
        have hm12 : φ_M α₁ ≠ φ_M α₂ := fun h => h12 (φ_M.injective h)
        have hm13 : φ_M α₁ ≠ φ_M α₃ := fun h => h13 (φ_M.injective h)
        have hm14 : φ_M α₁ ≠ φ_M α₄ := fun h => h14 (φ_M.injective h)
        have hm23 : φ_M α₂ ≠ φ_M α₃ := fun h => h23 (φ_M.injective h)
        have hm24 : φ_M α₂ ≠ φ_M α₄ := fun h => h24 (φ_M.injective h)
        have hm34 : φ_M α₃ ≠ φ_M α₄ := fun h => h34 (φ_M.injective h)
        have hpl := fun {e2 e4 : M}
            (he2 : e2 ^ 2 = (x_M - φ_M α₂) / (x_M - φ_M α₁))
            (he4 : e4 ^ 2 = (x_M - φ_M α₄) / (x_M - φ_M α₁)) =>
          plucker_cross_ratio_sunit_height_bound S_M hx1_M hm12 hm13 hm14 hm23 hm24 hm34
            hxM_int (hrootM_int α₁ hα₁_R) (hrootM_int α₂ hα₂_R)
            (hrootM_int α₃ hα₃_R) (hrootM_int α₄ hα₄_R)
            (hdiffM_unit α₁ hα₁_R α₂ hα₂_R h12) (hdiffM_unit α₁ hα₁_R α₃ hα₃_R h13)
            (hdiffM_unit α₁ hα₁_R α₄ hα₄_R h14) (hdiffM_unit α₂ hα₂_R α₃ hα₃_R h23)
            (hdiffM_unit α₂ hα₂_R α₄ hα₄_R h24) (hdiffM_unit α₃ hα₃_R α₄ hα₄_R h34)
            he2 hsq3 he4
        obtain ⟨hw1_0, _, hw1_b⟩ := hpl hsq2 hsq4
        obtain ⟨hw2_0, _, hw2_b⟩ := hpl hsq2 (by rw [neg_sq]; exact hsq4)
        obtain ⟨hw3_0, _, hw3_b⟩ := hpl (by rw [neg_sq]; exact hsq2) hsq4
        obtain ⟨hw4_0, _, hw4_b⟩ := hpl (by rw [neg_sq]; exact hsq2) (by rw [neg_sq]; exact hsq4)
        let w₁ := ((η₂ - 1) * (η₃ - η₄)) / ((η₃ - 1) * (η₂ - η₄))
        let w₂ := ((η₂ - 1) * (η₃ - (-η₄))) / ((η₃ - 1) * (η₂ - (-η₄)))
        let w₃ := ((-η₂ - 1) * (η₃ - η₄)) / ((η₃ - 1) * (-η₂ - η₄))
        let w₄ := ((-η₂ - 1) * (η₃ - (-η₄))) / ((η₃ - 1) * (-η₂ - (-η₄)))
        let B_W : ℝ := D_M * Real.exp (C₁ * subexpPsi W₀)
        have hBW_le : D_M * Real.exp (C_M * subexpPsi (max (siegelLogConductor S_M) 16)) ≤ B_W :=
          mul_le_mul_of_nonneg_left hexp_SM hDM_pos.le
        have hw1_h : absoluteLogHeight w₁ ≤ B_W := hw1_b.trans hBW_le
        have hw2_h : absoluteLogHeight w₂ ≤ B_W := hw2_b.trans hBW_le
        have hw3_h : absoluteLogHeight w₃ ≤ B_W := hw3_b.trans hBW_le
        have hw4_h : absoluteLogHeight w₄ ≤ B_W := hw4_b.trans hBW_le
        have hη2_diff : (η₂ - 1) * (η₂ + 1) = (φ_M α₁ - φ_M α₂) / (x_M - φ_M α₁) := by
          calc (η₂ - 1) * (η₂ + 1) = η₂ ^ 2 - 1 := by ring
            _ = (x_M - φ_M α₂) / (x_M - φ_M α₁) - 1 := by rw [hsq2]
            _ = (φ_M α₁ - φ_M α₂) / (x_M - φ_M α₁) := by rw [div_sub_one hx1_M]; congr 1; ring
        have hη2_m1 : η₂ - 1 ≠ 0 := left_ne_zero_of_mul
          (by rw [hη2_diff]; exact div_ne_zero (sub_ne_zero.mpr hm12) hx1_M)
        have hη2_p1 : η₂ + 1 ≠ 0 := right_ne_zero_of_mul
          (by rw [hη2_diff]; exact div_ne_zero (sub_ne_zero.mpr hm12) hx1_M)
        have hden1 : (η₃ - 1) * (η₂ - η₄) ≠ 0 := fun h => hw1_0 (by rw [h, div_zero])
        have hden2 : (η₃ - 1) * (η₂ - (-η₄)) ≠ 0 := fun h => hw2_0 (by rw [h, div_zero])
        have hden3 : (η₃ - 1) * (-η₂ - η₄) ≠ 0 := fun h => hw3_0 (by rw [h, div_zero])
        have hden4 : (η₃ - 1) * (-η₂ - (-η₄)) ≠ 0 := fun h => hw4_0 (by rw [h, div_zero])
        let t : M := (η₂ - 1) / (η₂ + 1)
        have h4sign : (w₁ * w₂) / (w₃ * w₄) = t ^ 2 := by
          rw [div_eq_iff (mul_ne_zero hw3_0 hw4_0)]
          dsimp only [w₁, w₂, w₃, w₄, t]
          rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
            div_eq_div_iff (mul_ne_zero hden1 hden2)
              (mul_ne_zero (pow_ne_zero 2 hη2_p1) (mul_ne_zero hden3 hden4))]
          ring
        have ht_h : absoluteLogHeight t ≤ 2 * B_W := by
          have hp := absoluteLogHeight_pow t 2
          rw [← h4sign] at hp
          have hd := absoluteLogHeight_div_le (w₁ * w₂) (w₃ * w₄)
          have hm1 := absoluteLogHeight_mul_le w₁ w₂
          have hm2 := absoluteLogHeight_mul_le w₃ w₄
          linarith [hp, hd, hm1, hm2, hw1_h, hw2_h, hw3_h, hw4_h]
        have h1_sub_t : 1 - t = (2 : M) / (η₂ + 1) := by
          dsimp only [t]; rw [one_sub_div hη2_p1]; congr 1; ring
        have h2M_ne : (2 : M) ≠ 0 := by norm_num
        have h1t_ne : 1 - t ≠ 0 := by rw [h1_sub_t]; exact div_ne_zero h2M_ne hη2_p1
        have hη2_rec : η₂ = (1 + t) / (1 - t) := by
          rw [eq_div_iff h1t_ne, h1_sub_t]
          dsimp only [t]
          rw [one_add_div hη2_p1, mul_div_assoc']
          congr 1; ring
        have hη2_h : absoluteLogHeight η₂ ≤ 2 + 4 * B_W := by
          have h1 : absoluteLogHeight η₂ ≤
              absoluteLogHeight (1 + t) + absoluteLogHeight (1 - t) := by
            conv_lhs => rw [hη2_rec]
            exact absoluteLogHeight_div_le _ _
          have h2 := absoluteLogHeight_add_le 1 t
          have h3 := absoluteLogHeight_sub_le 1 t
          rw [absoluteLogHeight_one] at h2 h3
          linarith [h1, h2, h3, ht_h, hlog2_le1]
        have hη2_sq_sub1 : η₂ ^ 2 - 1 = (φ_M α₁ - φ_M α₂) / (x_M - φ_M α₁) := by
          rw [← hη2_diff]; ring
        have hxM_rec : x_M = φ_M α₁ + (φ_M α₁ - φ_M α₂) / (η₂ ^ 2 - 1) := by
          rw [hη2_sq_sub1, div_div_eq_mul_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hm12)]
          ring
        have hxM_1 : absoluteLogHeight x_M ≤
            Real.log 2 + absoluteLogHeight (φ_M α₁) +
              absoluteLogHeight ((φ_M α₁ - φ_M α₂) / (η₂ ^ 2 - 1)) := by
          conv_lhs => rw [hxM_rec]
          exact absoluteLogHeight_add_le _ _
        have hxM_2 := absoluteLogHeight_div_le (φ_M α₁ - φ_M α₂) (η₂ ^ 2 - 1)
        have hxM_3 := absoluteLogHeight_sub_le (φ_M α₁) (φ_M α₂)
        have hxM_4 : absoluteLogHeight (η₂ ^ 2 - 1) ≤ Real.log 2 + 2 * absoluteLogHeight η₂ := by
          have hs := absoluteLogHeight_sub_le (η₂ ^ 2) 1
          rw [absoluteLogHeight_one, add_zero, absoluteLogHeight_pow] at hs; exact hs
        have ha1 : absoluteLogHeight (φ_M α₁) ≤ H_roots_M :=
          Finset.single_le_sum (fun α _ => absoluteLogHeight_nonneg (φ_M α)) hα₁_R
        have ha2 : absoluteLogHeight (φ_M α₂) ≤ H_roots_M :=
          Finset.single_le_sum (fun α _ => absoluteLogHeight_nonneg (φ_M α)) hα₂_R
        have hconst_exp :
            20 + 8 * H_roots_M ≤ (20 + 8 * H_roots_M) * Real.exp (C₁ * subexpPsi W₀) :=
          le_mul_of_one_le_right (by linarith) hexp_ge1
        have hBW_nn : 0 ≤ B_W := by dsimp only [B_W]; positivity
        dsimp only [B_W] at *
        linarith [hxM_1, hxM_2, hxM_3, hxM_4, hη2_h, ha1, ha2, hlog2_le1,
          hHrootsM_nn, hconst_exp, hBW_nn]
  -- Recover `absoluteLogHeight y` from `y ^ 2 = f.eval x`
  have hy_bound : absoluteLogHeight y ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
    have hp : (2 : ℝ) * absoluteLogHeight y = absoluteLogHeight (f.eval x) := by
      have h := absoluteLogHeight_pow y 2; rw [heq] at h; exact h.symm
    have hy_le_fx : absoluteLogHeight y ≤ absoluteLogHeight (f.eval x) := by
      linarith [hp, absoluteLogHeight_nonneg y]
    have hfx := hf_eval_h x
    have hCf_exp : C_f ≤ C_f * Real.exp (C₁ * subexpPsi W₀) :=
      le_mul_of_one_le_right hCf_nn hexp_ge1
    have hdeg_x : deg_sq * absoluteLogHeight x ≤
        (deg_sq * B_x_base) * Real.exp (C₁ * subexpPsi W₀) := by
      have hm := mul_le_mul_of_nonneg_left hx_bound hdegsq_pos.le
      linarith
    have hextra : 0 ≤ (1 + B_x_base + deg_sq) * Real.exp (C₁ * subexpPsi W₀) := by
      have hBx_nn : 0 ≤ B_x_base :=
        nonneg_of_mul_nonneg_left ((absoluteLogHeight_nonneg x).trans hx_bound) (Real.exp_pos _)
      positivity
    dsimp only [C₀]
    linarith [hy_le_fx, hfx, hCf_exp, hdeg_x, hextra]
  have hx_C0 : absoluteLogHeight x ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
    have hextra : 0 ≤ (C_f + 1 + deg_sq * (1 + B_x_base)) * Real.exp (C₁ * subexpPsi W₀) := by
      have hBx_nn : 0 ≤ B_x_base :=
        nonneg_of_mul_nonneg_left ((absoluteLogHeight_nonneg x).trans hx_bound) (Real.exp_pos _)
      positivity
    dsimp only [C₀]
    linarith [hx_bound, hextra]
  exact max_le hx_C0 hy_bound

/-- **General Weierstrass Hyperelliptic Curve Sub-Exponential Siegel Theorem
(`y^2 + P(x) y = Q(x)`, `3 ≤ (P^2 + 4 Q).natDegree`)**:
For every algebraic number field `K` and any polynomials `P, Q : K[X]` whose completed-square
discriminant polynomial `D = P ^ 2 + C 4 * Q` is separable with `3 ≤ D.natDegree` (covering all
genera `g ≥ 1`, both odd degree `2 g + 1` and even degree `2 g + 2`), there exist positive
constants `C₀, C₁ > 0` (depending only on `K`, `P`, and `Q`, completely independent of `S`, `x`,
and `y`) such that for every `S : Finset (FinitePlace K)` and every `S`-integral point
`(x, y) ∈ K × K` on `y ^ 2 + P.eval x * y = Q.eval x`,
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem weierstrass_hyperelliptic_siegel_subexponential
    {K : Type*} [Field K] [NumberField K]
    (P Q : K[X])
    (hsep : (P ^ 2 + C (4 : K) * Q).Separable)
    (hdeg3 : 3 ≤ (P ^ 2 + C (4 : K) * Q).natDegree) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        y ^ 2 + P.eval x * y = Q.eval x →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  let f : K[X] := P ^ 2 + C (4 : K) * Q
  obtain ⟨B₀, C₁, hB₀_pos, hC₁_pos, hshort⟩ :=
    short_hyperelliptic_siegel_subexponential f hsep hdeg3
  obtain ⟨hCP_nn, hP_eval⟩ := absoluteLogHeight_poly_eval_le P
  set C_P : ℝ := Real.log ((P.natDegree + 1 : ℕ) : ℝ) +
    ∑ i ∈ Finset.range (P.natDegree + 1), absoluteLogHeight (P.coeff i)
  let degP_sq : ℝ := ((P.natDegree + 1 : ℕ) : ℝ) ^ 2
  have hdegP_pos : 0 < degP_sq := by dsimp only [degP_sq]; positivity
  let C₀ : ℝ := 2 + C_P + (2 + degP_sq) * B₀
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; nlinarith only [hCP_nn, hdegP_pos, hB₀_pos]
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S x y hx_int heq => ?_⟩
  intro W₀
  let z : K := 2 * y + P.eval x
  have hz_sq : z ^ 2 = f.eval x := by
    dsimp only [z, f]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination 4 * heq
  have hmax_xz := hshort S x z hx_int hz_sq
  dsimp only at hmax_xz
  have hx_le : absoluteLogHeight x ≤ B₀ * Real.exp (C₁ * subexpPsi W₀) :=
    (le_max_left _ _).trans hmax_xz
  have hz_le : absoluteLogHeight z ≤ B₀ * Real.exp (C₁ * subexpPsi W₀) :=
    (le_max_right _ _).trans hmax_xz
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi2 := two_le_subexpPsi (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hy_rec : y = (z - P.eval x) / (2 : K) := by
    dsimp only [z]
    have h2_ne : (2 : K) ≠ 0 := by norm_num
    rw [add_sub_cancel_right, mul_div_cancel_left₀ y h2_ne]
  have hy_le : absoluteLogHeight y ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
    have h1 : absoluteLogHeight y ≤
        absoluteLogHeight (z - P.eval x) + absoluteLogHeight (2 : K) := by
      conv_lhs => rw [hy_rec]
      exact absoluteLogHeight_div_le _ _
    have h2 := absoluteLogHeight_sub_le z (P.eval x)
    have h3 := hP_eval x
    have h4 : absoluteLogHeight (2 : K) ≤ 1 := by
      have hc : ((2 : ℕ) : K) = (2 : K) := by norm_num
      rw [← hc]
      exact (absoluteLogHeight_natCast_le (K := K) 2).trans (by norm_num [hlog2_le1])
    have hc_exp : 2 + C_P ≤ (2 + C_P) * Real.exp (C₁ * subexpPsi W₀) :=
      le_mul_of_one_le_right (by linarith) hexp_ge1
    have hdeg_x : degP_sq * absoluteLogHeight x ≤
        (degP_sq * B₀) * Real.exp (C₁ * subexpPsi W₀) := by
      have hm := mul_le_mul_of_nonneg_left hx_le hdegP_pos.le
      linarith
    have hextra : 0 ≤ B₀ * Real.exp (C₁ * subexpPsi W₀) := by positivity
    dsimp only [C₀]
    linarith [h1, h2, h3, h4, hz_le, hlog2_le1, hc_exp, hdeg_x, hextra]
  have hx_C0 : absoluteLogHeight x ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
    have hextra : 0 ≤ (2 + C_P + (1 + degP_sq) * B₀) * Real.exp (C₁ * subexpPsi W₀) := by positivity
    dsimp only [C₀]
    linarith [hx_le, hextra]
  exact max_le hx_C0 hy_le


/-! ## Section 4: Conditional Arithmetic Plug-In for Uniform-Discriminant Fiber Families -/

/-- Fiber data of a bounded-degree Parshin cover over a single rational point: an algebraic number
field `M` together with a punctured value `u ∈ M \ {0, 1}` in `ℙ¹ \ {0, 1, ∞}`. -/
structure ParshinCoverFiber where
  M : Type _
  [instField : Field M]
  [instNumberField : NumberField M]
  u : M
  hu0 : u ≠ 0
  hu1 : u ≠ 1

attribute [instance] ParshinCoverFiber.instField ParshinCoverFiber.instNumberField

/-- Family of bounded-degree ramification-controlled Parshin covers assigning to each rational
point `p : Pt` a fiber `fiber p : ParshinCoverFiber` with `[M_p : ℚ] ≤ d_max`,
`|discr M_p| ≤ D_max`, `logarithmicRadical u_p ≤ R_max`, and affine height recovery
`coordHeight p ≤ A_rec * absoluteLogHeight u_p + B_rec`. -/
structure ParshinUnramifiedCoverFamily (Pt : Type*) where
  d_max : ℕ
  D_max : ℝ
  R_max : ℝ
  A_rec : ℝ
  B_rec : ℝ
  hD_ge1 : 1 ≤ D_max
  hA_nn : 0 ≤ A_rec
  fiber : Pt → ParshinCoverFiber
  hdeg : ∀ p : Pt, Module.finrank ℚ (fiber p).M ≤ d_max
  hdiscr : ∀ p : Pt, |(NumberField.discr (fiber p).M : ℝ)| ≤ D_max
  hrad : ∀ p : Pt, logarithmicRadical (fiber p).u ≤ R_max
  coordHeight : Pt → ℝ
  hrec : ∀ p : Pt, coordHeight p ≤ A_rec * absoluteLogHeight (fiber p).u + B_rec

/-- **Conditional Uniform-Discriminant Fiber Height Bound from Field-Uniform `abc`**:
Direct arithmetic plug-in of `uniform_number_field_abc_discriminant_polynomial`: given any
`ℱ : ParshinUnramifiedCoverFamily Pt` (whose uniform degree bound `d_max`, uniform discriminant
upper bound `D_max`, uniform radical bound `R_max`, and affine height-recovery step `hrec` are
assumed as structure fields, without formalizing the geometric construction of Parshin covers),
every `p : Pt` satisfies
`ℱ.coordHeight p ≤ ℱ.A_rec * (ℱ.D_max ^ C * exp (C * subexpPsi (max ℱ.R_max 16))) + ℱ.B_rec`
where `C = uniformAbcConst ℱ.d_max`. (When covers instead ramify with `log |discr M_p|` growing
linearly in `coordHeight p`, a uniform bound `D_max` is unavailable and contracting `coordHeight p`
via `hrec` requires linear small-slope control of `absoluteLogHeight` itself in `log |discr M_p|`,
as in `FieldUniformLinearAbcConjecture`.) -/
theorem parshin_cover_height_reduction_from_uniform_abc {Pt : Type*}
    (ℱ : ParshinUnramifiedCoverFamily Pt) (p : Pt) :
    let C := uniformAbcConst ℱ.d_max
    ℱ.coordHeight p ≤
      ℱ.A_rec * (ℱ.D_max ^ C * Real.exp (C * subexpPsi (max ℱ.R_max 16))) + ℱ.B_rec := by
  intro C
  have habc := uniform_number_field_abc_discriminant_polynomial
    ℱ.d_max (ℱ.hdeg p) (ℱ.fiber p).hu0 (ℱ.fiber p).hu1
  dsimp only at habc
  have hC_pos : 0 < C := uniformAbcConst_pos ℱ.d_max
  have hnM_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ (ℱ.fiber p).M : ℝ) := by
    exact_mod_cast finrank_rat_pos (ℱ.fiber p).M
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr (ℱ.fiber p).M : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr (ℱ.fiber p).M| :=
      Int.one_le_abs (NumberField.discr_ne_zero (ℱ.fiber p).M)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_le : |(NumberField.discr (ℱ.fiber p).M : ℝ)| ≤ ℱ.D_max := ℱ.hdiscr p
  have hrpow_le :
      |(NumberField.discr (ℱ.fiber p).M : ℝ)| ^
        (C / (Module.finrank ℚ (ℱ.fiber p).M : ℝ)) ≤ ℱ.D_max ^ C := by
    calc
      |(NumberField.discr (ℱ.fiber p).M : ℝ)| ^ (C / (Module.finrank ℚ (ℱ.fiber p).M : ℝ))
        ≤ ℱ.D_max ^ (C / (Module.finrank ℚ (ℱ.fiber p).M : ℝ)) :=
          Real.rpow_le_rpow (zero_le_one.trans hdiscr_ge1) hdiscr_le (by positivity)
      _ ≤ ℱ.D_max ^ C :=
          Real.rpow_le_rpow_of_exponent_le ℱ.hD_ge1
            (div_le_self hC_pos.le hnM_ge1)
  have hpsi_le :
      subexpPsi (max (logarithmicRadical (ℱ.fiber p).u) 16) ≤ subexpPsi (max ℱ.R_max 16) :=
    subexpPsi_mono (le_max_right _ _) (max_le_max_right 16 (ℱ.hrad p))
  have hexp_le :
      Real.exp (C * (max (logarithmicRadical (ℱ.fiber p).u) 16 *
          Real.log (Real.log (max (logarithmicRadical (ℱ.fiber p).u) 16)) /
          Real.log (max (logarithmicRadical (ℱ.fiber p).u) 16))) ≤
        Real.exp (C * subexpPsi (max ℱ.R_max 16)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpsi_le hC_pos.le)
  have hu_le :
      absoluteLogHeight (ℱ.fiber p).u ≤
        ℱ.D_max ^ C * Real.exp (C * subexpPsi (max ℱ.R_max 16)) :=
    habc.trans (mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le
      (Real.rpow_nonneg (zero_le_one.trans ℱ.hD_ge1) C))
  have hmul_le := mul_le_mul_of_nonneg_left hu_le ℱ.hA_nn
  linarith [ℱ.hrec p, hmul_le]

end TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
