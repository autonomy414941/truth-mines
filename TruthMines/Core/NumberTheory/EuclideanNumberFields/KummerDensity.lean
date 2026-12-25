module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TruthMines.Core.NumberTheory.ExplicitPrimeBounds.ChebyshevEffective
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.HarperCriterion
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.UniformDegreeOnePrimeBound

/-!
# Cutoff-Independent Kummer Non-Splitting Frobenius Proportion & Range 1 Chebotarev Lower Bound

This module establishes the Galois-theoretic Kummer non-splitting proportion and Range 1 Chebotarev
lower bound underlying the four-range proof of `numberField_artin_primitive_root_density_proved`
(completed in `KummerSynthesis.lean`):

1. **Primitive Fundamental Unit & Sharp Kummer Discriminant Bounds (`kummerStep_finrank_and_discr`)**:
   Extracts a basis element `ε ∈ (𝓞 K)ˣ` of the Dirichlet unit lattice (`∀ m ≥ 2, ∀ b : K, b^m ≠ ε`)
   and maximal `2`-power torsion `η ∈ (𝓞 K)ˣ` (`IsPrimitiveRoot η (2 ^ a₂)`), proves `[H_ℓ : K(ζ_ℓ)] = ℓ`
   for every prime `ℓ`, and establishes `(discr H_ℓ).natAbs ∣ (ℓ^2 * (discr K).natAbs)^{[H_ℓ : ℚ]}`
   via `aeval_derivative_mem_differentIdeal`.
2. **Cutoff-Independent Kummer Non-Splitting Frobenius Proportion (`kummer_nonsplitting_proportion_ge`)**:
   Proves a standalone uniform positive lower bound `c_K > 0` on the joint non-splitting Frobenius
   proportion in `Gal(M_Z / K₀)` across `U_2 = K₀(ξ)` (`ξ^2 = η`) and `U_ℓ = K₀(ζ_ℓ, ε^{1/ℓ})` for
   all odd primes `3 ≤ ℓ ≤ Z`, independent of the cutoff `Z : ℕ`.
3. **Range 1 Chebotarev Lower Bound (`range1_chebotarev_lower_bound`)**:
   Explicitly supplies `IsGalois ℚ M` and `Primes.frobAnalytic M` to `Primes.chebotarev M` on the
   dyadic band `B = [1/2, 1]` and descends good Frobenius places of `M` to degree-one places
   `𝔭 ∈ ones K₀ p` satisfying `∀ ℓ ≤ Z₀, ¬ failsAtPrime K₀ 𝔭 ℓ`.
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
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes
open TruthMines.Core.NumberTheory.Sieve
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds

/-! ## Section 1: Primitive Unit, Maximal `2`-Power Torsion, and Kummer Discriminant Divisibility -/

/-- Any `ℚ`-finite-dimensional `IntermediateField ℚ ℂ` is an algebraic `NumberField`. -/
lemma numberField_of_intermediateField (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] :
    NumberField L where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

instance instNumberFieldIntermediateField (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] :
    NumberField L :=
  numberField_of_intermediateField L

/-- Integrality of `x` from integrality of `x ^ m` (`0 < m`). -/
lemma isIntegral_of_pow_pos {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {m : ℕ} (hm : 0 < m) {x : S} (hx : IsIntegral R (x ^ m)) :
    IsIntegral R x := by
  rcases hx with ⟨P, hP_monic, hP_eval⟩
  by_cases hR : Nontrivial R
  · have _ : Nontrivial R := hR
    by_cases hd0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, ← hd0, hP_monic.coeff_natDegree] at hP_eval
      simp only [map_one, eval₂_one] at hP_eval
      have hsub : Subsingleton S := subsingleton_iff_zero_eq_one.mp hP_eval.symm
      exact ⟨X ^ m, monic_X_pow m, hsub.elim _ _⟩
    · refine ⟨P.comp (X ^ m), hP_monic.comp (monic_X_pow m) (by rw [natDegree_X_pow]; omega), ?_⟩
      simpa [eval₂_comp, eval₂_X_pow] using hP_eval
  · have hsubR : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have h10 : (1 : S) = 0 := by
      rw [← map_one (algebraMap R S), hsubR.elim (1 : R) 0, map_zero]
    have hsubS : Subsingleton S := subsingleton_iff_zero_eq_one.mp h10.symm
    exact ⟨X, monic_X, hsubS.elim _ _⟩

/-- Compositum of two `ℚ`-finite-dimensional `IntermediateField ℚ ℂ`s is finite-dimensional. -/
instance instFiniteDimensionalSup (A B : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] :
    FiniteDimensional ℚ ↥(A ⊔ B) := by
  let pbA := Field.powerBasisOfFiniteOfSeparable ℚ A
  let pbB := Field.powerBasisOfFiniteOfSeparable ℚ B
  let S : Set ℂ := {(pbA.gen : ℂ), (pbB.gen : ℂ)}
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have _ : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin fun z hz => by
      rcases Set.mem_insert_iff.mp hz with rfl | h2
      · exact IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral pbA.gen)
      · rw [Set.mem_singleton_iff.mp h2]
        exact IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral pbB.gen)
  have hle : A ⊔ B ≤ E := by
    refine sup_le ?_ ?_
    · intro x hx
      let A' : Subalgebra ℚ A := E.toSubalgebra.comap A.val
      have hgenA : pbA.gen ∈ A' :=
        IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _)
      have htopA : (⊤ : Subalgebra ℚ A) ≤ A' := by
        rw [← pbA.adjoin_gen_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact hgenA
      exact htopA (Algebra.mem_top : (⟨x, hx⟩ : A) ∈ ⊤)
    · intro x hx
      let B' : Subalgebra ℚ B := E.toSubalgebra.comap B.val
      have hgenB : pbB.gen ∈ B' :=
        IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have htopB : (⊤ : Subalgebra ℚ B) ≤ B' := by
        rw [← pbB.adjoin_gen_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact hgenB
      exact htopB (Algebra.mem_top : (⟨x, hx⟩ : B) ∈ ⊤)
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

/-- Adjoining a single complex element `x : ℂ` to `F : IntermediateField ℚ ℂ`. -/
abbrev adjoinComplex (F : IntermediateField ℚ ℂ) (x : ℂ) : IntermediateField ℚ ℂ :=
  F ⊔ IntermediateField.adjoin ℚ ({x} : Set ℂ)

lemma le_adjoinComplex (F : IntermediateField ℚ ℂ) (x : ℂ) : F ≤ adjoinComplex F x :=
  le_sup_left

lemma mem_adjoinComplex_self (F : IntermediateField ℚ ℂ) (x : ℂ) : x ∈ adjoinComplex F x :=
  (le_sup_right : IntermediateField.adjoin ℚ ({x} : Set ℂ) ≤ adjoinComplex F x)
    (IntermediateField.mem_adjoin_simple_self ℚ x)

lemma finiteDimensional_adjoinComplex (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    {x : ℂ} (hx : IsIntegral ℚ x) :
    FiniteDimensional ℚ (adjoinComplex F x) := by
  have _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]; exact hx)
  infer_instance
/-- Fast kernel-friendly `IsScalarTower ℚ A B` for any `ℚ`-algebras `A` and `B`
(avoiding expensive kernel `rfl` unfolding of `DivisionRing.toRatAlgebra`). -/
lemma isScalarTower_rat (A B : Type*) [Field A] [CharZero A]
    [Field B] [CharZero B] [Algebra ℚ A] [Algebra ℚ B] [Algebra A B] :
    IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq fun q => (RingHom.map_rat_algebraMap (algebraMap A B) q).symm

/-- Viewing `adjoinComplex F x` as an `F`-algebra via `IntermediateField.inclusion`, it is
generated over `F` as both an `IntermediateField` and an `Algebra` by `⟨x, mem_adjoinComplex_self F x⟩`
whenever `x` is algebraic over `ℚ`. -/
lemma adjoinComplex_adjoin_eq_top (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    {x : ℂ} (hx : IsIntegral ℚ x) :
    let E := adjoinComplex F x
    let _ : Algebra F E := (IntermediateField.inclusion (le_adjoinComplex F x)).toRingHom.toAlgebra
    IntermediateField.adjoin F ({(⟨x, mem_adjoinComplex_self F x⟩ : E)} : Set E) = ⊤ ∧
      Algebra.adjoin F ({(⟨x, mem_adjoinComplex_self F x⟩ : E)} : Set E) = ⊤ := by
  intro E _
  have _ : IsScalarTower ℚ F E := isScalarTower_rat F E
  have _ : FiniteDimensional ℚ E := finiteDimensional_adjoinComplex F hx
  have _ : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let θ : E := ⟨x, mem_adjoinComplex_self F x⟩
  let K_sub : IntermediateField F E := IntermediateField.adjoin F ({θ} : Set E)
  have hK_top : K_sub = ⊤ := by
    let φ : K_sub →ₐ[ℚ] ℂ :=
      E.val.comp
        { K_sub.val.toRingHom with
          commutes' := fun _ => rfl }
    have hE_le : E ≤ φ.fieldRange := by
      dsimp [E, adjoinComplex]
      refine sup_le ?_ ?_
      · intro y hy
        refine ⟨⟨algebraMap F E ⟨y, hy⟩, K_sub.algebraMap_mem ⟨y, hy⟩⟩, rfl⟩
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨⟨θ, IntermediateField.mem_adjoin_simple_self F θ⟩, rfl⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, hw⟩ := hE_le z.2
    have hzw : w.1 = z := Subtype.ext hw
    rw [← hzw]
    exact w.2
  refine ⟨hK_top, ?_⟩
  have hsub :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := F) θ)
  dsimp [K_sub] at hK_top
  rw [← hsub, hK_top]; rfl

/-- **Primitive Dirichlet Unit-Lattice Generator**:
every algebraic number field `K` with `Infinite (𝓞 K)ˣ` admits a unit `ε : (𝓞 K)ˣ` that is not an
`m`-th power in `K` for any integer `m ≥ 2` (`∀ m ≥ 2, ∀ b : K, b ^ m ≠ (ε : K)`). -/
lemma exists_primitive_unit (K : Type*) [Field K] [NumberField K] [Infinite (𝓞 K)ˣ] :
    ∃ ε : (𝓞 K)ˣ, ∀ m : ℕ, 2 ≤ m → ∀ b : K, b ^ m ≠ (ε : K) := by
  let L_unit := NumberField.Units.unitLattice K
  let bZ := NumberField.Units.basisUnitLattice K
  -- Show `0 < NumberField.Units.rank K` since `(𝓞 K)ˣ` is infinite while `torsion K` is finite
  have hrank_pos : 0 < NumberField.Units.rank K := by
    by_contra h0
    have hr0 : NumberField.Units.rank K = 0 := by omega
    have hall_tors : ∀ u : (𝓞 K)ˣ, u ∈ NumberField.Units.torsion K := by
      intro u
      let v_log : L_unit :=
        ⟨NumberField.Units.logEmbedding K (Additive.ofMul u), ⟨Additive.ofMul u, trivial, rfl⟩⟩
      have hv_zero : v_log = 0 := by
        rw [← bZ.sum_repr v_log]
        exact Finset.sum_eq_zero fun idx _ =>
          False.elim (Nat.not_lt_zero idx.1 (hr0 ▸ idx.2))
      exact NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mp
        (congrArg Subtype.val hv_zero)
    have _ : Finite (𝓞 K)ˣ :=
      Finite.of_injective (fun u : (𝓞 K)ˣ => (⟨u, hall_tors u⟩ : NumberField.Units.torsion K))
        fun _ _ h => congrArg Subtype.val h
    exact not_finite (𝓞 K)ˣ
  let idx₀ : Fin (NumberField.Units.rank K) := ⟨0, hrank_pos⟩
  rcases (bZ idx₀).property with ⟨u_add, -, hu_add⟩
  let ε : (𝓞 K)ˣ := Additive.toMul u_add
  refine ⟨ε, fun m hm b hb => ?_⟩
  have hm_pos : 0 < m := by omega
  have hε_ne : ((ε : 𝓞 K) : K) ≠ 0 := by
    intro h0
    apply Units.ne_zero ε
    exact RingOfIntegers.coe_injective h0
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow hm_pos.ne'] at hb
    exact hε_ne hb.symm
  -- Show `b` and `b⁻¹` are integral over `ℤ`, hence `b` comes from a unit `v : (𝓞 K)ˣ`
  have hb_int : IsIntegral ℤ b :=
    isIntegral_of_pow_pos hm_pos (hb.symm ▸ (ε : 𝓞 K).2)
  have hbinv_int : IsIntegral ℤ b⁻¹ := by
    have hint_εinv : IsIntegral ℤ (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2
    have hcoe_inv : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = ((ε : 𝓞 K) : K)⁻¹ := by
      apply mul_left_cancel₀ hε_ne
      rw [mul_inv_cancel₀ hε_ne]
      change (algebraMap (𝓞 K) K) (ε : 𝓞 K) * (algebraMap (𝓞 K) K) ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1
      rw [← map_mul, Units.mul_inv, map_one]
    have hpow_inv : (b⁻¹) ^ m = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      rw [inv_pow, hb, hcoe_inv]
    exact isIntegral_of_pow_pos hm_pos (hpow_inv.symm ▸ hint_εinv)
  let v : (𝓞 K)ˣ :=
    { val := ⟨b, hb_int⟩
      inv := ⟨b⁻¹, hbinv_int⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hb_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ hb_ne) }
  have hv_pow : v ^ m = ε := by
    apply Units.ext
    apply RingOfIntegers.coe_injective
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact hb
  let v_lat : L_unit :=
    ⟨NumberField.Units.logEmbedding K (Additive.ofMul v), ⟨Additive.ofMul v, trivial, rfl⟩⟩
  have hlat_eq : bZ idx₀ = m • v_lat := by
    apply Subtype.ext
    change (bZ idx₀ : NumberField.Units.dirichletUnitTheorem.logSpace K) =
      m • NumberField.Units.logEmbedding K (Additive.ofMul v)
    have hu_eq : NumberField.Units.logEmbedding K u_add =
        (bZ idx₀ : NumberField.Units.dirichletUnitTheorem.logSpace K) := hu_add
    rw [← hu_eq, ← map_nsmul]
    have hmul_eq : m • Additive.ofMul v = u_add := by
      change Additive.ofMul (v ^ m) = Additive.ofMul ε
      rw [hv_pow]
    rw [hmul_eq]
  have hrepr := congrArg (fun z : L_unit => bZ.repr z idx₀) hlat_eq
  rw [bZ.repr_self, Finsupp.single_eq_same, map_nsmul, Finsupp.coe_smul, Pi.smul_apply,
    nsmul_eq_mul] at hrepr
  have hge : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdvd : (m : ℤ) ∣ 1 := ⟨bZ.repr v_lat idx₀, hrepr⟩
  have hle1 : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  omega

/-- **Maximal `2`-Power Root of Unity in a Number Field**:
every algebraic number field `K` admits `a₂ ≥ 1` and a unit `η : (𝓞 K)ˣ` such that `η` is a
primitive `2 ^ a₂`-th root of unity in `K`, `K` contains no primitive `2 ^ (a₂ + 1)`-th root of
unity, and `(η : K)` is not a square in `K`. -/
lemma exists_max_two_pow_primitiveRoot (K : Type*) [Field K] [NumberField K] :
    ∃ (a₂ : ℕ) (η : (𝓞 K)ˣ),
      1 ≤ a₂ ∧
      IsPrimitiveRoot (η : K) (2 ^ a₂) ∧
      (∀ z : K, ¬ IsPrimitiveRoot z (2 ^ (a₂ + 1))) ∧
      (∀ b : K, b ^ 2 ≠ (η : K)) := by
  -- Every `2^a`-th root of unity in `K` lies in the finite set `S_K` of norm-1 algebraic integers
  let S_K : Set K := {z : K | IsIntegral ℤ z ∧ ∀ φ : (K →+* ℂ), ‖φ z‖ ≤ 1}
  have hSK_fin : S_K.Finite := NumberField.Embeddings.finite_of_norm_le K ℂ 1
  have hprim_bound : ∀ a : ℕ, (∃ z : K, IsPrimitiveRoot z (2 ^ a)) → a ≤ hSK_fin.toFinset.card := by
    intro a ⟨z, hz⟩
    have hpow_pos : 0 < 2 ^ a := pow_pos zero_lt_two a
    let f : Fin (2 ^ a) → K := fun j => z ^ (j : ℕ)
    have hf_mem : ∀ j : Fin (2 ^ a), f j ∈ hSK_fin.toFinset := by
      intro j
      rw [Set.Finite.mem_toFinset]
      have hz_pow1 : (f j) ^ (2 ^ a) = 1 := by
        dsimp [f]
        rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      refine ⟨isIntegral_of_pow_pos hpow_pos (hz_pow1 ▸ isIntegral_one), fun φ => ?_⟩
      have hn : ‖φ (f j)‖ ^ (2 ^ a) = 1 := by
        rw [← norm_pow, ← map_pow, hz_pow1, map_one, norm_one]
      by_contra hgt
      push Not at hgt
      have : 1 < ‖φ (f j)‖ ^ (2 ^ a) := one_lt_pow₀ hgt hpow_pos.ne'
      linarith
    have hf_inj : Function.Injective f := by
      intro i j hij
      ext
      exact hz.pow_inj i.2 j.2 hij
    have hcard : 2 ^ a ≤ hSK_fin.toFinset.card := by
      have hsub : (Finset.univ.image f) ⊆ hSK_fin.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
        exact hf_mem j
      simpa [Finset.card_image_of_injective _ hf_inj] using Finset.card_le_card hsub
    exact (Nat.lt_two_pow_self (n := a)).le.trans hcard
  let M : ℕ := hSK_fin.toFinset.card + 1
  let good : Finset ℕ := (Finset.Icc 1 M).filter (fun a => ∃ z : K, IsPrimitiveRoot z (2 ^ a))
  have h1_mem : 1 ∈ good := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, by dsimp [M]; omega⟩, ⟨(-1 : K), ?_⟩⟩
    rw [pow_one]
    exact IsPrimitiveRoot.neg_one (p := 0) (by norm_num : (0 : ℕ) ≠ 2)
  let a₂ : ℕ := good.max' ⟨1, h1_mem⟩
  have ha₂_mem : a₂ ∈ good := Finset.max'_mem good ⟨1, h1_mem⟩
  have ha₂_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂_mem).1).1
  obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp ha₂_mem).2
  have hno_succ : ∀ z : K, ¬ IsPrimitiveRoot z (2 ^ (a₂ + 1)) := by
    intro z hz
    have hle : a₂ + 1 ≤ hSK_fin.toFinset.card := hprim_bound (a₂ + 1) ⟨z, hz⟩
    have hmem : a₂ + 1 ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [M]; omega⟩, ⟨z, hz⟩⟩
    have hmax : a₂ + 1 ≤ a₂ := Finset.le_max' good (a₂ + 1) hmem
    omega
  -- Package `z₀` as a unit `η : (𝓞 K)ˣ`
  have hpow_pos : 0 < 2 ^ a₂ := pow_pos zero_lt_two a₂
  have hz₀_int : IsIntegral ℤ z₀ :=
    isIntegral_of_pow_pos hpow_pos (hz₀.pow_eq_one ▸ isIntegral_one)
  have hz₀_ne : z₀ ≠ 0 := hz₀.ne_zero hpow_pos.ne'
  have hz₀_inv_pow : (z₀⁻¹) ^ (2 ^ a₂) = 1 := by
    rw [inv_pow, hz₀.pow_eq_one, inv_one]
  have hz₀_inv_int : IsIntegral ℤ z₀⁻¹ :=
    isIntegral_of_pow_pos hpow_pos (hz₀_inv_pow ▸ isIntegral_one)
  let η : (𝓞 K)ˣ :=
    { val := ⟨z₀, hz₀_int⟩
      inv := ⟨z₀⁻¹, hz₀_inv_int⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hz₀_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ hz₀_ne) }
  refine ⟨a₂, η, ha₂_ge1, hz₀, hno_succ, fun b hb => ?_⟩
  change b ^ 2 = z₀ at hb
  -- If `b ^ 2 = z₀`, then `b` is a primitive `2 ^ (a₂ + 1)`-th root of unity!
  have hb_prim : IsPrimitiveRoot b (2 ^ (a₂ + 1)) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl => ?_⟩
    · rw [pow_succ', pow_mul, hb]
      exact hz₀.pow_eq_one
    · by_cases heven : 2 ∣ l
      · rcases heven with ⟨k, rfl⟩
        rw [pow_mul, hb] at hl
        have hdvd : 2 ^ a₂ ∣ k := hz₀.dvd_of_pow_eq_one k hl
        rw [pow_succ']
        exact mul_dvd_mul_left 2 hdvd
      · -- `l` odd and `b ^ l = 1` implies `z₀ ^ l = (b ^ 2) ^ l = (b ^ l) ^ 2 = 1`, so `2 ^ a₂ ∣ l`, impossible!
        have hz_l : z₀ ^ l = 1 := by
          rw [← hb, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
        have hdvd : 2 ^ a₂ ∣ l := hz₀.dvd_of_pow_eq_one l hz_l
        have h2_dvd : 2 ∣ 2 ^ a₂ := dvd_pow_self 2 (by omega)
        exact False.elim (heven (h2_dvd.trans hdvd))
  exact hno_succ b hb_prim

/-- **Monogenic Radical Extension Different Containment**:
for any extension of algebraic number fields `F ⊆ E`, integer `m ≥ 1`, unit `u : (𝓞 F)ˣ`, and
generator `θ : 𝓞 E` with `θ ^ m = algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F)` and `F[θ] = ⊤`, we have
`(m : 𝓞 E) ∈ differentIdeal (𝓞 F) (𝓞 E)`. -/
lemma natCast_mem_differentIdeal_of_pow_eq_unit
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {m : ℕ} (hm : 1 ≤ m) (u : (𝓞 F)ˣ) (θ : 𝓞 E)
    (hpow : θ ^ m = algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F))
    (hgen : Algebra.adjoin F ({(algebraMap (𝓞 E) E) θ} : Set E) = ⊤) :
    (m : 𝓞 E) ∈ differentIdeal (𝓞 F) (𝓞 E) := by
  have _ : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.map_rat_algebraMap (algebraMap F E)]
  have _ : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have _ : Algebra.IsSeparable F E := Algebra.IsSeparable.of_integral F E
  have hint : IsIntegral (𝓞 F) θ := Algebra.IsIntegral.isIntegral θ
  have haeval : aeval θ (X ^ m - C (u : 𝓞 F)) = 0 := by
    simp [map_sub, map_pow, hpow, Algebra.algebraMap_eq_smul_one]
  obtain ⟨R, hR⟩ := minpoly.isIntegrallyClosed_dvd hint haeval
  have hderiv := congrArg (fun P : (𝓞 F)[X] => aeval θ (derivative P)) hR
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul,
    map_mul, map_add, map_natCast, map_pow, aeval_X, minpoly.aeval, zero_mul, add_zero] at hderiv
  have hm_sub : θ ^ (m - 1) * θ = algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F) := by
    rw [← pow_succ, Nat.sub_add_cancel hm, hpow]
  have hu_inv :
      algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F) * algebraMap (𝓞 F) (𝓞 E) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hm_eq :
      (m : 𝓞 E) =
        aeval θ (derivative (minpoly (𝓞 F) θ)) *
          (aeval θ R * θ * algebraMap (𝓞 F) (𝓞 E) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) := by
    calc
      (m : 𝓞 E) = (m : 𝓞 E) * 1 := (mul_one _).symm
      _ = (m : 𝓞 E) * (algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F) *
            algebraMap (𝓞 F) (𝓞 E) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) := by rw [hu_inv]
      _ = ((m : 𝓞 E) * θ ^ (m - 1)) * θ *
            algebraMap (𝓞 F) (𝓞 E) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by
          rw [← hm_sub]; ring
      _ = aeval θ (derivative (minpoly (𝓞 F) θ)) *
            (aeval θ R * θ * algebraMap (𝓞 F) (𝓞 E) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) := by
          rw [hderiv]; ring
  rw [hm_eq]
  exact (differentIdeal (𝓞 F) (𝓞 E)).mul_mem_right _
    (aeval_derivative_mem_differentIdeal (𝓞 F) F E θ hgen)

/-- If `(N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)`, then `(NumberField.discr E).natAbs ∣ N ^ [E : ℚ]`. -/
lemma natAbs_discr_dvd_of_natCast_mem_differentIdeal_int
    {E : Type*} [Field E] [NumberField E] {N : ℕ}
    (hmem : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    (NumberField.discr E).natAbs ∣ N ^ (Module.finrank ℚ E) := by
  have hdvd_ideal :
      differentIdeal ℤ (𝓞 E) ∣ Ideal.span ({(N : 𝓞 E)} : Set (𝓞 E)) :=
    Ideal.dvd_iff_le.mpr ((differentIdeal ℤ (𝓞 E)).span_singleton_le_iff_mem.mpr hmem)
  rcases hdvd_ideal with ⟨Q, hQ⟩
  have hnorm := congrArg Ideal.absNorm hQ
  rw [map_mul, NumberField.absNorm_differentIdeal E (𝓞 E), Ideal.absNorm_span_natCast,
    NumberField.RingOfIntegers.rank] at hnorm
  exact ⟨Ideal.absNorm Q, hnorm⟩

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
/-- Multiplying a relative different element `(m : 𝓞 E)` by an absolute different element
`(N : 𝓞 F)` puts `((m * N : ℕ) : 𝓞 E)` into `differentIdeal ℤ (𝓞 E)`. -/
lemma natCast_mul_mem_differentIdeal_int
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {m N : ℕ} (hm : (m : 𝓞 E) ∈ differentIdeal (𝓞 F) (𝓞 E))
    (hN : (N : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F)) :
    (((m * N : ℕ) : 𝓞 E)) ∈ differentIdeal ℤ (𝓞 E) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E), Nat.cast_mul]
  refine Ideal.mul_mem_mul hm ?_
  simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 E)) hN

/-- **Monogenic Radical Extension Discriminant Divisibility**:
for any extension of algebraic number fields `F ⊆ E`, integer `m ≥ 1`, unit `u : (𝓞 F)ˣ`, and
generator `θ : 𝓞 E` with `θ ^ m = algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F)` and `F[θ] = ⊤`, we have
`(NumberField.discr E).natAbs ∣ (m * (NumberField.discr F).natAbs) ^ (Module.finrank ℚ E)`. -/
lemma natAbs_discr_dvd_of_pow_eq_unit
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {m : ℕ} (hm : 1 ≤ m) (u : (𝓞 F)ˣ) (θ : 𝓞 E)
    (hpow : θ ^ m = algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F))
    (hgen : Algebra.adjoin F ({(algebraMap (𝓞 E) E) θ} : Set E) = ⊤) :
    (NumberField.discr E).natAbs ∣ (m * (NumberField.discr F).natAbs) ^ (Module.finrank ℚ E) := by
  have hm_mem := natCast_mem_differentIdeal_of_pow_eq_unit hm u θ hpow hgen
  have hdF_mem : (((NumberField.discr F).natAbs : ℕ) : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F) := by
    rw [← NumberField.absNorm_differentIdeal F (𝓞 F)]
    exact Ideal.absNorm_mem (differentIdeal ℤ (𝓞 F))
  exact natAbs_discr_dvd_of_natCast_mem_differentIdeal_int
    (natCast_mul_mem_differentIdeal_int hm_mem hdF_mem)

/-- Two-step monogenic radical tower discriminant divisibility on abstract number fields
(preventing `RingOfIntegers.instAlgebra` from unfolding concrete `IntermediateField` towers). -/
lemma natAbs_discr_dvd_of_two_step_generators
    {K F E : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra K F] [Algebra F E]
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (u : (𝓞 K)ˣ) (ζ : F) (α : E)
    (hζ_pow : ζ ^ m₁ = 1)
    (hζ_gen : Algebra.adjoin K ({ζ} : Set F) = ⊤)
    (hα_pow : α ^ m₂ = algebraMap F E (algebraMap K F (u : K)))
    (hα_gen : Algebra.adjoin F ({α} : Set E) = ⊤) :
    (NumberField.discr E).natAbs ∣
      (m₂ * m₁ * (NumberField.discr K).natAbs) ^ (Module.finrank ℚ E) := by
  have _ : IsScalarTower (𝓞 K) (𝓞 F) F := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq' rfl
  let θ₁ : 𝓞 F := ⟨ζ, isIntegral_of_pow_pos (m := m₁) (by omega) (hζ_pow ▸ isIntegral_one)⟩
  have hpow₁ : θ₁ ^ m₁ = algebraMap (𝓞 K) (𝓞 F) ((1 : (𝓞 K)ˣ) : 𝓞 K) := by
    apply RingOfIntegers.coe_injective
    rw [Units.val_one, map_one, map_pow, map_one]
    exact hζ_pow
  have hmem₁ : (m₁ : 𝓞 F) ∈ differentIdeal (𝓞 K) (𝓞 F) :=
    natCast_mem_differentIdeal_of_pow_eq_unit hm₁ (1 : (𝓞 K)ˣ) θ₁ hpow₁ hζ_gen
  let u_F : (𝓞 F)ˣ := Units.map (algebraMap (𝓞 K) (𝓞 F)).toMonoidHom u
  have hα_int : IsIntegral ℤ α :=
    isIntegral_of_pow_pos (m := m₂) (by omega) (by
      rw [hα_pow]
      exact IsIntegral.map (algebraMap F E).toIntAlgHom
        (IsIntegral.map (algebraMap K F).toIntAlgHom (u : 𝓞 K).2))
  let θ₂ : 𝓞 E := ⟨α, hα_int⟩
  have hpow₂ : θ₂ ^ m₂ = algebraMap (𝓞 F) (𝓞 E) (u_F : 𝓞 F) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    have hrhs :
        algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) (u_F : 𝓞 F)) =
          algebraMap F E (algebraMap K F (u : K)) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
        IsScalarTower.algebraMap_apply (𝓞 F) F E]
      change algebraMap F E (algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) (u : 𝓞 K))) =
        algebraMap F E (algebraMap K F (algebraMap (𝓞 K) K (u : 𝓞 K)))
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F,
        IsScalarTower.algebraMap_apply (𝓞 K) K F]
    rw [hrhs]
    exact hα_pow
  have hmem₂ : (m₂ : 𝓞 E) ∈ differentIdeal (𝓞 F) (𝓞 E) :=
    natCast_mem_differentIdeal_of_pow_eq_unit hm₂ u_F θ₂ hpow₂ hα_gen
  have hdK_mem : (((NumberField.discr K).natAbs : ℕ) : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
    rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
    exact Ideal.absNorm_mem (differentIdeal ℤ (𝓞 K))
  have hmem_F := natCast_mul_mem_differentIdeal_int hmem₁ hdK_mem
  have hmem_E := natCast_mul_mem_differentIdeal_int hmem₂ hmem_F
  rw [← Nat.mul_assoc] at hmem_E
  exact natAbs_discr_dvd_of_natCast_mem_differentIdeal_int hmem_E

/-- Canonical complex primitive `n`-th root of unity `exp (2 π i / n)`. -/
def primRootComplex (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

lemma isPrimitiveRoot_primRootComplex {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (primRootComplex n) n :=
  Complex.isPrimitiveRoot_exp n hn

lemma isIntegral_primRootComplex {n : ℕ} (hn : n ≠ 0) :
    IsIntegral ℤ (primRootComplex n) :=
  isIntegral_of_pow_pos (Nat.pos_of_ne_zero hn)
    ((isPrimitiveRoot_primRootComplex hn).pow_eq_one ▸ isIntegral_one)

lemma isIntegral_rat_primRootComplex {n : ℕ} (hn : n ≠ 0) :
    IsIntegral ℚ (primRootComplex n) :=
  IsIntegral.tower_top (isIntegral_primRootComplex hn)

/-- The `n`-th cyclotomic subfield `ℚ(ζ_n) ⊆ ℂ` (`n ≠ 0`). -/
abbrev ratCyclotomicField (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({primRootComplex n} : Set ℂ)

instance instFiniteDimensionalRatCyclotomic (n : ℕ) [NeZero n] :
    FiniteDimensional ℚ (ratCyclotomicField n) :=
  IntermediateField.finiteDimensional_adjoin fun z hz => by
    rw [Set.mem_singleton_iff.mp hz]
    exact isIntegral_rat_primRootComplex (NeZero.ne n)

/-- Degree, Galois property, and discriminant prime factors of `ℚ(ζ_ℓ) ⊆ ℂ` for prime `ℓ`. -/
lemma finrank_and_galois_rat_cyclotomic {ℓ : ℕ} (hℓ : ℓ.Prime) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    IsGalois ℚ (ratCyclotomicField ℓ) ∧
      Module.finrank ℚ (ratCyclotomicField ℓ) = ℓ - 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr (ratCyclotomicField ℓ)).natAbs → p = ℓ := by
  intro _
  let Q_ℓ := ratCyclotomicField ℓ
  have _ : NeZero (ℓ : ℚ) := ⟨Nat.cast_ne_zero.mpr hℓ.ne_zero⟩
  have hζ : IsPrimitiveRoot (primRootComplex ℓ) ℓ := isPrimitiveRoot_primRootComplex hℓ.ne_zero
  have hint : IsIntegral ℚ (primRootComplex ℓ) := isIntegral_rat_primRootComplex hℓ.ne_zero
  have hmin : minpoly ℚ (primRootComplex ℓ) = Polynomial.cyclotomic ℓ ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hℓ.pos)).symm
  have hdeg : Module.finrank ℚ Q_ℓ = ℓ - 1 := by
    dsimp [Q_ℓ, ratCyclotomicField]
    rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime hℓ]
  -- `Q_ℓ` is the splitting field of `X ^ ℓ - 1` over `ℚ`
  have hQ_eq_rootSet :
      Q_ℓ = IntermediateField.adjoin ℚ (((X : ℚ[X]) ^ ℓ - 1).rootSet ℂ) := by
    apply le_antisymm
    · dsimp [Q_ℓ, ratCyclotomicField]
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      refine IntermediateField.subset_adjoin ℚ _ ?_
      rw [mem_rootSet_of_ne (by
        simpa using X_pow_sub_C_ne_zero hℓ.pos (1 : ℚ))]
      simp [hζ.pow_eq_one]
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [mem_rootSet_of_ne (by simpa using X_pow_sub_C_ne_zero hℓ.pos (1 : ℚ))] at hz
      have hz_pow : z ^ ℓ = 1 := by
        have : z ^ ℓ - 1 = 0 := by simpa using hz
        exact sub_eq_zero.mp this
      have hprod := X_pow_sub_C_eq_prod hζ hℓ.pos (one_pow ℓ)
      have heval : Polynomial.eval z ((X : ℂ[X]) ^ ℓ - C (1 : ℂ)) = 0 := by
        simp [hz_pow]
      rw [hprod, Polynomial.eval_prod] at heval
      rcases Finset.prod_eq_zero_iff.mp heval with ⟨j, -, hj⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one,
        sub_eq_zero] at hj
      rw [hj]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (primRootComplex ℓ)) j
  have hgal : IsGalois ℚ Q_ℓ := by
    let P0 : ℚ[X] := X ^ ℓ - 1
    let L0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P0.rootSet ℂ)
    have hsplit : (P0.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
    have _ : Polynomial.IsSplittingField ℚ L0 P0 :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit
    have _ : Normal ℚ L0 := Normal.of_isSplittingField P0
    have _ : FiniteDimensional ℚ L0 :=
      Polynomial.IsSplittingField.finiteDimensional L0 P0
    have _ : Algebra.IsSeparable ℚ L0 := Algebra.IsSeparable.of_integral ℚ L0
    have hgal0 : IsGalois ℚ L0 := {}
    have hEq : Q_ℓ = L0 := hQ_eq_rootSet
    exact hEq ▸ hgal0
  refine ⟨hgal, hdeg, fun p hp hp_dvd => ?_⟩
  let ζ_Q : Q_ℓ := ⟨primRootComplex ℓ, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hζ_Q_pow : ζ_Q ^ ℓ = 1 := Subtype.ext hζ.pow_eq_one
  let θ_Q : 𝓞 Q_ℓ := ⟨ζ_Q, isIntegral_of_pow_pos hℓ.pos (hζ_Q_pow ▸ isIntegral_one)⟩
  have hpow_θ : θ_Q ^ ℓ = algebraMap (𝓞 ℚ) (𝓞 Q_ℓ) ((1 : (𝓞 ℚ)ˣ) : 𝓞 ℚ) := by
    rw [Units.val_one, map_one]
    exact Subtype.ext hζ_Q_pow
  have hgen_θ : Algebra.adjoin ℚ ({(algebraMap (𝓞 Q_ℓ) Q_ℓ) θ_Q} : Set Q_ℓ) = ⊤ := by
    have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ((algebraMap (𝓞 Q_ℓ) Q_ℓ) θ_Q))
    have htop_if : IntermediateField.adjoin ℚ ({(algebraMap (𝓞 Q_ℓ) Q_ℓ) θ_Q} : Set Q_ℓ) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let J : IntermediateField ℚ ℂ :=
        (IntermediateField.adjoin ℚ ({(algebraMap (𝓞 Q_ℓ) Q_ℓ) θ_Q} : Set Q_ℓ)).map Q_ℓ.val
      have hQ_le_J : Q_ℓ ≤ J := by
        dsimp [Q_ℓ, ratCyclotomicField]
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨(algebraMap (𝓞 Q_ℓ) Q_ℓ) θ_Q,
          IntermediateField.mem_adjoin_simple_self ℚ _, rfl⟩
      obtain ⟨w, hw_mem, hw_eq⟩ := hQ_le_J y.2
      have : w = y := Subtype.ext hw_eq
      exact this ▸ hw_mem
    rw [← hsub, htop_if]
    rfl
  have hdvd := natAbs_discr_dvd_of_pow_eq_unit hℓ.one_le (1 : (𝓞 ℚ)ˣ) θ_Q hpow_θ hgen_θ
  rw [NumberField.discr_rat, Int.natAbs_one, mul_one] at hdvd
  have hp_dvd_ℓ : p ∣ ℓ := hp.dvd_of_dvd_pow (hp_dvd.trans hdvd)
  exact ((hℓ.dvd_iff_eq hp.ne_one).mp hp_dvd_ℓ).symm

/-- Choice of a complex `m`-th root (`m ≥ 1`) of any `z : ℂ`, integral over `ℤ` (and `ℚ`) whenever
`z` is integral over `ℤ`. -/
lemma exists_complex_nth_root {m : ℕ} (hm : 1 ≤ m) (z : ℂ) (hz_int : IsIntegral ℤ z) :
    ∃ α : ℂ, α ^ m = z ∧ IsIntegral ℤ α ∧ IsIntegral ℚ α := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z (by omega : 0 < m)
  have hintZ : IsIntegral ℤ α := isIntegral_of_pow_pos (by omega) (hα.symm ▸ hz_int)
  exact ⟨α, hα, hintZ, IsIntegral.tower_top hintZ⟩

/-- Cyclotomic base `K₀(ζ_ℓ)` of the `ℓ`-th Kummer extension over `K₀ : IntermediateField ℚ ℂ`. -/
def kummerCyclotomic (K₀ : IntermediateField ℚ ℂ) (ℓ : ℕ) : IntermediateField ℚ ℂ :=
  adjoinComplex K₀ (primRootComplex ℓ)

/-- Full `ℓ`-th Kummer extension `K₀(ζ_ℓ, α)` over `K₀ : IntermediateField ℚ ℂ`. -/
def kummerStep (K₀ : IntermediateField ℚ ℂ) (ℓ : ℕ) (α : ℂ) : IntermediateField ℚ ℂ :=
  adjoinComplex (kummerCyclotomic K₀ ℓ) α

lemma le_kummerCyclotomic (K₀ : IntermediateField ℚ ℂ) (ℓ : ℕ) :
    K₀ ≤ kummerCyclotomic K₀ ℓ :=
  le_adjoinComplex K₀ (primRootComplex ℓ)

lemma kummerCyclotomic_le_kummerStep (K₀ : IntermediateField ℚ ℂ) (ℓ : ℕ) (α : ℂ) :
    kummerCyclotomic K₀ ℓ ≤ kummerStep K₀ ℓ α :=
  le_adjoinComplex (kummerCyclotomic K₀ ℓ) α

lemma le_kummerStep (K₀ : IntermediateField ℚ ℂ) (ℓ : ℕ) (α : ℂ) :
    K₀ ≤ kummerStep K₀ ℓ α :=
  (le_kummerCyclotomic K₀ ℓ).trans (kummerCyclotomic_le_kummerStep K₀ ℓ α)

/-- Finite-dimensionality of `kummerCyclotomic K₀ ℓ` (`ℓ ≠ 0`) and `kummerStep K₀ ℓ α`. -/
lemma finiteDimensional_kummerStep
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (ε : (𝓞 K₀)ˣ) {ℓ : ℕ} (hℓ : ℓ.Prime) {α : ℂ} (hα : α ^ ℓ = ((ε : K₀) : ℂ)) :
    FiniteDimensional ℚ (kummerCyclotomic K₀ ℓ) ∧
      FiniteDimensional ℚ (kummerStep K₀ ℓ α) := by
  have hfdC : FiniteDimensional ℚ (kummerCyclotomic K₀ ℓ) :=
    finiteDimensional_adjoinComplex K₀ (isIntegral_rat_primRootComplex hℓ.ne_zero)
  have hint_ε_Z : IsIntegral ℤ (((ε : K₀) : ℂ)) :=
    IsIntegral.map K₀.val.toRingHom.toIntAlgHom (ε : 𝓞 K₀).2
  have hint_α_Q : IsIntegral ℚ α :=
    IsIntegral.tower_top (isIntegral_of_pow_pos hℓ.pos (hα.symm ▸ hint_ε_Z))
  exact ⟨hfdC, @finiteDimensional_adjoinComplex (kummerCyclotomic K₀ ℓ) hfdC α hint_α_Q⟩

/-- Abstract Kummer tower step on bare `Type*` number fields `K₀ ⊆ C ⊆ H`
(keeping `K₀, C, H` abstract so neither the elaborator nor the kernel ever unfolds `IntermediateField`
suprema during polynomial, Galois, or different-ideal checking). -/
lemma abstract_kummerStep_props
    {K₀ C H : Type*} [Field K₀] [NumberField K₀] [Field C] [NumberField C]
    [Field H] [NumberField H] [Algebra K₀ C] [Algebra C H] [Algebra K₀ H]
    [IsScalarTower K₀ C H]
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀))
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (ζ : C) (hζ : IsPrimitiveRoot ζ ℓ)
    (hC_if : IntermediateField.adjoin K₀ ({ζ} : Set C) = ⊤)
    (hC_alg : Algebra.adjoin K₀ ({ζ} : Set C) = ⊤)
    (α : H) (hα : α ^ ℓ = algebraMap C H (algebraMap K₀ C (ε : K₀)))
    (hH_if : IntermediateField.adjoin C ({α} : Set H) = ⊤)
    (hH_alg : Algebra.adjoin C ({α} : Set H) = ⊤) :
    IsGalois K₀ H ∧
      Module.finrank C H = ℓ ∧
      (NumberField.discr H).natAbs ∣
        (ℓ ^ 2 * (NumberField.discr K₀).natAbs) ^ (Module.finrank ℚ H) := by
  have _ : IsScalarTower ℚ K₀ C := isScalarTower_rat K₀ C
  have _ : IsScalarTower ℚ C H := isScalarTower_rat C H
  have _ : IsScalarTower ℚ K₀ H := isScalarTower_rat K₀ H
  have _ : FiniteDimensional K₀ C := Module.Finite.of_restrictScalars_finite ℚ K₀ C
  have _ : FiniteDimensional C H := Module.Finite.of_restrictScalars_finite ℚ C H
  have _ : FiniteDimensional K₀ H := Module.Finite.of_restrictScalars_finite ℚ K₀ H
  -- Step A: `1 ≤ [C : K₀] ≤ ℓ - 1`, hence `([C : K₀]).Coprime ℓ`
  have hdeg_CK_le : Module.finrank K₀ C ≤ ℓ - 1 := by
    have hint_ζ_K : IsIntegral K₀ ζ := Algebra.IsIntegral.isIntegral (R := K₀) ζ
    have hfin_eq : Module.finrank K₀ C = (minpoly K₀ ζ).natDegree := by
      have h1 := IntermediateField.adjoin.finrank hint_ζ_K
      have htop_deg : Module.finrank K₀ (⊤ : IntermediateField K₀ C) = Module.finrank K₀ C :=
        LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
      rw [hC_if, htop_deg] at h1
      exact h1
    have haeval_cyc : aeval ζ (Polynomial.cyclotomic ℓ K₀) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact hζ.isRoot_cyclotomic hℓ.pos
    have hdvd_cyc : minpoly K₀ ζ ∣ Polynomial.cyclotomic ℓ K₀ :=
      minpoly.dvd K₀ ζ haeval_cyc
    have hcyc_ne : (Polynomial.cyclotomic ℓ K₀) ≠ 0 := Polynomial.cyclotomic_ne_zero ℓ K₀
    rw [hfin_eq]
    exact (Polynomial.natDegree_le_of_dvd hdvd_cyc hcyc_ne).trans_eq
      ((Polynomial.natDegree_cyclotomic ℓ K₀).trans (Nat.totient_prime hℓ))
  have hdeg_CK_pos : 1 ≤ Module.finrank K₀ C := Module.finrank_pos
  have hcop_CK : (Module.finrank K₀ C).Coprime ℓ :=
    (hℓ.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Nat.le_of_dvd hdeg_CK_pos hdvd
      omega).symm
  -- Step B: `X ^ ℓ - C (algebraMap K₀ C ε)` is irreducible over `C`, so `[H : C] = ℓ`
  let ε_C : C := algebraMap K₀ C (ε : K₀)
  have hirr_C : Irreducible ((X : C[X]) ^ ℓ - Polynomial.C ε_C) := by
    refine X_pow_sub_C_irreducible_of_prime hℓ fun β hβ => ?_
    have hnorm : (Algebra.norm K₀ β) ^ ℓ = ((ε : K₀)) ^ (Module.finrank K₀ C) := by
      rw [← map_pow, hβ, Algebra.norm_algebraMap]
    obtain ⟨b, hb⟩ := (pow_mem_range_pow_of_coprime hcop_CK (ε : K₀)).mp ⟨Algebra.norm K₀ β, hnorm⟩
    exact hε_prim ℓ hℓ.two_le b hb
  have hmin_α : minpoly C α = (X : C[X]) ^ ℓ - Polynomial.C ε_C := by
    refine (minpoly.eq_of_irreducible_of_monic hirr_C ?_
      (monic_X_pow_sub_C ε_C hℓ.ne_zero)).symm
    rw [map_sub, aeval_X_pow, aeval_C, hα, sub_self]
  have hdeg_HC : Module.finrank C H = ℓ := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := C) α)
    have htop_deg : Module.finrank C (⊤ : IntermediateField C H) = Module.finrank C H :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [hH_if, htop_deg, hmin_α, natDegree_X_pow_sub_C] at h1
    exact h1
  -- Step C: `IsGalois K₀ H` as splitting field of `(X^ℓ - 1)(X^ℓ - C ε)` over `K₀`
  have hgal_KH : IsGalois K₀ H := by
    let P_gal : K₀[X] := (X ^ ℓ - Polynomial.C 1) * (X ^ ℓ - Polynomial.C (ε : K₀))
    let ζ_H : H := algebraMap C H ζ
    have hζ_H : IsPrimitiveRoot ζ_H ℓ :=
      hζ.map_of_injective (algebraMap C H).injective
    have hα_K : α ^ ℓ = algebraMap K₀ H (ε : K₀) := by
      rw [hα, ← IsScalarTower.algebraMap_apply K₀ C H]
    have hsplit_H : (P_gal.map (algebraMap K₀ H)).Splits := by
      dsimp [P_gal]
      rw [Polynomial.map_mul]
      refine Splits.mul ?_ ?_
      · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_one]
        exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ_H (one_pow ℓ)
      · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ_H hα_K
    have hsp : Polynomial.IsSplittingField K₀ H P_gal := by
      refine ⟨hsplit_H, ?_⟩
      rw [eq_top_iff]
      have hP1_ne : ((X : K₀[X]) ^ ℓ - Polynomial.C 1) ≠ 0 := X_pow_sub_C_ne_zero hℓ.pos (1 : K₀)
      have hP2_ne : ((X : K₀[X]) ^ ℓ - Polynomial.C (ε : K₀)) ≠ 0 :=
        X_pow_sub_C_ne_zero hℓ.pos (ε : K₀)
      have hP_ne : P_gal ≠ 0 := mul_ne_zero hP1_ne hP2_ne
      have hζ_in_roots : ζ_H ∈ P_gal.rootSet H := by
        rw [mem_rootSet_of_ne hP_ne]
        dsimp [P_gal]
        rw [map_mul, map_sub, aeval_X_pow, aeval_C, map_one, hζ_H.pow_eq_one, sub_self, zero_mul]
      have hα_in_roots : α ∈ P_gal.rootSet H := by
        rw [mem_rootSet_of_ne hP_ne]
        dsimp [P_gal]
        rw [map_mul, map_sub (aeval α) (X ^ ℓ) (Polynomial.C (ε : K₀)), aeval_X_pow, aeval_C, hα_K,
          sub_self, mul_zero]
      let S_sub : Subalgebra K₀ H := Algebra.adjoin K₀ (P_gal.rootSet H)
      have hζ_S : ζ_H ∈ S_sub := Algebra.subset_adjoin hζ_in_roots
      have hα_S : α ∈ S_sub := Algebra.subset_adjoin hα_in_roots
      let C_pull : Subalgebra K₀ C := S_sub.comap (IsScalarTower.toAlgHom K₀ C H)
      have hC_top : (⊤ : Subalgebra K₀ C) ≤ C_pull := by
        rw [← hC_alg, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact hζ_S
      have hC_in_S : ∀ y : C, algebraMap C H y ∈ S_sub :=
        fun y => hC_top (Algebra.mem_top : y ∈ ⊤)
      let S_sub_C : Subalgebra C H := { S_sub with algebraMap_mem' := hC_in_S }
      have hH_top : (⊤ : Subalgebra C H) ≤ S_sub_C := by
        rw [← hH_alg, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact hα_S
      intro w _
      exact hH_top (Algebra.mem_top : w ∈ ⊤)
    have _ : Polynomial.IsSplittingField K₀ H P_gal := hsp
    have _ : Normal K₀ H := Normal.of_isSplittingField P_gal
    have _ : Algebra.IsSeparable K₀ H := Algebra.IsSeparable.of_integral K₀ H
    exact {}
  -- Step D: Discriminant divisibility via `natAbs_discr_dvd_of_two_step_generators`
  have hdiscr_dvd :
      (NumberField.discr H).natAbs ∣
        (ℓ ^ 2 * (NumberField.discr K₀).natAbs) ^ (Module.finrank ℚ H) := by
    simpa only [sq] using
      natAbs_discr_dvd_of_two_step_generators hℓ.one_le hℓ.one_le ε ζ α
        hζ.pow_eq_one hC_alg hα hH_alg
  exact ⟨hgal_KH, hdeg_HC, hdiscr_dvd⟩

/-- **Sharp Degree, Galois Property, and Discriminant Divisibility of `H_ℓ = K₀(ζ_ℓ, α_ℓ)`**:
for any number field `K₀ : IntermediateField ℚ ℂ`, primitive unit `ε : (𝓞 K₀)ˣ`
(`∀ m ≥ 2, ∀ b : K₀, b ^ m ≠ (ε : K₀)`), prime `ℓ`, and `α : ℂ` with `α ^ ℓ = ((ε : K₀) : ℂ)`:
1. `H_ℓ = kummerStep K₀ ℓ α` is Galois over `K₀`,
2. `[H_ℓ : C_ℓ] = ℓ` where `C_ℓ = kummerCyclotomic K₀ ℓ`,
3. `ℓ * (ℓ - 1) ≤ [H_ℓ : ℚ]`, and
4. `(NumberField.discr H_ℓ).natAbs ∣ (ℓ ^ 2 * (NumberField.discr K₀).natAbs) ^ [H_ℓ : ℚ]`. -/
lemma kummerStep_finrank_and_discr
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀))
    {ℓ : ℕ} (hℓ : ℓ.Prime) {α : ℂ} (hα : α ^ ℓ = ((ε : K₀) : ℂ))
    [FiniteDimensional ℚ (kummerCyclotomic K₀ ℓ)]
    [FiniteDimensional ℚ (kummerStep K₀ ℓ α)] :
    let _ : Algebra K₀ (kummerCyclotomic K₀ ℓ) :=
      (IntermediateField.inclusion (le_kummerCyclotomic K₀ ℓ)).toRingHom.toAlgebra
    let _ : Algebra (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α) :=
      (IntermediateField.inclusion (kummerCyclotomic_le_kummerStep K₀ ℓ α)).toRingHom.toAlgebra
    let _ : Algebra K₀ (kummerStep K₀ ℓ α) :=
      (IntermediateField.inclusion (le_kummerStep K₀ ℓ α)).toRingHom.toAlgebra
    IsGalois K₀ (kummerStep K₀ ℓ α) ∧
      Module.finrank (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α) = ℓ ∧
      ℓ * (ℓ - 1) ≤ Module.finrank ℚ (kummerStep K₀ ℓ α) ∧
      (NumberField.discr (kummerStep K₀ ℓ α)).natAbs ∣
        (ℓ ^ 2 * (NumberField.discr K₀).natAbs) ^ (Module.finrank ℚ (kummerStep K₀ ℓ α)) := by
  intro hAlgKC hAlgCH hAlgKH
  have hζ : IsPrimitiveRoot (primRootComplex ℓ) ℓ := isPrimitiveRoot_primRootComplex hℓ.ne_zero
  have hint_ζ_Q : IsIntegral ℚ (primRootComplex ℓ) := isIntegral_rat_primRootComplex hℓ.ne_zero
  have hint_ε_Z : IsIntegral ℤ (((ε : K₀) : ℂ)) :=
    IsIntegral.map K₀.val.toRingHom.toIntAlgHom (ε : 𝓞 K₀).2
  have hint_α_Q : IsIntegral ℚ α :=
    IsIntegral.tower_top (isIntegral_of_pow_pos hℓ.pos (hα.symm ▸ hint_ε_Z))
  have hTower : @IsScalarTower K₀ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α)
      hAlgKC.toSMul hAlgCH.toSMul hAlgKH.toSMul :=
    @IsScalarTower.of_algebraMap_eq K₀ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α)
      _ _ _ hAlgKC hAlgCH hAlgKH fun _ => Subtype.ext rfl
  let ζ_C : kummerCyclotomic K₀ ℓ := ⟨primRootComplex ℓ, mem_adjoinComplex_self K₀ _⟩
  have hζ_C : IsPrimitiveRoot ζ_C ℓ := by
    rw [IsPrimitiveRoot.iff_def] at hζ ⊢
    exact ⟨Subtype.ext hζ.1, fun l hl => hζ.2 l (congrArg Subtype.val hl)⟩
  obtain ⟨hC_if, hC_alg⟩ := adjoinComplex_adjoin_eq_top K₀ hint_ζ_Q
  let α_H : kummerStep K₀ ℓ α := ⟨α, mem_adjoinComplex_self (kummerCyclotomic K₀ ℓ) α⟩
  obtain ⟨hH_if, hH_alg⟩ := adjoinComplex_adjoin_eq_top (kummerCyclotomic K₀ ℓ) hint_α_Q
  obtain ⟨hgal_KH, hdeg_HC, hdiscr_dvd⟩ :=
    @abstract_kummerStep_props K₀ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α)
      _ _ _ _ _ _ hAlgKC hAlgCH hAlgKH hTower
      ε hε_prim ℓ hℓ ζ_C hζ_C hC_if hC_alg α_H (Subtype.ext hα) hH_if hH_alg
  have hdeg_HQ_ge : ℓ * (ℓ - 1) ≤ Module.finrank ℚ (kummerStep K₀ ℓ α) := by
    have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    obtain ⟨_, hdegQ, _⟩ := finrank_and_galois_rat_cyclotomic hℓ
    have hQ_le_C : ratCyclotomicField ℓ ≤ kummerCyclotomic K₀ ℓ := le_sup_right
    let _ : Algebra (ratCyclotomicField ℓ) (kummerCyclotomic K₀ ℓ) :=
      (IntermediateField.inclusion hQ_le_C).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ (ratCyclotomicField ℓ) (kummerCyclotomic K₀ ℓ) :=
      isScalarTower_rat (ratCyclotomicField ℓ) (kummerCyclotomic K₀ ℓ)
    have _ : IsScalarTower ℚ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α) :=
      isScalarTower_rat (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α)
    have _ : FiniteDimensional (ratCyclotomicField ℓ) (kummerCyclotomic K₀ ℓ) :=
      Module.Finite.of_restrictScalars_finite ℚ (ratCyclotomicField ℓ) (kummerCyclotomic K₀ ℓ)
    have _ : FiniteDimensional (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α) :=
      Module.Finite.of_restrictScalars_finite ℚ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α)
    have hmul_C := Module.finrank_mul_finrank ℚ (ratCyclotomicField ℓ) (kummerCyclotomic K₀ ℓ)
    have hC_ge : ℓ - 1 ≤ Module.finrank ℚ (kummerCyclotomic K₀ ℓ) := by
      rw [← hmul_C, hdegQ]
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    have hmul_H :=
      Module.finrank_mul_finrank ℚ (kummerCyclotomic K₀ ℓ) (kummerStep K₀ ℓ α)
    rw [← hmul_H, hdeg_HC, mul_comm (Module.finrank ℚ (kummerCyclotomic K₀ ℓ)) ℓ]
    exact Nat.mul_le_mul_left ℓ hC_ge
  exact ⟨hgal_KH, hdeg_HC, hdeg_HQ_ge, hdiscr_dvd⟩

/-! ## Section 2: Factorial-Free Kummer Splitting Fields & Cutoff-Independent Frobenius Proportion -/

/-- Every complex `n`-th root of unity (`0 < n`) lies in `ratCyclotomicField n`, and
`ratCyclotomicField n` is Galois over `ℚ`. -/
lemma mem_and_isGalois_ratCyclotomicField {n : ℕ} (hn : 0 < n) :
    let _ : NeZero n := ⟨hn.ne'⟩
    (∀ z : ℂ, z ^ n = 1 → z ∈ ratCyclotomicField n) ∧
      IsGalois ℚ (ratCyclotomicField n) := by
  intro _
  have hζ : IsPrimitiveRoot (primRootComplex n) n := isPrimitiveRoot_primRootComplex hn.ne'
  have hmem_of_pow : ∀ z : ℂ, z ^ n = 1 → z ∈ ratCyclotomicField n := by
    intro z hz
    have hprod := X_pow_sub_C_eq_prod hζ hn (one_pow n)
    have heval : Polynomial.eval z ((X : ℂ[X]) ^ n - Polynomial.C (1 : ℂ)) = 0 := by
      simp [hz]
    rw [hprod, Polynomial.eval_prod] at heval
    rcases Finset.prod_eq_zero_iff.mp heval with ⟨j, -, hj⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one,
      sub_eq_zero] at hj
    rw [hj]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (primRootComplex n)) j
  have hQ_eq :
      ratCyclotomicField n = IntermediateField.adjoin ℚ (((X : ℚ[X]) ^ n - 1).rootSet ℂ) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      refine IntermediateField.subset_adjoin ℚ _ ?_
      rw [mem_rootSet_of_ne (by simpa using X_pow_sub_C_ne_zero hn (1 : ℚ))]
      simp [hζ.pow_eq_one]
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [mem_rootSet_of_ne (by simpa using X_pow_sub_C_ne_zero hn (1 : ℚ))] at hz
      have hz_pow : z ^ n = 1 := sub_eq_zero.mp (by simpa using hz)
      exact hmem_of_pow z hz_pow
  let P0 : ℚ[X] := X ^ n - 1
  let L0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P0.rootSet ℂ)
  have hsplit : (P0.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have _ : Polynomial.IsSplittingField ℚ L0 P0 :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have _ : Normal ℚ L0 := Normal.of_isSplittingField P0
  have _ : FiniteDimensional ℚ L0 := Polynomial.IsSplittingField.finiteDimensional L0 P0
  have _ : Algebra.IsSeparable ℚ L0 := Algebra.IsSeparable.of_integral ℚ L0
  have hgal0 : IsGalois ℚ L0 := {}
  exact ⟨hmem_of_pow, hQ_eq.symm ▸ hgal0⟩

/-- Explicit Galois closure of `K₀ : IntermediateField ℚ ℂ` inside `ℂ`, constructed as the
splitting field of the minimal polynomial over `ℚ` of a primitive element of `K₀`
(avoiding `normalClosure ℚ K₀ ℂ`, since `ℂ` is not algebraic over `ℚ`). -/
def galoisClosureOfField (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    ((minpoly ℚ ((Field.powerBasisOfFiniteOfSeparable ℚ K₀).gen : ℂ)).rootSet ℂ)

lemma galoisClosureOfField_props (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] :
    K₀ ≤ galoisClosureOfField K₀ ∧
      FiniteDimensional ℚ (galoisClosureOfField K₀) ∧
      IsGalois ℚ (galoisClosureOfField K₀) := by
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K₀
  let P : ℚ[X] := minpoly ℚ (pb.gen : ℂ)
  let N₀ := galoisClosureOfField K₀
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have _ : Polynomial.IsSplittingField ℚ N₀ P :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have hfd : FiniteDimensional ℚ N₀ := Polynomial.IsSplittingField.finiteDimensional N₀ P
  have _ : Normal ℚ N₀ := Normal.of_isSplittingField P
  have _ : Algebra.IsSeparable ℚ N₀ := Algebra.IsSeparable.of_integral ℚ N₀
  have hgal : IsGalois ℚ N₀ := {}
  have hle : K₀ ≤ N₀ := by
    intro x hx
    let A' : Subalgebra ℚ K₀ := N₀.toSubalgebra.comap K₀.val
    have hint_gen : IsIntegral ℚ (pb.gen : ℂ) :=
      IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral pb.gen)
    have hgen_in_roots : (pb.gen : ℂ) ∈ P.rootSet ℂ :=
      mem_rootSet.mpr ⟨minpoly.ne_zero hint_gen, minpoly.aeval ℚ (pb.gen : ℂ)⟩
    have hgen_mem : pb.gen ∈ A' := IntermediateField.subset_adjoin ℚ (P.rootSet ℂ) hgen_in_roots
    have htopA : (⊤ : Subalgebra ℚ K₀) ≤ A' := by
      rw [← pb.adjoin_gen_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact hgen_mem
    exact htopA (Algebra.mem_top : (⟨x, hx⟩ : K₀) ∈ ⊤)
  exact ⟨hle, hfd, hgal⟩

instance instFiniteDimensionalGaloisClosure (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] :
    FiniteDimensional ℚ (galoisClosureOfField K₀) :=
  (galoisClosureOfField_props K₀).2.1

instance instIsGaloisGaloisClosure (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] :
    IsGalois ℚ (galoisClosureOfField K₀) :=
  (galoisClosureOfField_props K₀).2.2

/-- Every complex conjugate (root of `minpoly ℚ (((ε : K₀) : ℂ))` in `ℂ`) of an algebraic unit
`ε : (𝓞 K₀)ˣ` lies in any normal `L : IntermediateField ℚ ℂ` containing `K₀`, is nonzero, and has
both `e` and `e⁻¹` integral over `ℤ` (hence gives a unit in `(𝓞 F)ˣ` for every `F ≥ L`). -/
lemma conjugates_of_unit_are_units
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (ε : (𝓞 K₀)ˣ)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hKL : K₀ ≤ L) :
    ∀ e ∈ (minpoly ℚ (((ε : K₀) : ℂ))).rootSet ℂ,
      e ∈ L ∧ e ≠ 0 ∧ IsIntegral ℤ e ∧ IsIntegral ℤ (e⁻¹) := by
  set u : ℂ := ((ε : K₀) : ℂ)
  set P_ε : ℚ[X] := minpoly ℚ u
  have hu_int_Z : IsIntegral ℤ u :=
    IsIntegral.map K₀.val.toRingHom.toIntAlgHom (ε : 𝓞 K₀).2
  have hu_int_Q : IsIntegral ℚ u := IsIntegral.tower_top hu_int_Z
  have hu_ne : u ≠ 0 := by
    intro h0
    have hK0 : ((ε : 𝓞 K₀) : K₀) = 0 := Subtype.ext h0
    exact Units.ne_zero ε (RingOfIntegers.coe_injective hK0)
  have huinv_eq : u⁻¹ = ((((ε⁻¹ : (𝓞 K₀)ˣ) : 𝓞 K₀) : K₀) : ℂ) := by
    apply mul_left_cancel₀ hu_ne
    rw [mul_inv_cancel₀ hu_ne]
    symm
    change K₀.val ((algebraMap (𝓞 K₀) K₀) (ε : 𝓞 K₀)) *
      K₀.val ((algebraMap (𝓞 K₀) K₀) ((ε⁻¹ : (𝓞 K₀)ˣ) : 𝓞 K₀)) = 1
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have huinv_int_Z : IsIntegral ℤ (u⁻¹) := by
    rw [huinv_eq]
    exact IsIntegral.map K₀.val.toRingHom.toIntAlgHom ((ε⁻¹ : (𝓞 K₀)ˣ) : 𝓞 K₀).2
  intro e he
  have hP_ne : P_ε ≠ 0 := minpoly.ne_zero hu_int_Q
  have he_aeval : aeval e P_ε = 0 := (mem_rootSet.mp he).2
  -- 1. `e ∈ L` because `P_ε = minpoly ℚ u_L` splits in the Galois extension `L / ℚ`
  have he_mem_L : e ∈ L := by
    let u_L : L := ⟨u, hKL ((ε : K₀).2)⟩
    have hmin_eq : P_ε = minpoly ℚ u_L :=
      minpoly.algHom_eq L.val L.val.injective u_L
    have hsplit_L : (P_ε.map (algebraMap ℚ L)).Splits := by
      rw [hmin_eq]
      exact IsGalois.splits ℚ u_L
    have hroots_map :
        ((P_ε.map (algebraMap ℚ L)).map L.val.toRingHom).roots =
          (P_ε.map (algebraMap ℚ L)).roots.map L.val :=
      hsplit_L.roots_map L.val.toRingHom
    have hmap_eq : (P_ε.map (algebraMap ℚ L)).map L.val.toRingHom = P_ε.map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    have he_in_roots : e ∈ (P_ε.map (algebraMap ℚ ℂ)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hP_ne)]
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact he_aeval
    rw [← hmap_eq, hroots_map, Multiset.mem_map] at he_in_roots
    rcases he_in_roots with ⟨w, _, rfl⟩
    exact w.2
  -- 2. `e ≠ 0` because `P_ε` is monic and irreducible while `u ≠ 0`
  have he_ne : e ≠ 0 := by
    intro he0
    rw [he0] at he_aeval
    have hXdvd : (X : ℚ[X]) ∣ P_ε :=
      Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.aeval_def] using he_aeval)
    have hP_irr : Irreducible P_ε := minpoly.irreducible hu_int_Q
    have hP_mon : P_ε.Monic := minpoly.monic hu_int_Q
    rcases hP_irr.dvd_iff.mp hXdvd with hX_unit | hassoc
    · exact Polynomial.not_isUnit_X hX_unit
    · have hEq : (X : ℚ[X]) = P_ε := eq_of_monic_of_associated monic_X hP_mon hassoc.symm
      have hu0 : u = 0 := by
        have := minpoly.aeval ℚ u
        change aeval u P_ε = 0 at this
        rw [← hEq, aeval_X] at this
        exact this
      exact hu_ne hu0
  -- 3. `IsIntegral ℤ e`
  have he_int_Z : IsIntegral ℤ e := by
    rcases hu_int_Z with ⟨C_Z, hC_mon, hC_eval⟩
    have haeval_u : aeval u (C_Z.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
      exact hC_eval
    have hdvd : P_ε ∣ C_Z.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ u haeval_u
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨C_Z, hC_mon, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, hQ, map_mul, he_aeval,
      zero_mul]
  -- 4. `IsIntegral ℤ (e⁻¹)` via the reversed polynomial of a monic `ℤ[X]` polynomial killing `u⁻¹`
  have heinv_int_Z : IsIntegral ℤ (e⁻¹) := by
    rcases huinv_int_Z with ⟨A_Z, hA_mon, hA_eval⟩
    let d : ℕ := A_Z.natDegree
    let A_rev : ℚ[X] :=
      ∑ i ∈ Finset.range (d + 1), Polynomial.C ((A_Z.coeff i : ℤ) : ℚ) * X ^ (d - i)
    have hrev_id : ∀ z : ℂ, z ≠ 0 → z ^ d * Polynomial.eval₂ (algebraMap ℤ ℂ) (z⁻¹) A_Z =
        aeval z A_rev := by
      intro z hz_ne
      rw [Polynomial.eval₂_eq_sum_range]
      dsimp [A_rev]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, aeval_C, aeval_X_pow]
      have hcast : algebraMap ℚ ℂ ((A_Z.coeff i : ℤ) : ℚ) = (algebraMap ℤ ℂ) (A_Z.coeff i) := by
        simp
      rw [hcast]
      have hpow_cancel : z ^ d * (z⁻¹) ^ i = z ^ (d - i) := by
        have hd_eq : d = (d - i) + i := (Nat.sub_add_cancel hi_le).symm
        nth_rw 1 [hd_eq]
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
      calc
        z ^ d * ((algebraMap ℤ ℂ) (A_Z.coeff i) * (z⁻¹) ^ i) =
            (algebraMap ℤ ℂ) (A_Z.coeff i) * (z ^ d * (z⁻¹) ^ i) := by ring
        _ = (algebraMap ℤ ℂ) (A_Z.coeff i) * z ^ (d - i) := by rw [hpow_cancel]
    have hu_rev : aeval u A_rev = 0 := by
      rw [← hrev_id u hu_ne, hA_eval, mul_zero]
    have hdvd_rev : P_ε ∣ A_rev := minpoly.dvd ℚ u hu_rev
    rcases hdvd_rev with ⟨Q, hQ⟩
    have he_rev : aeval e A_rev = 0 := by
      rw [hQ, map_mul, he_aeval, zero_mul]
    have he_A : Polynomial.eval₂ (algebraMap ℤ ℂ) (e⁻¹) A_Z = 0 := by
      have hmul0 : e ^ d * Polynomial.eval₂ (algebraMap ℤ ℂ) (e⁻¹) A_Z = 0 := by
        rw [hrev_id e he_ne, he_rev]
      exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero d he_ne)
    exact ⟨A_Z, hA_mon, he_A⟩
  exact ⟨he_mem_L, he_ne, he_int_Z, heinv_int_Z⟩

/-- Fixed choice of a complex `ℓ`-th root of `((ε : K₀) : ℂ)` for `ℓ > 0`. -/
def kummerRoot {K₀ : IntermediateField ℚ ℂ} (ε : (𝓞 K₀)ˣ) (ℓ : ℕ) : ℂ :=
  if h : 0 < ℓ then
    (IsAlgClosed.exists_pow_nat_eq (((ε : K₀) : ℂ)) h).choose
  else
    0

lemma kummerRoot_pow {K₀ : IntermediateField ℚ ℂ} (ε : (𝓞 K₀)ˣ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (kummerRoot ε ℓ) ^ ℓ = ((ε : K₀) : ℂ) := by
  unfold kummerRoot
  split_ifs
  exact (IsAlgClosed.exists_pow_nat_eq (((ε : K₀) : ℂ)) hℓ).choose_spec

/-- The `ℚ`-Galois radical splitting piece for prime `q`:
the splitting field over `ℚ` in `ℂ` of `(X ^ q - 1) * ((minpoly ℚ ε).comp (X ^ q))`. -/
def galoisPiece {K₀ : IntermediateField ℚ ℂ} (ε : (𝓞 K₀)ˣ) (q : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    ((((X : ℚ[X]) ^ q - 1) * ((minpoly ℚ (((ε : K₀) : ℂ))).comp (X ^ q))).rootSet ℂ)

lemma galoisPiece_props
    {K₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K₀] (ε : (𝓞 K₀)ˣ)
    {q : ℕ} (hq : q.Prime) :
    FiniteDimensional ℚ (galoisPiece ε q) ∧
      IsGalois ℚ (galoisPiece ε q) ∧
      primRootComplex q ∈ galoisPiece ε q ∧
      kummerRoot ε q ∈ galoisPiece ε q := by
  let P_ε : ℚ[X] := minpoly ℚ (((ε : K₀) : ℂ))
  let P_q : ℚ[X] := ((X : ℚ[X]) ^ q - 1) * (P_ε.comp (X ^ q))
  let G_q := galoisPiece ε q
  have hsplit : (P_q.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have _ : Polynomial.IsSplittingField ℚ G_q P_q :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have hfd : FiniteDimensional ℚ G_q := Polynomial.IsSplittingField.finiteDimensional G_q P_q
  have _ : Normal ℚ G_q := Normal.of_isSplittingField P_q
  have _ : Algebra.IsSeparable ℚ G_q := Algebra.IsSeparable.of_integral ℚ G_q
  have hgal : IsGalois ℚ G_q := {}
  have hint_ε : IsIntegral ℚ (((ε : K₀) : ℂ)) :=
    IsIntegral.tower_top (IsIntegral.map K₀.val.toRingHom.toIntAlgHom (ε : 𝓞 K₀).2)
  have hP1_ne : ((X : ℚ[X]) ^ q - 1) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero hq.pos (1 : ℚ)
  have hP2_mon : (P_ε.comp (X ^ q)).Monic :=
    (minpoly.monic hint_ε).comp (monic_X_pow q) (by rw [natDegree_X_pow]; exact hq.ne_zero)
  have hPq_ne : P_q ≠ 0 := mul_ne_zero hP1_ne hP2_mon.ne_zero
  have hζ_mem : primRootComplex q ∈ G_q := by
    refine IntermediateField.subset_adjoin ℚ (P_q.rootSet ℂ) ?_
    rw [mem_rootSet_of_ne hPq_ne]
    dsimp [P_q]
    have hζ1 : (primRootComplex q) ^ q = 1 :=
      (isPrimitiveRoot_primRootComplex hq.ne_zero).pow_eq_one
    simp [hζ1]
  have hα_mem : kummerRoot ε q ∈ G_q := by
    refine IntermediateField.subset_adjoin ℚ (P_q.rootSet ℂ) ?_
    rw [mem_rootSet_of_ne hPq_ne]
    dsimp [P_q]
    rw [map_mul, aeval_comp, aeval_X_pow, kummerRoot_pow ε hq.pos,
      minpoly.aeval ℚ (((ε : K₀) : ℂ)), mul_zero]
  exact ⟨hfd, hgal, hζ_mem, hα_mem⟩

/-- Recursive factorial-free Galois Kummer splitting field `M_Z` over `ℚ` inside `ℂ`:
- `M_0 = galoisClosureOfField K₀ ⊔ ratCyclotomicField (2 ^ (a₂ + 1))`,
- `M_{n+1} = M_n ⊔ galoisPiece ε (n + 1)` when `n + 1 ≥ 3` is prime, and `M_n` otherwise. -/
def kummerSplittingField (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) : ℕ → IntermediateField ℚ ℂ
  | 0 => galoisClosureOfField K₀ ⊔ ratCyclotomicField (2 ^ (a₂ + 1))
  | n + 1 =>
      if (n + 1).Prime ∧ 3 ≤ n + 1 then
        kummerSplittingField K₀ a₂ ε n ⊔ galoisPiece ε (n + 1)
      else
        kummerSplittingField K₀ a₂ ε n

lemma kummerSplittingField_zero
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) :
    kummerSplittingField K₀ a₂ ε 0 =
      galoisClosureOfField K₀ ⊔ ratCyclotomicField (2 ^ (a₂ + 1)) :=
  rfl

lemma kummerSplittingField_succ_pos
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (a₂ : ℕ) (ε : (𝓞 K₀)ˣ)
    {n : ℕ} (hq : (n + 1).Prime ∧ 3 ≤ n + 1) :
    kummerSplittingField K₀ a₂ ε (n + 1) =
      kummerSplittingField K₀ a₂ ε n ⊔ galoisPiece ε (n + 1) := by
  simp only [kummerSplittingField, hq, and_self, ↓reduceIte]

lemma kummerSplittingField_succ_neg
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (a₂ : ℕ) (ε : (𝓞 K₀)ˣ)
    {n : ℕ} (hq : ¬ ((n + 1).Prime ∧ 3 ≤ n + 1)) :
    kummerSplittingField K₀ a₂ ε (n + 1) = kummerSplittingField K₀ a₂ ε n := by
  simp only [kummerSplittingField, hq, ↓reduceIte]

lemma kummerSplittingField_finiteDimensional_and_isGalois
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) (Z : ℕ) :
    FiniteDimensional ℚ (kummerSplittingField K₀ a₂ ε Z) ∧
      IsGalois ℚ (kummerSplittingField K₀ a₂ ε Z) := by
  induction Z with
  | zero =>
      have hpos : 0 < 2 ^ (a₂ + 1) := pow_pos zero_lt_two _
      have _ : NeZero (2 ^ (a₂ + 1)) := ⟨hpos.ne'⟩
      obtain ⟨_, hgal_cyc⟩ := mem_and_isGalois_ratCyclotomicField hpos
      have _ : IsGalois ℚ (ratCyclotomicField (2 ^ (a₂ + 1))) := hgal_cyc
      rw [kummerSplittingField_zero]
      exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
      rcases ih with ⟨hfd_n, hgal_n⟩
      have _ : FiniteDimensional ℚ (kummerSplittingField K₀ a₂ ε n) := hfd_n
      have _ : IsGalois ℚ (kummerSplittingField K₀ a₂ ε n) := hgal_n
      by_cases hq : (n + 1).Prime ∧ 3 ≤ n + 1
      · rw [kummerSplittingField_succ_pos K₀ a₂ ε hq]
        obtain ⟨hfd_q, hgal_q, _, _⟩ := galoisPiece_props ε hq.1
        have _ : FiniteDimensional ℚ (galoisPiece ε (n + 1)) := hfd_q
        have _ : IsGalois ℚ (galoisPiece ε (n + 1)) := hgal_q
        exact ⟨inferInstance, inferInstance⟩
      · rw [kummerSplittingField_succ_neg K₀ a₂ ε hq]
        exact ⟨hfd_n, hgal_n⟩

instance instFiniteDimensionalKummerSplitting
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) (Z : ℕ) :
    FiniteDimensional ℚ (kummerSplittingField K₀ a₂ ε Z) :=
  (kummerSplittingField_finiteDimensional_and_isGalois K₀ a₂ ε Z).1

instance instIsGaloisKummerSplitting
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) (Z : ℕ) :
    IsGalois ℚ (kummerSplittingField K₀ a₂ ε Z) :=
  (kummerSplittingField_finiteDimensional_and_isGalois K₀ a₂ ε Z).2

lemma kummerSplittingField_mono
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) {Z₁ Z₂ : ℕ} (hZ : Z₁ ≤ Z₂) :
    kummerSplittingField K₀ a₂ ε Z₁ ≤ kummerSplittingField K₀ a₂ ε Z₂ := by
  induction Z₂, hZ using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
      refine ih.trans ?_
      by_cases hq : (n + 1).Prime ∧ 3 ≤ n + 1
      · rw [kummerSplittingField_succ_pos K₀ a₂ ε hq]
        exact le_sup_left
      · rw [kummerSplittingField_succ_neg K₀ a₂ ε hq]

lemma kummerSplittingField_containments
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    {a₂ : ℕ} {η : (𝓞 K₀)ˣ} (hη : IsPrimitiveRoot (η : K₀) (2 ^ a₂))
    {ξ : ℂ} (hξ : ξ ^ 2 = ((η : K₀) : ℂ))
    (ε : (𝓞 K₀)ˣ) (Z : ℕ) :
    K₀ ≤ kummerSplittingField K₀ a₂ ε Z ∧
      ξ ∈ kummerSplittingField K₀ a₂ ε Z ∧
      ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ Z →
        primRootComplex ℓ ∈ kummerSplittingField K₀ a₂ ε Z ∧
          kummerRoot ε ℓ ∈ kummerSplittingField K₀ a₂ ε Z := by
  have h0_le : kummerSplittingField K₀ a₂ ε 0 ≤ kummerSplittingField K₀ a₂ ε Z :=
    kummerSplittingField_mono K₀ a₂ ε (Nat.zero_le Z)
  have hK_le : K₀ ≤ kummerSplittingField K₀ a₂ ε Z :=
    (galoisClosureOfField_props K₀).1.trans
      ((le_sup_left : galoisClosureOfField K₀ ≤ kummerSplittingField K₀ a₂ ε 0).trans h0_le)
  have hpos : 0 < 2 ^ (a₂ + 1) := pow_pos zero_lt_two _
  obtain ⟨hcyc_mem, _⟩ := mem_and_isGalois_ratCyclotomicField hpos
  have hξ_pow : ξ ^ (2 ^ (a₂ + 1)) = 1 := by
    rw [pow_succ', pow_mul, hξ]
    change (K₀.val (η : K₀)) ^ (2 ^ a₂) = 1
    rw [← map_pow, hη.pow_eq_one]
    exact map_one K₀.val
  have hξ_mem : ξ ∈ kummerSplittingField K₀ a₂ ε Z :=
    h0_le ((le_sup_right : ratCyclotomicField (2 ^ (a₂ + 1)) ≤ kummerSplittingField K₀ a₂ ε 0)
      (hcyc_mem ξ hξ_pow))
  refine ⟨hK_le, hξ_mem, fun ℓ hℓ hℓ3 hℓZ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  have hle_Z : kummerSplittingField K₀ a₂ ε (n + 1) ≤ kummerSplittingField K₀ a₂ ε Z :=
    kummerSplittingField_mono K₀ a₂ ε hℓZ
  obtain ⟨_, _, hζ, hα⟩ := galoisPiece_props ε hℓ
  have hG_le : galoisPiece ε (n + 1) ≤ kummerSplittingField K₀ a₂ ε (n + 1) := by
    rw [kummerSplittingField_succ_pos K₀ a₂ ε ⟨hℓ, hℓ3⟩]
    exact le_sup_right
  exact ⟨hle_Z (hG_le hζ), hle_Z (hG_le hα)⟩

/-- Base threshold `B₁ ≥ 3` bounding all prime factors of `[M_0 : ℚ]` and `|disc(M_0)|`. -/
def kummerBaseCutoff (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) : ℕ :=
  max 3 (max (NumberField.discr (kummerSplittingField K₀ a₂ ε 0)).natAbs
    (Module.finrank ℚ (kummerSplittingField K₀ a₂ ε 0)))

/-- Adjoining `galoisPiece ε q` to any `ℚ`-Galois `L ≥ galoisClosureOfField K₀` introduces only
prime factors `≤ q` into `[L ⊔ G_q : ℚ]` and `(NumberField.discr (L ⊔ G_q)).natAbs`. -/
lemma sup_galoisPiece_prime_factors
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (ε : (𝓞 K₀)ˣ) {q B : ℕ} (hq : q.Prime) (hqB : q ≤ B)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hNL : galoisClosureOfField K₀ ≤ L)
    (hdeg_L : ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ L → p ≤ B)
    (hdiscr_L : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr L).natAbs → p ≤ B) :
    let _ : FiniteDimensional ℚ (galoisPiece ε q) := (galoisPiece_props ε hq).1
    (∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ ↥(L ⊔ galoisPiece ε q) → p ≤ B) ∧
      (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr ↥(L ⊔ galoisPiece ε q)).natAbs → p ≤ B) := by
  intro _
  have hKL : K₀ ≤ L := (galoisClosureOfField_props K₀).1.trans hNL
  have hconj := conjugates_of_unit_are_units K₀ ε L hKL
  -- Step 1: Adjoin `ζ_q := primRootComplex q` to `L`
  let L₀ : IntermediateField ℚ ℂ := adjoinComplex L (primRootComplex q)
  have hint_ζ : IsIntegral ℚ (primRootComplex q) := isIntegral_rat_primRootComplex hq.ne_zero
  have _ : FiniteDimensional ℚ L₀ := finiteDimensional_adjoinComplex L hint_ζ
  have hL₀_inv :
      L ≤ L₀ ∧
        (∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ L₀ → p ≤ B) ∧
        (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr L₀).natAbs → p ≤ B) := by
    let _ : Algebra L L₀ := (IntermediateField.inclusion (le_adjoinComplex L _)).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ L L₀ := isScalarTower_rat L L₀
    have _ : FiniteDimensional L L₀ := Module.Finite.of_restrictScalars_finite ℚ L L₀
    let ζ₀ : L₀ := ⟨primRootComplex q, mem_adjoinComplex_self L _⟩
    have hζ₀ : IsPrimitiveRoot ζ₀ q := by
      have hζ := isPrimitiveRoot_primRootComplex hq.ne_zero
      rw [IsPrimitiveRoot.iff_def] at hζ ⊢
      exact ⟨Subtype.ext hζ.1, fun l hl => hζ.2 l (congrArg Subtype.val hl)⟩
    obtain ⟨hL₀_if, hL₀_alg⟩ := adjoinComplex_adjoin_eq_top L hint_ζ
    have hdeg_rel : Module.finrank L L₀ ≤ q - 1 := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := L) ζ₀)
      have htop_deg : Module.finrank L (⊤ : IntermediateField L L₀) = Module.finrank L L₀ :=
        LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
      rw [hL₀_if, htop_deg] at h1
      have haeval : aeval ζ₀ (Polynomial.cyclotomic q L) = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
        exact hζ₀.isRoot_cyclotomic hq.pos
      rw [h1]
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd L ζ₀ haeval)
        (Polynomial.cyclotomic_ne_zero q L)).trans_eq
        ((Polynomial.natDegree_cyclotomic q L).trans (Nat.totient_prime hq))
    have hdeg_L₀ : ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ L₀ → p ≤ B := by
      intro p hp hp_dvd
      rw [← Module.finrank_mul_finrank ℚ L L₀] at hp_dvd
      rcases hp.dvd_mul.mp hp_dvd with h1 | h2
      · exact hdeg_L p hp h1
      · have hpos : 0 < Module.finrank L L₀ := Module.finrank_pos
        have hle := (Nat.le_of_dvd hpos h2).trans hdeg_rel
        omega
    have hdiscr_L₀ : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr L₀).natAbs → p ≤ B := by
      have hζ_pow : ζ₀ ^ q = 1 := hζ₀.pow_eq_one
      let θ₀ : 𝓞 L₀ := ⟨ζ₀, isIntegral_of_pow_pos hq.pos (hζ_pow ▸ isIntegral_one)⟩
      have hpow₀ : θ₀ ^ q = algebraMap (𝓞 L) (𝓞 L₀) ((1 : (𝓞 L)ˣ) : 𝓞 L) := by
        rw [Units.val_one, map_one]
        exact Subtype.ext hζ_pow
      have hdvd := natAbs_discr_dvd_of_pow_eq_unit hq.one_le (1 : (𝓞 L)ˣ) θ₀ hpow₀ hL₀_alg
      intro p hp hp_dvd
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow (hp_dvd.trans hdvd)) with hpq | hpL
      · have : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hpq).symm
        omega
      · exact hdiscr_L p hp hpL
    exact ⟨le_adjoinComplex L _, hdeg_L₀, hdiscr_L₀⟩
  have hint_sub : ∀ {E : IntermediateField ℚ ℂ} {w : E}, IsIntegral ℤ (w : ℂ) → IsIntegral ℤ w := by
    intro E w ⟨Q_Z, hQm, hQe⟩
    have hcomp : E.val.toRingHom.comp (algebraMap ℤ E) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    refine ⟨Q_Z, hQm, E.val.injective ?_⟩
    rw [Polynomial.hom_eval₂, hcomp, map_zero]
    exact hQe
  -- Step 2: Fold radical extensions `F ↦ adjoinComplex F (q-th root of e)` over all roots `e` of `P_ε`
  let P_ε : ℚ[X] := minpoly ℚ (((ε : K₀) : ℂ))
  have hfin_roots : (P_ε.rootSet ℂ).Finite := Polynomial.rootSet_finite P_ε ℂ
  let rootList : List ℂ := hfin_roots.toFinset.toList
  have hlist_sub : ∀ e ∈ rootList, e ∈ P_ε.rootSet ℂ := by
    intro e he
    exact hfin_roots.mem_toFinset.mp (Finset.mem_toList.mp he)
  -- Auxiliary induction adjoining `q`-th roots of any sublist `l` of `P_ε.rootSet ℂ`
  have hfold :
      ∀ (l : List ℂ), (∀ e ∈ l, e ∈ P_ε.rootSet ℂ) →
        ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F),
          L₀ ≤ F ∧
          (∀ e ∈ l, ∃ β : ℂ, β ^ q = e ∧ β ∈ F) ∧
          (∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ F → p ≤ B) ∧
          (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr F).natAbs → p ≤ B) := by
    intro l
    induction l with
    | nil =>
        intro _
        exact ⟨L₀, inferInstance, le_rfl, fun _ h => False.elim (List.not_mem_nil h),
          hL₀_inv.2.1, hL₀_inv.2.2⟩
    | cons e tl ih =>
        intro hsub
        obtain ⟨F, hfdF, hL₀F, hroots_tl, hdegF, hdiscrF⟩ :=
          ih (fun x hx => hsub x (List.mem_cons_of_mem e hx))
        have _ : FiniteDimensional ℚ F := hfdF
        obtain ⟨he_L, he_ne, he_intZ, heinv_intZ⟩ := hconj e (hsub e List.mem_cons_self)
        have he_F : e ∈ F := hL₀F (hL₀_inv.1 he_L)
        obtain ⟨β, hβ_pow, hβ_intZ, hβ_intQ⟩ := exists_complex_nth_root hq.one_le e he_intZ
        let F' : IntermediateField ℚ ℂ := adjoinComplex F β
        have hfdF' : FiniteDimensional ℚ F' := finiteDimensional_adjoinComplex F hβ_intQ
        have _ : FiniteDimensional ℚ F' := hfdF'
        let _ : Algebra F F' := (IntermediateField.inclusion (le_adjoinComplex F β)).toRingHom.toAlgebra
        have _ : IsScalarTower ℚ F F' := isScalarTower_rat F F'
        have _ : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
        let e_el : F := ⟨e, he_F⟩
        have he_el_ne : e_el ≠ 0 := fun h0 => he_ne (congrArg Subtype.val h0)
        have he_el_int : IsIntegral ℤ e_el := hint_sub he_intZ
        have heinv_el_int : IsIntegral ℤ (e_el⁻¹) := hint_sub heinv_intZ
        let u_e : (𝓞 F)ˣ :=
          { val := ⟨e_el, he_el_int⟩
            inv := ⟨e_el⁻¹, heinv_el_int⟩
            val_inv := Subtype.ext (mul_inv_cancel₀ he_el_ne)
            inv_val := Subtype.ext (inv_mul_cancel₀ he_el_ne) }
        obtain ⟨hF'_if, hF'_alg⟩ := adjoinComplex_adjoin_eq_top F hβ_intQ
        let β_el : F' := ⟨β, mem_adjoinComplex_self F β⟩
        have hdeg_F' : ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ F' → p ≤ B := by
          have hdeg_rel : Module.finrank F F' ≤ q := by
            have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) β_el)
            have htop_deg : Module.finrank F (⊤ : IntermediateField F F') = Module.finrank F F' :=
              LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
            rw [hF'_if, htop_deg] at h1
            have haeval : aeval β_el ((X : F[X]) ^ q - Polynomial.C e_el) = 0 := by
              have hpow_el : β_el ^ q = algebraMap F F' e_el := Subtype.ext hβ_pow
              rw [map_sub, aeval_X_pow, aeval_C, hpow_el, sub_self]
            rw [h1]
            exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F β_el haeval)
              (X_pow_sub_C_ne_zero hq.pos e_el)).trans_eq (natDegree_X_pow_sub_C)
          intro p hp hp_dvd
          rw [← Module.finrank_mul_finrank ℚ F F'] at hp_dvd
          rcases hp.dvd_mul.mp hp_dvd with h1 | h2
          · exact hdegF p hp h1
          · exact ((Nat.le_of_dvd Module.finrank_pos h2).trans hdeg_rel).trans hqB
        have hdiscr_F' : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr F').natAbs → p ≤ B := by
          let θ_β : 𝓞 F' := ⟨β_el, hint_sub hβ_intZ⟩
          have hpow_θ : θ_β ^ q = algebraMap (𝓞 F) (𝓞 F') (u_e : 𝓞 F) :=
            Subtype.ext (Subtype.ext hβ_pow)
          have hdvd := natAbs_discr_dvd_of_pow_eq_unit hq.one_le u_e θ_β hpow_θ hF'_alg
          intro p hp hp_dvd
          rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow (hp_dvd.trans hdvd)) with hpq | hpF
          · have : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hpq).symm
            omega
          · exact hdiscrF p hp hpF
        refine ⟨F', hfdF', hL₀F.trans (le_adjoinComplex F β), ?_, hdeg_F', hdiscr_F'⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨β, hβ_pow, mem_adjoinComplex_self F β⟩
        · obtain ⟨γ, hγ_pow, hγ_F⟩ := hroots_tl x htl
          exact ⟨γ, hγ_pow, (le_adjoinComplex F β) hγ_F⟩
  obtain ⟨L_r, hfdLr, hL₀_Lr, hroots_Lr, hdeg_Lr, hdiscr_Lr⟩ := hfold rootList hlist_sub
  have _ : FiniteDimensional ℚ L_r := hfdLr
  -- Step 3: Show `L ⊔ galoisPiece ε q ≤ L_r`, then transfer degree and discriminant divisibility!
  have hsup_le : L ⊔ galoisPiece ε q ≤ L_r := by
    refine sup_le (hL₀_inv.1.trans hL₀_Lr) ?_
    dsimp [galoisPiece]
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    have hint_ε : IsIntegral ℚ (((ε : K₀) : ℂ)) :=
      IsIntegral.tower_top (IsIntegral.map K₀.val.toRingHom.toIntAlgHom (ε : 𝓞 K₀).2)
    have hP_ne : (((X : ℚ[X]) ^ q - 1) * (P_ε.comp (X ^ q))) ≠ 0 :=
      mul_ne_zero (by simpa using X_pow_sub_C_ne_zero hq.pos (1 : ℚ))
        ((minpoly.monic hint_ε).comp (monic_X_pow q) (by rw [natDegree_X_pow]; exact hq.ne_zero)).ne_zero
    rw [mem_rootSet_of_ne hP_ne, map_mul, mul_eq_zero] at hz
    have hζ : IsPrimitiveRoot (primRootComplex q) q := isPrimitiveRoot_primRootComplex hq.ne_zero
    have hζ_mem_Lr : primRootComplex q ∈ L_r := hL₀_Lr (mem_adjoinComplex_self L _)
    rcases hz with hz1 | hz2
    · have hz_pow1 : z ^ q = 1 := sub_eq_zero.mp (by simpa using hz1)
      have hprod := X_pow_sub_C_eq_prod hζ hq.pos (one_pow q)
      have heval : Polynomial.eval z ((X : ℂ[X]) ^ q - Polynomial.C (1 : ℂ)) = 0 := by simp [hz_pow1]
      rw [hprod, Polynomial.eval_prod] at heval
      rcases Finset.prod_eq_zero_iff.mp heval with ⟨j, -, hj⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one,
        sub_eq_zero] at hj
      rw [hj]
      exact pow_mem hζ_mem_Lr j
    · rw [aeval_comp, aeval_X_pow] at hz2
      have hzq_in_roots : z ^ q ∈ P_ε.rootSet ℂ :=
        mem_rootSet.mpr ⟨minpoly.ne_zero hint_ε, hz2⟩
      have hzq_in_list : z ^ q ∈ rootList :=
        Finset.mem_toList.mpr (hfin_roots.mem_toFinset.mpr hzq_in_roots)
      obtain ⟨β, hβ_pow, hβ_Lr⟩ := hroots_Lr (z ^ q) hzq_in_list
      have hprod := X_pow_sub_C_eq_prod hζ hq.pos hβ_pow
      have heval : Polynomial.eval z ((X : ℂ[X]) ^ q - Polynomial.C (z ^ q)) = 0 := by simp
      rw [hprod, Polynomial.eval_prod] at heval
      rcases Finset.prod_eq_zero_iff.mp heval with ⟨j, -, hj⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      rw [hj]
      exact L_r.mul_mem (pow_mem hζ_mem_Lr j) hβ_Lr
  let _ : Algebra ↥(L ⊔ galoisPiece ε q) L_r :=
    (IntermediateField.inclusion hsup_le).toRingHom.toAlgebra
  refine ⟨fun p hp hp_dvd => ?_, fun p hp hp_dvd => ?_⟩
  · have _ : IsScalarTower ℚ ↥(L ⊔ galoisPiece ε q) L_r :=
      isScalarTower_rat ↥(L ⊔ galoisPiece ε q) L_r
    have _ : FiniteDimensional ↥(L ⊔ galoisPiece ε q) L_r :=
      Module.Finite.of_restrictScalars_finite ℚ ↥(L ⊔ galoisPiece ε q) L_r
    have hdvd_Lr : Module.finrank ℚ ↥(L ⊔ galoisPiece ε q) ∣ Module.finrank ℚ L_r :=
      ⟨Module.finrank ↥(L ⊔ galoisPiece ε q) L_r,
        (Module.finrank_mul_finrank ℚ ↥(L ⊔ galoisPiece ε q) L_r).symm⟩
    exact hdeg_Lr p hp (hp_dvd.trans hdvd_Lr)
  · have hdvd_discr :
        (NumberField.discr ↥(L ⊔ galoisPiece ε q)).natAbs ∣ (NumberField.discr L_r).natAbs :=
      Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr ↥(L ⊔ galoisPiece ε q) L_r)
    exact hdiscr_Lr p hp (hp_dvd.trans hdvd_discr)

/-- **Prime-Divisor Invariant for `kummerSplittingField K₀ a₂ ε Z`**:
every prime factor of `[M_Z : ℚ]` or `(NumberField.discr M_Z).natAbs` is at most
`max (kummerBaseCutoff K₀ a₂ ε) Z`. -/
lemma kummerSplittingField_prime_factors_le
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) (Z : ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ (kummerSplittingField K₀ a₂ ε Z) →
      p ≤ max (kummerBaseCutoff K₀ a₂ ε) Z) ∧
    (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr (kummerSplittingField K₀ a₂ ε Z)).natAbs →
      p ≤ max (kummerBaseCutoff K₀ a₂ ε) Z) := by
  induction Z with
  | zero =>
      refine ⟨fun p _ hp_dvd => ?_, fun p _ hp_dvd => ?_⟩
      · have hle : p ≤ Module.finrank ℚ (kummerSplittingField K₀ a₂ ε 0) :=
          Nat.le_of_dvd Module.finrank_pos hp_dvd
        exact hle.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · have hpos : 0 < (NumberField.discr (kummerSplittingField K₀ a₂ ε 0)).natAbs :=
          Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
        have hle : p ≤ (NumberField.discr (kummerSplittingField K₀ a₂ ε 0)).natAbs :=
          Nat.le_of_dvd hpos hp_dvd
        exact hle.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  | succ n ih =>
      have hle_B : max (kummerBaseCutoff K₀ a₂ ε) n ≤ max (kummerBaseCutoff K₀ a₂ ε) (n + 1) :=
        max_le_max_left _ (Nat.le_succ n)
      have hdeg_n : ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ (kummerSplittingField K₀ a₂ ε n) →
          p ≤ max (kummerBaseCutoff K₀ a₂ ε) (n + 1) :=
        fun p hp hd => (ih.1 p hp hd).trans hle_B
      have hdiscr_n :
          ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr (kummerSplittingField K₀ a₂ ε n)).natAbs →
            p ≤ max (kummerBaseCutoff K₀ a₂ ε) (n + 1) :=
        fun p hp hd => (ih.2 p hp hd).trans hle_B
      have htr : ∀ (A B : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] [FiniteDimensional ℚ B],
          A = B → Module.finrank ℚ A = Module.finrank ℚ B ∧ NumberField.discr A = NumberField.discr B := by
        rintro A B _ _ rfl
        exact ⟨rfl, rfl⟩
      by_cases hq : (n + 1).Prime ∧ 3 ≤ n + 1
      · have _ : FiniteDimensional ℚ (galoisPiece ε (n + 1)) := (galoisPiece_props ε hq.1).1
        obtain ⟨heq_deg, heq_discr⟩ := htr _ _ (kummerSplittingField_succ_pos K₀ a₂ ε hq)
        have hNL : galoisClosureOfField K₀ ≤ kummerSplittingField K₀ a₂ ε n :=
          (le_sup_left : galoisClosureOfField K₀ ≤ kummerSplittingField K₀ a₂ ε 0).trans
            (kummerSplittingField_mono K₀ a₂ ε (Nat.zero_le n))
        obtain ⟨h1, h2⟩ := sup_galoisPiece_prime_factors K₀ ε hq.1 (le_max_right _ _)
          (kummerSplittingField K₀ a₂ ε n) hNL hdeg_n hdiscr_n
        rw [heq_deg, heq_discr]
        exact ⟨h1, h2⟩
      · obtain ⟨heq_deg, heq_discr⟩ := htr _ _ (kummerSplittingField_succ_neg K₀ a₂ ε hq)
        rw [heq_deg, heq_discr]
        exact ⟨hdeg_n, hdiscr_n⟩

lemma three_le_kummerBaseCutoff
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (a₂ : ℕ) (ε : (𝓞 K₀)ˣ) :
    3 ≤ kummerBaseCutoff K₀ a₂ ε :=
  le_max_left 3 _

attribute [irreducible] kummerBaseCutoff kummerSplittingField galoisPiece galoisClosureOfField

/-! ### Abstract Galois Fiber Counting and Linearly Disjoint Galois Group Products -/

/-- In a tower of finite Galois extensions `K ⊆ L ⊆ E`, every fiber of
`AlgEquiv.restrictNormalHom L : Gal(E/K) →* Gal(L/K)` has exact cardinality `Module.finrank L E`. -/
lemma card_restrictNormalHom_fiber
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [FiniteDimensional K E] [IsGalois K L] [IsGalois K E]
    (σ : Gal(L/K)) :
    ((Finset.univ : Finset Gal(E/K)).filter
      (fun τ => AlgEquiv.restrictNormalHom L τ = σ)).card = Module.finrank L E := by
  have _ : FiniteDimensional K L := Module.Finite.of_injective
    (IsScalarTower.toAlgHom K L E).toLinearMap (algebraMap L E).injective
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite K L E
  let res : Gal(E/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  let kerSet : Finset Gal(E/K) := Finset.univ.filter (fun κ => res κ = 1)
  have hfiber_eq : ∀ σ' : Gal(L/K),
      ((Finset.univ : Finset Gal(E/K)).filter (fun τ => res τ = σ')).card = kerSet.card := by
    intro σ'
    obtain ⟨τ₀, hτ₀⟩ := AlgEquiv.restrictNormalHom_surjective E σ'
    symm
    refine Finset.card_bij (fun κ _ => τ₀ * κ) ?_ ?_ ?_
    · intro κ hκ
      rw [Finset.mem_filter] at hκ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hτ₀, hκ.2, mul_one]
    · intro κ₁ _ κ₂ _ hEq
      exact mul_left_cancel hEq
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨τ₀⁻¹ * τ, ?_, mul_inv_cancel_left τ₀ τ⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_inv, hτ₀, hτ.2, inv_mul_cancel]
  have hsum :
      (Finset.univ : Finset Gal(E/K)).card =
        ∑ σ' ∈ (Finset.univ : Finset Gal(L/K)),
          ((Finset.univ : Finset Gal(E/K)).filter (fun τ => res τ = σ')).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := res) (s := (Finset.univ : Finset Gal(E/K))) (t := (Finset.univ : Finset Gal(L/K)))
      (fun _ _ => Finset.mem_univ _))
  have hsum_const :
      ∑ σ' ∈ (Finset.univ : Finset Gal(L/K)),
          ((Finset.univ : Finset Gal(E/K)).filter (fun τ => res τ = σ')).card =
        (Finset.univ : Finset Gal(L/K)).card * kerSet.card := by
    rw [Finset.sum_congr rfl (fun σ' _ => hfiber_eq σ'), Finset.sum_const, smul_eq_mul]
  have hcardE : (Finset.univ : Finset Gal(E/K)).card = Module.finrank K E := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hcardL : (Finset.univ : Finset Gal(L/K)).card = Module.finrank K L := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hmul : Module.finrank K L * kerSet.card = Module.finrank K L * Module.finrank L E := by
    calc
      Module.finrank K L * kerSet.card = (Finset.univ : Finset Gal(E/K)).card := by
        rw [← hcardL, ← hsum_const, ← hsum]
      _ = Module.finrank K E := hcardE
      _ = Module.finrank K L * Module.finrank L E := (Module.finrank_mul_finrank K L E).symm
  have hker : kerSet.card = Module.finrank L E :=
    Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  exact (hfiber_eq σ).trans hker

/-- Summing a uniform lower bound `m` on `P`-filtered fibers of `AlgEquiv.restrictNormalHom L`
over a subset `S_L ⊆ Gal(L/K)` yields `m * S_L.card ≤ (univ.filter P).card`. -/
lemma card_filter_ge_of_restrictNormalHom_fibers
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [FiniteDimensional K E] [IsGalois K L] [IsGalois K E]
    (S_L : Finset Gal(L/K)) (P : Gal(E/K) → Prop) [DecidablePred P] (m : ℕ)
    (hfib : ∀ σ ∈ S_L,
      m ≤ (((Finset.univ : Finset Gal(E/K)).filter
        (fun τ => AlgEquiv.restrictNormalHom L τ = σ)).filter P).card) :
    m * S_L.card ≤ ((Finset.univ : Finset Gal(E/K)).filter P).card := by
  let fib : Gal(L/K) → Finset Gal(E/K) := fun σ =>
    ((Finset.univ : Finset Gal(E/K)).filter
      (fun τ => AlgEquiv.restrictNormalHom L τ = σ)).filter P
  have hdisj : (S_L : Set Gal(L/K)).PairwiseDisjoint fib := by
    intro σ₁ _ σ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro τ h₁ h₂
    have he₁ : AlgEquiv.restrictNormalHom L τ = σ₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
    have he₂ : AlgEquiv.restrictNormalHom L τ = σ₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
    exact hne (he₁.symm.trans he₂)
  have hsub : S_L.biUnion fib ⊆ (Finset.univ : Finset Gal(E/K)).filter P := by
    intro τ hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨σ, _, hτσ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτσ).2⟩
  calc
    m * S_L.card = ∑ _σ ∈ S_L, m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ σ ∈ S_L, (fib σ).card := Finset.sum_le_sum hfib
    _ = (S_L.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset Gal(E/K)).filter P).card := Finset.card_le_card hsub

/-- At most one element in a fiber of `AlgEquiv.restrictNormalHom L : Gal(E/K) →* Gal(L/K)` can fix
a subset `S_gen ⊆ E` that generates `E` as an `L`-algebra (`Algebra.adjoin L S_gen = ⊤`). -/
lemma card_restrictNormalHom_fiber_fixing_le_one
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [FiniteDimensional K E] [Normal K L] (S_gen : Set E) (hgen : Algebra.adjoin L S_gen = ⊤)
    (σ : Gal(L/K)) :
    (((Finset.univ : Finset Gal(E/K)).filter
      (fun τ => AlgEquiv.restrictNormalHom L τ = σ)).filter
        (fun τ => ∀ x ∈ S_gen, τ x = x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro τ₁ h₁ τ₂ h₂
  have hres₁ : AlgEquiv.restrictNormalHom L τ₁ = σ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
  have hres₂ : AlgEquiv.restrictNormalHom L τ₂ = σ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
  have hfix₁ : ∀ x ∈ S_gen, τ₁ x = x := (Finset.mem_filter.mp h₁).2
  have hfix₂ : ∀ x ∈ S_gen, τ₂ x = x := (Finset.mem_filter.mp h₂).2
  let Eq_sub : Subalgebra L E :=
    { carrier := {x : E | τ₁ x = τ₂ x}
      mul_mem' := fun {a b} ha hb => by change τ₁ (a * b) = τ₂ (a * b); rw [map_mul, map_mul, ha, hb]
      one_mem' := by change τ₁ 1 = τ₂ 1; rw [map_one, map_one]
      add_mem' := fun {a b} ha hb => by change τ₁ (a + b) = τ₂ (a + b); rw [map_add, map_add, ha, hb]
      zero_mem' := by change τ₁ 0 = τ₂ 0; rw [map_zero, map_zero]
      algebraMap_mem' := fun y => by
        change τ₁ (algebraMap L E y) = τ₂ (algebraMap L E y)
        have hc₁ : τ₁ (algebraMap L E y) = algebraMap L E ((AlgEquiv.restrictNormalHom L τ₁) y) :=
          (AlgEquiv.restrictNormal_commutes τ₁ L y).symm
        have hc₂ : τ₂ (algebraMap L E y) = algebraMap L E ((AlgEquiv.restrictNormalHom L τ₂) y) :=
          (AlgEquiv.restrictNormal_commutes τ₂ L y).symm
        rw [hc₁, hc₂, hres₁, hres₂] }
  have htop : (⊤ : Subalgebra L E) ≤ Eq_sub := by
    rw [← hgen, Algebra.adjoin_le_iff]
    intro x hx
    change τ₁ x = τ₂ x
    rw [hfix₁ x hx, hfix₂ x hx]
  ext z
  exact htop (Algebra.mem_top : z ∈ ⊤)

/-- When two finite Galois intermediate fields `A, B : IntermediateField F E` are linearly disjoint
over `F`, `IntermediateField.restrictNormalHomSupProd A B` is a bijection
`Gal(↥(A ⊔ B)/F) → Gal(A/F) × Gal(B/F)`. -/
lemma restrictNormalHomSupProd_bijective_of_linearDisjoint
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (A B : IntermediateField F E)
    [FiniteDimensional F A] [FiniteDimensional F B] [IsGalois F A] [IsGalois F B]
    (hdisj : A.LinearDisjoint B) :
    Function.Bijective (IntermediateField.restrictNormalHomSupProd A B) := by
  have _ : FiniteDimensional F ↥(A ⊔ B) := IntermediateField.finiteDimensional_sup A B
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨IntermediateField.restrictNormalHomSupProd_injective A B, ?_⟩
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank]
  exact hdisj.finrank_sup

/-- A finite Galois simple extension `A = F⟮α⟯` of degree `> 1` admits an automorphism `σ : Gal(A/F)`
moving `α`. -/
lemma exists_aut_ne_self_of_adjoin_simple
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α : E} (hα_alg : IsAlgebraic F α)
    (hdeg : 1 < Module.finrank F ↥(IntermediateField.adjoin F ({α} : Set E)))
    [IsGalois F ↥(IntermediateField.adjoin F ({α} : Set E))] :
    let A := IntermediateField.adjoin F ({α} : Set E)
    ∃ σ : Gal(A/F), (σ ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : E) ≠ α := by
  intro A
  have _ : FiniteDimensional F A :=
    IntermediateField.finiteDimensional_adjoin fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact hα_alg.isIntegral
  have hcard : 1 < Fintype.card Gal(A/F) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact hdeg
  have _ : Nontrivial Gal(A/F) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨σ, hσ_ne⟩ := exists_ne (1 : Gal(A/F))
  refine ⟨σ, fun hfix => hσ_ne ?_⟩
  let θ : A := ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
  have hθ_fix : σ θ = θ := Subtype.ext hfix
  let Eq_sub : Subalgebra F A :=
    { carrier := {x : A | σ x = x}
      mul_mem' := fun {a b} ha hb => by change σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := fun {a b} ha hb => by change σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      algebraMap_mem' := σ.commutes }
  have hA_top : IntermediateField.adjoin F ({θ} : Set A) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let J : IntermediateField F E := (IntermediateField.adjoin F ({θ} : Set A)).map A.val
    have hA_le : A ≤ J := by
      dsimp [A]
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨θ, IntermediateField.mem_adjoin_simple_self F θ, rfl⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := hA_le z.2
    have : w = z := Subtype.ext hw_eq
    exact this ▸ hw_mem
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) θ)
  have halg_top : Algebra.adjoin F ({θ} : Set A) = ⊤ := by
    rw [← hsub, hA_top]; rfl
  have htop : (⊤ : Subalgebra F A) ≤ Eq_sub := by
    rw [← halg_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hθ_fix
  apply AlgEquiv.ext
  intro z
  exact htop (Algebra.mem_top : z ∈ ⊤)

/-- Adjoining a primitive `q`-th root of unity `ζ ∈ M` (`q` prime) over a characteristic-zero field
`K₀` yields a finite abelian Galois extension `K₀⟮ζ⟯ / K₀`. -/
lemma isAbelianGalois_adjoin_primRoot
    {K₀ M : Type*} [Field K₀] [CharZero K₀] [Field M] [Algebra K₀ M]
    {q : ℕ} (hq : q.Prime) {ζ : M} (hζ : IsPrimitiveRoot ζ q) :
    let C_q := IntermediateField.adjoin K₀ ({ζ} : Set M)
    FiniteDimensional K₀ C_q ∧ IsAbelianGalois K₀ C_q := by
  intro C_q
  have hint : IsIntegral K₀ ζ :=
    isIntegral_of_pow_pos hq.pos (hζ.pow_eq_one ▸ isIntegral_one)
  have hfd : FiniteDimensional K₀ C_q :=
    IntermediateField.finiteDimensional_adjoin fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]; exact hint
  have _ : FiniteDimensional K₀ C_q := hfd
  let ζ_C : C_q := ⟨ζ, IntermediateField.mem_adjoin_simple_self K₀ ζ⟩
  have hζ_C : IsPrimitiveRoot ζ_C q := by
    rw [IsPrimitiveRoot.iff_def] at hζ ⊢
    exact ⟨Subtype.ext hζ.1, fun l hl => hζ.2 l (congrArg Subtype.val hl)⟩
  have hC_top : IntermediateField.adjoin K₀ ({ζ_C} : Set C_q) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let J : IntermediateField K₀ M := (IntermediateField.adjoin K₀ ({ζ_C} : Set C_q)).map C_q.val
    have hle : C_q ≤ J := by
      dsimp [C_q]
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨ζ_C, IntermediateField.mem_adjoin_simple_self K₀ ζ_C, rfl⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := hle z.2
    have : w = z := Subtype.ext hw_eq
    exact this ▸ hw_mem
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K₀) ζ_C)
  have halg_top : Algebra.adjoin K₀ ({ζ_C} : Set C_q) = ⊤ := by
    rw [← hsub, hC_top]; rfl
  let P0 : K₀[X] := X ^ q - Polynomial.C 1
  have hsplit : (P0.map (algebraMap K₀ C_q)).Splits := by
    dsimp [P0]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_one]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ_C (one_pow q)
  have hsp : Polynomial.IsSplittingField K₀ C_q P0 := by
    refine ⟨hsplit, ?_⟩
    rw [eq_top_iff, ← halg_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    refine Algebra.subset_adjoin ?_
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero hq.pos (1 : K₀))]
    rw [map_sub, aeval_X_pow, aeval_C, map_one, hζ_C.pow_eq_one, sub_self]
  have _ : Polynomial.IsSplittingField K₀ C_q P0 := hsp
  have _ : Normal K₀ C_q := Normal.of_isSplittingField P0
  have _ : Algebra.IsSeparable K₀ C_q := Algebra.IsSeparable.of_integral K₀ C_q
  have _ : IsGalois K₀ C_q := {}
  have hpow_root : ∀ σ : Gal(C_q/K₀), ∃ a : ℕ, σ ζ_C = ζ_C ^ a := by
    intro σ
    have hpow1 : (σ ζ_C) ^ q = 1 := by
      rw [← map_pow, hζ_C.pow_eq_one, map_one]
    have hprod := X_pow_sub_C_eq_prod hζ_C hq.pos (one_pow q)
    have heval : Polynomial.eval (σ ζ_C) ((X : C_q[X]) ^ q - Polynomial.C (1 : C_q)) = 0 := by
      simp [hpow1]
    rw [hprod, Polynomial.eval_prod] at heval
    rcases Finset.prod_eq_zero_iff.mp heval with ⟨a, -, ha⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one,
      sub_eq_zero] at ha
    exact ⟨a, ha⟩
  have _ : IsMulCommutative Gal(C_q/K₀) :=
    .of_comm fun σ τ => by
      obtain ⟨a, ha⟩ := hpow_root σ
      obtain ⟨b, hb⟩ := hpow_root τ
      have hζ_comm : (σ * τ) ζ_C = (τ * σ) ζ_C := by
        change σ (τ ζ_C) = τ (σ ζ_C)
        rw [hb, map_pow, ha, ← pow_mul, mul_comm a b, pow_mul, ← hb, ← map_pow, ← ha]
      let Eq_sub : Subalgebra K₀ C_q :=
        { carrier := {x : C_q | (σ * τ) x = (τ * σ) x}
          mul_mem' := fun {x y} hx hy => by
            change (σ * τ) (x * y) = (τ * σ) (x * y); rw [map_mul, map_mul, hx, hy]
          one_mem' := by change (σ * τ) 1 = (τ * σ) 1; rw [map_one, map_one]
          add_mem' := fun {x y} hx hy => by
            change (σ * τ) (x + y) = (τ * σ) (x + y); rw [map_add, map_add, hx, hy]
          zero_mem' := by change (σ * τ) 0 = (τ * σ) 0; rw [map_zero, map_zero]
          algebraMap_mem' := fun k => by
            change (σ * τ) (algebraMap K₀ C_q k) = (τ * σ) (algebraMap K₀ C_q k)
            rw [(σ * τ).commutes, (τ * σ).commutes] }
      have htop : (⊤ : Subalgebra K₀ C_q) ≤ Eq_sub := by
        rw [← halg_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact hζ_comm
      apply AlgEquiv.ext
      intro z
      exact htop (Algebra.mem_top : z ∈ ⊤)
  exact ⟨hfd, {}⟩

/-- Adjoining a square root `ξ ∈ M` of a nonsquare `η ∈ K₀` over a characteristic-zero field `K₀`
yields an abelian Galois quadratic extension `K₀⟮ξ⟯ / K₀` of degree `2`. -/
lemma isAbelianGalois_adjoin_nonsquare
    {K₀ M : Type*} [Field K₀] [CharZero K₀] [Field M] [CharZero M] [Algebra K₀ M]
    {η : K₀} (hη : ∀ b : K₀, b ^ 2 ≠ η) {ξ : M} (hξ : ξ ^ 2 = algebraMap K₀ M η) :
    let U₂ := IntermediateField.adjoin K₀ ({ξ} : Set M)
    FiniteDimensional K₀ U₂ ∧ Module.finrank K₀ U₂ = 2 ∧ IsAbelianGalois K₀ U₂ := by
  intro U₂
  have hirr : Irreducible ((X : K₀[X]) ^ 2 - Polynomial.C η) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two hη
  have hint : IsIntegral K₀ ξ :=
    ⟨X ^ 2 - Polynomial.C η, monic_X_pow_sub_C η (by norm_num), by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hξ, sub_self]⟩
  have hfd : FiniteDimensional K₀ U₂ :=
    IntermediateField.finiteDimensional_adjoin fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]; exact hint
  have _ : FiniteDimensional K₀ U₂ := hfd
  have hmin : minpoly K₀ ξ = (X : K₀[X]) ^ 2 - Polynomial.C η := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C η (by norm_num))).symm
    rw [map_sub, aeval_X_pow, aeval_C, hξ, sub_self]
  have hdeg : Module.finrank K₀ U₂ = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  let ξ_U : U₂ := ⟨ξ, IntermediateField.mem_adjoin_simple_self K₀ ξ⟩
  have hξ_U : ξ_U ^ 2 = algebraMap K₀ U₂ η := Subtype.ext hξ
  have hU_top : IntermediateField.adjoin K₀ ({ξ_U} : Set U₂) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let J : IntermediateField K₀ M := (IntermediateField.adjoin K₀ ({ξ_U} : Set U₂)).map U₂.val
    have hle : U₂ ≤ J := by
      dsimp [U₂]
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨ξ_U, IntermediateField.mem_adjoin_simple_self K₀ ξ_U, rfl⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := hle z.2
    have : w = z := Subtype.ext hw_eq
    exact this ▸ hw_mem
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K₀) ξ_U)
  have halg_top : Algebra.adjoin K₀ ({ξ_U} : Set U₂) = ⊤ := by
    rw [← hsub, hU_top]; rfl
  let P2 : K₀[X] := X ^ 2 - Polynomial.C η
  have hsplit : (P2.map (algebraMap K₀ U₂)).Splits := by
    dsimp [P2]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have _ : CharP U₂ 0 := CharP.ofCharZero U₂
    have hneg1 : IsPrimitiveRoot (-1 : U₂) 2 :=
      IsPrimitiveRoot.neg_one (p := 0) (by norm_num : (0 : ℕ) ≠ 2)
    exact X_pow_sub_C_splits_of_isPrimitiveRoot hneg1 hξ_U
  have hsp : Polynomial.IsSplittingField K₀ U₂ P2 := by
    refine ⟨hsplit, ?_⟩
    rw [eq_top_iff, ← halg_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    refine Algebra.subset_adjoin ?_
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by norm_num) η)]
    rw [map_sub, aeval_X_pow, aeval_C, hξ_U, sub_self]
  have _ : Polynomial.IsSplittingField K₀ U₂ P2 := hsp
  have _ : Normal K₀ U₂ := Normal.of_isSplittingField P2
  have _ : Algebra.IsSeparable K₀ U₂ := Algebra.IsSeparable.of_integral K₀ U₂
  have _ : IsGalois K₀ U₂ := {}
  have hcard : Nat.card Gal(U₂/K₀) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclic Gal(U₂/K₀) := isCyclic_of_prime_card hcard
  exact ⟨hfd, hdeg, IsAbelianGalois.of_isCyclic K₀ U₂⟩

/-- Two-generator Kummer subextension `K₀⟮ζ, α⟯` (`ζ` primitive `q`-th root of unity, `α ^ q = ε`)
inside `M` is finite and Galois over `K₀`. -/
lemma isGalois_adjoin_primRoot_and_root
    {K₀ M : Type*} [Field K₀] [CharZero K₀] [Field M] [Algebra K₀ M] [FiniteDimensional K₀ M]
    {q : ℕ} (hq : q.Prime) {e₀ : K₀}
    {ζ α : M} (hζ : IsPrimitiveRoot ζ q) (hα : α ^ q = algebraMap K₀ M e₀) :
    let H_q := IntermediateField.adjoin K₀ ({ζ, α} : Set M)
    FiniteDimensional K₀ H_q ∧ IsGalois K₀ H_q := by
  intro H_q
  have hfd : FiniteDimensional K₀ H_q :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have _ : FiniteDimensional K₀ H_q := hfd
  let ζ_H : H_q := ⟨ζ, IntermediateField.subset_adjoin K₀ _ (Set.mem_insert _ _)⟩
  let α_H : H_q := ⟨α,
    IntermediateField.subset_adjoin K₀ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hζ_H : IsPrimitiveRoot ζ_H q := by
    rw [IsPrimitiveRoot.iff_def] at hζ ⊢
    exact ⟨Subtype.ext hζ.1, fun l hl => hζ.2 l (congrArg Subtype.val hl)⟩
  have hα_H : α_H ^ q = algebraMap K₀ H_q e₀ := Subtype.ext hα
  let P_gal : K₀[X] := (X ^ q - Polynomial.C 1) * (X ^ q - Polynomial.C e₀)
  have hsplit : (P_gal.map (algebraMap K₀ H_q)).Splits := by
    dsimp [P_gal]
    rw [Polynomial.map_mul]
    refine Splits.mul ?_ ?_
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_one]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ_H (one_pow q)
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ_H hα_H
  have hsp : Polynomial.IsSplittingField K₀ H_q P_gal := by
    refine ⟨hsplit, ?_⟩
    rw [eq_top_iff]
    let S_sub : Subalgebra K₀ H_q := Algebra.adjoin K₀ (P_gal.rootSet H_q)
    have hP_ne : P_gal ≠ 0 :=
      mul_ne_zero (X_pow_sub_C_ne_zero hq.pos (1 : K₀)) (X_pow_sub_C_ne_zero hq.pos e₀)
    have hζ_in : ζ_H ∈ S_sub := by
      refine Algebra.subset_adjoin ?_
      rw [mem_rootSet_of_ne hP_ne]
      dsimp [P_gal]
      rw [map_mul, map_sub, aeval_X_pow, aeval_C, map_one, hζ_H.pow_eq_one, sub_self, zero_mul]
    have hα_in : α_H ∈ S_sub := by
      refine Algebra.subset_adjoin ?_
      rw [mem_rootSet_of_ne hP_ne]
      dsimp [P_gal]
      rw [map_mul, map_sub (aeval α_H) (X ^ q) (Polynomial.C e₀), aeval_X_pow, aeval_C, hα_H,
        sub_self, mul_zero]
    let J_if : IntermediateField K₀ H_q := IntermediateField.adjoin K₀ ({ζ_H, α_H} : Set H_q)
    have hJ_sub : J_if.toSubalgebra = Algebra.adjoin K₀ ({ζ_H, α_H} : Set H_q) :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ =>
        Algebra.IsAlgebraic.isAlgebraic (R := K₀) x
    have hJ_top : J_if = ⊤ := by
      rw [eq_top_iff]
      intro z _
      let J_M : IntermediateField K₀ M := J_if.map H_q.val
      have hHq_le : H_q ≤ J_M := by
        dsimp [H_q]
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | h2
        · exact ⟨ζ_H, IntermediateField.subset_adjoin K₀ _ (Set.mem_insert _ _), rfl⟩
        · rw [Set.mem_singleton_iff.mp h2]
          exact ⟨α_H, IntermediateField.subset_adjoin K₀ _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)), rfl⟩
      obtain ⟨w, hw_mem, hw_eq⟩ := hHq_le z.2
      have : w = z := Subtype.ext hw_eq
      exact this ▸ hw_mem
    have halg_top : Algebra.adjoin K₀ ({ζ_H, α_H} : Set H_q) = ⊤ := by
      rw [← hJ_sub, hJ_top]; rfl
    have hle_S : (⊤ : Subalgebra K₀ H_q) ≤ S_sub := by
      rw [← halg_top, Algebra.adjoin_le_iff]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | h2
      · exact hζ_in
      · rw [Set.mem_singleton_iff.mp h2]; exact hα_in
    intro w _
    exact hle_S (Algebra.mem_top : w ∈ ⊤)
  have _ : Polynomial.IsSplittingField K₀ H_q P_gal := hsp
  have _ : Normal K₀ H_q := Normal.of_isSplittingField P_gal
  have _ : Algebra.IsSeparable K₀ H_q := Algebra.IsSeparable.of_integral K₀ H_q
  exact ⟨hfd, {}⟩

/-- Single Kummer tower step above an intermediate field `E_ab ⊆ E₀ ⊆ M` containing `ζ_q` when
`α_q ∉ E_ab` and `[E₀ : E_ab]` is coprime to the odd prime `q ≥ 3`:
`E₁ = E₀ ⊔ K₀⟮ζ_q, α_q⟯` is Galois over `K₀` of degree `[E₁ : K₀] = [E₀ : K₀] * q`, and any
`τ₀ : Gal(E₀/K₀)` extends to `τ₁ : Gal(E₁/K₀)` moving `α_q`. -/
lemma kummer_tower_step_above_base
    {K₀ M : Type*} [Field K₀] [CharZero K₀] [Field M] [Algebra K₀ M] [FiniteDimensional K₀ M]
    (E_ab E₀ : IntermediateField K₀ M)
    [FiniteDimensional K₀ E_ab] [FiniteDimensional K₀ E₀] [IsGalois K₀ E₀]
    (hEab_E₀ : E_ab ≤ E₀)
    {d₀ q : ℕ} (hd₀ : Module.finrank K₀ E₀ = Module.finrank K₀ E_ab * d₀)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hcop : d₀.Coprime q)
    {e₀ : K₀} {ζ α : M}
    (hζ : IsPrimitiveRoot ζ q) (hζ_Eab : ζ ∈ E_ab)
    (hα : α ^ q = algebraMap K₀ M e₀) (hα_not : α ∉ E_ab)
    (τ₀ : Gal(E₀/K₀)) :
    ∃ (E₁ : IntermediateField K₀ M) (_ : FiniteDimensional K₀ E₁) (_ : IsGalois K₀ E₁)
      (hle : E₀ ≤ E₁) (hα₁ : α ∈ E₁) (τ₁ : Gal(E₁/K₀)),
      Module.finrank K₀ E₁ = Module.finrank K₀ E_ab * (d₀ * q) ∧
      (∀ y : E₀, (τ₁ ⟨(y : M), hle y.2⟩ : M) = (τ₀ y : M)) ∧
      (τ₁ ⟨α, hα₁⟩ : M) ≠ α := by
  let H_q : IntermediateField K₀ M := IntermediateField.adjoin K₀ ({ζ, α} : Set M)
  obtain ⟨hfdHq, hgalHq⟩ := isGalois_adjoin_primRoot_and_root hq hζ hα
  have _ : FiniteDimensional K₀ H_q := hfdHq
  have _ : IsGalois K₀ H_q := hgalHq
  let E₁ : IntermediateField K₀ M := E₀ ⊔ H_q
  have hfdE₁ : FiniteDimensional K₀ E₁ := IntermediateField.finiteDimensional_sup E₀ H_q
  have _ : FiniteDimensional K₀ E₁ := hfdE₁
  have hgalE₁ : IsGalois K₀ E₁ := inferInstance
  have _ : IsGalois K₀ E₁ := hgalE₁
  have hle : E₀ ≤ E₁ := le_sup_left
  have hα₁ : α ∈ E₁ :=
    (le_sup_right : H_q ≤ E₁)
      (IntermediateField.subset_adjoin K₀ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let _ : Algebra E_ab E₀ := (IntermediateField.inclusion hEab_E₀).toRingHom.toAlgebra
  let _ : Algebra E₀ E₁ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower K₀ E_ab E₀ := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : IsScalarTower K₀ E₀ E₁ := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : FiniteDimensional E_ab E₀ := Module.Finite.of_restrictScalars_finite K₀ E_ab E₀
  have _ : FiniteDimensional E₀ E₁ := Module.Finite.of_restrictScalars_finite K₀ E₀ E₁
  have hdeg_EabE₀ : Module.finrank E_ab E₀ = d₀ := by
    have hmul := Module.finrank_mul_finrank K₀ E_ab E₀
    rw [hd₀] at hmul
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  let α_el : E₁ := ⟨α, hα₁⟩
  have hα_el_pow : α_el ^ q = algebraMap E₀ E₁ (algebraMap K₀ E₀ e₀) := by
    rw [← IsScalarTower.algebraMap_apply K₀ E₀ E₁]
    exact Subtype.ext hα
  -- `E₁ = E₀⟮α_el⟯` and `E₀[α_el] = ⊤`
  have hE₁_gen :
      IntermediateField.adjoin E₀ ({α_el} : Set E₁) = ⊤ ∧
        Algebra.adjoin E₀ ({α_el} : Set E₁) = ⊤ := by
    let J_if : IntermediateField E₀ E₁ := IntermediateField.adjoin E₀ ({α_el} : Set E₁)
    have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := E₀) α_el)
    have hJ_top : J_if = ⊤ := by
      rw [eq_top_iff]
      have _ : IsScalarTower K₀ E₀ E₁ := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      let M_sub : IntermediateField K₀ M := (J_if.restrictScalars K₀).map E₁.val
      have hE₁_le_M : E₁ ≤ M_sub := by
        dsimp [E₁]
        refine sup_le ?_ ?_
        · intro y hy
          exact ⟨algebraMap E₀ E₁ ⟨y, hy⟩, J_if.algebraMap_mem ⟨y, hy⟩, rfl⟩
        · dsimp [H_q]
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          rcases Set.mem_insert_iff.mp hy with rfl | h2
          · have hζ₀ : y ∈ E₀ := hEab_E₀ hζ_Eab
            exact ⟨algebraMap E₀ E₁ ⟨y, hζ₀⟩, J_if.algebraMap_mem ⟨y, hζ₀⟩, rfl⟩
          · rw [Set.mem_singleton_iff.mp h2]
            exact ⟨α_el, IntermediateField.mem_adjoin_simple_self E₀ α_el, rfl⟩
      intro z _
      obtain ⟨w, hwJ, hw_eq⟩ := hE₁_le_M z.2
      have : w = z := Subtype.ext hw_eq
      exact this ▸ hwJ
    dsimp [J_if] at hJ_top
    refine ⟨hJ_top, ?_⟩
    rw [← hsub, hJ_top]; rfl
  -- `[E₁ : E₀] = q` by `Algebra.norm E_ab` + `pow_mem_range_pow_of_coprime`
  have hcop' : (Module.finrank E_ab E₀).Coprime q := hdeg_EabE₀ ▸ hcop
  have hirr : Irreducible ((X : E₀[X]) ^ q - Polynomial.C (algebraMap K₀ E₀ e₀)) := by
    refine X_pow_sub_C_irreducible_of_prime hq fun β hβ => ?_
    have hnorm :
        (Algebra.norm E_ab β) ^ q =
          (algebraMap K₀ E_ab e₀) ^ (Module.finrank E_ab E₀) := by
      rw [← map_pow, hβ, IsScalarTower.algebraMap_apply K₀ E_ab E₀, Algebra.norm_algebraMap]
    obtain ⟨γ, hγ⟩ :=
      (pow_mem_range_pow_of_coprime hcop' (algebraMap K₀ E_ab e₀)).mp
        ⟨Algebra.norm E_ab β, hnorm⟩
    have hγ_M : (γ : M) ^ q = algebraMap K₀ M e₀ := congrArg Subtype.val hγ
    have hprod := X_pow_sub_C_eq_prod hζ hq.pos hγ_M
    have heval : Polynomial.eval α ((X : M[X]) ^ q - Polynomial.C (algebraMap K₀ M e₀)) = 0 := by
      simp [hα]
    rw [hprod, Polynomial.eval_prod] at heval
    rcases Finset.prod_eq_zero_iff.mp heval with ⟨j, -, hj⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    apply hα_not
    rw [hj]
    exact E_ab.mul_mem (pow_mem hζ_Eab j) γ.2
  have hmin : minpoly E₀ α_el = (X : E₀[X]) ^ q - Polynomial.C (algebraMap K₀ E₀ e₀) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_
      (monic_X_pow_sub_C _ hq.ne_zero)).symm
    rw [map_sub, aeval_X_pow, aeval_C, hα_el_pow, sub_self]
  have hdeg_rel : Module.finrank E₀ E₁ = q := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := E₀) α_el)
    have htop_deg : Module.finrank E₀ (⊤ : IntermediateField E₀ E₁) = Module.finrank E₀ E₁ :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [hE₁_gen.1, htop_deg, hmin, natDegree_X_pow_sub_C] at h1
    exact h1
  let fib := (Finset.univ : Finset Gal(E₁/K₀)).filter
    (fun τ => AlgEquiv.restrictNormalHom E₀ τ = τ₀)
  have hfib_card : fib.card = q :=
    (card_restrictNormalHom_fiber (K := K₀) (L := E₀) (E := E₁) τ₀).trans hdeg_rel
  have hfix_le1 : (fib.filter (fun τ => ∀ x ∈ ({α_el} : Set E₁), τ x = x)).card ≤ 1 :=
    card_restrictNormalHom_fiber_fixing_le_one ({α_el} : Set E₁) hE₁_gen.2 τ₀
  have hgood_pos : 0 < (fib.filter (fun τ => ¬ (∀ x ∈ ({α_el} : Set E₁), τ x = x))).card := by
    by_contra h0
    have hempty : fib.filter (fun τ => ¬ (∀ x ∈ ({α_el} : Set E₁), τ x = x)) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hsub : fib ⊆ fib.filter (fun τ => ∀ x ∈ ({α_el} : Set E₁), τ x = x) := by
      intro τ hτ
      rw [Finset.mem_filter]
      refine ⟨hτ, ?_⟩
      by_contra hnot
      have : τ ∈ (∅ : Finset Gal(E₁/K₀)) := hempty ▸ Finset.mem_filter.mpr ⟨hτ, hnot⟩
      exact Finset.notMem_empty τ this
    have hle_card := Finset.card_le_card hsub
    omega
  obtain ⟨τ₁, hτ₁_mem⟩ := Finset.card_pos.mp hgood_pos
  have hτ₁_res : AlgEquiv.restrictNormalHom E₀ τ₁ = τ₀ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₁_mem).1).2
  have hτ₁_α : (τ₁ α_el : M) ≠ α := by
    intro hEq
    apply (Finset.mem_filter.mp hτ₁_mem).2
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Subtype.ext hEq
  refine ⟨E₁, hfdE₁, hgalE₁, hle, hα₁, τ₁, ?_, ?_, hτ₁_α⟩
  · rw [← Module.finrank_mul_finrank K₀ E₀ E₁, hd₀, hdeg_rel, Nat.mul_assoc]
  · intro y
    have hcomm := AlgEquiv.restrictNormal_commutes τ₁ E₀ y
    rw [← hτ₁_res]
    exact (congrArg Subtype.val hcomm).symm

/-- **Phase A Abstract Joint Non-Fixing Automorphism Theorem**:
in any finite Galois extension `M / K₀` of algebraic number fields containing a square root `ξ` of
a nonsquare `η ∈ K₀`, a primitive `q`-th root of unity `ζ_q`, and a `q`-th root `α_q` of a primitive
unit `ε ∈ (𝓞 K₀)ˣ` for every odd prime `3 ≤ q ≤ Z`, there exists `g : Gal(M / K₀)` that simultaneously
moves `ξ` (`g ξ ≠ ξ`) and moves every `α_q` (`g α_q ≠ α_q`). -/
lemma phaseA_exists_good_galK
    {K₀ M : Type*} [Field K₀] [NumberField K₀] [Field M] [NumberField M]
    [Algebra K₀ M] [IsGalois K₀ M]
    {η : K₀} (hη : ∀ b : K₀, b ^ 2 ≠ η) {ξ : M} (hξ : ξ ^ 2 = algebraMap K₀ M η)
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀))
    (Z : ℕ)
    (ζ_fn : ℕ → M) (hζ_fn : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ Z → IsPrimitiveRoot (ζ_fn q) q)
    (α_fn : ℕ → M) (hα_fn : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ Z →
      (α_fn q) ^ q = algebraMap K₀ M (ε : K₀)) :
    ∃ g : Gal(M/K₀),
      g ξ ≠ ξ ∧ ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ Z → g (α_fn q) ≠ α_fn q := by
  have _ : IsScalarTower ℚ K₀ M := isScalarTower_rat K₀ M
  have _ : FiniteDimensional K₀ M := Module.Finite.of_restrictScalars_finite ℚ K₀ M
  let S_fin : Finset ℕ := (Finset.Icc 3 Z).filter Nat.Prime
  have hS_mem : ∀ q : ℕ, q ∈ S_fin ↔ q.Prime ∧ 3 ≤ q ∧ q ≤ Z := by
    intro q
    simp only [S_fin, Finset.mem_filter, Finset.mem_Icc]
    tauto
  -- Step 1: Build the abelian cyclotomic-quadratic base `E_ab = K₀⟮ξ⟯ ⊔ ⨆_{q ∈ S_fin} K₀⟮ζ_q⟯`
  let U₂ : IntermediateField K₀ M := IntermediateField.adjoin K₀ ({ξ} : Set M)
  obtain ⟨hfdU₂, _, habU₂⟩ := isAbelianGalois_adjoin_nonsquare hη hξ
  have _ : FiniteDimensional K₀ U₂ := hfdU₂
  have _ : IsAbelianGalois K₀ U₂ := habU₂
  have hbuild_Eab :
      ∀ (l : List ℕ), (∀ q ∈ l, q.Prime ∧ 3 ≤ q ∧ q ≤ Z) →
        ∃ (E : IntermediateField K₀ M) (_ : FiniteDimensional K₀ E) (_ : IsAbelianGalois K₀ E),
          U₂ ≤ E ∧ ∀ q ∈ l, ζ_fn q ∈ E := by
    intro l
    induction l with
    | nil =>
        intro _
        exact ⟨U₂, inferInstance, inferInstance, le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons q tl ih =>
        intro hl
        obtain ⟨hq_p, hq3, hqZ⟩ := hl q List.mem_cons_self
        obtain ⟨E₀, hfd0, hab0, hU_le, htl_mem⟩ :=
          ih (fun r hr => hl r (List.mem_cons_of_mem q hr))
        have _ : FiniteDimensional K₀ E₀ := hfd0
        have _ : IsAbelianGalois K₀ E₀ := hab0
        let C_q : IntermediateField K₀ M := IntermediateField.adjoin K₀ ({ζ_fn q} : Set M)
        obtain ⟨hfdC, habC⟩ := isAbelianGalois_adjoin_primRoot (K₀ := K₀) hq_p (hζ_fn q hq_p hq3 hqZ)
        have _ : FiniteDimensional K₀ C_q := hfdC
        have _ : IsAbelianGalois K₀ C_q := habC
        refine ⟨E₀ ⊔ C_q, IntermediateField.finiteDimensional_sup E₀ C_q, inferInstance,
          hU_le.trans le_sup_left, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrtl
        · exact (le_sup_right : C_q ≤ E₀ ⊔ C_q) (IntermediateField.mem_adjoin_simple_self K₀ _)
        · exact (le_sup_left : E₀ ≤ E₀ ⊔ C_q) (htl_mem r hrtl)
  obtain ⟨E_ab, hfdEab, habEab, hU₂_Eab, hζ_Eab_list⟩ :=
    hbuild_Eab S_fin.toList (fun q hq => (hS_mem q).mp (Finset.mem_toList.mp hq))
  have _ : FiniteDimensional K₀ E_ab := hfdEab
  have _ : IsAbelianGalois K₀ E_ab := habEab
  have hξ_Eab : ξ ∈ E_ab := hU₂_Eab (IntermediateField.mem_adjoin_simple_self K₀ ξ)
  have hζ_Eab : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ Z → ζ_fn q ∈ E_ab := fun q hq h3 hZ =>
    hζ_Eab_list q (Finset.mem_toList.mpr ((hS_mem q).mpr ⟨hq, h3, hZ⟩))
  -- Step 2 (inside `E_ab`): Handle `ξ` and all primes `q ∈ S_fin` with `α_fn q ∈ E_ab`
  let T_fin : Finset ℕ := S_fin.filter (fun q => α_fn q ∈ E_ab)
  let R_fin : Finset ℕ := S_fin.filter (fun q => α_fn q ∉ E_ab)
  let ξ_E : E_ab := ⟨ξ, hξ_Eab⟩
  have hξ_E_sq : ξ_E ^ 2 = algebraMap K₀ E_ab η := Subtype.ext hξ
  let A₂ : IntermediateField K₀ E_ab := IntermediateField.adjoin K₀ ({ξ_E} : Set E_ab)
  obtain ⟨hfdA₂, hdegA₂, _⟩ := isAbelianGalois_adjoin_nonsquare hη hξ_E_sq
  have _ : FiniteDimensional K₀ A₂ := hfdA₂
  obtain ⟨σ₂, hσ₂⟩ := exists_aut_ne_self_of_adjoin_simple
    (Algebra.IsAlgebraic.isAlgebraic (R := K₀) ξ_E) (by rw [hdegA₂]; norm_num)
  have hstep_T :
      ∀ (l : List ℕ), l.Nodup →
        (∀ q ∈ l, q.Prime ∧ 3 ≤ q ∧ q ≤ Z ∧ α_fn q ∈ E_ab) →
        ∃ (F : IntermediateField K₀ E_ab) (_ : FiniteDimensional K₀ F) (σ : Gal(F/K₀)),
          A₂ ≤ F ∧
          (∀ p : ℕ, p.Prime → p ∣ Module.finrank K₀ F → p = 2 ∨ p ∈ l) ∧
          (∀ hξF : ξ_E ∈ F, (σ ⟨ξ_E, hξF⟩ : E_ab) ≠ ξ_E) ∧
          (∀ q ∈ l, ∀ hαE : α_fn q ∈ E_ab,
            ∃ hαF : (⟨α_fn q, hαE⟩ : E_ab) ∈ F,
              (σ ⟨⟨α_fn q, hαE⟩, hαF⟩ : E_ab) ≠ ⟨α_fn q, hαE⟩) := by
    intro l
    induction l with
    | nil =>
        intro _ _
        refine ⟨A₂, inferInstance, σ₂, le_rfl, ?_, ?_, fun _ h => False.elim (List.not_mem_nil h)⟩
        · intro p hp hdvd
          rw [hdegA₂] at hdvd
          exact Or.inl ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hdvd).symm
        · intro _
          exact hσ₂
    | cons q tl ih =>
        intro hnodup hl
        obtain ⟨hq_not_tl, hnodup_tl⟩ := List.nodup_cons.mp hnodup
        obtain ⟨hq_p, hq3, hqZ, hαq_E⟩ := hl q List.mem_cons_self
        obtain ⟨F₀, hfdF₀, σ₀, hA₂_F₀, hprimes_F₀, hσ₀_ξ, hσ₀_tl⟩ :=
          ih hnodup_tl (fun r hr => hl r (List.mem_cons_of_mem q hr))
        have _ : FiniteDimensional K₀ F₀ := hfdF₀
        let α_E : E_ab := ⟨α_fn q, hαq_E⟩
        have hα_E_pow : α_E ^ q = algebraMap K₀ E_ab (ε : K₀) := Subtype.ext (hα_fn q hq_p hq3 hqZ)
        let A_q : IntermediateField K₀ E_ab := IntermediateField.adjoin K₀ ({α_E} : Set E_ab)
        have hirr_q : Irreducible ((X : K₀[X]) ^ q - Polynomial.C (ε : K₀)) :=
          X_pow_sub_C_irreducible_of_prime hq_p (hε_prim q hq_p.two_le)
        have hint_αE : IsIntegral K₀ α_E := Algebra.IsIntegral.isIntegral α_E
        have _ : FiniteDimensional K₀ A_q :=
          IntermediateField.finiteDimensional_adjoin fun z hz => by
            rw [Set.mem_singleton_iff.mp hz]; exact hint_αE
        have hmin_q : minpoly K₀ α_E = (X : K₀[X]) ^ q - Polynomial.C (ε : K₀) := by
          refine (minpoly.eq_of_irreducible_of_monic hirr_q ?_
            (monic_X_pow_sub_C (ε : K₀) hq_p.ne_zero)).symm
          rw [map_sub, aeval_X_pow, aeval_C, hα_E_pow, sub_self]
        have hdeg_Aq : Module.finrank K₀ A_q = q := by
          rw [IntermediateField.adjoin.finrank hint_αE, hmin_q, natDegree_X_pow_sub_C]
        have hcop : (Module.finrank K₀ F₀).Coprime (Module.finrank K₀ A_q) := by
          rw [hdeg_Aq]
          refine (hq_p.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
          rcases hprimes_F₀ q hq_p hdvd with hq2 | hq_in_tl
          · omega
          · exact hq_not_tl hq_in_tl
        have hdisj : F₀.LinearDisjoint A_q := IntermediateField.LinearDisjoint.of_finrank_coprime hcop
        obtain ⟨σ_q, hσ_q⟩ := exists_aut_ne_self_of_adjoin_simple
          (Algebra.IsAlgebraic.isAlgebraic (R := K₀) α_E) (by rw [hdeg_Aq]; omega)
        have hbij := restrictNormalHomSupProd_bijective_of_linearDisjoint F₀ A_q hdisj
        obtain ⟨σ, hσ_prod⟩ := hbij.2 (σ₀, σ_q)
        have hσ_F₀ : (IntermediateField.restrictNormalHomSupProd F₀ A_q σ).1 = σ₀ :=
          congrArg Prod.fst hσ_prod
        have hσ_Aq : (IntermediateField.restrictNormalHomSupProd F₀ A_q σ).2 = σ_q :=
          congrArg Prod.snd hσ_prod
        refine ⟨F₀ ⊔ A_q, IntermediateField.finiteDimensional_sup F₀ A_q, σ,
          hA₂_F₀.trans le_sup_left, ?_, ?_, ?_⟩
        · intro p hp hdvd
          rw [hdisj.finrank_sup, hdeg_Aq] at hdvd
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · rcases hprimes_F₀ p hp h1 with rfl | htl
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem q htl)
          · exact Or.inr (List.mem_cons.mpr (Or.inl ((hq_p.dvd_iff_eq hp.ne_one).mp h2).symm))
        · intro hξF
          let _ : Algebra F₀ ↥(F₀ ⊔ A_q) := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
          have hξF₀ : ξ_E ∈ F₀ := hA₂_F₀ (IntermediateField.mem_adjoin_simple_self K₀ ξ_E)
          have hcomm := AlgEquiv.restrictNormal_commutes σ F₀ ⟨ξ_E, hξF₀⟩
          have hval : (σ ⟨ξ_E, hξF⟩ : E_ab) = (σ₀ ⟨ξ_E, hξF₀⟩ : E_ab) := by
            rw [← hσ_F₀]
            exact (congrArg Subtype.val hcomm).symm
          rw [hval]
          exact hσ₀_ξ hξF₀
        · intro r hr hαE
          rcases List.mem_cons.mp hr with rfl | hrtl
          · let _ : Algebra A_q ↥(F₀ ⊔ A_q) := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
            have hαAq : (⟨α_fn r, hαE⟩ : E_ab) ∈ A_q :=
              IntermediateField.mem_adjoin_simple_self K₀ α_E
            have hαFA : (⟨α_fn r, hαE⟩ : E_ab) ∈ F₀ ⊔ A_q :=
              (le_sup_right : A_q ≤ F₀ ⊔ A_q) hαAq
            refine ⟨hαFA, ?_⟩
            have hcomm := AlgEquiv.restrictNormal_commutes σ A_q ⟨⟨α_fn r, hαE⟩, hαAq⟩
            have hval : (σ ⟨⟨α_fn r, hαE⟩, hαFA⟩ : E_ab) = (σ_q ⟨α_E, hαAq⟩ : E_ab) := by
              rw [← hσ_Aq]
              exact (congrArg Subtype.val hcomm).symm
            rw [hval]
            exact hσ_q
          · let _ : Algebra F₀ ↥(F₀ ⊔ A_q) := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
            obtain ⟨hαF₀, hne₀⟩ := hσ₀_tl r hrtl hαE
            have hαFA : (⟨α_fn r, hαE⟩ : E_ab) ∈ F₀ ⊔ A_q :=
              (le_sup_left : F₀ ≤ F₀ ⊔ A_q) hαF₀
            refine ⟨hαFA, ?_⟩
            have hcomm := AlgEquiv.restrictNormal_commutes σ F₀ ⟨⟨α_fn r, hαE⟩, hαF₀⟩
            have hval : (σ ⟨⟨α_fn r, hαE⟩, hαFA⟩ : E_ab) = (σ₀ ⟨⟨α_fn r, hαE⟩, hαF₀⟩ : E_ab) := by
              rw [← hσ_F₀]
              exact (congrArg Subtype.val hcomm).symm
            rw [hval]
            exact hne₀
  obtain ⟨F_T, hfdFT, σ_T, hA₂_FT, _, hσT_ξ, hσT_T⟩ :=
    hstep_T T_fin.toList (Finset.nodup_toList _) (fun q hq => by
      have hmem := Finset.mem_filter.mp (Finset.mem_toList.mp hq)
      obtain ⟨h1, h2, h3⟩ := (hS_mem q).mp hmem.1
      exact ⟨h1, h2, h3, hmem.2⟩)
  have _ : FiniteDimensional K₀ F_T := hfdFT
  obtain ⟨τ_Eab, hτ_Eab⟩ := AlgEquiv.restrictNormalHom_surjective E_ab σ_T
  have hτEab_ξ : (τ_Eab ξ_E : M) ≠ ξ := by
    have hξF : ξ_E ∈ F_T := hA₂_FT (IntermediateField.mem_adjoin_simple_self K₀ ξ_E)
    have hcomm := AlgEquiv.restrictNormal_commutes τ_Eab F_T ⟨ξ_E, hξF⟩
    intro hEq
    apply hσT_ξ hξF
    have h1 : τ_Eab ξ_E = ξ_E := Subtype.ext hEq
    have h2 : ((AlgEquiv.restrictNormalHom F_T τ_Eab) ⟨ξ_E, hξF⟩ : E_ab) = τ_Eab ξ_E := hcomm
    rw [hτ_Eab] at h2
    exact h2.trans h1
  have hτEab_T : ∀ q ∈ T_fin, ∃ hαE : α_fn q ∈ E_ab, (τ_Eab ⟨α_fn q, hαE⟩ : M) ≠ α_fn q := by
    intro q hqT
    have hαE : α_fn q ∈ E_ab := (Finset.mem_filter.mp hqT).2
    obtain ⟨hαF, hneF⟩ := hσT_T q (Finset.mem_toList.mpr hqT) hαE
    refine ⟨hαE, fun hEq => hneF ?_⟩
    have hcomm := AlgEquiv.restrictNormal_commutes τ_Eab F_T ⟨⟨α_fn q, hαE⟩, hαF⟩
    have h2 : ((AlgEquiv.restrictNormalHom F_T τ_Eab) ⟨⟨α_fn q, hαE⟩, hαF⟩ : E_ab) =
        τ_Eab ⟨α_fn q, hαE⟩ := hcomm
    rw [hτ_Eab] at h2
    exact h2.trans (Subtype.ext hEq)
  -- Step 3 (above `E_ab` in `M`): Kummer tower over `R_fin` (`α_fn q ∉ E_ab`) via `kummer_tower_step_above_base`
  have hstep_R :
      ∀ (l : List ℕ), l.Nodup →
        (∀ q ∈ l, q.Prime ∧ 3 ≤ q ∧ q ≤ Z ∧ α_fn q ∉ E_ab) →
        ∃ (E : IntermediateField K₀ M) (_ : FiniteDimensional K₀ E) (_ : IsGalois K₀ E)
          (hle : E_ab ≤ E) (d : ℕ) (τ : Gal(E/K₀)),
          Module.finrank K₀ E = Module.finrank K₀ E_ab * d ∧
          (∀ p : ℕ, p.Prime → p ∣ d → p ∈ l) ∧
          ((τ ⟨ξ, hle hξ_Eab⟩ : M) ≠ ξ) ∧
          (∀ q ∈ T_fin, ∃ hqE : α_fn q ∈ E, (τ ⟨α_fn q, hqE⟩ : M) ≠ α_fn q) ∧
          (∀ q ∈ l, ∃ hqE : α_fn q ∈ E, (τ ⟨α_fn q, hqE⟩ : M) ≠ α_fn q) := by
    intro l
    induction l with
    | nil =>
        intro _ _
        refine ⟨E_ab, inferInstance, inferInstance, le_rfl, 1, τ_Eab, (Nat.mul_one _).symm,
          fun p hp hdvd => False.elim (hp.not_dvd_one hdvd), hτEab_ξ, hτEab_T,
          fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons q tl ih =>
        intro hnodup hl
        obtain ⟨hq_not_tl, hnodup_tl⟩ := List.nodup_cons.mp hnodup
        obtain ⟨hq_p, hq3, hqZ, hαq_not_Eab⟩ := hl q List.mem_cons_self
        obtain ⟨E₀, hfd0, hgal0, hEab_E₀, d₀, τ₀, hd₀, hprimes_0, hξ_0, hT_0, htl_0⟩ :=
          ih hnodup_tl (fun r hr => hl r (List.mem_cons_of_mem q hr))
        have _ : FiniteDimensional K₀ E₀ := hfd0
        have _ : IsGalois K₀ E₀ := hgal0
        have hcop : d₀.Coprime q :=
          (hq_p.coprime_iff_not_dvd.mpr fun hdvd => hq_not_tl (hprimes_0 q hq_p hdvd)).symm
        obtain ⟨E₁, hfd1, hgal1, hE₀_E₁, hαq_E₁, τ₁, hd₁, hτ₁_ext, hτ₁_α⟩ :=
          kummer_tower_step_above_base E_ab E₀ hEab_E₀ hd₀ hq_p hq3 hcop
            (hζ_fn q hq_p hq3 hqZ) (hζ_Eab q hq_p hq3 hqZ)
            (hα_fn q hq_p hq3 hqZ) hαq_not_Eab τ₀
        refine ⟨E₁, hfd1, hgal1, hEab_E₀.trans hE₀_E₁, d₀ * q, τ₁, hd₁, ?_, ?_, ?_, ?_⟩
        · intro p hp hdvd
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact List.mem_cons_of_mem q (hprimes_0 p hp h1)
          · exact List.mem_cons.mpr (Or.inl ((hq_p.dvd_iff_eq hp.ne_one).mp h2).symm)
        · rw [hτ₁_ext ⟨ξ, hEab_E₀ hξ_Eab⟩]
          exact hξ_0
        · intro r hrT
          obtain ⟨hrE₀, hne₀⟩ := hT_0 r hrT
          refine ⟨hE₀_E₁ hrE₀, ?_⟩
          rw [hτ₁_ext ⟨α_fn r, hrE₀⟩]
          exact hne₀
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hrtl
          · exact ⟨hαq_E₁, hτ₁_α⟩
          · obtain ⟨hrE₀, hne₀⟩ := htl_0 r hrtl
            refine ⟨hE₀_E₁ hrE₀, ?_⟩
            rw [hτ₁_ext ⟨α_fn r, hrE₀⟩]
            exact hne₀
  obtain ⟨E_fin, hfdEfin, hgalEfin, hEab_Efin, _, τ_fin, _, _, hξ_fin, hT_fin, hR_fin⟩ :=
    hstep_R R_fin.toList (Finset.nodup_toList _) (fun q hq => by
      have hmem := Finset.mem_filter.mp (Finset.mem_toList.mp hq)
      obtain ⟨h1, h2, h3⟩ := (hS_mem q).mp hmem.1
      exact ⟨h1, h2, h3, hmem.2⟩)
  have _ : FiniteDimensional K₀ E_fin := hfdEfin
  have _ : IsGalois K₀ E_fin := hgalEfin
  obtain ⟨g, hg_res⟩ := AlgEquiv.restrictNormalHom_surjective M τ_fin
  refine ⟨g, ?_, ?_⟩
  · intro hEq
    apply hξ_fin
    have hcomm := AlgEquiv.restrictNormal_commutes g E_fin ⟨ξ, hEab_Efin hξ_Eab⟩
    have hval : (τ_fin ⟨ξ, hEab_Efin hξ_Eab⟩ : M) = g ξ := by
      rw [← hg_res]
      exact hcomm
    exact hval.trans hEq
  · intro q hq h3 hZ
    have hq_S : q ∈ S_fin := (hS_mem q).mpr ⟨hq, h3, hZ⟩
    by_cases hq_in_Eab : α_fn q ∈ E_ab
    · obtain ⟨hqE, hne⟩ := hT_fin q (Finset.mem_filter.mpr ⟨hq_S, hq_in_Eab⟩)
      intro hEq
      apply hne
      have hcomm := AlgEquiv.restrictNormal_commutes g E_fin ⟨α_fn q, hqE⟩
      have hval : (τ_fin ⟨α_fn q, hqE⟩ : M) = g (α_fn q) := by
        rw [← hg_res]
        exact hcomm
      exact hval.trans hEq
    · obtain ⟨hqE, hne⟩ := hR_fin q (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hq_S, hq_in_Eab⟩))
      intro hEq
      apply hne
      have hcomm := AlgEquiv.restrictNormal_commutes g E_fin ⟨α_fn q, hqE⟩
      have hval : (τ_fin ⟨α_fn q, hqE⟩ : M) = g (α_fn q) := by
        rw [← hg_res]
        exact hcomm
      exact hval.trans hEq

/-! ### Phase B Inductive Proportion Lower Bound and `kummer_nonsplitting_proportion_ge` -/

/-- Joint non-splitting predicate on `Gal(M / K₀)` up to prime cutoff `Z`:
`τ` moves `ξ` (`ξ^2 = η`) and does not fix both `ζ_ℓ` and `α_ℓ` (`α_ℓ^ℓ = ε`) for any odd prime
`3 ≤ ℓ ≤ Z`. -/
def isKummerGoodGalK (K₀ : IntermediateField ℚ ℂ) (ξ : ℂ) (ε : (𝓞 K₀)ˣ)
    (Z : ℕ) (M : IntermediateField ℚ ℂ) [Algebra K₀ M] (τ : Gal(M/K₀)) : Prop :=
  (∀ hξM : ξ ∈ M, (τ ⟨ξ, hξM⟩ : ℂ) ≠ ξ) ∧
  (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ Z →
    ∀ hζM : primRootComplex ℓ ∈ M, ∀ hαM : kummerRoot ε ℓ ∈ M,
      ¬ ((τ ⟨primRootComplex ℓ, hζM⟩ : ℂ) = primRootComplex ℓ ∧
         (τ ⟨kummerRoot ε ℓ, hαM⟩ : ℂ) = kummerRoot ε ℓ))

/-- Joint non-splitting Frobenius predicate on `Gal(M / ℚ)` up to prime cutoff `Z`:
`g` fixes `K₀` pointwise, moves `ξ`, and does not fix both `ζ_ℓ` and `α_ℓ` for any odd prime
`3 ≤ ℓ ≤ Z`. -/
def isKummerGoodFrob (K₀ : IntermediateField ℚ ℂ) (ξ : ℂ) (ε : (𝓞 K₀)ˣ)
    (Z : ℕ) (M : IntermediateField ℚ ℂ) (g : Gal(M/ℚ)) : Prop :=
  (∀ x : ℂ, x ∈ K₀ → ∀ hxM : x ∈ M, (g ⟨x, hxM⟩ : ℂ) = x) ∧
  (∀ hξM : ξ ∈ M, (g ⟨ξ, hξM⟩ : ℂ) ≠ ξ) ∧
  (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ Z →
    ∀ hζM : primRootComplex ℓ ∈ M, ∀ hαM : kummerRoot ε ℓ ∈ M,
      ¬ ((g ⟨primRootComplex ℓ, hζM⟩ : ℂ) = primRootComplex ℓ ∧
         (g ⟨kummerRoot ε ℓ, hαM⟩ : ℂ) = kummerRoot ε ℓ))

/-- Relative degree `[↥(A ⊔ B) : ℚ] = [B : ℚ] * [A : ℚ]` whenever `B / ℚ` is Galois and
`disc(A)`, `disc(B)` share no prime factors. -/
lemma finrank_sup_eq_mul_of_discr_disjoint
    (A B : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] [IsGalois ℚ B]
    (hdiscr : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr A).natAbs →
      p ∣ (NumberField.discr B).natAbs → False) :
    Module.finrank ℚ ↥(A ⊔ B) = Module.finrank ℚ B * Module.finrank ℚ A := by
  let I : IntermediateField ℚ ℂ := B ⊓ A
  let _ : Algebra I B := (IntermediateField.inclusion (inf_le_left : I ≤ B)).toRingHom.toAlgebra
  let _ : Algebra I A := (IntermediateField.inclusion (inf_le_right : I ≤ A)).toRingHom.toAlgebra
  have hdvdB : (NumberField.discr I).natAbs ∣ (NumberField.discr B).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr I B)
  have hdvdA : (NumberField.discr I).natAbs ∣ (NumberField.discr A).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr I A)
  have hdiscrI_eq1 : (NumberField.discr I).natAbs = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    exact hdiscr p hp (hp_dvd.trans hdvdA) (hp_dvd.trans hdvdB)
  have hdegI_le1 : Module.finrank ℚ I ≤ 1 := by
    by_contra hgt1
    have h1lt : 1 < Module.finrank ℚ I := by omega
    have hgt2 := NumberField.abs_discr_gt_two h1lt
    have habs1 : |NumberField.discr I| = 1 := by
      rw [← Int.natCast_natAbs, hdiscrI_eq1]; rfl
    omega
  have hBA : B ≤ A ⊔ B := le_sup_right
  have hAB : A ≤ A ⊔ B := le_sup_left
  let K₁ : IntermediateField ℚ ↥(A ⊔ B) := B.restrict hBA
  let K₂ : IntermediateField ℚ ↥(A ⊔ B) := A.restrict hAB
  have hK₁_eq : Module.finrank ℚ K₁ = Module.finrank ℚ B :=
    (IntermediateField.restrictAlgEquiv hBA).symm.toLinearEquiv.finrank_eq
  have hK₂_eq : Module.finrank ℚ K₂ = Module.finrank ℚ A :=
    (IntermediateField.restrictAlgEquiv hAB).symm.toLinearEquiv.finrank_eq
  have _ : IsGalois ℚ K₁ :=
    IsGalois.of_algEquiv (IntermediateField.restrictAlgEquiv hBA)
  have hsup_top : K₁ ⊔ K₂ = ⊤ := by
    rw [← IntermediateField.lift_inj, IntermediateField.lift_top, IntermediateField.lift_sup,
      IntermediateField.lift_restrict hBA, IntermediateField.lift_restrict hAB, sup_comm]
  have hinf_bot : K₁ ⊓ K₂ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    have hlift_eq : IntermediateField.lift (K₁ ⊓ K₂) = I := by
      rw [IntermediateField.lift_inf, IntermediateField.lift_restrict hBA,
        IntermediateField.lift_restrict hAB]
    have hfin_lift :
        Module.finrank ℚ ↥(K₁ ⊓ K₂) = Module.finrank ℚ ↥(IntermediateField.lift (K₁ ⊓ K₂)) :=
      (IntermediateField.liftAlgEquiv (K₁ ⊓ K₂)).toLinearEquiv.finrank_eq
    have hEqI : Module.finrank ℚ ↥(IntermediateField.lift (K₁ ⊓ K₂)) = Module.finrank ℚ I := by
      revert hlift_eq
      generalize IntermediateField.lift (K₁ ⊓ K₂) = J
      rintro rfl; rfl
    have hpos : 0 < Module.finrank ℚ ↥(K₁ ⊓ K₂) := Module.finrank_pos
    omega
  have hdisj : K₁.LinearDisjoint K₂ := IntermediateField.LinearDisjoint.of_inf_eq_bot hinf_bot
  have htop_fin : Module.finrank ℚ ↥(⊤ : IntermediateField ℚ ↥(A ⊔ B)) = Module.finrank ℚ ↥(A ⊔ B) :=
    LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  rw [← htop_fin, ← hsup_top, hdisj.finrank_sup, hK₁_eq, hK₂_eq]

/-- Abstract Phase B prime-step tower lemma on bare `Type*` number fields `K₀ ⊆ L ⊆ C ⊆ H`. -/
lemma abstract_phaseB_prime_step_props
    {K₀ L C H : Type*} [Field K₀] [Field L] [Field C] [Field H]
    [NumberField K₀] [NumberField L] [NumberField C] [NumberField H]
    [Algebra K₀ L] [Algebra L C] [Algebra C H] [Algebra K₀ C] [Algebra K₀ H] [Algebra L H]
    [IsScalarTower ℚ K₀ C] [IsScalarTower ℚ L C] [IsScalarTower L C H]
    [IsScalarTower K₀ L H] [IsScalarTower K₀ C H]
    [IsGalois ℚ L]
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀))
    {q : ℕ} (hq : q.Prime)
    (hdeg_L : ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ L → p < q)
    (hdeg_LC : Module.finrank L C = q - 1)
    (ζ : C) (hζ : IsPrimitiveRoot ζ q)
    (hC_alg : Algebra.adjoin L ({ζ} : Set C) = ⊤)
    (α : H) (hα : α ^ q = algebraMap K₀ H (ε : K₀))
    (hH_if : IntermediateField.adjoin C ({α} : Set H) = ⊤)
    (hH_alg : Algebra.adjoin C ({α} : Set H) = ⊤) :
    IsGalois K₀ H ∧
      Module.finrank L H = q * (q - 1) ∧
      Algebra.adjoin L ({algebraMap C H ζ, α} : Set H) = ⊤ := by
  have hT_QKL : IsScalarTower ℚ K₀ L :=
    IsScalarTower.of_algebraMap_eq fun x => ((algebraMap K₀ L).map_rat_algebraMap x).symm
  have hT_QKH : IsScalarTower ℚ K₀ H :=
    IsScalarTower.of_algebraMap_eq fun x => ((algebraMap K₀ H).map_rat_algebraMap x).symm
  have _ : FiniteDimensional K₀ C := Module.Finite.of_restrictScalars_finite ℚ K₀ C
  have _ : FiniteDimensional L C := Module.Finite.of_restrictScalars_finite ℚ L C
  have _ : FiniteDimensional K₀ L := Module.Finite.of_restrictScalars_finite ℚ K₀ L
  have _ : FiniteDimensional K₀ H := Module.Finite.of_restrictScalars_finite ℚ K₀ H
  have _ : FiniteDimensional C H := Module.Finite.of_restrictScalars_finite K₀ C H
  have _ : FiniteDimensional L H := Module.Finite.of_restrictScalars_finite K₀ L H
  have hcop_KC : (Module.finrank K₀ C).Coprime q := by
    refine (hq.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hdvdQ : q ∣ Module.finrank ℚ C :=
      hdvd.trans ⟨Module.finrank ℚ K₀, by
        rw [mul_comm]; exact (Module.finrank_mul_finrank ℚ K₀ C).symm⟩
    rw [← Module.finrank_mul_finrank ℚ L C, hdeg_LC] at hdvdQ
    rcases hq.dvd_mul.mp hdvdQ with h1 | h2
    · exact Nat.lt_irrefl q (hdeg_L q hq h1)
    · have hq2 : 2 ≤ q := hq.two_le
      have : q ≤ q - 1 := Nat.le_of_dvd (by omega) h2
      omega
  let ε_C : C := algebraMap K₀ C (ε : K₀)
  have hirr_H : Irreducible ((X : C[X]) ^ q - Polynomial.C ε_C) := by
    refine X_pow_sub_C_irreducible_of_prime hq fun β hβ => ?_
    have hnorm : (Algebra.norm K₀ β) ^ q = ((ε : K₀)) ^ (Module.finrank K₀ C) := by
      rw [← map_pow, hβ, Algebra.norm_algebraMap]
    obtain ⟨b, hb⟩ :=
      (pow_mem_range_pow_of_coprime hcop_KC (ε : K₀)).mp ⟨Algebra.norm K₀ β, hnorm⟩
    exact hε_prim q hq.two_le b hb
  have hα_C_pow : α ^ q = algebraMap C H ε_C := by
    rw [hα, IsScalarTower.algebraMap_apply K₀ C H]
  have hmin_α : minpoly C α = (X : C[X]) ^ q - Polynomial.C ε_C := by
    refine (minpoly.eq_of_irreducible_of_monic hirr_H ?_
      (monic_X_pow_sub_C ε_C hq.ne_zero)).symm
    rw [map_sub, aeval_X_pow, aeval_C, hα_C_pow, sub_self]
  have hdeg_HC : Module.finrank C H = q := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := C) α)
    have htop_deg : Module.finrank C (⊤ : IntermediateField C H) = Module.finrank C H :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [hH_if, htop_deg, hmin_α, natDegree_X_pow_sub_C] at h1
    exact h1
  have hdeg_HL : Module.finrank L H = q * (q - 1) := by
    rw [← Module.finrank_mul_finrank L C H, hdeg_LC, hdeg_HC, mul_comm]
  let ζ_H : H := algebraMap C H ζ
  have hgen_LH : Algebra.adjoin L ({ζ_H, α} : Set H) = ⊤ := by
    rw [eq_top_iff]
    let S_sub : Subalgebra L H := Algebra.adjoin L ({ζ_H, α} : Set H)
    have hζ_S : algebraMap C H ζ ∈ S_sub := Algebra.subset_adjoin (Set.mem_insert _ _)
    have hα_S : α ∈ S_sub :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    let C_pull : Subalgebra L C := S_sub.comap (IsScalarTower.toAlgHom L C H)
    have hC_top : (⊤ : Subalgebra L C) ≤ C_pull := by
      rw [← hC_alg, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact hζ_S
    let S_sub_C : Subalgebra C H :=
      { S_sub with algebraMap_mem' := fun y => hC_top (Algebra.mem_top : y ∈ ⊤) }
    have hH_top : (⊤ : Subalgebra C H) ≤ S_sub_C := by
      rw [← hH_alg, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact hα_S
    intro w _
    exact hH_top (Algebra.mem_top : w ∈ ⊤)
  have hgal_KH : IsGalois K₀ H := by
    have _ : IsScalarTower ℚ K₀ L := hT_QKL
    have _ : IsGalois K₀ L := IsGalois.tower_top_of_isGalois ℚ K₀ L
    let L_sub : IntermediateField K₀ H := (IsScalarTower.toAlgHom K₀ L H).fieldRange
    have _ : IsGalois K₀ L_sub :=
      IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K₀ L H))
    have hζ_H : IsPrimitiveRoot ζ_H q := hζ.map_of_injective (algebraMap C H).injective
    let U_sub : IntermediateField K₀ H := IntermediateField.adjoin K₀ ({ζ_H, α} : Set H)
    obtain ⟨_, hgalU⟩ := isGalois_adjoin_primRoot_and_root hq hζ_H hα
    have _ : IsGalois K₀ U_sub := hgalU
    have hsup_top : L_sub ⊔ U_sub = ⊤ := by
      rw [eq_top_iff]
      let J_sub : Subalgebra L H :=
        { (L_sub ⊔ U_sub).toSubalgebra with
          algebraMap_mem' := fun y =>
            (le_sup_left : L_sub ≤ L_sub ⊔ U_sub) ⟨y, rfl⟩ }
      have htopJ : (⊤ : Subalgebra L H) ≤ J_sub := by
        rw [← hgen_LH, Algebra.adjoin_le_iff]
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | h2
        · exact (le_sup_right : U_sub ≤ L_sub ⊔ U_sub)
            (IntermediateField.subset_adjoin K₀ _ (Set.mem_insert _ _))
        · rw [Set.mem_singleton_iff.mp h2]
          exact (le_sup_right : U_sub ≤ L_sub ⊔ U_sub)
            (IntermediateField.subset_adjoin K₀ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      intro w _
      exact htopJ (Algebra.mem_top : w ∈ ⊤)
    have hgal_sup : IsGalois K₀ ↥(L_sub ⊔ U_sub) := inferInstance
    rw [hsup_top] at hgal_sup
    exact IsGalois.of_algEquiv IntermediateField.topEquiv
  exact ⟨hgal_KH, hdeg_HL, hgen_LH⟩

/-- Existential intermediate prime-step extension `H` (`L ≤ H ≤ M'`) with explicit `[Algebra]`
instances as existential witnesses (zero term-mode `let _ : Algebra`). -/
private lemma exists_phaseB_prime_step_field
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀))
    (L M' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hKL : K₀ ≤ L) (hLM' : L ≤ M') {q : ℕ} (hq : q.Prime)
    (hζM' : primRootComplex q ∈ M') (hαM' : kummerRoot ε q ∈ M')
    (hdeg_L : ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ L → p < q)
    (hdiscr_L : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr L).natAbs → p < q) :
    ∃ (H : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ H)
      (_ : L ≤ H) (_ : H ≤ M')
      (hζH : primRootComplex q ∈ H) (hαH : kummerRoot ε q ∈ H)
      (algLH : Algebra L H) (algKH : Algebra K₀ H),
      (∀ x : L, (@algebraMap ↥L ↥H _ _ algLH x : ℂ) = (x : ℂ)) ∧
      (∀ x : K₀, (@algebraMap ↥K₀ ↥H _ _ algKH x : ℂ) = (x : ℂ)) ∧
      @IsGalois ↥K₀ _ ↥H _ algKH ∧
      @Module.finrank ↥L ↥H _ _ algLH.toModule = q * (q - 1) ∧
      @Algebra.adjoin ↥L ↥H _ _ algLH ({(⟨primRootComplex q, hζH⟩ : H),
        (⟨kummerRoot ε q, hαH⟩ : H)} : Set H) = ⊤ := by
  let L_cyc := adjoinComplex L (primRootComplex q)
  let H := adjoinComplex L_cyc (kummerRoot ε q)
  have hint_ζ : IsIntegral ℚ (primRootComplex q) := isIntegral_rat_primRootComplex hq.ne_zero
  have hint_ε_Z : IsIntegral ℤ (((ε : K₀) : ℂ)) :=
    IsIntegral.map K₀.val.toRingHom.toIntAlgHom (ε : 𝓞 K₀).2
  have hα_pow : (kummerRoot ε q) ^ q = ((ε : K₀) : ℂ) := kummerRoot_pow ε hq.pos
  have hint_α : IsIntegral ℚ (kummerRoot ε q) :=
    IsIntegral.tower_top (isIntegral_of_pow_pos hq.pos (hα_pow.symm ▸ hint_ε_Z))
  have _ : FiniteDimensional ℚ L_cyc := finiteDimensional_adjoinComplex L hint_ζ
  have hfdH : FiniteDimensional ℚ H := finiteDimensional_adjoinComplex L_cyc hint_α
  have _ : FiniteDimensional ℚ H := hfdH
  have hLH : L ≤ H := (le_adjoinComplex L _).trans (le_adjoinComplex L_cyc _)
  have hHM' : H ≤ M' := by
    refine sup_le (sup_le hLM' ?_) ?_
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hζM'
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hαM'
  let _ : Algebra K₀ L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  let _ : Algebra L L_cyc :=
    (IntermediateField.inclusion (le_adjoinComplex L _)).toRingHom.toAlgebra
  let _ : Algebra L_cyc H :=
    (IntermediateField.inclusion (le_adjoinComplex L_cyc _)).toRingHom.toAlgebra
  let _ : Algebra K₀ L_cyc :=
    (IntermediateField.inclusion (hKL.trans (le_adjoinComplex L _))).toRingHom.toAlgebra
  let hAlgLH : Algebra L H := (IntermediateField.inclusion hLH).toRingHom.toAlgebra
  let hAlgKH : Algebra K₀ H := (IntermediateField.inclusion (hKL.trans hLH)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₀ L_cyc := isScalarTower_rat K₀ L_cyc
  have _ : IsScalarTower ℚ L L_cyc := isScalarTower_rat L L_cyc
  have _ : IsScalarTower ℚ L H := isScalarTower_rat L H
  have _ : IsScalarTower L L_cyc H := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : IsScalarTower K₀ L H := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : IsScalarTower K₀ L_cyc H := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : FiniteDimensional L L_cyc := Module.Finite.of_restrictScalars_finite ℚ L L_cyc
  have _ : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨hgalQ, hdegQ, hdiscrQ⟩ := finrank_and_galois_rat_cyclotomic hq
  have _ : IsGalois ℚ (ratCyclotomicField q) := hgalQ
  have hdeg_LC : Module.finrank L L_cyc = q - 1 := by
    have hmul1 : Module.finrank ℚ L_cyc = (q - 1) * Module.finrank ℚ L := by
      have hdisj := finrank_sup_eq_mul_of_discr_disjoint L (ratCyclotomicField q)
        (fun p hp hdL hdQ => Nat.ne_of_lt (hdiscr_L p hp hdL) (hdiscrQ p hp hdQ))
      exact hdisj.trans (by rw [hdegQ])
    have hmul2 := Module.finrank_mul_finrank ℚ L L_cyc
    rw [hmul1, mul_comm (q - 1)] at hmul2
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul2
  let ζ_C : L_cyc := ⟨primRootComplex q, mem_adjoinComplex_self L _⟩
  have hζ_C : IsPrimitiveRoot ζ_C q := by
    have hζ := isPrimitiveRoot_primRootComplex hq.ne_zero
    rw [IsPrimitiveRoot.iff_def] at hζ ⊢
    exact ⟨Subtype.ext hζ.1, fun l hl => hζ.2 l (congrArg Subtype.val hl)⟩
  obtain ⟨_, hC_alg⟩ := adjoinComplex_adjoin_eq_top L hint_ζ
  let α_H : H := ⟨kummerRoot ε q, mem_adjoinComplex_self L_cyc _⟩
  obtain ⟨hH_if, hH_alg⟩ := adjoinComplex_adjoin_eq_top L_cyc hint_α
  obtain ⟨hgalKH, hdegLH, hgenLH⟩ :=
    abstract_phaseB_prime_step_props ε hε_prim hq hdeg_L hdeg_LC ζ_C hζ_C hC_alg
      α_H (Subtype.ext hα_pow) hH_if hH_alg
  exact ⟨H, hfdH, hLH, hHM',
    (le_adjoinComplex L_cyc _) (mem_adjoinComplex_self L _),
    mem_adjoinComplex_self L_cyc _, hAlgLH, hAlgKH, fun _ => rfl, fun _ => rfl, hgalKH, hdegLH, hgenLH⟩

/-- Algebraic telescoping step for the Phase B product:
for every real `t ≥ 3`, `((t * (t + 1) - 1) / (t * (t + 1))) * (t / (2 * (t - 1))) ≥ (t + 1) / (2 * t)`. -/
lemma phaseB_telescoping_step {t : ℝ} (ht : 3 ≤ t) :
    (t + 1) / (2 * t) ≤ ((t * (t + 1) - 1) / (t * (t + 1))) * (t / (2 * (t - 1))) := by
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t + 1 := by linarith
  have htm1_pos : 0 < t - 1 := by linarith
  have hmul_eq :
      ((t * (t + 1) - 1) / (t * (t + 1))) * (t / (2 * (t - 1))) =
        (t ^ 2 + t - 1) / (2 * (t - 1) * (t + 1)) := by
    field_simp [ht_pos.ne', ht1_pos.ne', htm1_pos.ne']
  rw [hmul_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Bijection between `isKummerGoodGalK` in `Gal(A / K₀)` and `isKummerGoodFrob` in `Gal(A / ℚ)`
whenever `K₀ ≤ A` and `IsGalois ℚ A`. -/
private lemma card_goodGalK_eq_card_goodFrob
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    (ξ : ℂ) (ε : (𝓞 K₀)ˣ) (Z : ℕ)
    (A : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] [IsGalois ℚ A]
    [Algebra K₀ A] [IsScalarTower ℚ K₀ A] (hKA : K₀ ≤ A)
    (halg : ∀ x : K₀, (algebraMap K₀ A x : ℂ) = (x : ℂ)) :
    ((Finset.univ : Finset Gal(A/K₀)).filter (isKummerGoodGalK K₀ ξ ε Z A)).card =
      ((Finset.univ : Finset Gal(A/ℚ)).filter (isKummerGoodFrob K₀ ξ ε Z A)).card := by
  refine Finset.card_bij (fun τ _ => τ.restrictScalars ℚ) ?_ ?_ ?_
  · intro τ hτ
    have hτ_good : isKummerGoodGalK K₀ ξ ε Z A τ := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hτ_good.1, hτ_good.2⟩
    intro x hxK hxA
    have hEq : (⟨x, hxA⟩ : A) = algebraMap K₀ A ⟨x, hxK⟩ := Subtype.ext (halg ⟨x, hxK⟩).symm
    change (τ ⟨x, hxA⟩ : ℂ) = x
    rw [hEq, τ.commutes]
    exact halg ⟨x, hxK⟩
  · intro τ₁ _ τ₂ _ hEq
    exact AlgEquiv.restrictScalars_injective ℚ hEq
  · intro g hg
    have hg_good : isKummerGoodFrob K₀ ξ ε Z A g := (Finset.mem_filter.mp hg).2
    let τ : Gal(A/K₀) :=
      { g with
        commutes' := fun x => by
          apply Subtype.ext
          change (g (algebraMap K₀ A x) : ℂ) = (algebraMap K₀ A x : ℂ)
          have hxA : ((x : K₀) : ℂ) ∈ A := hKA x.2
          have h1 : (algebraMap K₀ A x : A) = ⟨((x : K₀) : ℂ), hxA⟩ := Subtype.ext (halg x)
          rw [h1, hg_good.1 ((x : K₀) : ℂ) x.2 hxA] }
    have hτ_mem : τ ∈ (Finset.univ : Finset Gal(A/K₀)).filter (isKummerGoodGalK K₀ ξ ε Z A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_good.2.1, hg_good.2.2⟩
    exact ⟨τ, hτ_mem, AlgEquiv.ext fun _ => rfl⟩

private lemma finrank_tower_three
    {K L H M : Type*} [Field K] [Field L] [Field H] [Field M]
    [Algebra K L] [Algebra L H] [Algebra H M] [Algebra K H] [Algebra K M]
    [IsScalarTower K L H] [IsScalarTower K H M]
    [FiniteDimensional K L] [FiniteDimensional L H] [FiniteDimensional H M] :
    Module.finrank K M = Module.finrank H M * (Module.finrank L H * Module.finrank K L) := by
  have _ : FiniteDimensional K H := Module.Finite.trans L H
  have hm1 := Module.finrank_mul_finrank K L H
  have hm2 := Module.finrank_mul_finrank K H M
  rw [← hm2, ← hm1]
  ring

private lemma phaseB_nat_ratio_step
    {n dHM dQL dQM cL cM dQB : ℕ}
    (hn3 : 3 ≤ n) (hdHM : 0 < dHM) (hdQL : 0 < dQL)
    (hcomb : dHM * (((n + 1) * n - 1) * cL) ≤ cM)
    (hdeg : dQM = dHM * (((n + 1) * n) * dQL))
    (hih : ((n : ℝ) / (2 * ((n : ℝ) - 1))) * (1 / (dQB : ℝ)) ≤ (cL : ℝ) / (dQL : ℝ)) :
    (((n + 1 : ℕ) : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) - 1))) * (1 / (dQB : ℝ)) ≤
      (cM : ℝ) / (dQM : ℝ) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hdHM_pos : (0 : ℝ) < (dHM : ℝ) := by exact_mod_cast hdHM
  have hdQL_pos : (0 : ℝ) < (dQL : ℝ) := by exact_mod_cast hdQL
  have hnn1_ge1 : 1 ≤ (n + 1) * n := by nlinarith
  have hcast_sub : (((n + 1) * n - 1 : ℕ) : ℝ) = ((n : ℝ) * ((n : ℝ) + 1) - 1) := by
    rw [Nat.cast_sub hnn1_ge1]; push_cast; ring
  have hratio :
      ((((n : ℝ) * ((n : ℝ) + 1) - 1) / ((n : ℝ) * ((n : ℝ) + 1))) *
        ((cL : ℝ) / (dQL : ℝ))) ≤ (cM : ℝ) / (dQM : ℝ) := by
    have hreal_comb :
        (dHM : ℝ) * (((n : ℝ) * ((n : ℝ) + 1) - 1) * (cL : ℝ)) ≤ (cM : ℝ) := by
      rw [← hcast_sub]; exact_mod_cast hcomb
    have hreal_deg :
        (dQM : ℝ) = (dHM : ℝ) * (((n : ℝ) * ((n : ℝ) + 1)) * (dQL : ℝ)) := by
      rw [hdeg]; push_cast; ring
    rw [hreal_deg]
    have hdiv :
        ((((n : ℝ) * ((n : ℝ) + 1) - 1) / ((n : ℝ) * ((n : ℝ) + 1))) *
          ((cL : ℝ) / (dQL : ℝ))) =
        ((dHM : ℝ) * (((n : ℝ) * ((n : ℝ) + 1) - 1) * (cL : ℝ))) /
          ((dHM : ℝ) * (((n : ℝ) * ((n : ℝ) + 1)) * (dQL : ℝ))) := by
      field_simp [hdHM_pos.ne', hdQL_pos.ne']
    rw [hdiv]
    exact div_le_div_of_nonneg_right hreal_comb (by positivity)
  have htele := phaseB_telescoping_step hn_real
  have hfac_nn : 0 ≤ ((n : ℝ) * ((n : ℝ) + 1) - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    have : (1 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
    positivity
  calc
    (((n + 1 : ℕ) : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) - 1))) * (1 / (dQB : ℝ))
        = (((n : ℝ) + 1) / (2 * (n : ℝ))) * (1 / (dQB : ℝ)) := by push_cast; ring
    _ ≤ ((((n : ℝ) * ((n : ℝ) + 1) - 1) / ((n : ℝ) * ((n : ℝ) + 1))) *
          ((n : ℝ) / (2 * ((n : ℝ) - 1)))) * (1 / (dQB : ℝ)) :=
          mul_le_mul_of_nonneg_right htele (by positivity)
    _ = (((n : ℝ) * ((n : ℝ) + 1) - 1) / ((n : ℝ) * ((n : ℝ) + 1))) *
          (((n : ℝ) / (2 * ((n : ℝ) - 1))) * (1 / (dQB : ℝ))) := by ring
    _ ≤ (((n : ℝ) * ((n : ℝ) + 1) - 1) / ((n : ℝ) * ((n : ℝ) + 1))) *
          ((cL : ℝ) / (dQL : ℝ)) := mul_le_mul_of_nonneg_left hih hfac_nn
    _ ≤ (cM : ℝ) / (dQM : ℝ) := hratio

/-- Prime inductive step formulated purely over `Gal(_ / ℚ)` and `Module.finrank ℚ _`
(zero `Algebra K₀ _` in the statement!). -/
private lemma phaseB_inductive_prime_step_rat
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    {a₂ : ℕ} {η : (𝓞 K₀)ˣ} (hη_prim : IsPrimitiveRoot (η : K₀) (2 ^ a₂))
    {ξ : ℂ} (hξ : ξ ^ 2 = ((η : K₀) : ℂ))
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀))
    {n dQB : ℕ} (hn_ge3 : 3 ≤ n) (hq : (n + 1).Prime ∧ 3 ≤ n + 1)
    (hdeg_inv : ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ (kummerSplittingField K₀ a₂ ε n) → p ≤ n)
    (hdiscr_inv : ∀ p : ℕ, p.Prime →
      p ∣ (NumberField.discr (kummerSplittingField K₀ a₂ ε n)).natAbs → p ≤ n)
    (ih :
      ((n : ℝ) / (2 * ((n : ℝ) - 1))) * (1 / (dQB : ℝ)) ≤
        (((Finset.univ : Finset Gal((kummerSplittingField K₀ a₂ ε n)/ℚ)).filter
          (isKummerGoodFrob K₀ ξ ε n (kummerSplittingField K₀ a₂ ε n))).card : ℝ) /
            (Module.finrank ℚ (kummerSplittingField K₀ a₂ ε n) : ℝ)) :
    (((n + 1 : ℕ) : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) - 1))) * (1 / (dQB : ℝ)) ≤
      (((Finset.univ : Finset Gal((kummerSplittingField K₀ a₂ ε (n + 1))/ℚ)).filter
        (isKummerGoodFrob K₀ ξ ε (n + 1) (kummerSplittingField K₀ a₂ ε (n + 1)))).card : ℝ) /
          (Module.finrank ℚ (kummerSplittingField K₀ a₂ ε (n + 1)) : ℝ) := by
  set L := kummerSplittingField K₀ a₂ ε n
  set M' := kummerSplittingField K₀ a₂ ε (n + 1)
  have _ : FiniteDimensional ℚ L := instFiniteDimensionalKummerSplitting K₀ a₂ ε n
  have _ : IsGalois ℚ L := instIsGaloisKummerSplitting K₀ a₂ ε n
  have _ : FiniteDimensional ℚ M' := instFiniteDimensionalKummerSplitting K₀ a₂ ε (n + 1)
  have _ : IsGalois ℚ M' := instIsGaloisKummerSplitting K₀ a₂ ε (n + 1)
  obtain ⟨hKL, hξL, hoddL⟩ := kummerSplittingField_containments K₀ hη_prim hξ ε n
  obtain ⟨hKM', _, hoddM'⟩ := kummerSplittingField_containments K₀ hη_prim hξ ε (n + 1)
  have hLM' : L ≤ M' := kummerSplittingField_mono K₀ a₂ ε (Nat.le_succ n)
  obtain ⟨hζM', hαM'⟩ := hoddM' (n + 1) hq.1 hq.2 le_rfl
  have hdeg_lt : ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ L → p < n + 1 := fun p hp hd => by
    have := hdeg_inv p hp hd; omega
  have hdiscr_lt : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr L).natAbs → p < n + 1 := fun p hp hd => by
    have := hdiscr_inv p hp hd; omega
  obtain ⟨H, hfdH, hLH, hHM', hζH_mem, hαH_mem, algLH, algKH, halgLH, halgKH, hgalKH, hdegLH, hgenLH⟩ :=
    exists_phaseB_prime_step_field K₀ ε hε_prim L M' hKL hLM' hq.1 hζM' hαM' hdeg_lt hdiscr_lt
  have _ : FiniteDimensional ℚ H := hfdH
  let _ : Algebra K₀ L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  let _ : Algebra K₀ M' := (IntermediateField.inclusion hKM').toRingHom.toAlgebra
  let _ : Algebra L H := algLH
  let _ : Algebra K₀ H := algKH
  let _ : Algebra H M' := (IntermediateField.inclusion hHM').toRingHom.toAlgebra
  have _ : IsGalois K₀ H := hgalKH
  have _ : IsScalarTower ℚ K₀ L := isScalarTower_rat K₀ L
  have _ : IsScalarTower ℚ K₀ H := isScalarTower_rat K₀ H
  have _ : IsScalarTower ℚ K₀ M' := isScalarTower_rat K₀ M'
  have _ : IsScalarTower K₀ L H := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext ((halgKH x).trans (halgLH (algebraMap K₀ L x)).symm)
  have _ : IsScalarTower K₀ H M' := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (halgKH x).symm
  have _ : FiniteDimensional K₀ L := Module.Finite.of_restrictScalars_finite ℚ K₀ L
  have _ : FiniteDimensional K₀ H := Module.Finite.of_restrictScalars_finite ℚ K₀ H
  have _ : FiniteDimensional K₀ M' := Module.Finite.of_restrictScalars_finite ℚ K₀ M'
  have _ : FiniteDimensional L H := Module.Finite.of_restrictScalars_finite K₀ L H
  have _ : FiniteDimensional H M' := Module.Finite.of_restrictScalars_finite K₀ H M'
  have _ : IsGalois K₀ L := IsGalois.tower_top_of_isGalois ℚ K₀ L
  have _ : IsGalois K₀ M' := IsGalois.tower_top_of_isGalois ℚ K₀ M'
  let goodL := (Finset.univ : Finset Gal(L/K₀)).filter (isKummerGoodGalK K₀ ξ ε n L)
  let goodH := (Finset.univ : Finset Gal(H/K₀)).filter (isKummerGoodGalK K₀ ξ ε (n + 1) H)
  let goodM' := (Finset.univ : Finset Gal(M'/K₀)).filter (isKummerGoodGalK K₀ ξ ε (n + 1) M')
  let ζ_H : H := ⟨primRootComplex (n + 1), hζH_mem⟩
  let α_H : H := ⟨kummerRoot ε (n + 1), hαH_mem⟩
  have hLH_card : ((n + 1) * n - 1) * goodL.card ≤ goodH.card := by
    refine card_filter_ge_of_restrictNormalHom_fibers (K := K₀) (L := L) (E := H)
      goodL (isKummerGoodGalK K₀ ξ ε (n + 1) H) ((n + 1) * n - 1) ?_
    intro σ hσ
    have hσ_good : isKummerGoodGalK K₀ ξ ε n L σ := (Finset.mem_filter.mp hσ).2
    let fib := (Finset.univ : Finset Gal(H/K₀)).filter
      (fun τ => AlgEquiv.restrictNormalHom L τ = σ)
    have hfib_card : fib.card = (n + 1) * n := by
      rw [card_restrictNormalHom_fiber (K := K₀) (L := L) (E := H) σ, hdegLH]; simp
    have hfix_le1 : (fib.filter (fun τ => ∀ x ∈ ({ζ_H, α_H} : Set H), τ x = x)).card ≤ 1 :=
      card_restrictNormalHom_fiber_fixing_le_one ({ζ_H, α_H} : Set H) hgenLH σ
    have hsub_good :
        fib \ (fib.filter (fun τ => ∀ x ∈ ({ζ_H, α_H} : Set H), τ x = x)) ⊆
          fib.filter (isKummerGoodGalK K₀ ξ ε (n + 1) H) := by
      intro τ hτ
      obtain ⟨hτ_fib, hτ_not_fix⟩ := Finset.mem_sdiff.mp hτ
      have hres : AlgEquiv.restrictNormalHom L τ = σ := (Finset.mem_filter.mp hτ_fib).2
      refine Finset.mem_filter.mpr ⟨hτ_fib, fun hξH => ?_, fun ℓ hℓ h3 hℓ_le hζH' hαH' => ?_⟩
      · have hcomm := AlgEquiv.restrictNormal_commutes τ L ⟨ξ, hξL⟩
        have hEq_ξ : (⟨ξ, hξH⟩ : H) = algebraMap L H ⟨ξ, hξL⟩ := Subtype.ext (halgLH ⟨ξ, hξL⟩).symm
        have hval : (τ ⟨ξ, hξH⟩ : ℂ) = (σ ⟨ξ, hξL⟩ : ℂ) := by
          rw [hEq_ξ, ← hres]
          exact ((congrArg Subtype.val hcomm).symm).trans (halgLH _)
        rw [hval]; exact hσ_good.1 hξL
      · by_cases hℓ_n : ℓ ≤ n
        · obtain ⟨hζL', hαL'⟩ := hoddL ℓ hℓ h3 hℓ_n
          have hc1 := AlgEquiv.restrictNormal_commutes τ L ⟨primRootComplex ℓ, hζL'⟩
          have hc2 := AlgEquiv.restrictNormal_commutes τ L ⟨kummerRoot ε ℓ, hαL'⟩
          have hEq1 : (⟨primRootComplex ℓ, hζH'⟩ : H) = algebraMap L H ⟨primRootComplex ℓ, hζL'⟩ :=
            Subtype.ext (halgLH ⟨primRootComplex ℓ, hζL'⟩).symm
          have hEq2 : (⟨kummerRoot ε ℓ, hαH'⟩ : H) = algebraMap L H ⟨kummerRoot ε ℓ, hαL'⟩ :=
            Subtype.ext (halgLH ⟨kummerRoot ε ℓ, hαL'⟩).symm
          have hv1 : (τ ⟨primRootComplex ℓ, hζH'⟩ : ℂ) = (σ ⟨primRootComplex ℓ, hζL'⟩ : ℂ) := by
            rw [hEq1, ← hres]; exact ((congrArg Subtype.val hc1).symm).trans (halgLH _)
          have hv2 : (τ ⟨kummerRoot ε ℓ, hαH'⟩ : ℂ) = (σ ⟨kummerRoot ε ℓ, hαL'⟩ : ℂ) := by
            rw [hEq2, ← hres]; exact ((congrArg Subtype.val hc2).symm).trans (halgLH _)
          rw [hv1, hv2]; exact hσ_good.2 ℓ hℓ h3 hℓ_n hζL' hαL'
        · have hℓ_eq : ℓ = n + 1 := by omega
          subst hℓ_eq
          intro hboth
          apply hτ_not_fix
          refine Finset.mem_filter.mpr ⟨hτ_fib, fun x hx => ?_⟩
          rcases Set.mem_insert_iff.mp hx with rfl | h2
          · exact Subtype.ext hboth.1
          · rw [Set.mem_singleton_iff.mp h2]; exact Subtype.ext hboth.2
    have hsdiff_card :
        (n + 1) * n - 1 ≤
          (fib \ (fib.filter (fun τ => ∀ x ∈ ({ζ_H, α_H} : Set H), τ x = x))).card := by
      have hle := Finset.le_card_sdiff
        (fib.filter (fun τ => ∀ x ∈ ({ζ_H, α_H} : Set H), τ x = x)) fib
      omega
    exact hsdiff_card.trans (Finset.card_le_card hsub_good)
  have hHM'_card : Module.finrank H M' * goodH.card ≤ goodM'.card := by
    refine card_filter_ge_of_restrictNormalHom_fibers (K := K₀) (L := H) (E := M')
      goodH (isKummerGoodGalK K₀ ξ ε (n + 1) M') (Module.finrank H M') ?_
    intro τ hτ
    have hτ_good : isKummerGoodGalK K₀ ξ ε (n + 1) H τ := (Finset.mem_filter.mp hτ).2
    let fib := (Finset.univ : Finset Gal(M'/K₀)).filter
      (fun γ => AlgEquiv.restrictNormalHom H γ = τ)
    have hfib_card : fib.card = Module.finrank H M' :=
      card_restrictNormalHom_fiber (K := K₀) (L := H) (E := M') τ
    have hfib_sub : fib ⊆ fib.filter (isKummerGoodGalK K₀ ξ ε (n + 1) M') := by
      intro γ hγ
      have hres : AlgEquiv.restrictNormalHom H γ = τ := (Finset.mem_filter.mp hγ).2
      refine Finset.mem_filter.mpr ⟨hγ, fun hξM'' => ?_, fun ℓ hℓ h3 hℓ_le hζM'' hαM'' => ?_⟩
      · have hξH : ξ ∈ H := hLH hξL
        have hcomm := AlgEquiv.restrictNormal_commutes γ H ⟨ξ, hξH⟩
        have hval : (γ ⟨ξ, hξM''⟩ : ℂ) = (τ ⟨ξ, hξH⟩ : ℂ) := by
          rw [← hres]; exact (congrArg Subtype.val hcomm).symm
        rw [hval]; exact hτ_good.1 hξH
      · have hζα_H : primRootComplex ℓ ∈ H ∧ kummerRoot ε ℓ ∈ H := by
          by_cases hℓ_n : ℓ ≤ n
          · exact ⟨hLH (hoddL ℓ hℓ h3 hℓ_n).1, hLH (hoddL ℓ hℓ h3 hℓ_n).2⟩
          · have hℓ_eq : ℓ = n + 1 := by omega
            subst hℓ_eq; exact ⟨ζ_H.2, α_H.2⟩
        have hc1 := AlgEquiv.restrictNormal_commutes γ H ⟨primRootComplex ℓ, hζα_H.1⟩
        have hc2 := AlgEquiv.restrictNormal_commutes γ H ⟨kummerRoot ε ℓ, hζα_H.2⟩
        have hv1 : (γ ⟨primRootComplex ℓ, hζM''⟩ : ℂ) = (τ ⟨primRootComplex ℓ, hζα_H.1⟩ : ℂ) := by
          rw [← hres]; exact (congrArg Subtype.val hc1).symm
        have hv2 : (γ ⟨kummerRoot ε ℓ, hαM''⟩ : ℂ) = (τ ⟨kummerRoot ε ℓ, hζα_H.2⟩ : ℂ) := by
          rw [← hres]; exact (congrArg Subtype.val hc2).symm
        rw [hv1, hv2]; exact hτ_good.2 ℓ hℓ h3 hℓ_le hζα_H.1 hζα_H.2
    rw [← hfib_card]; exact Finset.card_le_card hfib_sub
  have hcard_L : goodL.card =
      ((Finset.univ : Finset Gal(L/ℚ)).filter (isKummerGoodFrob K₀ ξ ε n L)).card :=
    card_goodGalK_eq_card_goodFrob K₀ ξ ε n L hKL (fun _ => rfl)
  have hcard_M' : goodM'.card =
      ((Finset.univ : Finset Gal(M'/ℚ)).filter (isKummerGoodFrob K₀ ξ ε (n + 1) M')).card :=
    card_goodGalK_eq_card_goodFrob K₀ ξ ε (n + 1) M' hKM' (fun _ => rfl)
  have hcard_comb :
      Module.finrank H M' * (((n + 1) * n - 1) *
        ((Finset.univ : Finset Gal(L/ℚ)).filter (isKummerGoodFrob K₀ ξ ε n L)).card) ≤
      ((Finset.univ : Finset Gal(M'/ℚ)).filter (isKummerGoodFrob K₀ ξ ε (n + 1) M')).card := by
    rw [← hcard_L, ← hcard_M']
    exact (Nat.mul_le_mul_left _ hLH_card).trans hHM'_card
  have hdeg_tower_Q :
      Module.finrank ℚ M' =
        Module.finrank H M' * (((n + 1) * n) * Module.finrank ℚ L) := by
    have _ : IsScalarTower ℚ L H := isScalarTower_rat L H
    have _ : IsScalarTower ℚ H M' := isScalarTower_rat H M'
    have ht3 := finrank_tower_three (K := ℚ) (L := L) (H := H) (M := M')
    have hsub1 : (n + 1) * (n + 1 - 1) = (n + 1) * n := by simp
    rw [hdegLH, hsub1] at ht3
    exact ht3
  exact phaseB_nat_ratio_step hn_ge3 (Module.finrank_pos (R := H) (M := M'))
    (Module.finrank_pos (R := ℚ) (M := L)) hcard_comb hdeg_tower_Q ih

/-- Auxiliary cutoff-parameterized Kummer non-splitting proportion bound over `Gal(_ / ℚ)`
(zero term-mode `let _ : Algebra`). -/
private lemma kummer_nonsplitting_proportion_ge_of_cutoff
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    {a₂ : ℕ} {η : (𝓞 K₀)ˣ} (hη_prim : IsPrimitiveRoot (η : K₀) (2 ^ a₂))
    (hη_nonsq : ∀ b : K₀, b ^ 2 ≠ (η : K₀))
    {ξ : ℂ} (hξ : ξ ^ 2 = ((η : K₀) : ℂ))
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀))
    (B : ℕ) (hB_ge3 : 3 ≤ B)
    (hB_inv : ∀ n : ℕ, B ≤ n →
      (∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ (kummerSplittingField K₀ a₂ ε n) → p ≤ n) ∧
      (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr (kummerSplittingField K₀ a₂ ε n)).natAbs → p ≤ n)) :
    let c_K : ℝ := 1 / (2 * (Module.finrank ℚ (kummerSplittingField K₀ a₂ ε B) : ℝ))
    0 < c_K ∧
      ∀ Z : ℕ,
        K₀ ≤ kummerSplittingField K₀ a₂ ε (max B Z) ∧
        ξ ∈ kummerSplittingField K₀ a₂ ε (max B Z) ∧
        (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ Z →
          primRootComplex ℓ ∈ kummerSplittingField K₀ a₂ ε (max B Z) ∧
            kummerRoot ε ℓ ∈ kummerSplittingField K₀ a₂ ε (max B Z)) ∧
        c_K ≤ (((Finset.univ : Finset Gal((kummerSplittingField K₀ a₂ ε (max B Z))/ℚ)).filter
          (isKummerGoodFrob K₀ ξ ε Z (kummerSplittingField K₀ a₂ ε (max B Z)))).card : ℝ) /
            (Fintype.card Gal((kummerSplittingField K₀ a₂ ε (max B Z))/ℚ) : ℝ) := by
  intro c_K
  let M_B := kummerSplittingField K₀ a₂ ε B
  have _ : FiniteDimensional ℚ M_B := instFiniteDimensionalKummerSplitting K₀ a₂ ε B
  have _ : IsGalois ℚ M_B := instIsGaloisKummerSplitting K₀ a₂ ε B
  let dQB : ℕ := Module.finrank ℚ M_B
  have hdQB_pos : 0 < dQB := Module.finrank_pos
  have hdQB_real_pos : (0 : ℝ) < (dQB : ℝ) := by exact_mod_cast hdQB_pos
  have hc_pos : 0 < c_K := by
    change 0 < 1 / (2 * (dQB : ℝ))
    positivity
  have hprop_ge :
      ∀ N : ℕ, B ≤ N →
        ((N : ℝ) / (2 * ((N : ℝ) - 1))) * (1 / (dQB : ℝ)) ≤
          (((Finset.univ : Finset Gal((kummerSplittingField K₀ a₂ ε N)/ℚ)).filter
            (isKummerGoodFrob K₀ ξ ε N (kummerSplittingField K₀ a₂ ε N))).card : ℝ) /
              (Module.finrank ℚ (kummerSplittingField K₀ a₂ ε N) : ℝ) := by
    intro N hBN
    induction N, hBN using Nat.le_induction with
    | base =>
        obtain ⟨hKMB, hξMB, hoddMB⟩ := kummerSplittingField_containments K₀ hη_prim hξ ε B
        let _ : Algebra K₀ M_B := (IntermediateField.inclusion hKMB).toRingHom.toAlgebra
        have _ : IsScalarTower ℚ K₀ M_B := isScalarTower_rat K₀ M_B
        have _ : FiniteDimensional K₀ M_B := Module.Finite.of_restrictScalars_finite ℚ K₀ M_B
        have _ : IsGalois K₀ M_B := IsGalois.tower_top_of_isGalois ℚ K₀ M_B
        let ζ_fn : ℕ → M_B := fun q =>
          if h : q.Prime ∧ 3 ≤ q ∧ q ≤ B then
            ⟨primRootComplex q, (hoddMB q h.1 h.2.1 h.2.2).1⟩
          else 1
        let α_fn : ℕ → M_B := fun q =>
          if h : q.Prime ∧ 3 ≤ q ∧ q ≤ B then
            ⟨kummerRoot ε q, (hoddMB q h.1 h.2.1 h.2.2).2⟩
          else 1
        have hζ_fn : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ B → IsPrimitiveRoot (ζ_fn q) q := by
          intro q hq h3 hZ
          have hcond : q.Prime ∧ 3 ≤ q ∧ q ≤ B := ⟨hq, h3, hZ⟩
          have hEq : ζ_fn q = ⟨primRootComplex q, (hoddMB q hq h3 hZ).1⟩ :=
            dite_eq_left_of_eq_true (eq_true hcond)
          rw [hEq]
          have hζ := isPrimitiveRoot_primRootComplex hq.ne_zero
          rw [IsPrimitiveRoot.iff_def] at hζ ⊢
          exact ⟨Subtype.ext hζ.1, fun l hl => hζ.2 l (congrArg Subtype.val hl)⟩
        have hα_fn : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ B →
            (α_fn q) ^ q = algebraMap K₀ M_B (ε : K₀) := by
          intro q hq h3 hZ
          have hcond : q.Prime ∧ 3 ≤ q ∧ q ≤ B := ⟨hq, h3, hZ⟩
          have hEq : α_fn q = ⟨kummerRoot ε q, (hoddMB q hq h3 hZ).2⟩ :=
            dite_eq_left_of_eq_true (eq_true hcond)
          rw [hEq]
          exact Subtype.ext (kummerRoot_pow ε hq.pos)
        obtain ⟨τ₀, hτ₀_ξ, hτ₀_α⟩ :=
          phaseA_exists_good_galK (η := (η : K₀)) hη_nonsq (ξ := (⟨ξ, hξMB⟩ : M_B))
            (Subtype.ext hξ) ε hε_prim B ζ_fn hζ_fn α_fn hα_fn
        have hτ₀_good : isKummerGoodGalK K₀ ξ ε B M_B τ₀ := by
          refine ⟨fun hξ' => fun hEq => hτ₀_ξ (Subtype.ext hEq), fun ℓ hℓ h3 hZ hζ' hα' hboth => ?_⟩
          apply hτ₀_α ℓ hℓ h3 hZ
          have hcond : ℓ.Prime ∧ 3 ≤ ℓ ∧ ℓ ≤ B := ⟨hℓ, h3, hZ⟩
          have hEq : α_fn ℓ = ⟨kummerRoot ε ℓ, hα'⟩ := by
            dsimp [α_fn]; rw [dite_eq_left_of_eq_true (eq_true hcond)]
          rw [hEq]
          exact Subtype.ext hboth.2
        have hcard_eq := card_goodGalK_eq_card_goodFrob K₀ ξ ε B M_B hKMB (fun _ => rfl)
        have hcard_ge1 :
            (1 : ℝ) ≤ (((Finset.univ : Finset Gal(M_B/ℚ)).filter
              (isKummerGoodFrob K₀ ξ ε B M_B)).card : ℝ) := by
          rw [← hcard_eq]
          exact_mod_cast Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₀_good⟩⟩
        have hB_real : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge3
        have hfactor_le1 : (B : ℝ) / (2 * ((B : ℝ) - 1)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        calc
          ((B : ℝ) / (2 * ((B : ℝ) - 1))) * (1 / (dQB : ℝ))
              ≤ 1 * (1 / (dQB : ℝ)) := mul_le_mul_of_nonneg_right hfactor_le1 (by positivity)
          _ = 1 / (dQB : ℝ) := one_mul _
          _ ≤ (((Finset.univ : Finset Gal(M_B/ℚ)).filter
                (isKummerGoodFrob K₀ ξ ε B M_B)).card : ℝ) / (dQB : ℝ) :=
                div_le_div_of_nonneg_right hcard_ge1 hdQB_real_pos.le
    | succ n hn ih =>
        have hn_ge3 : 3 ≤ n := hB_ge3.trans hn
        have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge3
        by_cases hq : (n + 1).Prime ∧ 3 ≤ n + 1
        · obtain ⟨hdeg_inv, hdiscr_inv⟩ := hB_inv n hn
          exact phaseB_inductive_prime_step_rat K₀ hη_prim hξ ε hε_prim hn_ge3 hq
            hdeg_inv hdiscr_inv ih
        · have hEqM : kummerSplittingField K₀ a₂ ε (n + 1) = kummerSplittingField K₀ a₂ ε n :=
            kummerSplittingField_succ_neg K₀ a₂ ε hq
          have hpred_eq :
              ∀ (A : IntermediateField ℚ ℂ) (g : Gal(A/ℚ)),
                isKummerGoodFrob K₀ ξ ε (n + 1) A g ↔ isKummerGoodFrob K₀ ξ ε n A g := by
            intro A g
            refine ⟨fun h => ⟨h.1, h.2.1, fun ℓ hℓ h3 hle => h.2.2 ℓ hℓ h3 (hle.trans (Nat.le_succ n))⟩,
              fun h => ⟨h.1, h.2.1, fun ℓ hℓ h3 hle => ?_⟩⟩
            by_cases hℓ_n : ℓ ≤ n
            · exact h.2.2 ℓ hℓ h3 hℓ_n
            · have hℓ_eq : ℓ = n + 1 := by omega
              subst hℓ_eq; exact False.elim (hq ⟨hℓ, h3⟩)
          have hgen :
              ∀ (A C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] [FiniteDimensional ℚ C],
                A = C →
                (((Finset.univ : Finset Gal(A/ℚ)).filter
                  (isKummerGoodFrob K₀ ξ ε (n + 1) A)).card : ℝ) / (Module.finrank ℚ A : ℝ) =
                (((Finset.univ : Finset Gal(C/ℚ)).filter
                  (isKummerGoodFrob K₀ ξ ε n C)).card : ℝ) / (Module.finrank ℚ C : ℝ) := by
            rintro A C _ _ rfl
            have hfin_eq :
                (Finset.univ : Finset Gal(A/ℚ)).filter (isKummerGoodFrob K₀ ξ ε (n + 1) A) =
                  (Finset.univ : Finset Gal(A/ℚ)).filter (isKummerGoodFrob K₀ ξ ε n A) := by
              ext g
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hpred_eq A g
            rw [hfin_eq]
          have hsame := hgen _ _ hEqM
          rw [hsame]
          have hmono :
              (((n + 1 : ℕ) : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) - 1))) ≤
                ((n : ℝ) / (2 * ((n : ℝ) - 1))) := by
            push_cast
            rw [add_sub_cancel_right, div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
          have hdQB_nn : 0 ≤ (1 : ℝ) / (dQB : ℝ) := by positivity
          exact (mul_le_mul_of_nonneg_right hmono hdQB_nn).trans ih
  refine ⟨hc_pos, fun Z => ?_⟩
  let N : ℕ := max B Z
  let M := kummerSplittingField K₀ a₂ ε N
  have _ : FiniteDimensional ℚ M := instFiniteDimensionalKummerSplitting K₀ a₂ ε N
  have _ : IsGalois ℚ M := instIsGaloisKummerSplitting K₀ a₂ ε N
  obtain ⟨hKM, hξM, hoddM⟩ := kummerSplittingField_containments K₀ hη_prim hξ ε N
  refine ⟨hKM, hξM, fun ℓ hℓ h3 hZ => hoddM ℓ hℓ h3 (hZ.trans (le_max_right B Z)), ?_⟩
  let goodN := (Finset.univ : Finset Gal(M/ℚ)).filter (isKummerGoodFrob K₀ ξ ε N M)
  let goodZ := (Finset.univ : Finset Gal(M/ℚ)).filter (isKummerGoodFrob K₀ ξ ε Z M)
  have hsub_NZ : goodN ⊆ goodZ := by
    intro g hg
    have hg_good : isKummerGoodFrob K₀ ξ ε N M g := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_good.1, hg_good.2.1,
      fun ℓ hℓ h3 hZ => hg_good.2.2 ℓ hℓ h3 (hZ.trans (le_max_right B Z))⟩
  have hcard_NZ : (goodN.card : ℝ) ≤ (goodZ.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_NZ
  have hprop_N := hprop_ge N (le_max_left B Z)
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by
    have : 3 ≤ N := hB_ge3.trans (le_max_left B Z)
    exact_mod_cast this
  have hhalf_le : (1 : ℝ) / 2 ≤ (N : ℝ) / (2 * ((N : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hcardGalQ : (Fintype.card Gal(M/ℚ) : ℝ) = (Module.finrank ℚ M : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hQM_nn : 0 ≤ (Module.finrank ℚ M : ℝ) := Nat.cast_nonneg _
  calc
    c_K = ((1 / 2 : ℝ) * (1 / (dQB : ℝ))) := by
          change 1 / (2 * (dQB : ℝ)) = (1 / 2 : ℝ) * (1 / (dQB : ℝ))
          ring
    _ ≤ (goodN.card : ℝ) / (Module.finrank ℚ M : ℝ) :=
          (mul_le_mul_of_nonneg_right hhalf_le (by positivity)).trans hprop_N
    _ ≤ (goodZ.card : ℝ) / (Module.finrank ℚ M : ℝ) :=
          div_le_div_of_nonneg_right hcard_NZ hQM_nn
    _ = (goodZ.card : ℝ) / (Fintype.card Gal(M/ℚ) : ℝ) := by rw [hcardGalQ]

/-- **Cutoff-Independent Kummer Non-Splitting Frobenius Proportion (`kummer_nonsplitting_proportion_ge`)**:
for any algebraic number field `K₀ : IntermediateField ℚ ℂ`, maximal `2`-power root of unity
`η : (𝓞 K₀)ˣ` (`IsPrimitiveRoot (η : K₀) (2 ^ a₂)`, `∀ b : K₀, b ^ 2 ≠ (η : K₀)`), complex square
root `ξ : ℂ` (`ξ ^ 2 = ((η : K₀) : ℂ)`), and primitive unit `ε : (𝓞 K₀)ˣ`
(`∀ m ≥ 2, ∀ b : K₀, b ^ m ≠ (ε : K₀)`), there exists a **cutoff-independent** constant `c_K > 0`
such that for **every** cutoff `Z : ℕ`, setting `M := kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z)`:
- `M` is finite-dimensional and Galois over `ℚ`,
- `K₀ ≤ M`, `ξ ∈ M`, and `primRootComplex ℓ, kummerRoot ε ℓ ∈ M` for all odd primes `3 ≤ ℓ ≤ Z`, and
- the proportion of elements `g ∈ Gal(M / ℚ)` satisfying `isKummerGoodFrob K₀ ξ ε Z M g` is at least
  `c_K`. -/
theorem kummer_nonsplitting_proportion_ge
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    {a₂ : ℕ} {η : (𝓞 K₀)ˣ} (hη_prim : IsPrimitiveRoot (η : K₀) (2 ^ a₂))
    (hη_nonsq : ∀ b : K₀, b ^ 2 ≠ (η : K₀))
    {ξ : ℂ} (hξ : ξ ^ 2 = ((η : K₀) : ℂ))
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀)) :
    ∃ c_K : ℝ, 0 < c_K ∧
      ∀ Z : ℕ,
        K₀ ≤ kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z) ∧
        ξ ∈ kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z) ∧
        (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ Z →
          primRootComplex ℓ ∈ kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z) ∧
            kummerRoot ε ℓ ∈ kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z)) ∧
        c_K ≤
          (((Finset.univ :
              Finset Gal((kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z))/ℚ)).filter
            (isKummerGoodFrob K₀ ξ ε Z
              (kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z)))).card : ℝ) /
            (Fintype.card
              Gal((kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z))/ℚ) : ℝ) := by
  let B₁ := kummerBaseCutoff K₀ a₂ ε
  have hinv : ∀ n : ℕ, B₁ ≤ n →
      (∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ (kummerSplittingField K₀ a₂ ε n) → p ≤ n) ∧
      (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr (kummerSplittingField K₀ a₂ ε n)).natAbs → p ≤ n) := by
    intro n hn
    obtain ⟨h1, h2⟩ := kummerSplittingField_prime_factors_le K₀ a₂ ε n
    have hmax : max B₁ n = n := Nat.max_eq_right hn
    exact ⟨fun p hp hd => hmax ▸ h1 p hp hd, fun p hp hd => hmax ▸ h2 p hp hd⟩
  obtain ⟨hc_pos, hZ⟩ :=
    kummer_nonsplitting_proportion_ge_of_cutoff K₀ hη_prim hη_nonsq hξ ε hε_prim
      B₁ (three_le_kummerBaseCutoff K₀ a₂ ε) hinv
  exact ⟨_, hc_pos, hZ⟩

/-! ## Section 3: Frobenius Root Criterion and Range 1 Chebotarev Lower Bound -/

section Section3

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Prime.PIT
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

/-- A degree-one prime ideal `𝔭 : FinPlace K` *fails unit surjectivity at prime `ℓ`* if `ℓ` is
prime, `ℓ ∣ (𝔭.resPrime.val - 1)`, and every global unit `u : (𝓞 K)ˣ` reduces modulo `𝔭.asIdeal`
to an `ℓ`-th power in `(𝓞 K ⧸ 𝔭.asIdeal)ˣ` (in the sense that its `((p - 1) / ℓ)`-th power is `1`). -/
def failsAtPrime (K : Type*) [Field K] [NumberField K] (𝔭 : FinPlace K) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ ∣ (𝔭.resPrime.val - 1) ∧
    ∀ u : (𝓞 K)ˣ, (unitQuotientMap (𝓞 K) 𝔭.asIdeal u) ^ ((𝔭.resPrime.val - 1) / ℓ) = 1

/-- Every finite place `v ∈ pPlaces F p` over a rational prime `p > |discr F|` is unramified
(`v.e = 1`). -/
lemma ramificationIdx_eq_one_of_gt_natAbs_discr
    {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (hgt : (NumberField.discr F).natAbs < p) {v : FinPlace F} (hv : v ∈ pPlaces F p) :
    v.e = 1 := by
  have hnd : ¬ (p : ℤ) ∣ NumberField.discr F := by
    rw [Int.natCast_dvd]
    exact fun hd => hgt.not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)) hd)
  have hun := (NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F)
    (Nat.prime_iff_prime_int.mp hp)).mp hnd
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  exact hun.ramificationIdx_eq_one ⟨by rw [v.under_int, hvp]⟩

/-- **Root-of-unity non-collision modulo `w.asIdeal`**:
if `u : 𝓞 F` satisfies `u ^ ℓ = 1` (`ℓ` prime), `u - 1 ∈ w.asIdeal`, and `w.resPrime.val ≠ ℓ`,
then `u = 1`. -/
lemma eq_one_of_pow_prime_eq_one_of_sub_one_mem
    {F : Type*} [Field F] [NumberField F]
    {w : FinPlace F} {ℓ : ℕ} (hℓ : ℓ.Prime) (hpℓ : w.resPrime.val ≠ ℓ)
    {u : 𝓞 F} (hpow : u ^ ℓ = 1) (hsub : u - 1 ∈ w.asIdeal) :
    u = 1 := by
  by_contra hu_ne
  have hmul : (∑ j ∈ Finset.range ℓ, u ^ j) * (u - 1) = 0 := by
    rw [geom_sum_mul, hpow, sub_self]
  have hsum_zero : ∑ j ∈ Finset.range ℓ, u ^ j = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hu_ne)
  let q := Ideal.Quotient.mk w.asIdeal
  have hqu : q u = 1 := by
    have h0 : q (u - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsub
    rw [map_sub, map_one] at h0
    exact sub_eq_zero.mp h0
  have hq_ell : q (ℓ : 𝓞 F) = 0 := by
    have h1 : q (∑ j ∈ Finset.range ℓ, u ^ j) = 0 := by rw [hsum_zero, map_zero]
    rw [map_sum] at h1
    have h2 : (∑ j ∈ Finset.range ℓ, q (u ^ j)) = (ℓ : 𝓞 F ⧸ w.asIdeal) := by
      have hterm : ∀ j ∈ Finset.range ℓ, q (u ^ j) = (1 : 𝓞 F ⧸ w.asIdeal) := fun j _ => by
        rw [map_pow, hqu, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [map_natCast, ← h2]
    exact h1
  have hell_mem : (ℓ : 𝓞 F) ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hq_ell
  exact hpℓ ((w.prime_mem_iff ℓ hℓ).mp hell_mem)

/-- **Unified Frobenius `ℓ`-th Root Fixing Lemma** on bare `Type*` number fields:
if `v : FinPlace M` satisfies `IsFrob v g` with `v.resPrime.val ≠ ℓ` (`ℓ` prime, `ℓ ∣ p - 1`),
`u : (𝓞 M)ˣ` is fixed by `g` and satisfies `(u : 𝓞 M) ^ ((p - 1) / ℓ) - 1 ∈ v.asIdeal`, and
`θ : 𝓞 M` satisfies `θ ^ ℓ = (u : 𝓞 M)`, then `g • θ = θ`. -/
lemma frob_fixes_nth_root_of_unit_pow_congr
    {M : Type*} [Field M] [NumberField M]
    {v : FinPlace M} {g : Gal(M/ℚ)} (hg : Primes.IsFrob v g)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hpℓ : v.resPrime.val ≠ ℓ)
    (hdvd : ℓ ∣ (v.resPrime.val - 1))
    (u : (𝓞 M)ˣ) (hu_fix : g • (u : 𝓞 M) = (u : 𝓞 M))
    (hu_congr : (u : 𝓞 M) ^ ((v.resPrime.val - 1) / ℓ) - 1 ∈ v.asIdeal)
    (θ : 𝓞 M) (hθ : θ ^ ℓ = (u : 𝓞 M)) :
    g • θ = θ := by
  set p : ℕ := v.resPrime.val
  have hp_ge2 : 2 ≤ p := v.resPrime.prop.two_le
  have hmul_div : ℓ * ((p - 1) / ℓ) = p - 1 := Nat.mul_div_cancel' hdvd
  have hp_eq : (p - 1) + 1 = p := by omega
  have hθ_p1 : θ ^ (p - 1) - 1 ∈ v.asIdeal := by
    have hpow_eq : θ ^ (p - 1) = (u : 𝓞 M) ^ ((p - 1) / ℓ) := by
      conv_lhs => rw [← hmul_div, pow_mul, hθ]
    rwa [hpow_eq]
  have hθ_p : θ ^ p - θ ∈ v.asIdeal := by
    have hfac : θ ^ p - θ = θ * (θ ^ (p - 1) - 1) := by
      conv_lhs => rw [← hp_eq, pow_succ']
      ring
    rw [hfac]
    exact v.asIdeal.mul_mem_left θ hθ_p1
  have hg_sub : g • θ - θ ∈ v.asIdeal := by
    have h1 : g • θ - θ ^ p ∈ v.asIdeal := hg.2 θ
    have hsum := v.asIdeal.add_mem h1 hθ_p
    have hEq : (g • θ - θ ^ p) + (θ ^ p - θ) = g • θ - θ := by ring
    rwa [hEq] at hsum
  let θ_inv : 𝓞 M := θ ^ (ℓ - 1) * ((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M)
  have hθ_mul_inv : θ * θ_inv = 1 := by
    dsimp [θ_inv]
    rw [← mul_assoc]
    have hpow_ell : θ * θ ^ (ℓ - 1) = θ ^ ℓ := by
      have hℓ1 : 1 + (ℓ - 1) = ℓ := by have := hℓ.one_le; omega
      conv_rhs => rw [← hℓ1, pow_add, pow_one]
    rw [hpow_ell, hθ]
    exact Units.mul_inv u
  let w : 𝓞 M := (g • θ) * θ_inv
  have hw_sub : w - 1 ∈ v.asIdeal := by
    have hfac : w - 1 = (g • θ - θ) * θ_inv := by
      dsimp [w]; rw [sub_mul, hθ_mul_inv]
    rw [hfac]
    exact v.asIdeal.mul_mem_right θ_inv hg_sub
  have hw_pow : w ^ ℓ = 1 := by
    dsimp [w, θ_inv]
    rw [mul_pow, mul_pow]
    have hsmul_pow : (g • θ) ^ ℓ = (u : 𝓞 M) := by
      have hhom : ((g • θ) ^ ℓ : 𝓞 M) = g • (θ ^ ℓ) := by
        apply Subtype.ext
        change (g (θ : M)) ^ ℓ = g (((θ ^ ℓ : 𝓞 M) : M))
        rw [← map_pow]; rfl
      rw [hhom, hθ, hu_fix]
    have hinv_pow : (θ ^ (ℓ - 1)) ^ ℓ * (((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M) ^ ℓ) = ((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M) := by
      rw [← pow_mul, mul_comm (ℓ - 1) ℓ, pow_mul, hθ]
      have hcancel : (u : 𝓞 M) * ((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M) = 1 := Units.mul_inv u
      have hℓ_split : ℓ = (ℓ - 1) + 1 := by have := hℓ.one_le; omega
      conv_lhs => rw [show (((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M) ^ ℓ) =
        (((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M) ^ (ℓ - 1)) * ((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M) by
          conv_lhs => rw [hℓ_split, pow_add, pow_one]]
      rw [← mul_assoc, ← mul_pow, hcancel, one_pow, one_mul]
    rw [hsmul_pow, hinv_pow]
    exact Units.mul_inv u
  have hw_eq1 : w = 1 :=
    eq_one_of_pow_prime_eq_one_of_sub_one_mem hℓ hpℓ hw_pow hw_sub
  calc
    g • θ = (g • θ) * 1 := (mul_one _).symm
    _ = (g • θ) * (θ_inv * θ) := by rw [mul_comm θ_inv θ, hθ_mul_inv]
    _ = w * θ := (mul_assoc _ _ _).symm
    _ = 1 * θ := by rw [hw_eq1]
    _ = θ := one_mul _

/-- **Frobenius Consequence of `isKummerGoodFrob`**:
if `g : Gal(M / ℚ)` satisfies `isKummerGoodFrob K₀ ξ ε Z₀ M g` and `v : FinPlace M` lies above a
prime `p` with `max 2 Z₀ < p.val` and `IsFrob v g`, then the restricted place
`𝔭 := v.comap (IntermediateField.inclusion hKM).toRingHom` lies in `ones K₀ p` and does NOT satisfy
`failsAtPrime K₀ 𝔭 ℓ` for any `ℓ ≤ Z₀`. -/
lemma good_comap_of_isKummerGoodFrob
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    {η : (𝓞 K₀)ˣ} {ξ : ℂ} (hξ : ξ ^ 2 = ((η : K₀) : ℂ))
    (ε : (𝓞 K₀)ˣ) (Z₀ : ℕ)
    (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (hKM : K₀ ≤ M) (hξM : ξ ∈ M)
    (hoddM : ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ Z₀ →
      primRootComplex ℓ ∈ M ∧ kummerRoot ε ℓ ∈ M)
    {g : Gal(M/ℚ)} (hg_good : isKummerGoodFrob K₀ ξ ε Z₀ M g)
    {p : Nat.Primes} (hp_gt : max 2 Z₀ < p.val)
    {v : FinPlace M} (hv_p : v.resPrime = p) (hv_frob : Primes.IsFrob v g) :
    let i : K₀ →+* M := (IntermediateField.inclusion hKM).toRingHom
    v.comap i ∈ ones K₀ p ∧ ∀ ℓ : ℕ, ℓ ≤ Z₀ → ¬ failsAtPrime K₀ (v.comap i) ℓ := by
  intro i
  have hg_fixes_i : ∀ x : K₀, g (i x) = i x := fun x =>
    Subtype.ext (hg_good.1 (x : ℂ) x.2 (hKM x.2))
  have hf1 : (v.comap i).f = 1 := (hv_frob.fixes_iff i).mp hg_fixes_i
  have hres_eq : (v.comap i).resPrime = p := (FinPlace.resPrime_comap i v).trans hv_p
  have hmem_ones : v.comap i ∈ ones K₀ p :=
    Finset.mem_filter.mpr ⟨Primes.mem_pPlaces_iff.mpr hres_eq, hf1⟩
  refine ⟨hmem_ones, fun ℓ hℓ_le hfail => ?_⟩
  rcases hfail with ⟨hℓ, hℓ_dvd_comap, hpow_all⟩
  rw [hres_eq] at hℓ_dvd_comap hpow_all
  have hℓ_dvd : ℓ ∣ (v.resPrime.val - 1) := by rwa [hv_p]
  have hp_ne_ℓ : v.resPrime.val ≠ ℓ := by
    rw [hv_p]
    have hZ : Z₀ < p.val := (le_max_right 2 Z₀).trans_lt hp_gt
    omega
  let j : 𝓞 K₀ →+* 𝓞 M := RingOfIntegers.mapRingHom i
  have hunit_lift :
      ∀ u : (𝓞 K₀)ˣ,
        g • ((Units.map j.toMonoidHom u : (𝓞 M)ˣ) : 𝓞 M) =
          ((Units.map j.toMonoidHom u : (𝓞 M)ˣ) : 𝓞 M) ∧
        (((Units.map j.toMonoidHom u : (𝓞 M)ˣ) : 𝓞 M)) ^ ((v.resPrime.val - 1) / ℓ) - 1 ∈
          v.asIdeal := by
    intro u
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      exact hg_fixes_i (u : K₀)
    · rw [hv_p]
      have hq1 := hpow_all u
      have hval1 : Ideal.Quotient.mk (v.comap i).asIdeal
          (((u : 𝓞 K₀) ^ ((p.val - 1) / ℓ)) - 1) = 0 := by
        rw [map_sub, map_one, map_pow]
        have hqval : (Ideal.Quotient.mk (v.comap i).asIdeal (u : 𝓞 K₀)) ^ ((p.val - 1) / ℓ) = 1 := by
          simpa [unitQuotientMap] using congrArg Units.val hq1
        rw [hqval, sub_self]
      have hmem_comap : (u : 𝓞 K₀) ^ ((p.val - 1) / ℓ) - 1 ∈ (v.comap i).asIdeal :=
        Ideal.Quotient.eq_zero_iff_mem.mp hval1
      rw [FinPlace.mem_comap_asIdeal, map_sub, map_one, map_pow] at hmem_comap
      exact hmem_comap
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    obtain ⟨hη_fix, hη_congr⟩ := hunit_lift η
    let ξ_M : M := ⟨ξ, hξM⟩
    have hξ_M_sq : ξ_M ^ 2 = i (η : K₀) := Subtype.ext hξ
    have hint_η : IsIntegral ℤ (i (η : K₀)) :=
      ((Units.map j.toMonoidHom η : (𝓞 M)ˣ) : 𝓞 M).2
    let θ_ξ : 𝓞 M := ⟨ξ_M, isIntegral_of_pow_pos zero_lt_two (hξ_M_sq.symm ▸ hint_η)⟩
    have hθ_ξ_sq : θ_ξ ^ 2 = ((Units.map j.toMonoidHom η : (𝓞 M)ˣ) : 𝓞 M) :=
      Subtype.ext hξ_M_sq
    have hg_θ_ξ : g • θ_ξ = θ_ξ :=
      frob_fixes_nth_root_of_unit_pow_congr hv_frob Nat.prime_two hp_ne_ℓ hℓ_dvd
        (Units.map j.toMonoidHom η) hη_fix hη_congr θ_ξ hθ_ξ_sq
    have hg_ξ_val : (g ⟨ξ, hξM⟩ : ℂ) = ξ :=
      congrArg (fun z : 𝓞 M => ((z : M) : ℂ)) hg_θ_ξ
    exact hg_good.2.1 hξM hg_ξ_val
  · have hℓ3 : 3 ≤ ℓ := by
      have := hℓ.two_le; omega
    obtain ⟨hζM, hαM⟩ := hoddM ℓ hℓ hℓ3 hℓ_le
    -- First show `g` fixes `ζ_ℓ`
    let ζ_M : M := ⟨primRootComplex ℓ, hζM⟩
    have hζ_pow_C : (primRootComplex ℓ) ^ ℓ = 1 :=
      (isPrimitiveRoot_primRootComplex hℓ.ne_zero).pow_eq_one
    have hζ_M_pow : ζ_M ^ ℓ = 1 := Subtype.ext hζ_pow_C
    let θ_ζ : 𝓞 M := ⟨ζ_M, isIntegral_of_pow_pos hℓ.pos (hζ_M_pow.symm ▸ isIntegral_one)⟩
    have hθ_ζ_pow : θ_ζ ^ ℓ = ((1 : (𝓞 M)ˣ) : 𝓞 M) := Subtype.ext hζ_M_pow
    have h1_fix : g • ((1 : (𝓞 M)ˣ) : 𝓞 M) = ((1 : (𝓞 M)ˣ) : 𝓞 M) :=
      Subtype.ext (map_one g)
    have h1_congr : (((1 : (𝓞 M)ˣ) : 𝓞 M)) ^ ((v.resPrime.val - 1) / ℓ) - 1 ∈ v.asIdeal := by
      rw [Units.val_one, one_pow, sub_self]
      exact v.asIdeal.zero_mem
    have hg_θ_ζ : g • θ_ζ = θ_ζ :=
      frob_fixes_nth_root_of_unit_pow_congr hv_frob hℓ hp_ne_ℓ hℓ_dvd 1 h1_fix h1_congr θ_ζ hθ_ζ_pow
    have hg_ζ_val : (g ⟨primRootComplex ℓ, hζM⟩ : ℂ) = primRootComplex ℓ :=
      congrArg (fun z : 𝓞 M => ((z : M) : ℂ)) hg_θ_ζ
    -- Next show `g` fixes `α_ℓ`
    obtain ⟨hε_fix, hε_congr⟩ := hunit_lift ε
    let α_M : M := ⟨kummerRoot ε ℓ, hαM⟩
    have hα_M_pow : α_M ^ ℓ = i (ε : K₀) := Subtype.ext (kummerRoot_pow ε hℓ.pos)
    have hint_ε : IsIntegral ℤ (i (ε : K₀)) :=
      ((Units.map j.toMonoidHom ε : (𝓞 M)ˣ) : 𝓞 M).2
    let θ_α : 𝓞 M := ⟨α_M, isIntegral_of_pow_pos hℓ.pos (hα_M_pow.symm ▸ hint_ε)⟩
    have hθ_α_pow : θ_α ^ ℓ = ((Units.map j.toMonoidHom ε : (𝓞 M)ˣ) : 𝓞 M) :=
      Subtype.ext hα_M_pow
    have hg_θ_α : g • θ_α = θ_α :=
      frob_fixes_nth_root_of_unit_pow_congr hv_frob hℓ hp_ne_ℓ hℓ_dvd
        (Units.map j.toMonoidHom ε) hε_fix hε_congr θ_α hθ_α_pow
    have hg_α_val : (g ⟨kummerRoot ε ℓ, hαM⟩ : ℂ) = kummerRoot ε ℓ :=
      congrArg (fun z : 𝓞 M => ((z : M) : ℂ)) hg_θ_α
    exact hg_good.2.2 ℓ hℓ hℓ3 hℓ_le hζM hαM ⟨hg_ζ_val, hg_α_val⟩

/-- Single-interval dyadic band `B = [1 / 2, 1]` of logarithmic length `Real.log 2`. -/
def dyadicHalfBand : Primes.Band where
  intervals := {((1 / 2 : ℝ), (1 : ℝ))}
  pos i hi := by
    rw [Finset.mem_singleton] at hi; rw [hi]; norm_num
  lt i hi := by
    rw [Finset.mem_singleton] at hi; rw [hi]; norm_num
  separated i hi j hj hij := by
    rw [Finset.mem_singleton] at hi hj
    exact False.elim (hij (hi.trans hj.symm))

lemma dyadicHalfBand_logLength : dyadicHalfBand.logLength = Real.log 2 := by
  dsimp [Primes.Band.logLength, dyadicHalfBand]
  rw [Finset.sum_singleton, Real.log_one, zero_sub,
    show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]

lemma mem_dyadicHalfBand_primes_inv {x : ℝ} (hx : 0 < x) {p : Nat.Primes} :
    p ∈ dyadicHalfBand.primes (1 / x) ↔ x / 2 ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ x := by
  rw [Primes.Band.mem_primes, Primes.Band.mem_carrier]
  simp only [dyadicHalfBand, Finset.mem_singleton, exists_eq_left, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have hm1 := mul_le_mul_of_nonneg_left h1 hx.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hx.le
    have heq : x * (1 / x * (p.val : ℝ)) = (p.val : ℝ) := by field_simp [hx.ne']
    rw [heq] at hm1 hm2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hx]; linarith
    · rw [one_div_mul_eq_div, div_le_one hx]; exact h2

lemma dyadicHalfBand_primes_subset_primes {x : ℝ} (hx : 0 < x) :
    dyadicHalfBand.primes (1 / x) ⊆ primes ⌊x⌋₊ := by
  intro p hp
  have hle : (p.val : ℝ) ≤ x := (mem_dyadicHalfBand_primes_inv hx |>.mp hp).2
  exact mem_primes.mpr ((Nat.le_floor_iff hx.le).mpr hle)

/-- Per-prime Frobenius weight upper bound on `dyadicHalfBand.primes (1 / x)` for an abstract
`ℚ`-Galois field `M : IntermediateField ℚ ℂ` (keeping `M` as a plain variable so tactics never
unfold `kummerSplittingField` or `NumberField.discr`). -/
private lemma range1_prime_weight_sum_le
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    {η : (𝓞 K₀)ˣ} {ξ : ℂ} (hξ : ξ ^ 2 = ((η : K₀) : ℂ))
    (ε : (𝓞 K₀)ˣ) (Z₀ : ℕ)
    (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (hKM : K₀ ≤ M) (hξM : ξ ∈ M)
    (hoddM : ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ Z₀ →
      primRootComplex ℓ ∈ M ∧ kummerRoot ε ℓ ∈ M)
    {x : ℝ} (hx_ge2 : 2 ≤ x)
    (hdiscrK_lt : ((NumberField.discr K₀).natAbs : ℝ) < x / 2)
    (hZ₀_lt : ((max 2 Z₀ : ℕ) : ℝ) < x / 2) :
    let goodQ : Finset Gal(M/ℚ) :=
      (Finset.univ : Finset Gal(M/ℚ)).filter (isKummerGoodFrob K₀ ξ ε Z₀ M)
    let goodOnes : Nat.Primes → Finset (FinPlace K₀) :=
      fun p => (ones K₀ p).filter (fun 𝔭 => ∀ ℓ : ℕ, ℓ ≤ Z₀ → ¬ failsAtPrime K₀ 𝔭 ℓ)
    (∑ g ∈ goodQ, dyadicHalfBand.weight (1 / x) (Primes.primeWeight g)) ≤
      ((2 * Real.log x) / (x * (Module.finrank ℚ K₀ : ℝ))) *
        ∑ p ∈ dyadicHalfBand.primes (1 / x), ((goodOnes p).card : ℝ) := by
  intro goodQ goodOnes
  have hx_pos : 0 < x := by linarith only [hx_ge2]
  let i_hom : K₀ →+* M := (IntermediateField.inclusion hKM).toRingHom
  have hprime_upper :
      ∀ p ∈ dyadicHalfBand.primes (1 / x),
        (∑ g ∈ goodQ, Primes.primeWeight g p) ≤
          ((2 * Real.log x) / (x * (Module.finrank ℚ K₀ : ℝ))) * ((goodOnes p).card : ℝ) := by
    intro p hp_band
    obtain ⟨hp_lo, hp_hi⟩ := (mem_dyadicHalfBand_primes_inv hx_pos).mp hp_band
    have hp_gt_discrK : (NumberField.discr K₀).natAbs < p.val := by
      have : ((NumberField.discr K₀).natAbs : ℝ) < (p.val : ℝ) := lt_of_lt_of_le hdiscrK_lt hp_lo
      exact_mod_cast this
    have hp_gt_Z₀ : max 2 Z₀ < p.val := by
      have : ((max 2 Z₀ : ℕ) : ℝ) < (p.val : ℝ) := lt_of_lt_of_le hZ₀_lt hp_lo
      exact_mod_cast this
    have hmass_le :
        (∑ g ∈ goodQ, Primes.mass g p) ≤
          ((goodOnes p).card : ℝ) / (Module.finrank ℚ K₀ : ℝ) := by
      have hdisj : (goodQ : Set Gal(M/ℚ)).PairwiseDisjoint (fun g => Primes.frobPlaces g p) := by
        intro g₁ _ g₂ _ hne
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
        exact (Primes.mem_frobPlaces.mp hv₁).2.unique (Primes.mem_frobPlaces.mp hv₂).2
      have hsub :
          goodQ.biUnion (fun g => Primes.frobPlaces g p) ⊆
            (pPlaces M p.val).filter (fun v => v.comap i_hom ∈ goodOnes p) := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨g, hg_mem, hvf⟩
        have hg_good : isKummerGoodFrob K₀ ξ ε Z₀ M g := (Finset.mem_filter.mp hg_mem).2
        obtain ⟨hvp, hvfrob⟩ := Primes.mem_frobPlaces.mp hvf
        obtain ⟨hones, hnofail⟩ :=
          good_comap_of_isKummerGoodFrob K₀ hξ ε Z₀ M hKM hξM hoddM hg_good hp_gt_Z₀ hvp hvfrob
        exact Finset.mem_filter.mpr ⟨Primes.mem_pPlaces_iff.mpr hvp,
          Finset.mem_filter.mpr ⟨hones, hnofail⟩⟩
      have hbi :
          (∑ g ∈ goodQ, Primes.mass g p) =
            ∑ v ∈ goodQ.biUnion (fun g => Primes.frobPlaces g p), v.place.weight := by
        dsimp [Primes.mass]
        exact (Finset.sum_biUnion hdisj).symm
      have hpush_C :=
        congrArg Complex.re
          (Primes.weight_push i_hom p (fun u => if u ∈ goodOnes p then (1 : ℂ) else 0))
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hpush_C
      have hpush_L :
          (∑ v ∈ (pPlaces M p.val).filter (fun v => v.comap i_hom ∈ goodOnes p), v.place.weight) =
            ∑ v ∈ pPlaces M p.val,
              v.place.weight * (if v.comap i_hom ∈ goodOnes p then (1 : ℂ) else 0).re := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : v.comap i_hom ∈ goodOnes p <;> simp [h]
      have hpush_R :
          (∑ u ∈ pPlaces K₀ p.val,
              u.place.weight * (if u ∈ goodOnes p then (1 : ℂ) else 0).re) =
            ((goodOnes p).card : ℝ) / (Module.finrank ℚ K₀ : ℝ) := by
        have hsub_ones : goodOnes p ⊆ pPlaces K₀ p.val :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hrew :
            (∑ u ∈ pPlaces K₀ p.val,
                u.place.weight * (if u ∈ goodOnes p then (1 : ℂ) else 0).re) =
              ∑ u ∈ goodOnes p, u.place.weight := by
          symm
          refine (Finset.sum_congr rfl fun u hu => ?_).trans
            (Finset.sum_subset hsub_ones fun u _ hu => by simp [hu])
          simp [hu]
        rw [hrew]
        have hu_wt : ∀ u ∈ goodOnes p, u.place.weight = 1 / (Module.finrank ℚ K₀ : ℝ) := by
          intro u hu
          have hu_ones : u ∈ ones K₀ p := (Finset.mem_filter.mp hu).1
          have hu_p : u ∈ pPlaces K₀ p.val := (Finset.mem_filter.mp hu_ones).1
          have hu_f : u.f = 1 := (Finset.mem_filter.mp hu_ones).2
          have hu_e : u.e = 1 := ramificationIdx_eq_one_of_gt_natAbs_discr p.prop hp_gt_discrK hu_p
          simp [Place.weight, FinPlace.deg, hu_e, hu_f]
        rw [Finset.sum_congr rfl hu_wt, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hbi]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => v.place.weight_pos.le).trans ?_
      rw [hpush_L, hpush_C, hpush_R]
    have hdLog_le : Primes.dLog p ≤ (2 * Real.log x) / x := by
      unfold Primes.dLog
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
      have hlogp_nn : 0 ≤ Real.log (p.val : ℝ) :=
        Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
      have hlogp_le : Real.log (p.val : ℝ) ≤ Real.log x := Real.log_le_log hp_pos hp_hi
      have h1 : ((p.val : ℝ) - 1) / (p.val : ℝ) ^ 2 ≤ 1 / (p.val : ℝ) := by
        rw [div_le_div_iff₀ (pow_pos hp_pos 2) hp_pos]
        nlinarith only [hp_pos]
      have h2 : 1 / (p.val : ℝ) ≤ 2 / x := by
        rw [div_le_div_iff₀ hp_pos hx_pos]
        linarith only [hp_lo]
      calc
        ((p.val : ℝ) - 1) / (p.val : ℝ) ^ 2 * Real.log (p.val : ℝ)
            ≤ (2 / x) * Real.log x :=
              mul_le_mul (h1.trans h2) hlogp_le hlogp_nn (by positivity)
        _ = (2 * Real.log x) / x := by ring
    calc
      (∑ g ∈ goodQ, Primes.primeWeight g p)
          = (∑ g ∈ goodQ, Primes.mass g p) * Primes.dLog p := by
            dsimp [Primes.primeWeight]; rw [← Finset.sum_mul]
      _ ≤ (((goodOnes p).card : ℝ) / (Module.finrank ℚ K₀ : ℝ)) * ((2 * Real.log x) / x) :=
            mul_le_mul hmass_le hdLog_le (Primes.dLog_pos p).le (by positivity)
      _ = ((2 * Real.log x) / (x * (Module.finrank ℚ K₀ : ℝ))) * ((goodOnes p).card : ℝ) := by
            ring
  dsimp [Primes.Band.weight]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp => hprime_upper p hp

private lemma range1_cancel_rhs {x d L S : ℝ} (hx : x ≠ 0) (hd : d ≠ 0) (hL : L ≠ 0) :
    ((x * d) / (2 * L)) * (((2 * L) / (x * d)) * S) = S := by
  field_simp [hx, hd, hL]

private lemma range1_cancel_lhs {x d L c_K l2 : ℝ} (hL : L ≠ 0) :
    ((x * d) / (2 * L)) * (c_K * (l2 / 2)) = (d * c_K * l2 / 4) * x / L := by
  field_simp [hL]
  ring

/-- **Range 1 Chebotarev Lower Bound (`range1_chebotarev_lower_bound`)**:
given an algebraic number field `K₀ : IntermediateField ℚ ℂ`, maximal `2`-power torsion `η : (𝓞 K₀)ˣ`,
square root `ξ : ℂ` (`ξ^2 = η`), and primitive unit `ε : (𝓞 K₀)ˣ`, there exists a **cutoff-independent**
constant `c₁ > 0` such that for **every** cutoff `Z₀ : ℕ`, there exists `X₁ ≥ 2` such that for every
`x ≥ X₁`, the count of degree-one primes `𝔭 ∈ ones K₀ p` with `p ∈ dyadicHalfBand.primes (1 / x)`
(`x / 2 ≤ p ≤ x`) that do NOT fail unit surjectivity at any prime `ℓ ≤ Z₀` is at least
`c₁ * x / Real.log x`. -/
lemma range1_chebotarev_lower_bound
    (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀]
    {a₂ : ℕ} {η : (𝓞 K₀)ˣ} (hη_prim : IsPrimitiveRoot (η : K₀) (2 ^ a₂))
    (hη_nonsq : ∀ b : K₀, b ^ 2 ≠ (η : K₀))
    {ξ : ℂ} (hξ : ξ ^ 2 = ((η : K₀) : ℂ))
    (ε : (𝓞 K₀)ˣ) (hε_prim : ∀ m : ℕ, 2 ≤ m → ∀ b : K₀, b ^ m ≠ (ε : K₀)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ Z₀ : ℕ, ∃ X₁ : ℝ, 2 ≤ X₁ ∧
        ∀ x : ℝ, X₁ ≤ x →
          c₁ * x / Real.log x ≤
            ∑ p ∈ dyadicHalfBand.primes (1 / x),
              (((ones K₀ p).filter
                (fun 𝔭 => ∀ ℓ : ℕ, ℓ ≤ Z₀ → ¬ failsAtPrime K₀ 𝔭 ℓ)).card : ℝ) := by
  obtain ⟨c_K, hcK_pos, hKummer⟩ :=
    kummer_nonsplitting_proportion_ge K₀ hη_prim hη_nonsq hξ ε hε_prim
  have hdegK_pos : (0 : ℝ) < (Module.finrank ℚ K₀ : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K₀))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₁ : ℝ := (Module.finrank ℚ K₀ : ℝ) * c_K * Real.log 2 / 4
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁, hc₁_pos, fun Z₀ => ?_⟩
  -- Abstract `M` via existential witness so tactics never unfold `kummerSplittingField`
  have hexM :
      ∃ (M : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ M) (_ : IsGalois ℚ M),
        K₀ ≤ M ∧ ξ ∈ M ∧
        (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ Z₀ →
          primRootComplex ℓ ∈ M ∧ kummerRoot ε ℓ ∈ M) ∧
        c_K ≤ (((Finset.univ : Finset Gal(M/ℚ)).filter
          (isKummerGoodFrob K₀ ξ ε Z₀ M)).card : ℝ) / (Fintype.card Gal(M/ℚ) : ℝ) := by
    obtain ⟨hKM, hξM, hoddM, hpropQ⟩ := hKummer Z₀
    exact ⟨kummerSplittingField K₀ a₂ ε (max (kummerBaseCutoff K₀ a₂ ε) Z₀),
      instFiniteDimensionalKummerSplitting K₀ a₂ ε _,
      instIsGaloisKummerSplitting K₀ a₂ ε _,
      hKM, hξM, hoddM, hpropQ⟩
  obtain ⟨M, hfdM, hgalM, hKM, hξM, hoddM, hpropQ⟩ := hexM
  have _ : FiniteDimensional ℚ M := hfdM
  have _ : IsGalois ℚ M := hgalM
  -- Explicitly invoke `Primes.frobAnalytic M` and `Primes.chebotarev M` (Early Draft Feedback #3)
  have hfrob_an : Primes.FrobAnalytic M := Primes.frobAnalytic M
  have hcheb : Primes.Chebotarev M := Primes.chebotarev M hfrob_an
  let goodQ : Finset Gal(M/ℚ) :=
    (Finset.univ : Finset Gal(M/ℚ)).filter (isKummerGoodFrob K₀ ξ ε Z₀ M)
  have hdegM_pos : (0 : ℝ) < (Module.finrank ℚ M : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := M))
  have hcardGalM : (Fintype.card Gal(M/ℚ) : ℝ) = (Module.finrank ℚ M : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let c_single : ℝ := (Real.log 2 / 2) / (Module.finrank ℚ M : ℝ)
  have hc_lt : c_single < dyadicHalfBand.logLength / (Module.finrank ℚ M : ℝ) := by
    rw [dyadicHalfBand_logLength]
    dsimp [c_single]
    exact div_lt_div_of_pos_right (by linarith only [hlog2_pos]) hdegM_pos
  have hev_s : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ g ∈ goodQ, c_single ≤ dyadicHalfBand.weight s (Primes.primeWeight g) :=
    (Filter.eventually_all_finset goodQ).mpr fun g _ => hcheb.band g dyadicHalfBand hc_lt
  have htend_inv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun x hx => one_div_pos.mpr hx⟩
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hev_x := htend_inv.eventually hev_s
  rw [Filter.eventually_atTop] at hev_x
  obtain ⟨X_cheb, hX_cheb⟩ := hev_x
  let X₁ : ℝ :=
    max (max 2 X_cheb)
      (max (2 * ((NumberField.discr K₀).natAbs : ℝ) + 2) (2 * ((max 2 Z₀ : ℕ) : ℝ) + 2))
  refine ⟨X₁, (le_max_left 2 X_cheb).trans (le_max_left _ _), fun x hx => ?_⟩
  have hx_ge2 : 2 ≤ x := ((le_max_left 2 X_cheb).trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < x := by linarith only [hx_ge2]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx_ge2])
  have hx_cheb : X_cheb ≤ x := ((le_max_right 2 X_cheb).trans (le_max_left _ _)).trans hx
  have hdiscrK_lt : ((NumberField.discr K₀).natAbs : ℝ) < x / 2 := by
    have h1 : 2 * ((NumberField.discr K₀).natAbs : ℝ) + 2 ≤ x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    linarith only [h1]
  have hZ₀_lt : ((max 2 Z₀ : ℕ) : ℝ) < x / 2 := by
    have h1 : 2 * ((max 2 Z₀ : ℕ) : ℝ) + 2 ≤ x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    linarith only [h1]
  have hsum_cheb_ge :
      c_K * (Real.log 2 / 2) ≤
        ∑ g ∈ goodQ, dyadicHalfBand.weight (1 / x) (Primes.primeWeight g) := by
    have h1 : (goodQ.card : ℝ) * c_single ≤
        ∑ g ∈ goodQ, dyadicHalfBand.weight (1 / x) (Primes.primeWeight g) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun g hg => hX_cheb x hx_cheb g hg
    have h2 : c_K * (Real.log 2 / 2) ≤ (goodQ.card : ℝ) * c_single := by
      dsimp [c_single]
      have hprop' : c_K ≤ (goodQ.card : ℝ) / (Module.finrank ℚ M : ℝ) := by
        rwa [← hcardGalM]
      calc
        c_K * (Real.log 2 / 2) ≤
            ((goodQ.card : ℝ) / (Module.finrank ℚ M : ℝ)) * (Real.log 2 / 2) :=
          mul_le_mul_of_nonneg_right hprop' (by positivity)
        _ = (goodQ.card : ℝ) * ((Real.log 2 / 2) / (Module.finrank ℚ M : ℝ)) := by ring
    exact h2.trans h1
  have htotal_upper :=
    range1_prime_weight_sum_le K₀ hξ ε Z₀ M hKM hξM hoddM hx_ge2 hdiscrK_lt hZ₀_lt
  let goodOnes : Nat.Primes → Finset (FinPlace K₀) :=
    fun p => (ones K₀ p).filter (fun 𝔭 => ∀ ℓ : ℕ, ℓ ≤ Z₀ → ¬ failsAtPrime K₀ 𝔭 ℓ)
  have hcomb : c_K * (Real.log 2 / 2) ≤
      ((2 * Real.log x) / (x * (Module.finrank ℚ K₀ : ℝ))) *
        ∑ p ∈ dyadicHalfBand.primes (1 / x), ((goodOnes p).card : ℝ) :=
    hsum_cheb_ge.trans htotal_upper
  have hfac_pos : 0 < (x * (Module.finrank ℚ K₀ : ℝ)) / (2 * Real.log x) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
  have hrhs_simp :
      ((x * (Module.finrank ℚ K₀ : ℝ)) / (2 * Real.log x)) *
        (((2 * Real.log x) / (x * (Module.finrank ℚ K₀ : ℝ))) *
          ∑ p ∈ dyadicHalfBand.primes (1 / x), ((goodOnes p).card : ℝ)) =
        ∑ p ∈ dyadicHalfBand.primes (1 / x), ((goodOnes p).card : ℝ) :=
    range1_cancel_rhs hx_pos.ne' hdegK_pos.ne' hlogx_pos.ne'
  have hlhs_simp :
      ((x * (Module.finrank ℚ K₀ : ℝ)) / (2 * Real.log x)) * (c_K * (Real.log 2 / 2)) =
        c₁ * x / Real.log x :=
    range1_cancel_lhs hlogx_pos.ne'
  rwa [hrhs_simp, hlhs_simp] at hmul

end Section3

end TruthMines.Core.NumberTheory.EuclideanNumberFields
end
