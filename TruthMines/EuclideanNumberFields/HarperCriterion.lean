module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.CFT.Dual
public import TruthMines.Core.NumberTheory.Arith.Prime.Density
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.EuclideanNumberFields.LargeSieve
public import TruthMines.EuclideanNumberFields.MotzkinFiltration

/-!
# The Harper–Murty Euclidean Criterion for Principal Ideal Domain Rings of Integers

This module proves the Harper–Murty Euclidean criterion (`Harper 2004`, Theorem 1 & Lemma 2;
`Murty–Petersen 2012`, Theorem 1.5): for any algebraic number field `K` whose ring of integers `𝓞 K`
is a Principal Ideal Domain with `Infinite (𝓞 K)ˣ`, if the set `unitSurjectivePrimesUpTo K x` of
unit-surjective prime ideals of norm `≤ x` has cardinality at least `c * x / (Real.log x) ^ 2` for
some `c > 0` and all `x ≥ X₀`, then `IsEuclideanDomain (𝓞 K)`.

## Proof Structure

1. **Stage-1 Generators & Missing-Coset Lower Bound (`missing_classes_ge_unitRange_of_not_stageTwo`)**:
   Defines `stageOneGenerators K` (`0`, units `(𝓞 K)ˣ`, and principal generators of unit-surjective
   prime ideals `B₁`) and `stageTwoPrimes K` (`B₂`, prime ideals modulo which every residue class has
   a representative in `stageOneGenerators K`). By `(𝓞 K)ˣ`-invariance of `stageOneGenerators K`,
   every `𝔭 ∉ stageTwoPrimes K` misses an entire `(𝓞 K)ˣ`-coset of size
   `f(𝔭) = Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range`.
2. **Gupta–Murty `t = 1` Bound, Wilson Large Sieve & Dyadic Summability
   (`summable_not_stageTwo_degreeOne`)**:
   Bounds `#{𝔭 : f(𝔭) ≤ Y} ≤ C_GM * Y^2` using an infinite-order unit `u ∈ (𝓞 K)ˣ`, combines
   unit-balanced `B₁(x^2)` generators (`exists_unit_balanced_generator`) with Wilson's degree-1
   missing-residue large sieve (`wilson_degree_one_missing_classes_sum_le`) to prove
   `#{𝔭 ∉ B₂ : (N𝔭).Prime ∧ N𝔭 ≤ x} = O_K(x^{3/4} (log x)^2)`, and sums dyadically to establish
   `∑_{𝔭 ∉ B₂, deg 𝔭 = 1} (N𝔭)^{-1} < ∞`.
3. **Dirichlet Ray-Class Principal Generator Congruence (`exists_stageTwo_prime_generator_congr`)**:
   Constructs the open finite-index ray-congruence subgroup `U = Idele.box V ⊔ Idele.diag.range` in
   `TruthMines.Core.NumberTheory.Arith` and applies `PrimeDensity.orthogonality`,
   `HasMean.degreeOne`, and `HasMean.of_sub` (powered by `Thesis.assemblyStepLTheory`) to produce for
   every coprime pair `(α, β)` a stage-2 prime ideal `𝔭 = Ideal.span {π} ∈ stageTwoPrimes K` with
   `β ∣ (π - α)`.
4. **Harper's Stage-Weighted Motzkin Induction (`harper_murty_criterion`)**:
   Inducts on the integer complexity measure `μ(β) = 4 * Ω(β) + Λ(β)` (where `wt(π) ∈ {1, 2, 3}`
   records the minimal prime stage `B₁ ⊆ B₂ ⊆ univ`) to prove `β ∈ motzkinSet (𝓞 K) (μ(β) + 3)` for
   all nonzero `β ∈ 𝓞 K`, concluding `IsEuclideanDomain (𝓞 K)` by Motzkin's criterion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TruthMines.EuclideanNumberFields

open scoped Classical BigOperators nonZeroDivisors
open NumberField IsDedekindDomain Filter Topology

/-! ## Section 1: Stage-1 Generators, Stage-2 Primes, and Missing-Coset Lower Bound -/

/-- The set of stage-1 elements of `𝓞 K`: `0`, units of `𝓞 K`, and principal generators of
unit-surjective prime ideals `𝔭` (`IsUnitSurjectivePrime K 𝔭`). -/
def stageOneGenerators (K : Type*) [Field K] [NumberField K] : Set (𝓞 K) :=
  {x : 𝓞 K | x = 0 ∨ IsUnit x ∨
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
      IsUnitSurjectivePrime K 𝔭 ∧ 𝔭.asIdeal = Ideal.span ({x} : Set (𝓞 K))}

/-- The set `B₂` of stage-2 nonzero prime ideals of `𝓞 K`: prime ideals `𝔭` such that every residue
class modulo `𝔭.asIdeal` is represented by an element of `stageOneGenerators K`. -/
def stageTwoPrimes (K : Type*) [Field K] [NumberField K] : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 : HeightOneSpectrum (𝓞 K) |
    ∀ a : 𝓞 K, ∃ r ∈ stageOneGenerators K, r - a ∈ 𝔭.asIdeal}

private lemma span_singleton_unit_mul {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    Ideal.span ({(u : R) * x} : Set R) = Ideal.span ({x} : Set R) := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(u : R), mul_comm _ _⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨(↑(u⁻¹) : R), ?_⟩
    calc
      x = ((u : R) * (↑(u⁻¹) : R)) * x := by rw [Units.mul_inv, one_mul]
      _ = ((u : R) * x) * (↑(u⁻¹) : R) := by ring

/-- Multiplication by any unit `u : (𝓞 K)ˣ` preserves `stageOneGenerators K`. -/
private lemma stageOneGenerators_mul_unit {K : Type*} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) {x : 𝓞 K} (hx : x ∈ stageOneGenerators K) :
    (u : 𝓞 K) * x ∈ stageOneGenerators K := by
  rcases hx with rfl | hu | ⟨𝔭, hsurj, hspan⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inr (Or.inl (u.isUnit.mul hu))
  · exact Or.inr (Or.inr ⟨𝔭, hsurj, hspan.trans (span_singleton_unit_mul u x).symm⟩)

/-- Every element of `stageOneGenerators K` belongs to `motzkinSet (𝓞 K) 2`. -/
private lemma stageOneGenerators_subset_motzkinSet_two (K : Type*) [Field K] [NumberField K] :
    stageOneGenerators K ⊆ motzkinSet (𝓞 K) 2 := by
  intro x hx
  rcases hx with rfl | hu | ⟨𝔭, hsurj, hspan⟩
  · exact zero_mem_motzkinSet (𝓞 K) 2
  · exact motzkinSet_subset_succ (𝓞 K) 1 (mem_motzkinSet_one_iff.mpr (Or.inr hu))
  · have hx_ne : x ≠ 0 := by
      intro h0
      apply 𝔭.ne_bot
      rw [hspan, h0]
      simp
    refine Set.mem_union_right _ ⟨hx_ne, fun a => ?_⟩
    by_cases ha : a ∈ 𝔭.asIdeal
    · refine ⟨0, zero_mem_motzkinSet (𝓞 K) 1, ?_⟩
      rw [sub_zero, ← Ideal.mem_span_singleton, ← hspan]
      exact ha
    · have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
      let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
      have hqa_ne : Ideal.Quotient.mk 𝔭.asIdeal a ≠ 0 :=
        mt Ideal.Quotient.eq_zero_iff_mem.mp ha
      obtain ⟨u, hu_eq⟩ := hsurj (Units.mk0 (Ideal.Quotient.mk 𝔭.asIdeal a) hqa_ne)
      refine ⟨(u : 𝓞 K), mem_motzkinSet_one_iff.mpr (Or.inr u.isUnit), ?_⟩
      rw [← Ideal.mem_span_singleton, ← hspan, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have hu_val : Ideal.Quotient.mk 𝔭.asIdeal (u : 𝓞 K) = Ideal.Quotient.mk 𝔭.asIdeal a :=
        congrArg Units.val hu_eq
      rw [hu_val, sub_self]

/-- Every principal generator of a prime ideal in `stageTwoPrimes K` belongs to
`motzkinSet (𝓞 K) 3`. -/
private lemma generator_mem_motzkinSet_three_of_stageTwo {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ stageTwoPrimes K)
    {π : 𝓞 K} (hspan : 𝔭.asIdeal = Ideal.span ({π} : Set (𝓞 K))) :
    π ∈ motzkinSet (𝓞 K) 3 := by
  have hπ_ne : π ≠ 0 := by
    intro h0
    apply 𝔭.ne_bot
    rw [hspan, h0]
    simp
  refine Set.mem_union_right _ ⟨hπ_ne, fun a => ?_⟩
  obtain ⟨r, hr, hmem⟩ := h𝔭 a
  refine ⟨r, stageOneGenerators_subset_motzkinSet_two K hr, ?_⟩
  rw [← Ideal.mem_span_singleton, ← hspan]
  have hneg : -(r - a) ∈ 𝔭.asIdeal := 𝔭.asIdeal.neg_mem hmem
  simpa only [neg_sub] using hneg

/-- If `𝔭 ∉ stageTwoPrimes K` and `A ⊆ stageOneGenerators K`, then `A` misses at least
`Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range` residue classes in `𝓞 K ⧸ 𝔭.asIdeal`. -/
private lemma missing_classes_ge_unitRange_of_not_stageTwo {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hnot : 𝔭 ∉ stageTwoPrimes K)
    (A : Finset (𝓞 K)) (hA : ∀ x ∈ A, x ∈ stageOneGenerators K) :
    Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range ≤
      Ideal.absNorm 𝔭.asIdeal - (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card := by
  have hcard_Q : Nat.card (𝓞 K ⧸ 𝔭.asIdeal) = Ideal.absNorm 𝔭.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hQ_pos : 0 < Ideal.absNorm 𝔭.asIdeal :=
    lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm 𝔭)
  have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Q]; exact hQ_pos.ne')
  let _ : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Fintype (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range := Fintype.ofFinite _
  have hex_miss : ∃ a₀ : 𝓞 K, ∀ r ∈ stageOneGenerators K, r - a₀ ∉ 𝔭.asIdeal := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨a₀, ha₀⟩ := hex_miss
  have ha₀_not : a₀ ∉ 𝔭.asIdeal := by
    intro hmem
    have h0 : (0 : 𝓞 K) ∈ stageOneGenerators K := Or.inl rfl
    exact ha₀ 0 h0 (by simpa using 𝔭.asIdeal.neg_mem hmem)
  have hq₀_ne : Ideal.Quotient.mk 𝔭.asIdeal a₀ ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp ha₀_not
  let w₀ : (𝓞 K ⧸ 𝔭.asIdeal)ˣ := Units.mk0 (Ideal.Quotient.mk 𝔭.asIdeal a₀) hq₀_ne
  let ι : (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range ↪ (𝓞 K ⧸ 𝔭.asIdeal) :=
    ⟨fun y => ((w₀ * y.val : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) : 𝓞 K ⧸ 𝔭.asIdeal),
      fun y₁ y₂ h => by
        have hu : w₀ * y₁.val = w₀ * y₂.val := Units.ext h
        exact Subtype.ext (mul_left_cancel hu)⟩
  let C : Finset (𝓞 K ⧸ 𝔭.asIdeal) := Finset.univ.map ι
  have hdisj : Disjoint C (A.image (Ideal.Quotient.mk 𝔭.asIdeal)) := by
    rw [Finset.disjoint_left]
    intro q hqC hqA
    rcases Finset.mem_map.mp hqC with ⟨⟨y, u, rfl⟩, _, rfl⟩
    rcases Finset.mem_image.mp hqA with ⟨x, hxA, hx_eq⟩
    have hux : ((↑(u⁻¹) : 𝓞 K) * x) - a₀ ∈ 𝔭.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hx_eq]
      change Ideal.Quotient.mk 𝔭.asIdeal (↑(u⁻¹) : 𝓞 K) *
          (Ideal.Quotient.mk 𝔭.asIdeal a₀ * Ideal.Quotient.mk 𝔭.asIdeal (u : 𝓞 K)) -
          Ideal.Quotient.mk 𝔭.asIdeal a₀ = 0
      have hinv :
          Ideal.Quotient.mk 𝔭.asIdeal (↑(u⁻¹) : 𝓞 K) * Ideal.Quotient.mk 𝔭.asIdeal (u : 𝓞 K) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      calc
        Ideal.Quotient.mk 𝔭.asIdeal (↑(u⁻¹) : 𝓞 K) *
            (Ideal.Quotient.mk 𝔭.asIdeal a₀ * Ideal.Quotient.mk 𝔭.asIdeal (u : 𝓞 K)) -
            Ideal.Quotient.mk 𝔭.asIdeal a₀
          = Ideal.Quotient.mk 𝔭.asIdeal a₀ *
              (Ideal.Quotient.mk 𝔭.asIdeal (↑(u⁻¹) : 𝓞 K) * Ideal.Quotient.mk 𝔭.asIdeal (u : 𝓞 K)) -
              Ideal.Quotient.mk 𝔭.asIdeal a₀ := by ring
        _ = 0 := by rw [hinv, mul_one, sub_self]
    exact ha₀ ((↑(u⁻¹) : 𝓞 K) * x) (stageOneGenerators_mul_unit u⁻¹ (hA x hxA)) hux
  have hsum_le :
      C.card + (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card ≤ Ideal.absNorm 𝔭.asIdeal := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have h1 : (C ∪ A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card ≤ Fintype.card (𝓞 K ⧸ 𝔭.asIdeal) :=
      Finset.card_le_univ _
    rwa [← Nat.card_eq_fintype_card, hcard_Q] at h1
  have hC_card : C.card = Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range := by
    dsimp [C]
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
  omega

/-! ## Section 2: Gupta–Murty `t = 1` Bound, Wilson Large Sieve, and Dyadic Summability -/

/-- Every number field `K` with `Infinite (𝓞 K)ˣ` admits a unit `u : (𝓞 K)ˣ` of infinite
multiplicative order (`∀ m ≥ 1, u ^ m ≠ 1`). -/
private lemma exists_infinite_order_unit (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] :
    ∃ u : (𝓞 K)ˣ, ∀ m : ℕ, 1 ≤ m → u ^ m ≠ 1 := by
  let B_set : Set (𝓞 K)ˣ := {u : (𝓞 K)ˣ | ∀ φ : (K →+* ℂ), ‖φ (u : K)‖ ≤ 1}
  have hB_fin : B_set.Finite := by
    let S_K : Set K := {z : K | IsIntegral ℤ z ∧ ∀ φ : (K →+* ℂ), ‖φ z‖ ≤ 1}
    have hSK_fin : S_K.Finite := NumberField.Embeddings.finite_of_norm_le K ℂ 1
    let toK : (𝓞 K)ˣ → K := fun u => ((u : 𝓞 K) : K)
    have htoK_inj : Function.Injective toK := fun u₁ u₂ h =>
      Units.ext (RingOfIntegers.coe_injective h)
    refine Set.Finite.of_finite_image (hSK_fin.subset ?_) htoK_inj.injOn
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(u : 𝓞 K).2, hu⟩
  have hcompl_inf : (Set.univ \ B_set).Infinite := Set.infinite_univ.sdiff hB_fin
  obtain ⟨u, -, hu_not⟩ := hcompl_inf.nonempty
  have hex_φ : ∃ φ : (K →+* ℂ), 1 < ‖φ (u : K)‖ := by
    by_contra hall
    push Not at hall
    exact hu_not hall
  obtain ⟨φ, hφ_gt1⟩ := hex_φ
  refine ⟨u, fun m hm hpow => ?_⟩
  have hnorm_pow : ‖φ (((u ^ m : (𝓞 K)ˣ) : 𝓞 K) : K)‖ = ‖φ (u : K)‖ ^ m := by
    have hcoe : (((u ^ m : (𝓞 K)ˣ) : 𝓞 K) : K) = (u : K) ^ m := by
      simp [RingOfIntegers.coe_eq_algebraMap]
    rw [hcoe, map_pow, norm_pow]
  have hgt1 : 1 < ‖φ (u : K)‖ ^ m := one_lt_pow₀ hφ_gt1 (by omega)
  rw [← hnorm_pow, hpow] at hgt1
  have hone : (((1 : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := rfl
  rw [hone, map_one, norm_one] at hgt1
  exact lt_irrefl _ hgt1

/-- Helper: if an ideal `I` is contained in every prime ideal `𝔭` of a `Finset` `S`, then `I` is
contained in their product `∏ 𝔭 ∈ S, 𝔭.asIdeal`. -/
private lemma ideal_le_prod_of_forall_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (S : Finset (HeightOneSpectrum R))
    (hS : ∀ 𝔭 ∈ S, I ≤ 𝔭.asIdeal) :
    I ≤ ∏ 𝔭 ∈ S, 𝔭.asIdeal := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert 𝔭₀ S' h𝔭₀ ih =>
    rw [Finset.prod_insert h𝔭₀]
    have hI₀ : I ≤ 𝔭₀.asIdeal := hS 𝔭₀ (Finset.mem_insert_self _ _)
    have hIS : I ≤ ∏ 𝔭 ∈ S', 𝔭.asIdeal :=
      ih (fun 𝔭 h𝔭 => hS 𝔭 (Finset.mem_insert_of_mem h𝔭))
    set J : Ideal R := ∏ 𝔭 ∈ S', 𝔭.asIdeal
    have hnot_le : ¬ (J ≤ 𝔭₀.asIdeal) := by
      intro hJ_le
      have hex_le : ∀ T : Finset (HeightOneSpectrum R),
          (∏ 𝔭 ∈ T, 𝔭.asIdeal) ≤ 𝔭₀.asIdeal → ∃ 𝔭 ∈ T, 𝔭.asIdeal ≤ 𝔭₀.asIdeal := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro h1
          simp only [Finset.prod_empty, Ideal.one_eq_top] at h1
          exact False.elim (𝔭₀.isPrime.ne_top (top_unique h1))
        | @insert q T' hq ihT =>
          rw [Finset.prod_insert hq]
          intro hmul
          rcases 𝔭₀.isPrime.mul_le.mp hmul with hq_le | hT_le
          · exact ⟨q, Finset.mem_insert_self _ _, hq_le⟩
          · obtain ⟨q', hq'T, hq'_le⟩ := ihT hT_le
            exact ⟨q', Finset.mem_insert_of_mem hq'T, hq'_le⟩
      obtain ⟨𝔭, h𝔭_mem, h𝔭_le⟩ := hex_le S' hJ_le
      have heq : 𝔭.asIdeal = 𝔭₀.asIdeal :=
        𝔭.isMaximal.eq_of_le 𝔭₀.isPrime.ne_top h𝔭_le
      exact h𝔭₀ (HeightOneSpectrum.ext heq ▸ h𝔭_mem)
    have hsup_top : 𝔭₀.asIdeal ⊔ J = ⊤ := by
      by_contra hne_top
      have heq := 𝔭₀.isMaximal.eq_of_le hne_top le_sup_left
      exact hnot_le (le_sup_right.trans heq.symm.le)
    have h1_mem : (1 : R) ∈ 𝔭₀.asIdeal ⊔ J := by rw [hsup_top]; trivial
    rcases Submodule.mem_sup.mp h1_mem with ⟨a, ha, b, hb, hab⟩
    intro x hx
    have hx_eq : x = a * x + x * b := by
      calc
        x = 1 * x := (one_mul x).symm
        _ = (a + b) * x := by rw [hab]
        _ = a * x + x * b := by ring
    rw [hx_eq]
    exact (𝔭₀.asIdeal * J).add_mem
      (Ideal.mul_mem_mul ha (hIS hx))
      (Ideal.mul_mem_mul (hI₀ hx) hb)

/-- **Gupta–Murty `t = 1` Small-Image Bound**:
for any number field `K` with `Infinite (𝓞 K)ˣ`, there exists `C_GM ≥ 1` such that for every
`Y ≥ 1` and every `Finset` `S` of prime ideals `𝔭` of `𝓞 K` with
`Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range ≤ Y`, we have `(S.card : ℝ) ≤ C_GM * (Y : ℝ) ^ 2`. -/
private lemma card_primes_small_unitRange_le (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] :
    ∃ C_GM : ℝ, 1 ≤ C_GM ∧
      ∀ (Y : ℕ), 1 ≤ Y →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ 𝔭 ∈ S, Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range ≤ Y) →
        (S.card : ℝ) ≤ C_GM * (Y : ℝ) ^ 2 := by
  obtain ⟨u, hu_ord⟩ := exists_infinite_order_unit K
  let n : ℕ := Module.finrank ℚ K
  let U_max : ℝ := 2 + ∑ φ : (K →+* ℂ), ‖φ (u : K)‖
  have hU_ge2 : 2 ≤ U_max := by
    have hnn : 0 ≤ ∑ φ : (K →+* ℂ), ‖φ (u : K)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [U_max]
    linarith
  have hU_pos : 0 < U_max := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogU_nn : 0 ≤ Real.log U_max := Real.log_nonneg (by linarith)
  let C_GM : ℝ := 1 + (2 * (n : ℝ) * Real.log U_max) / Real.log 2
  have hCGM_ge1 : 1 ≤ C_GM := by
    dsimp [C_GM]
    have : 0 ≤ (2 * (n : ℝ) * Real.log U_max) / Real.log 2 :=
      div_nonneg (mul_nonneg (by positivity) hlogU_nn) hlog2_pos.le
    linarith
  refine ⟨C_GM, hCGM_ge1, fun Y hY S hS => ?_⟩
  let factorFn : ℕ → 𝓞 K := fun m => (((u ^ m : (𝓞 K)ˣ) : 𝓞 K) - 1)
  let prodY : 𝓞 K := ∏ m ∈ Finset.Icc 1 Y, factorFn m
  have hfactor_ne : ∀ m ∈ Finset.Icc 1 Y, factorFn m ≠ 0 := by
    intro m hm h0
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hueq : ((u ^ m : (𝓞 K)ˣ) : 𝓞 K) = 1 := sub_eq_zero.mp h0
    exact hu_ord m hm1 (Units.ext hueq)
  have hprod_ne : prodY ≠ 0 := Finset.prod_ne_zero_iff.mpr hfactor_ne
  let I_Y : Ideal (𝓞 K) := Ideal.span ({prodY} : Set (𝓞 K))
  have hIY_le_all : ∀ 𝔭 ∈ S, I_Y ≤ 𝔭.asIdeal := by
    intro 𝔭 h𝔭
    rw [Ideal.span_singleton_le_iff_mem]
    have hcard_Q : Nat.card (𝓞 K ⧸ 𝔭.asIdeal) = Ideal.absNorm 𝔭.asIdeal := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have hQ_pos : 0 < Ideal.absNorm 𝔭.asIdeal :=
      lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm 𝔭)
    have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_Q]; exact hQ_pos.ne')
    let G_𝔭 := (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range
    let fG : Fintype G_𝔭 := Fintype.ofFinite G_𝔭
    let m_𝔭 : ℕ := Nat.card G_𝔭
    have hm_pos : 1 ≤ m_𝔭 := by
      dsimp [m_𝔭]
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    have hm_le : m_𝔭 ≤ Y := hS 𝔭 h𝔭
    have hm_mem : m_𝔭 ∈ Finset.Icc 1 Y := Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩
    let g_u : G_𝔭 := ⟨unitQuotientMap (𝓞 K) 𝔭.asIdeal u, ⟨u, rfl⟩⟩
    have hg_pow : g_u ^ m_𝔭 = 1 := by
      dsimp [m_𝔭]
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hu_mod : unitQuotientMap (𝓞 K) 𝔭.asIdeal (u ^ m_𝔭) = 1 := by
      rw [map_pow]
      exact congrArg Subtype.val hg_pow
    have hfac_mem : factorFn m_𝔭 ∈ 𝔭.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hval : Ideal.Quotient.mk 𝔭.asIdeal ((u ^ m_𝔭 : (𝓞 K)ˣ) : 𝓞 K) = 1 :=
        congrArg Units.val hu_mod
      have hval' : Ideal.Quotient.mk 𝔭.asIdeal ((u : 𝓞 K) ^ m_𝔭) = 1 := by
        rwa [Units.val_pow_eq_pow_val] at hval
      dsimp [factorFn]
      rw [map_sub, map_one, hval', sub_self]
    have hdvd : factorFn m_𝔭 ∣ prodY := Finset.dvd_prod_of_mem factorFn hm_mem
    rcases hdvd with ⟨q, hq⟩
    rw [hq]
    exact 𝔭.asIdeal.mul_mem_right q hfac_mem
  have hIY_le_prod : I_Y ≤ ∏ 𝔭 ∈ S, 𝔭.asIdeal := ideal_le_prod_of_forall_le S hIY_le_all
  have hdvd_ideal : (∏ 𝔭 ∈ S, 𝔭.asIdeal) ∣ I_Y := Ideal.dvd_iff_le.mpr hIY_le_prod
  have hIY_norm_pos : 1 ≤ Ideal.absNorm I_Y := by
    dsimp [I_Y]
    rw [Ideal.absNorm_span_singleton]
    have hprodK : (prodY : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).mpr hprod_ne
    have hnormQ : Algebra.norm ℚ (prodY : K) ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hprodK
    have hnormZ : Algebra.norm ℤ prodY ≠ 0 := by
      intro h0
      apply hnormQ
      rw [← Algebra.coe_norm_int prodY, h0]
      simp
    exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hnormZ)
  have h2_pow_le_norm : 2 ^ S.card ≤ Ideal.absNorm I_Y := by
    rcases hdvd_ideal with ⟨J_rem, hJ_eq⟩
    have hnorm_dvd : Ideal.absNorm (∏ 𝔭 ∈ S, 𝔭.asIdeal) ∣ Ideal.absNorm I_Y :=
      ⟨Ideal.absNorm J_rem, by rw [hJ_eq, map_mul]⟩
    have hprod_ge : 2 ^ S.card ≤ Ideal.absNorm (∏ 𝔭 ∈ S, 𝔭.asIdeal) := by
      calc
        2 ^ S.card = ∏ _𝔭 ∈ S, 2 := by simp
        _ ≤ ∏ 𝔭 ∈ S, Ideal.absNorm 𝔭.asIdeal :=
          Finset.prod_le_prod fun 𝔭 _ => HeightOneSpectrum.one_lt_absNorm 𝔭
        _ = Ideal.absNorm (∏ 𝔭 ∈ S, 𝔭.asIdeal) := (map_prod _ _ _).symm
    exact hprod_ge.trans (Nat.le_of_dvd hIY_norm_pos hnorm_dvd)
  -- Bound `Ideal.absNorm I_Y ≤ U_max ^ (2 * n * Y ^ 2)` via complex embeddings
  have hemb_prod : ∀ φ : (K →+* ℂ), ‖φ (prodY : K)‖ ≤ U_max ^ (2 * Y ^ 2) := by
    intro φ
    have hφ_u : ‖φ (u : K)‖ ≤ U_max := by
      have hsingle : ‖φ (u : K)‖ ≤ ∑ ψ : (K →+* ℂ), ‖ψ (u : K)‖ :=
        Finset.single_le_sum (fun ψ _ => norm_nonneg (ψ (u : K))) (Finset.mem_univ φ)
      dsimp [U_max]; linarith
    have hcoe_prod : (prodY : K) = ∏ m ∈ Finset.Icc 1 Y, ((u : K) ^ m - 1) := by
      dsimp [prodY, factorFn]
      push_cast
      refine Finset.prod_congr rfl fun m _ => ?_
      simp [RingOfIntegers.coe_eq_algebraMap]
    rw [hcoe_prod, map_prod, norm_prod]
    have hterm_le : ∀ m ∈ Finset.Icc 1 Y, ‖φ ((u : K) ^ m - 1)‖ ≤ U_max ^ (2 * Y) := by
      intro m hm
      obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hm
      rw [map_sub, map_pow, map_one]
      have hpow_le : ‖φ (u : K)‖ ^ m ≤ U_max ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) hφ_u m
      have hU_m_ge1 : 1 ≤ U_max ^ m := one_le_pow₀ (by linarith)
      have hm_le_2Y : m + 1 ≤ 2 * Y := by omega
      calc
        ‖φ (u : K) ^ m - 1‖
          ≤ ‖φ (u : K) ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖φ (u : K)‖ ^ m + 1 := by rw [norm_pow, norm_one]
        _ ≤ U_max ^ m + U_max ^ m := by linarith
        _ = 2 * U_max ^ m := by ring
        _ ≤ U_max * U_max ^ m :=
            mul_le_mul_of_nonneg_right hU_ge2 (pow_nonneg hU_pos.le m)
        _ = U_max ^ (m + 1) := by rw [pow_succ']
        _ ≤ U_max ^ (2 * Y) := pow_le_pow_right₀ (by linarith) hm_le_2Y
    have hprod_le :
        (∏ m ∈ Finset.Icc 1 Y, ‖φ ((u : K) ^ m - 1)‖) ≤
          ∏ _m ∈ Finset.Icc 1 Y, U_max ^ (2 * Y) := by
      have haux : ∀ T : Finset ℕ,
          (∀ m ∈ T, ‖φ ((u : K) ^ m - 1)‖ ≤ U_max ^ (2 * Y)) →
          (∏ m ∈ T, ‖φ ((u : K) ^ m - 1)‖) ≤ ∏ _m ∈ T, U_max ^ (2 * Y) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert m T hm ih =>
          intro hT
          rw [Finset.prod_insert hm, Finset.prod_insert hm]
          exact mul_le_mul (hT m (Finset.mem_insert_self _ _))
            (ih fun k hk => hT k (Finset.mem_insert_of_mem hk))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (pow_nonneg hU_pos.le _)
      exact haux (Finset.Icc 1 Y) hterm_le
    refine hprod_le.trans ?_
    have hcard_Icc : (Finset.Icc 1 Y).card = Y := by simp
    rw [Finset.prod_const, hcard_Icc, ← pow_mul]
    have hexp_eq : 2 * Y * Y = 2 * Y ^ 2 := by ring
    rw [hexp_eq]
  have hnorm_IY_le : (Ideal.absNorm I_Y : ℝ) ≤ U_max ^ (2 * n * Y ^ 2) := by
    have h1 : ((Ideal.absNorm I_Y : ℕ) : ℤ) = |Algebra.norm ℤ prodY| := by
      dsimp [I_Y]
      rw [Ideal.absNorm_span_singleton, Int.natCast_natAbs]
    have h2 : ((Ideal.absNorm I_Y : ℕ) : ℚ) = |Algebra.norm ℚ (prodY : K)| := by
      rw [← Algebra.coe_norm_int prodY, ← Int.cast_abs]
      exact_mod_cast h1
    have h3 : (Ideal.absNorm I_Y : ℝ) = |(Algebra.norm ℚ (prodY : K) : ℝ)| := by
      have h3' : ((Ideal.absNorm I_Y : ℕ) : ℝ) = ((|Algebra.norm ℚ (prodY : K)| : ℚ) : ℝ) := by
        exact_mod_cast h2
      simpa only [Rat.cast_abs] using h3'
    have hC_prod := Algebra.norm_eq_prod_embeddings ℚ ℂ (prodY : K)
    let hEquiv : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
      { toFun := AlgHom.toRingHom
        invFun := fun f => f.toRatAlgHom
        left_inv := fun f => by ext; rfl
        right_inv := fun f => by ext; rfl }
    have hnormC : |(Algebra.norm ℚ (prodY : K) : ℝ)| = ∏ φ : (K →+* ℂ), ‖φ (prodY : K)‖ := by
      calc
        |(Algebra.norm ℚ (prodY : K) : ℝ)|
          = ‖((Algebra.norm ℚ (prodY : K) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (prodY : K))‖ := by simp
        _ = ‖∏ σ : (K →ₐ[ℚ] ℂ), σ (prodY : K)‖ := by rw [hC_prod]
        _ = ∏ σ : (K →ₐ[ℚ] ℂ), ‖σ (prodY : K)‖ := norm_prod _ _
        _ = ∏ φ : (K →+* ℂ), ‖φ (prodY : K)‖ :=
            Equiv.prod_comp hEquiv (fun φ : (K →+* ℂ) => ‖φ (prodY : K)‖)
    rw [h3, hnormC]
    have hprod_emb :
        ∀ T : Finset (K →+* ℂ),
          (∏ φ ∈ T, ‖φ (prodY : K)‖) ≤ ∏ _φ ∈ T, U_max ^ (2 * Y ^ 2) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert φ T hφ ih =>
        rw [Finset.prod_insert hφ, Finset.prod_insert hφ]
        exact mul_le_mul (hemb_prod φ) ih
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (pow_nonneg hU_pos.le _)
    calc
      (∏ φ : (K →+* ℂ), ‖φ (prodY : K)‖)
        ≤ ∏ _φ : (K →+* ℂ), U_max ^ (2 * Y ^ 2) := hprod_emb Finset.univ
      _ = (U_max ^ (2 * Y ^ 2)) ^ (Fintype.card (K →+* ℂ)) := by simp
      _ = (U_max ^ (2 * Y ^ 2)) ^ n := by rw [NumberField.Embeddings.card K ℂ]
      _ = U_max ^ (2 * n * Y ^ 2) := by
          rw [← pow_mul]
          congr 1; ring
  have h2_le_U : (2 : ℝ) ^ S.card ≤ U_max ^ (2 * n * Y ^ 2) :=
    (by exact_mod_cast h2_pow_le_norm : (2 : ℝ) ^ S.card ≤ (Ideal.absNorm I_Y : ℝ)).trans
      hnorm_IY_le
  have hlog_ineq := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) S.card) h2_le_U
  rw [Real.log_pow, Real.log_pow] at hlog_ineq
  have hcard_le :
      (S.card : ℝ) ≤ ((2 * (n : ℝ) * Real.log U_max) / Real.log 2) * (Y : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    have hcast_exp : ((2 * n * Y ^ 2 : ℕ) : ℝ) * Real.log U_max =
        (2 * (n : ℝ) * Real.log U_max) * (Y : ℝ) ^ 2 := by
      push_cast; ring
    linarith
  have hY2_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    nlinarith
  dsimp [C_GM]
  nlinarith

/-- **Sublinear Counting Bound `#E₁(x) = O_K(x^{7/8})` on Non-Stage-2 Degree-1 Primes**
(`Harper 2004`, pp. 61–62):
combining Gupta–Murty's `t = 1` bound for `f(𝔭) ≤ ⌊x^{1/4}⌋₊` with Wilson's degree-1 large sieve on
unit-balanced `B₁(x^2)` generators for `f(𝔭) > ⌊x^{1/4}⌋₊` bounds the number of degree-1 prime
ideals outside `stageTwoPrimes K` of norm `≤ x` by `C_E * x^{7/8}`. -/
private lemma card_not_stageTwo_degreeOne_le (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] [IsPrincipalIdealRing (𝓞 K)]
    {c X₀ : ℝ} (hc_pos : 0 < c) (_hX₀ : 2 ≤ X₀)
    (hdens : ∀ x : ℝ, X₀ ≤ x →
      (unitSurjectivePrimesUpTo K x).Finite ∧
        c * x / (Real.log x) ^ 2 ≤ ((unitSurjectivePrimesUpTo K x).ncard : ℝ)) :
    ∃ C_E : ℝ, 1 ≤ C_E ∧
      ∀ x : ℝ, max 16 (X₀ + 1) ≤ x →
      ∀ (P : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ 𝔭 ∈ P, (Ideal.absNorm 𝔭.asIdeal).Prime ∧
          𝔭 ∉ stageTwoPrimes K ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x) →
        (P.card : ℝ) ≤ C_E * x ^ (7 / 8 : ℝ) := by
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨C_bal, hC_bal, hbal⟩ := exists_unit_balanced_generator K
  obtain ⟨C_LS, hC_LS, hLS⟩ := wilson_degree_one_missing_classes_sum_le K
  obtain ⟨C_GM, hC_GM, hGM⟩ := card_primes_small_unitRange_le K
  let C_large : ℝ := (1024 * C_LS * ((3 * C_bal) ^ n + 1)) / c
  let C_E : ℝ := 1 + C_GM + C_large
  have hCE_ge1 : 1 ≤ C_E := by
    have hCl_nn : 0 ≤ C_large := by
      dsimp [C_large]
      exact div_nonneg
        (mul_nonneg (by linarith) (add_nonneg (pow_nonneg (by linarith) n) zero_le_one))
        hc_pos.le
    dsimp [C_E]
    linarith
  refine ⟨C_E, hCE_ge1, fun x hx P hP => ?_⟩
  have hx_ge16 : 16 ≤ x := (le_max_left 16 (X₀ + 1)).trans hx
  have hx_ge_X₀ : X₀ ≤ x := by linarith [(le_max_right 16 (X₀ + 1)).trans hx]
  have hx_pos : 0 < x := by linarith
  have hx2_ge_X₀ : X₀ ≤ x ^ 2 := by nlinarith
  -- Choose `Y = ⌊x^{1/4}⌋₊`
  have hx14_ge2 : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h16]
    exact Real.rpow_le_rpow (by norm_num) hx_ge16 (by norm_num)
  let Y : ℕ := Nat.floor (x ^ (1 / 4 : ℝ))
  have hY_ge1 : 1 ≤ Y := by
    have : 2 ≤ Y := Nat.le_floor hx14_ge2
    omega
  have hY_le : (Y : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
  have hx14_lt_Y1 : x ^ (1 / 4 : ℝ) < ((Y + 1 : ℕ) : ℝ) := by
    dsimp [Y]; push_cast
    exact Nat.lt_floor_add_one (x ^ (1 / 4 : ℝ))
  let P_small := P.filter fun 𝔭 => Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range ≤ Y
  let P_large := P.filter fun 𝔭 => ¬ (Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range ≤ Y)
  have hP_split : (P.card : ℝ) = (P_small.card : ℝ) + (P_large.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (fun 𝔭 => Nat.card (unitQuotientMap (𝓞 K) 𝔭.asIdeal).range ≤ Y) (s := P)).symm
  -- Bound `P_small` via Gupta–Murty
  have hsmall_le : (P_small.card : ℝ) ≤ C_GM * x ^ (7 / 8 : ℝ) := by
    have hgm := hGM Y hY_ge1 P_small (fun 𝔭 h𝔭 => (Finset.mem_filter.mp h𝔭).2)
    have hY2_le : (Y : ℝ) ^ 2 ≤ x ^ (7 / 8 : ℝ) := by
      calc
        (Y : ℝ) ^ 2
          ≤ (x ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Y) hY_le 2
        _ = x ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
            norm_num
        _ ≤ x ^ (7 / 8 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact hgm.trans (mul_le_mul_of_nonneg_left hY2_le (by linarith))
  -- Build unit-balanced generator set `A` for `unitSurjectivePrimesUpTo K (x ^ 2)`
  obtain ⟨hB1_fin, hB1_card⟩ := hdens (x ^ 2) hx2_ge_X₀
  let B1_fin : Finset (HeightOneSpectrum (𝓞 K)) := hB1_fin.toFinset
  have hgen_choice :
      ∀ 𝔭₁ : HeightOneSpectrum (𝓞 K),
        ∃ β₁ : 𝓞 K,
          𝔭₁.asIdeal = Ideal.span ({β₁} : Set (𝓞 K)) ∧
          ∀ i : Fin n,
            |((intBasisFin K).repr β₁ i : ℝ)| ≤
              C_bal * ((Ideal.absNorm 𝔭₁.asIdeal : ℝ) ^ (1 / (n : ℝ))) := by
    intro 𝔭₁
    let β₀ : 𝓞 K := Submodule.IsPrincipal.generator 𝔭₁.asIdeal
    have hspan₀ : Ideal.span ({β₀} : Set (𝓞 K)) = 𝔭₁.asIdeal :=
      Submodule.IsPrincipal.span_singleton_generator 𝔭₁.asIdeal
    have hβ₀_ne : β₀ ≠ 0 := by
      intro h0
      apply 𝔭₁.ne_bot
      rw [← hspan₀, h0]
      simp
    obtain ⟨u, hu⟩ := hbal β₀ hβ₀_ne
    refine ⟨(u : 𝓞 K) * β₀, hspan₀.symm.trans (span_singleton_unit_mul u β₀).symm, ?_⟩
    intro i
    simpa only [hspan₀] using hu i
  choose genFn hgenFn using hgen_choice
  have hgen_inj : Function.Injective genFn := by
    intro 𝔭₁ 𝔭₂ hEq
    apply HeightOneSpectrum.ext
    rw [(hgenFn 𝔭₁).1, (hgenFn 𝔭₂).1, hEq]
  let A : Finset (𝓞 K) := B1_fin.image genFn
  have hA_card : (A.card : ℝ) = ((unitSurjectivePrimesUpTo K (x ^ 2)).ncard : ℝ) := by
    dsimp [A, B1_fin]
    rw [Finset.card_image_of_injective _ hgen_inj, Set.ncard_eq_toFinset_card _ hB1_fin]
  have hA_stage1 : ∀ z ∈ A, z ∈ stageOneGenerators K := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨𝔭₁, h𝔭₁, rfl⟩
    have hmem : 𝔭₁ ∈ unitSurjectivePrimesUpTo K (x ^ 2) := hB1_fin.mem_toFinset.mp h𝔭₁
    exact Or.inr (Or.inr ⟨𝔭₁, hmem.1, (hgenFn 𝔭₁).1⟩)
  let N : ℕ := Nat.ceil (C_bal * x ^ (2 / (n : ℝ))) + 1
  have hN_ge1 : 1 ≤ N := by omega
  have hA_box : ∀ z ∈ A, ∀ i : Fin n, |((intBasisFin K).repr z i : ℝ)| ≤ (N : ℝ) := by
    intro z hz i
    rcases Finset.mem_image.mp hz with ⟨𝔭₁, h𝔭₁, rfl⟩
    have hmem : 𝔭₁ ∈ unitSurjectivePrimesUpTo K (x ^ 2) := hB1_fin.mem_toFinset.mp h𝔭₁
    have hnorm_le : (Ideal.absNorm 𝔭₁.asIdeal : ℝ) ≤ x ^ 2 := hmem.2
    have hrpow_le :
        (Ideal.absNorm 𝔭₁.asIdeal : ℝ) ^ (1 / (n : ℝ)) ≤ x ^ (2 / (n : ℝ)) := by
      calc
        (Ideal.absNorm 𝔭₁.asIdeal : ℝ) ^ (1 / (n : ℝ))
          ≤ (x ^ 2) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hnorm_le (by positivity)
        _ = x ^ (2 / (n : ℝ)) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
            congr 1; push_cast; ring
    calc
      |((intBasisFin K).repr (genFn 𝔭₁) i : ℝ)|
        ≤ C_bal * (Ideal.absNorm 𝔭₁.asIdeal : ℝ) ^ (1 / (n : ℝ)) := (hgenFn 𝔭₁).2 i
      _ ≤ C_bal * x ^ (2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by linarith)
      _ ≤ (Nat.ceil (C_bal * x ^ (2 / (n : ℝ))) : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
  -- Apply Wilson's degree-1 large sieve on `P_large`
  have hPlarge_deg1 :
      ∀ 𝔭 ∈ P_large, (Ideal.absNorm 𝔭.asIdeal).Prime ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x := by
    intro 𝔭 h𝔭
    have hinP := (Finset.mem_filter.mp h𝔭).1
    exact ⟨(hP 𝔭 hinP).1, (hP 𝔭 hinP).2.2⟩
  have hwilson := hLS N hN_ge1 x (by linarith) P_large hPlarge_deg1 A hA_box
  -- Upper bound `(N : ℝ) ^ n ≤ (3 * C_bal) ^ n * x ^ 2`
  have hNn_le : (N : ℝ) ^ n ≤ (3 * C_bal) ^ n * x ^ 2 := by
    have hx_rpow_ge1 : (1 : ℝ) ≤ x ^ (2 / (n : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hceil_lt :
        (Nat.ceil (C_bal * x ^ (2 / (n : ℝ))) : ℝ) < C_bal * x ^ (2 / (n : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by positivity))
    have hN_le : (N : ℝ) ≤ (3 * C_bal) * x ^ (2 / (n : ℝ)) := by
      dsimp [N]; push_cast
      have : (2 : ℝ) ≤ 2 * C_bal * x ^ (2 / (n : ℝ)) := by nlinarith
      linarith
    have hxr_pow : (x ^ (2 / (n : ℝ))) ^ n = x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      have : (2 / (n : ℝ)) * (n : ℝ) = 2 := by field_simp [hnR_pos.ne']
      rw [this]; norm_num
    calc
      (N : ℝ) ^ n
        ≤ ((3 * C_bal) * x ^ (2 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le n
      _ = (3 * C_bal) ^ n * (x ^ (2 / (n : ℝ))) ^ n := mul_pow _ _ _
      _ = (3 * C_bal) ^ n * x ^ 2 := by rw [hxr_pow]
  -- Lower bound each `𝔭 ∈ P_large` summand by `x ^ (1 / 4) / x`
  have hsum_large_ge :
      (P_large.card : ℝ) * (x ^ (1 / 4 : ℝ) / x) ≤
        ∑ 𝔭 ∈ P_large,
          ((Ideal.absNorm 𝔭.asIdeal -
            (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) /
          (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
    have hconst :
        (P_large.card : ℝ) * (x ^ (1 / 4 : ℝ) / x) =
          ∑ _𝔭 ∈ P_large, (x ^ (1 / 4 : ℝ) / x) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun 𝔭 h𝔭 => ?_
    obtain ⟨hinP, hgtY⟩ := Finset.mem_filter.mp h𝔭
    have hnot2 : 𝔭 ∉ stageTwoPrimes K := (hP 𝔭 hinP).2.1
    have hnorm_le : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x := (hP 𝔭 hinP).2.2
    have hnorm_pos : (0 : ℝ) < (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (hP 𝔭 hinP).1.pos
    have hmiss_nat := missing_classes_ge_unitRange_of_not_stageTwo hnot2 A hA_stage1
    have hY1_le : Y + 1 ≤ Ideal.absNorm 𝔭.asIdeal - (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card :=
      (Nat.lt_of_not_le hgtY).trans_le hmiss_nat
    have hx14_le_miss :
        x ^ (1 / 4 : ℝ) ≤
          ((Ideal.absNorm 𝔭.asIdeal - (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) :=
      hx14_lt_Y1.le.trans (by exact_mod_cast hY1_le)
    calc
      x ^ (1 / 4 : ℝ) / x
        ≤ x ^ (1 / 4 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) hnorm_pos hnorm_le
      _ ≤ ((Ideal.absNorm 𝔭.asIdeal -
            (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) /
            (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
          div_le_div_of_nonneg_right hx14_le_miss hnorm_pos.le
  -- Lower bound `(A.card : ℝ) ≥ (c / 4) * x ^ 2 / (Real.log x) ^ 2`
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_x2 : Real.log (x ^ 2) = 2 * Real.log x := by
    simp
  have hA_card_ge : (c / 4) * x ^ 2 / (Real.log x) ^ 2 ≤ (A.card : ℝ) := by
    rw [hA_card]
    refine (le_of_eq ?_).trans hB1_card
    rw [hlog_x2]
    have hlog_ne : Real.log x ≠ 0 := hlogx_pos.ne'
    field_simp [hlog_ne]
    ring
  -- Bound `(Real.log x) ^ 2 ≤ 256 * x ^ (1 / 8)`
  have hlog_sq_le : (Real.log x) ^ 2 ≤ 256 * x ^ (1 / 8 : ℝ) := by
    have hr_pos : 0 < x ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have h1 : Real.log (x ^ (1 / 16 : ℝ)) ≤ x ^ (1 / 16 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hr_pos]
    rw [Real.log_rpow hx_pos] at h1
    have hlog_le : Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by linarith
    calc
      (Real.log x) ^ 2
        ≤ (16 * x ^ (1 / 16 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlogx_pos.le hlog_le 2
      _ = 256 * (x ^ (1 / 16 : ℝ)) ^ 2 := by ring
      _ = 256 * x ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast (x ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]
          norm_num
  -- Solve for `(P_large.card : ℝ)`
  have hlarge_le : (P_large.card : ℝ) ≤ C_large * x ^ (7 / 8 : ℝ) := by
    have hlhs_chain :
        ((c / 4) * x ^ 2 / (Real.log x) ^ 2) * ((P_large.card : ℝ) * (x ^ (1 / 4 : ℝ) / x)) ≤
          C_LS * ((3 * C_bal) ^ n + 1) * x ^ 2 := by
      have h1 :
          ((c / 4) * x ^ 2 / (Real.log x) ^ 2) * ((P_large.card : ℝ) * (x ^ (1 / 4 : ℝ) / x)) ≤
            (A.card : ℝ) *
              (∑ 𝔭 ∈ P_large,
                ((Ideal.absNorm 𝔭.asIdeal -
                  (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) /
                (Ideal.absNorm 𝔭.asIdeal : ℝ)) :=
        mul_le_mul hA_card_ge hsum_large_ge
          (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          (Nat.cast_nonneg _)
      have h2 :
          C_LS * ((N : ℝ) ^ n + x ^ 2) ≤ C_LS * ((3 * C_bal) ^ n + 1) * x ^ 2 := by
        have : (N : ℝ) ^ n + x ^ 2 ≤ ((3 * C_bal) ^ n + 1) * x ^ 2 := by linarith [hNn_le]
        calc
          C_LS * ((N : ℝ) ^ n + x ^ 2)
            ≤ C_LS * (((3 * C_bal) ^ n + 1) * x ^ 2) :=
              mul_le_mul_of_nonneg_left this (by linarith)
          _ = C_LS * ((3 * C_bal) ^ n + 1) * x ^ 2 := by ring
      exact (h1.trans hwilson).trans h2
    have hlog2_pos : 0 < (Real.log x) ^ 2 := sq_pos_of_pos hlogx_pos
    have hx14_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hclear :
        c * x ^ 2 * (P_large.card : ℝ) * x ^ (1 / 4 : ℝ) ≤
          4 * C_LS * ((3 * C_bal) ^ n + 1) * x ^ 2 * x * (Real.log x) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hlhs_chain
        (show 0 ≤ 4 * x * (Real.log x) ^ 2 by positivity)
      have hlhs_simp :
          (((c / 4) * x ^ 2 / (Real.log x) ^ 2) * ((P_large.card : ℝ) * (x ^ (1 / 4 : ℝ) / x))) *
              (4 * x * (Real.log x) ^ 2) =
            c * x ^ 2 * (P_large.card : ℝ) * x ^ (1 / 4 : ℝ) := by
        field_simp [hx_pos.ne', hlog2_pos.ne']
      rw [hlhs_simp] at hmul
      linarith
    have hcancel_x2 :
        c * (P_large.card : ℝ) * x ^ (1 / 4 : ℝ) ≤
          4 * C_LS * ((3 * C_bal) ^ n + 1) * x * (Real.log x) ^ 2 := by
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      have h1 : x ^ 2 * (c * (P_large.card : ℝ) * x ^ (1 / 4 : ℝ)) ≤
          x ^ 2 * (4 * C_LS * ((3 * C_bal) ^ n + 1) * x * (Real.log x) ^ 2) := by
        linarith [hclear]
      exact le_of_mul_le_mul_left h1 hx2_pos
    have hsub_log :
        c * (P_large.card : ℝ) * x ^ (1 / 4 : ℝ) ≤
          1024 * C_LS * ((3 * C_bal) ^ n + 1) * (x * x ^ (1 / 8 : ℝ)) := by
      have hcoeff_nn : 0 ≤ 4 * C_LS * ((3 * C_bal) ^ n + 1) * x :=
        mul_nonneg (mul_nonneg (by linarith) (add_nonneg (pow_nonneg (by linarith) n) zero_le_one))
          hx_pos.le
      calc
        c * (P_large.card : ℝ) * x ^ (1 / 4 : ℝ)
          ≤ (4 * C_LS * ((3 * C_bal) ^ n + 1) * x) * (Real.log x) ^ 2 := by
            linarith [hcancel_x2]
        _ ≤ (4 * C_LS * ((3 * C_bal) ^ n + 1) * x) * (256 * x ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sq_le hcoeff_nn
        _ = 1024 * C_LS * ((3 * C_bal) ^ n + 1) * (x * x ^ (1 / 8 : ℝ)) := by ring
    have hrpow_id : x * x ^ (1 / 8 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (7 / 8 : ℝ) := by
      calc
        x * x ^ (1 / 8 : ℝ)
          = x ^ (1 : ℝ) * x ^ (1 / 8 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) + (1 / 8 : ℝ)) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ ((1 / 4 : ℝ) + (7 / 8 : ℝ)) := by norm_num
        _ = x ^ (1 / 4 : ℝ) * x ^ (7 / 8 : ℝ) := Real.rpow_add hx_pos _ _
    rw [hrpow_id] at hsub_log
    have hcancel_x14 :
        c * (P_large.card : ℝ) ≤ 1024 * C_LS * ((3 * C_bal) ^ n + 1) * x ^ (7 / 8 : ℝ) := by
      have h1 : x ^ (1 / 4 : ℝ) * (c * (P_large.card : ℝ)) ≤
          x ^ (1 / 4 : ℝ) * (1024 * C_LS * ((3 * C_bal) ^ n + 1) * x ^ (7 / 8 : ℝ)) := by
        linarith [hsub_log]
      exact le_of_mul_le_mul_left h1 hx14_pos
    dsimp [C_large]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith [hcancel_x14]
  have hx78_nn : 0 ≤ x ^ (7 / 8 : ℝ) := Real.rpow_nonneg hx_pos.le _
  rw [hP_split]
  dsimp [C_E]
  nlinarith [hsmall_le, hlarge_le, hx78_nn]

/-- **Dyadic Summability of `(N𝔭)^{-1}` Over Non-Stage-2 Degree-1 Prime Ideals**
(`Harper 2004`, p. 62):
under the `c * x / (Real.log x)^2` unit-surjective prime density hypothesis, the series
`∑_{v ∈ FinPlace K, (N v).Prime ∧ v ∉ B₂} (N v)^{-1}` converges. -/
private lemma summable_not_stageTwo_degreeOne (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] [IsPrincipalIdealRing (𝓞 K)]
    {c X₀ : ℝ} (hc_pos : 0 < c) (hX₀ : 2 ≤ X₀)
    (hdens : ∀ x : ℝ, X₀ ≤ x →
      (unitSurjectivePrimesUpTo K x).Finite ∧
        c * x / (Real.log x) ^ 2 ≤ ((unitSurjectivePrimesUpTo K x).ncard : ℝ)) :
    Summable (fun v : TruthMines.Core.NumberTheory.Arith.FinPlace K =>
      (if (Ideal.absNorm v.asIdeal).Prime ∧ (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K
        then (1 : ℝ) else 0) *
        TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v) := by
  obtain ⟨C_E, hCE_ge1, hCE⟩ := card_not_stageTwo_degreeOne_le K hc_pos hX₀ hdens
  let X₁ : ℝ := max 16 (X₀ + 1)
  have hX₁_ge16 : 16 ≤ X₁ := le_max_left _ _
  have hX₁_pos : 0 < X₁ := by linarith
  have hw2_sum :
      Summable (TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight (K := K) 2) :=
    TruthMines.Core.NumberTheory.Arith.PrimeDensity.summable_weight (by norm_num : (1 : ℝ) < 2)
  let q : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let M_small : ℝ := X₁ * ∑' v : TruthMines.Core.NumberTheory.Arith.FinPlace K,
    TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 2 v
  let M_large : ℝ := (2 * C_E) / (1 - q)
  let f : TruthMines.Core.NumberTheory.Arith.FinPlace K → ℝ := fun v =>
    (if (Ideal.absNorm v.asIdeal).Prime ∧ (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K
      then (1 : ℝ) else 0) *
      TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v
  have hf_nn : ∀ v, 0 ≤ f v := fun v => by
    dsimp [f]
    refine mul_nonneg (by split_ifs <;> norm_num) ?_
    exact (TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight_pos 1 v).le
  refine summable_of_sum_le hf_nn (c := M_small + M_large) (fun F => ?_)
  let F_E := F.filter fun v : TruthMines.Core.NumberTheory.Arith.FinPlace K =>
    (Ideal.absNorm v.asIdeal).Prime ∧ (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K
  have hF_eq :
      ∑ v ∈ F, f v =
        ∑ v ∈ F_E, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v := by
    dsimp [F_E, f]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hF_eq]
  let F_small := F_E.filter fun v => (Ideal.absNorm v.asIdeal : ℝ) ≤ X₁
  let F_large := F_E.filter fun v => ¬ ((Ideal.absNorm v.asIdeal : ℝ) ≤ X₁)
  have hsplit :
      (∑ v ∈ F_E, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v) =
        (∑ v ∈ F_small, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v) +
          (∑ v ∈ F_large, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v) :=
    (Finset.sum_filter_add_sum_filter_not F_E
      (fun v => (Ideal.absNorm v.asIdeal : ℝ) ≤ X₁) _).symm
  rw [hsplit]
  -- Bound `F_small` via `weight 1 v ≤ X₁ * weight 2 v`
  have hsmall_le :
      (∑ v ∈ F_small, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v) ≤ M_small := by
    have hpt :
        ∀ v ∈ F_small,
          TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v ≤
            X₁ * TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 2 v := by
      intro v hv
      have hle : (Ideal.absNorm v.asIdeal : ℝ) ≤ X₁ := (Finset.mem_filter.mp hv).2
      have hNv_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
        Nat.cast_pos.mpr (lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm v))
      dsimp [TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight]
      have hid :
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 : ℝ)) =
            (Ideal.absNorm v.asIdeal : ℝ) * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
        calc
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 : ℝ))
            = (Ideal.absNorm v.asIdeal : ℝ) ^ ((1 : ℝ) + (-(2 : ℝ))) := by norm_num
          _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) *
                (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := Real.rpow_add hNv_pos _ _
          _ = (Ideal.absNorm v.asIdeal : ℝ) *
                (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by rw [Real.rpow_one]
      rw [hid]
      exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hNv_pos.le _)
    calc
      (∑ v ∈ F_small, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v)
        ≤ ∑ v ∈ F_small, X₁ * TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 2 v :=
          Finset.sum_le_sum hpt
      _ = X₁ * ∑ v ∈ F_small, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 2 v := by
          rw [← Finset.mul_sum]
      _ ≤ M_small := by
          dsimp [M_small]
          refine mul_le_mul_of_nonneg_left ?_ hX₁_pos.le
          exact hw2_sum.sum_le_tsum F_small fun v _ =>
            (TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight_pos 2 v).le
  -- Bound `F_large` by partitioning along `idx v = Nat.log 2 (Ideal.absNorm v.asIdeal - 1)`
  let idx : TruthMines.Core.NumberTheory.Arith.FinPlace K → ℕ :=
    fun v => Nat.log 2 (Ideal.absNorm v.asIdeal - 1)
  have hidx_bounds :
      ∀ v : TruthMines.Core.NumberTheory.Arith.FinPlace K,
        (2 : ℝ) ^ (idx v) < (Ideal.absNorm v.asIdeal : ℝ) ∧
          (Ideal.absNorm v.asIdeal : ℝ) ≤ (2 : ℝ) ^ (idx v + 1) := by
    intro v
    have hNv_ge2 : 2 ≤ Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm v
    have hm_ne : Ideal.absNorm v.asIdeal - 1 ≠ 0 := by omega
    have hlo : 2 ^ (idx v) ≤ Ideal.absNorm v.asIdeal - 1 := Nat.pow_log_le_self 2 hm_ne
    have hhi : Ideal.absNorm v.asIdeal - 1 < 2 ^ (idx v + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hlo' : 2 ^ (idx v) < Ideal.absNorm v.asIdeal := by omega
    have hhi' : Ideal.absNorm v.asIdeal ≤ 2 ^ (idx v + 1) := by omega
    exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
  let K_max : ℕ := F_large.sup idx + 1
  have hmaps : ∀ v ∈ F_large, idx v ∈ Finset.range K_max := by
    intro v hv
    rw [Finset.mem_range]
    have : idx v ≤ F_large.sup idx := Finset.le_sup hv
    dsimp [K_max]; omega
  have hlarge_le :
      (∑ v ∈ F_large, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v) ≤ M_large := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell_le :
        ∀ k ∈ Finset.range K_max,
          (∑ v ∈ F_large.filter (fun v => idx v = k),
            TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v) ≤
            (2 * C_E) * q ^ k := by
      intro k _
      let Pk := F_large.filter (fun v => idx v = k)
      by_cases hPk : Pk.Nonempty
      · obtain ⟨v₀, hv₀⟩ := hPk
        have hv₀_large : v₀ ∈ F_large := (Finset.mem_filter.mp hv₀).1
        have hgt_X₁ : X₁ < (Ideal.absNorm v₀.asIdeal : ℝ) :=
          lt_of_not_ge (Finset.mem_filter.mp hv₀_large).2
        have hk_eq : idx v₀ = k := (Finset.mem_filter.mp hv₀).2
        have hx_k_ge : X₁ ≤ (2 : ℝ) ^ (k + 1) := by
          have := (hidx_bounds v₀).2
          rw [hk_eq] at this
          linarith
        have hPk_prop :
            ∀ 𝔭 ∈ Pk, (Ideal.absNorm 𝔭.asIdeal).Prime ∧
              (𝔭 : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K ∧
              (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          intro 𝔭 h𝔭
          obtain ⟨hfl, hik⟩ := Finset.mem_filter.mp h𝔭
          have hfE : 𝔭 ∈ F_E := (Finset.mem_filter.mp hfl).1
          obtain ⟨hpr, hnot2⟩ := (Finset.mem_filter.mp hfE).2
          have hhi := (hidx_bounds 𝔭).2
          rw [hik] at hhi
          exact ⟨hpr, hnot2, hhi⟩
        have hcard_Pk : (Pk.card : ℝ) ≤ C_E * ((2 : ℝ) ^ (k + 1)) ^ (7 / 8 : ℝ) :=
          hCE ((2 : ℝ) ^ (k + 1)) hx_k_ge Pk hPk_prop
        have hwt_le :
            ∀ v ∈ Pk,
              TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v ≤ ((2 : ℝ) ^ k)⁻¹ := by
          intro v hv
          have hik : idx v = k := (Finset.mem_filter.mp hv).2
          have hlo : (2 : ℝ) ^ k < (Ideal.absNorm v.asIdeal : ℝ) := by
            have := (hidx_bounds v).1
            rwa [hik] at this
          dsimp [TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight]
          rw [Real.rpow_neg_one]
          exact inv_anti₀ (pow_pos (by norm_num) k) hlo.le
        have hpow_alg :
            ((2 : ℝ) ^ (k + 1)) ^ (7 / 8 : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ 2 * q ^ k := by
          have h1 :
              ((2 : ℝ) ^ (k + 1)) ^ (7 / 8 : ℝ) =
                (2 : ℝ) ^ (7 / 8 : ℝ) * ((2 : ℝ) ^ (7 / 8 : ℝ)) ^ k := by
            rw [pow_succ', Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) k),
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          have h2 :
              ((2 : ℝ) ^ (7 / 8 : ℝ)) ^ k * ((2 : ℝ) ^ k)⁻¹ = q ^ k := by
            rw [← inv_pow, ← mul_pow]
            congr 1
            dsimp [q]
            rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            norm_num
          have h3 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
            conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          calc
            ((2 : ℝ) ^ (k + 1)) ^ (7 / 8 : ℝ) * ((2 : ℝ) ^ k)⁻¹
              = (2 : ℝ) ^ (7 / 8 : ℝ) * (((2 : ℝ) ^ (7 / 8 : ℝ)) ^ k * ((2 : ℝ) ^ k)⁻¹) := by
                rw [h1]; ring
            _ = (2 : ℝ) ^ (7 / 8 : ℝ) * q ^ k := by rw [h2]
            _ ≤ 2 * q ^ k := mul_le_mul_of_nonneg_right h3 (pow_nonneg hq_pos.le k)
        calc
          (∑ v ∈ Pk, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v)
            ≤ ∑ _v ∈ Pk, ((2 : ℝ) ^ k)⁻¹ := Finset.sum_le_sum hwt_le
          _ = (Pk.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_E * ((2 : ℝ) ^ (k + 1)) ^ (7 / 8 : ℝ)) * ((2 : ℝ) ^ k)⁻¹ :=
              mul_le_mul_of_nonneg_right hcard_Pk (inv_nonneg.mpr (pow_nonneg (by norm_num) k))
          _ = C_E * (((2 : ℝ) ^ (k + 1)) ^ (7 / 8 : ℝ) * ((2 : ℝ) ^ k)⁻¹) := by ring
          _ ≤ C_E * (2 * q ^ k) := mul_le_mul_of_nonneg_left hpow_alg (by linarith)
          _ = (2 * C_E) * q ^ k := by ring
      · have hPk_empty : Pk = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPk
        change (∑ v ∈ Pk, TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v) ≤ _
        rw [hPk_empty, Finset.sum_empty]
        exact mul_nonneg (by linarith) (pow_nonneg hq_pos.le k)
    calc
      (∑ k ∈ Finset.range K_max,
          ∑ v ∈ F_large.filter (fun v => idx v = k),
            TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v)
        ≤ ∑ k ∈ Finset.range K_max, (2 * C_E) * q ^ k := Finset.sum_le_sum hshell_le
      _ = (2 * C_E) * ∑ k ∈ Finset.range K_max, q ^ k := by rw [← Finset.mul_sum]
      _ ≤ M_large := by
          dsimp [M_large]
          have hgeom : ∑ k ∈ Finset.range K_max, q ^ k ≤ 1 / (1 - q) := by
            have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
            rw [geom_sum_eq hq_lt1.ne]
            have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
            have hrew : (q ^ K_max - 1) / (q - 1) = (1 - q ^ K_max) / (1 - q) := by
              field_simp [hne, h1mq_pos.ne']
              ring
            rw [hrew]
            exact div_le_div_of_nonneg_right
              (sub_le_self 1 (pow_nonneg hq_pos.le K_max)) h1mq_pos.le
          have : (2 * C_E) * (1 / (1 - q)) = (2 * C_E) / (1 - q) := mul_one_div _ _
          rw [← this]
          exact mul_le_mul_of_nonneg_left hgeom (by linarith)
  linarith [hsmall_le, hlarge_le]

/-! ## Section 3: Dirichlet Ray-Class Principal Generator Congruence via Adelic Orthogonality -/

/-- Local ray-congruence open subgroup `{u ∈ w.subgroup | ((u : Completion) - 1) * b_w⁻¹ ∈ w.subring}`
at a finite place `w : FinPlace K` for a nonzero modulus `bK ∈ K`. -/
private def localRaySubgroup {K : Type*} [Field K] [NumberField K]
    (w : TruthMines.Core.NumberTheory.Arith.FinPlace K) (bK : K) :
    Subgroup (TruthMines.Core.NumberTheory.Arith.Place.fin w).Completionˣ :=
  let pw := TruthMines.Core.NumberTheory.Arith.Place.fin w
  let bw : pw.Completion := algebraMap K pw.Completion bK
  { carrier := {u : pw.Completionˣ | u ∈ pw.subgroup ∧ ((u : pw.Completion) - 1) * bw⁻¹ ∈ pw.subring}
    one_mem' := ⟨pw.subgroup.one_mem, by simp [pw.subring.zero_mem]⟩
    mul_mem' := by
      rintro u₁ u₂ ⟨hu₁_sub, hu₁_cong⟩ ⟨hu₂_sub, hu₂_cong⟩
      refine ⟨pw.subgroup.mul_mem hu₁_sub hu₂_sub, ?_⟩
      have hu₂_int : (u₂ : pw.Completion) ∈ pw.subring :=
        (pw.mem_subgroup_subring u₂).mp hu₂_sub |>.1
      have hident :
          (((u₁ * u₂ : pw.Completionˣ) : pw.Completion) - 1) * bw⁻¹ =
            (((u₁ : pw.Completion) - 1) * bw⁻¹) * (u₂ : pw.Completion) +
              (((u₂ : pw.Completion) - 1) * bw⁻¹) := by
        push_cast; ring
      rw [hident]
      exact pw.subring.add_mem (pw.subring.mul_mem hu₁_cong hu₂_int) hu₂_cong
    inv_mem' := by
      rintro u ⟨hu_sub, hu_cong⟩
      refine ⟨pw.subgroup.inv_mem hu_sub, ?_⟩
      have hu_inv_int : ((u⁻¹ : pw.Completionˣ) : pw.Completion) ∈ pw.subring :=
        (pw.mem_subgroup_subring u).mp hu_sub |>.2
      have hmul_inv : (u : pw.Completion) * ((u⁻¹ : pw.Completionˣ) : pw.Completion) = 1 := by
        exact_mod_cast u.mul_inv
      have hident :
          (((u⁻¹ : pw.Completionˣ) : pw.Completion) - 1) * bw⁻¹ =
            - ((((u : pw.Completion) - 1) * bw⁻¹) * ((u⁻¹ : pw.Completionˣ) : pw.Completion)) := by
        calc
          (((u⁻¹ : pw.Completionˣ) : pw.Completion) - 1) * bw⁻¹
            = (((u⁻¹ : pw.Completionˣ) : pw.Completion) -
                (u : pw.Completion) * ((u⁻¹ : pw.Completionˣ) : pw.Completion)) * bw⁻¹ := by
              rw [hmul_inv]
          _ = - ((((u : pw.Completion) - 1) * bw⁻¹) *
                ((u⁻¹ : pw.Completionˣ) : pw.Completion)) := by ring
      rw [hident]
      exact pw.subring.neg_mem (pw.subring.mul_mem hu_cong hu_inv_int) }

private lemma isOpen_localRaySubgroup {K : Type*} [Field K] [NumberField K]
    (w : TruthMines.Core.NumberTheory.Arith.FinPlace K) (bK : K) :
    IsOpen (localRaySubgroup w bK :
      Set (TruthMines.Core.NumberTheory.Arith.Place.fin w).Completionˣ) := by
  let pw := TruthMines.Core.NumberTheory.Arith.Place.fin w
  let bw : pw.Completion := algebraMap K pw.Completion bK
  have hcont : Continuous (fun u : pw.Completionˣ => ((u : pw.Completion) - 1) * bw⁻¹) :=
    (Units.continuous_val.sub continuous_const).mul continuous_const
  exact pw.isOpen_subgroup.inter (pw.isOpen_subring.preimage hcont)

/-- Core case (`α ≠ 0` and `¬ IsUnit β`) of the Dirichlet Ray-Class Principal Generator Congruence
Theorem with `𝔭 ∈ stageTwoPrimes K`. -/
private lemma exists_stageTwo_prime_generator_congr_aux (K : Type*) [Field K] [NumberField K]
    (hsum : Summable (fun v : TruthMines.Core.NumberTheory.Arith.FinPlace K =>
      (if (Ideal.absNorm v.asIdeal).Prime ∧ (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K
        then (1 : ℝ) else 0) *
        TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v))
    {α β : 𝓞 K} (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0) (hcop : IsCoprime α β) :
    ∃ (𝔭 : HeightOneSpectrum (𝓞 K)) (π : 𝓞 K),
      𝔭 ∈ stageTwoPrimes K ∧
      𝔭.asIdeal = Ideal.span ({π} : Set (𝓞 K)) ∧
      β ∣ (α - π) := by
  open TruthMines.Core.NumberTheory.Arith in
  let _ : Thesis.LTheory := Thesis.assemblyStepLTheory
  have hαK_ne : (α : K) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).mpr hα_ne
  have hβK_ne : (β : K) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).mpr hβ_ne
  let a₀ : Kˣ := Units.mk0 (α : K) hαK_ne
  let S_fin : Set (FinPlace K) := {w : FinPlace K | w.abv (β : K) < 1}
  have hS_fin : S_fin.Finite := by
    have hev : {w : FinPlace K | w.abv (β : K) ≠ 1}.Finite :=
      Filter.eventually_cofinite.mp (Place.eventually_iff_fin.mp (Place.eventually_one hβK_ne))
    exact hev.subset fun w (hw : w.abv (β : K) < 1) => hw.ne
  let S : Set (Place K) := Place.fin '' S_fin
  have hS : S.Finite := hS_fin.image Place.fin
  have hfin_mem_S : ∀ w : FinPlace K, Place.fin w ∈ S ↔ w ∈ S_fin := by
    intro w
    constructor
    · rintro ⟨w', hw', heq⟩
      exact Place.fin.inj heq ▸ hw'
    · intro hw
      exact ⟨w, hw, rfl⟩
  have hα_abv_on_S : ∀ w ∈ S_fin, w.abv (α : K) = 1 := by
    intro w hw
    rw [w.abv_eq_one_iff α]
    intro hα_mem
    have hβ_mem : β ∈ w.asIdeal := by
      by_contra hβ_not
      have habv1 : w.abv (β : K) = 1 := (w.abv_eq_one_iff β).mpr hβ_not
      exact ( show w.abv (β : K) < 1 from hw ).ne habv1
    rcases hcop with ⟨x, y, hxy⟩
    have h1_mem : (1 : 𝓞 K) ∈ w.asIdeal := by
      rw [← hxy]
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left x hα_mem) (w.asIdeal.mul_mem_left y hβ_mem)
    exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have hdiag_a₀_sub : ∀ w ∈ S_fin, Idele.diag a₀ (.fin w) ∈ (Place.fin w).subgroup := by
    intro w hw
    rw [Place.mem_subgroup_fin, Idele.diag_apply_val, Place.norm_algebraMap]
    exact hα_abv_on_S w hw
  -- Construct the open ray-congruence subgroup `U = Idele.box V ⊔ Idele.diag.range`
  let V : ∀ p : Place K, Subgroup p.Completionˣ := fun p =>
    match p with
    | .inf _ => ⊤
    | .fin w => if w ∈ S_fin then localRaySubgroup w (β : K) else (Place.fin w).subgroup
  have hV_le_sub : ∀ w : FinPlace K, V (.fin w) ≤ (Place.fin w).subgroup := by
    intro w
    dsimp [V]
    split_ifs with hw
    · exact fun _ hu => hu.1
    · exact le_rfl
  have hbox_open : IsOpen (Idele.box V : Set (Idele K)) := by
    refine Idele.isOpen_box (fun p => ?_) ?_
    · cases p with
      | inf _ => exact isOpen_univ
      | fin w =>
        dsimp [V]
        split_ifs
        · exact isOpen_localRaySubgroup w (β : K)
        · exact (Place.fin w).isOpen_subgroup
    · rw [Place.eventually_iff_fin]
      filter_upwards [show S_finᶜ ∈ cofinite by simpa using hS_fin] with w hw
      dsimp [V]
      rw [ite_eq_right (show w ∉ S_fin from hw)]
  let U : Subgroup (Idele K) := Idele.box V ⊔ Idele.diag.range
  have hU_open : IsOpen (U : Set (Idele K)) := Subgroup.isOpen_mono le_sup_left hbox_open
  have hd : Idele.diag.range ≤ U := le_sup_right
  have _ : U.FiniteIndex := Idele.finiteIndex hU_open hd
  let x₀ : Idele K := Idele.packs S hS (fun p => (Idele.diag a₀ p.val)⁻¹)
  have hx₀_level : x₀ ∈ Idele.level ∅ := by
    rw [Idele.mem_level]
    intro p _
    cases p with
    | inf w => simp
    | fin w =>
      by_cases hw : Place.fin w ∈ S
      · have hw_fin : w ∈ S_fin := (hfin_mem_S w).mp hw
        dsimp [x₀]
        rw [Idele.packs_of_mem hS _ hw]
        exact (Place.fin w).subgroup.inv_mem (hdiag_a₀_sub w hw_fin)
      · dsimp [x₀]
        rw [Idele.packs_of_notMem hS _ hw]
        exact (Place.fin w).subgroup.one_mem
  let A_ann := CFT.Hecke.ann U
  have hcard_A : Nat.card A_ann = U.index := CFT.Hecke.card_ann hU_open hd
  have hcard_pos : 0 < Nat.card A_ann := by
    rw [hcard_A]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have _ : Finite A_ann := Nat.finite_of_card_ne_zero hcard_pos.ne'
  let t_char : A_ann →* TruthMines.Core.NumberTheory.Transcendence.qbar :=
    (CFT.Hecke.eval x₀).comp A_ann.subtype
  have horth := (PrimeDensity.orthogonality A_ann.subtype A_ann.subtype_injective t_char).degreeOne
    (fun w => by split_ifs <;> simp)
  let f₁ : FinPlace K → ℂ := fun v =>
    if v.deg = 1 then
      (if ∀ a : A_ann, A_ann.subtype a (PrimeDensity.varpi v) = t_char a then 1 else 0)
    else 0
  change PrimeDensity.HasMean f₁ ((Nat.card A_ann : ℂ)⁻¹) at horth
  let bad : Set (FinPlace K) :=
    S_fin ∪ {v : FinPlace K | (Ideal.absNorm v.asIdeal).Prime ∧
      (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K}
  let g₁ : FinPlace K → ℂ := fun v => if v ∉ bad then f₁ v else 0
  have hsub_sum : Summable (fun v : FinPlace K => (g₁ v - f₁ v) * PrimeDensity.weight 1 v) := by
    have hS_sum :
        Summable (fun v : FinPlace K =>
          (if v ∈ S_fin then (1 : ℝ) else 0) * PrimeDensity.weight 1 v) := by
      refine summable_of_ne_finset_zero (s := hS_fin.toFinset) fun v hv => ?_
      have hv_not : v ∉ S_fin := fun h => hv (hS_fin.mem_toFinset.mpr h)
      simp [hv_not]
    refine (hS_sum.add hsum).of_norm_bounded fun v => ?_
    have hw_nn : 0 ≤ PrimeDensity.weight 1 v := (PrimeDensity.weight_pos 1 v).le
    have hf₁_norm : ‖f₁ v‖ ≤ 1 := by
      change ‖if v.deg = 1 then
        (if ∀ a : A_ann, A_ann.subtype a (PrimeDensity.varpi v) = t_char a then (1 : ℂ) else 0)
        else 0‖ ≤ 1
      by_cases h1 : v.deg = 1
      · rw [ite_eq_left h1]
        by_cases h2 : ∀ a : A_ann, A_ann.subtype a (PrimeDensity.varpi v) = t_char a
        · rw [ite_eq_left h2]; simp
        · rw [ite_eq_right h2]; simp
      · rw [ite_eq_right h1]; simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hw_nn
    by_cases hv : v ∈ bad
    · have hg0 : g₁ v = 0 := ite_eq_right (not_not.mpr hv)
      rw [hg0, zero_sub, norm_neg]
      rcases hv with hvS | hvE
      · have h1 : (if v ∈ S_fin then (1 : ℝ) else 0) = 1 := ite_eq_left hvS
        have h2 : 0 ≤ (if (Ideal.absNorm v.asIdeal).Prime ∧
            (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
      · have h1 : 0 ≤ (if v ∈ S_fin then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h2 : (if (Ideal.absNorm v.asIdeal).Prime ∧
            (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K then (1 : ℝ) else 0) = 1 :=
          ite_eq_left hvE
        linarith
    · have hgeq : g₁ v = f₁ v := ite_eq_left hv
      rw [hgeq, sub_self, norm_zero]
      have h1 : 0 ≤ (if v ∈ S_fin then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h2 : 0 ≤ (if (Ideal.absNorm v.asIdeal).Prime ∧
          (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      linarith
  have hmean_g := horth.of_sub hsub_sum
  have hmean_ne : ((Nat.card A_ann : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne')
  have hfreq := hmean_g.frequently hmean_ne
  obtain ⟨v, hv_ne⟩ := hfreq.exists
  have hv_not_bad : v ∉ bad := by
    by_contra hbad
    have : g₁ v = 0 := ite_eq_right (not_not.mpr hbad)
    exact hv_ne this
  rw [show g₁ v = f₁ v from ite_eq_left hv_not_bad] at hv_ne
  have hv_deg1 : v.deg = 1 := by
    by_contra hnd
    have : f₁ v = 0 := ite_eq_right hnd
    exact hv_ne this
  have hv_char : ∀ a : A_ann, A_ann.subtype a (PrimeDensity.varpi v) = t_char a := by
    by_contra hnc
    have : f₁ v = 0 := by
      change (if v.deg = 1 then
        (if ∀ a : A_ann, A_ann.subtype a (PrimeDensity.varpi v) = t_char a then (1 : ℂ) else 0)
        else 0) = 0
      rw [ite_eq_left hv_deg1, ite_eq_right hnc]
    exact hv_ne this
  have hv_not_S : v ∉ S_fin := fun h => hv_not_bad (Or.inl h)
  have hv_prime_norm : (Ideal.absNorm v.asIdeal).Prime := by
    have hf1 : v.f = 1 := by
      have hmul : v.e * v.f = 1 := hv_deg1
      exact Nat.eq_one_of_mul_eq_one_left hmul
    rw [v.absNorm_eq, hf1, pow_one]
    exact v.resPrime.property
  have hv_stage2 : (v : HeightOneSpectrum (𝓞 K)) ∈ stageTwoPrimes K := by
    by_contra hnot2
    exact hv_not_bad (Or.inr ⟨hv_prime_norm, hnot2⟩)
  -- Character agreement implies `PrimeDensity.varpi v / x₀ ∈ U`
  have hdiv_mem_U : PrimeDensity.varpi v / x₀ ∈ U := by
    by_contra hnotU
    obtain ⟨ψ, hψ_ker, hψ_ne⟩ := CFT.Hecke.separates hU_open hd hnotU
    let aψ : A_ann := ⟨ψ, hψ_ker⟩
    have hEq : ψ (PrimeDensity.varpi v) = ψ x₀ := hv_char aψ
    apply hψ_ne
    rw [map_div, hEq, div_self (ψ.ne_zero x₀)]
  obtain ⟨y, hy_box, _, ⟨c₀, rfl⟩, hyc_eq⟩ := Subgroup.mem_sup.mp hdiv_mem_U
  have hvarpi_eq : PrimeDensity.varpi v = (x₀ * y) * Idele.diag c₀ := by
    calc
      PrimeDensity.varpi v
        = (PrimeDensity.varpi v / x₀) * x₀ := (div_mul_cancel _ _).symm
      _ = (y * Idele.diag c₀) * x₀ := by rw [← hyc_eq]
      _ = (x₀ * y) * Idele.diag c₀ := by
        rw [mul_comm (y * Idele.diag c₀) x₀, ← mul_assoc]
  -- Identify `v.asIdeal = Ideal.span {π}` where `(π : K) = (c₀ : K)`
  have hy_level : y ∈ Idele.level ∅ := by
    rw [Idele.mem_level]
    intro p _
    cases p with
    | inf _ => simp
    | fin w => exact hV_le_sub w (hy_box (.fin w))
  have hxy_ideal : Idele.ideal (x₀ * y) = 1 :=
    (Idele.ideal_eq_one (x₀ * y)).mpr ((Idele.level ∅).mul_mem hx₀_level hy_level)
  have hvarpi_ideal :
      (Idele.ideal (PrimeDensity.varpi v)).val = (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
    dsimp [PrimeDensity.varpi]
    rw [Idele.ideal_single, v.ord_uniformizer, zpow_one, FractionalIdeal.coe_mk0]
  have hideal_eq :
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (c₀ : K) := by
    have h1 := congrArg (fun u : (FracIdeal K)ˣ => u.val) (congrArg Idele.ideal hvarpi_eq)
    rw [map_mul, hxy_ideal, one_mul, Idele.ideal_diag, hvarpi_ideal,
      coe_toPrincipalIdeal] at h1
    exact h1
  have hc₀_int : IsIntegral ℤ (c₀ : K) := by
    have hmem_v : (c₀ : K) ∈ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [hideal_eq]
      exact FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (c₀ : K)
    have hle_one : (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 :=
      FractionalIdeal.coeIdeal_le_one
    obtain ⟨π₀, hπ₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp (hle_one hmem_v)
    rw [← hπ₀]
    exact π₀.2
  let π : 𝓞 K := ⟨(c₀ : K), hc₀_int⟩
  have hπ_coe : (π : K) = (c₀ : K) := rfl
  have hv_span : v.asIdeal = Ideal.span ({π} : Set (𝓞 K)) := by
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    rw [hideal_eq, FractionalIdeal.coeIdeal_span_singleton]
    rfl
  -- Verify `β ∣ (α - π)` via `FinPlace.isIntegral_iff` on `((α : K) - (c₀ : K)) / (β : K)`
  have hquot_int : IsIntegral ℤ (((α : K) - (c₀ : K)) / (β : K)) := by
    rw [FinPlace.isIntegral_iff]
    intro w
    by_cases hw : w ∈ S_fin
    · have hw_ne_v : w ≠ v := fun h => hv_not_S (h ▸ hw)
      have hpw_ne : Place.fin w ≠ Place.fin v := fun h => hw_ne_v (Place.fin.inj h)
      have hcomp := congrArg (fun z : Idele K => z (.fin w)) hvarpi_eq
      dsimp [PrimeDensity.varpi] at hcomp
      rw [Idele.single_ne hpw_ne] at hcomp
      change 1 = (x₀ (.fin w) * y (.fin w)) * Idele.diag c₀ (.fin w) at hcomp
      have hx₀_w : x₀ (.fin w) = (Idele.diag a₀ (.fin w))⁻¹ := by
        dsimp [x₀]
        exact Idele.packs_of_mem hS _ ((hfin_mem_S w).mpr hw)
      rw [hx₀_w] at hcomp
      -- `1 = (diag a₀ w)⁻¹ * y w * diag c₀ w`, so `y w⁻¹ = diag c₀ w * (diag a₀ w)⁻¹`
      have hy_inv_eq :
          (y (.fin w))⁻¹ = Idele.diag c₀ (.fin w) * (Idele.diag a₀ (.fin w))⁻¹ := by
        calc
          (y (.fin w))⁻¹
            = (y (.fin w))⁻¹ * (((Idele.diag a₀ (.fin w))⁻¹ * y (.fin w)) *
                Idele.diag c₀ (.fin w)) := by
              rw [← hcomp, mul_one]
          _ = Idele.diag c₀ (.fin w) * (Idele.diag a₀ (.fin w))⁻¹ := by
              rw [mul_comm ((Idele.diag a₀ (.fin w))⁻¹) (y (.fin w)), ← mul_assoc, ← mul_assoc,
                inv_mul_cancel, one_mul, mul_comm]
      have hyw_mem : y (.fin w) ∈ localRaySubgroup w (β : K) := by
        have hbox_w := hy_box (.fin w)
        dsimp [V] at hbox_w
        rwa [ite_eq_left hw] at hbox_w
      have hyinv_mem : (y (.fin w))⁻¹ ∈ localRaySubgroup w (β : K) :=
        (localRaySubgroup w (β : K)).inv_mem hyw_mem
      have hsubring_mem := hyinv_mem.2
      rw [Place.mem_subring_fin] at hsubring_mem
      have hval_u :
          (((y (.fin w))⁻¹ : (Place.fin w).Completionˣ) : (Place.fin w).Completion) =
            algebraMap K (Place.fin w).Completion ((c₀ : K) / (α : K)) := by
        rw [hy_inv_eq]
        push_cast
        rw [Idele.diag_apply_val, Idele.diag_apply_val]
        change algebraMap K _ (c₀ : K) * (algebraMap K _ (α : K))⁻¹ =
          algebraMap K _ ((c₀ : K) / (α : K))
        rw [div_eq_mul_inv, map_mul, map_inv₀]
      rw [hval_u] at hsubring_mem
      have hnorm_div :
          w.abv ((((c₀ : K) / (α : K)) - 1) / (β : K)) ≤ 1 := by
        change (Place.fin w).abv ((((c₀ : K) / (α : K)) - 1) / (β : K)) ≤ 1
        rw [← Place.norm_algebraMap]
        have halg :
            algebraMap K (Place.fin w).Completion ((((c₀ : K) / (α : K)) - 1) / (β : K)) =
              (algebraMap K (Place.fin w).Completion ((c₀ : K) / (α : K)) - 1) *
                (algebraMap K (Place.fin w).Completion (β : K))⁻¹ := by
          rw [div_eq_mul_inv, map_mul, map_sub, map_one, map_inv₀]
        rw [halg]
        exact hsubring_mem
      have hid_K :
          (((α : K) - (c₀ : K)) / (β : K)) =
            - ((α : K) * ((((c₀ : K) / (α : K)) - 1) / (β : K))) := by
        field_simp [hαK_ne, hβK_ne]
        ring
      rw [hid_K, w.abv.map_neg, map_mul, hα_abv_on_S w hw, one_mul]
      exact hnorm_div
    · have habv_β_ge1 : 1 ≤ w.abv (β : K) := not_lt.mp hw
      have habv_β_eq1 : w.abv (β : K) = 1 := le_antisymm (w.abv_le_one β) habv_β_ge1
      have hdiff_coe : (α : K) - (c₀ : K) = ((α - π : 𝓞 K) : K) := by
        rw [← hπ_coe]
        simp only [RingOfIntegers.coe_eq_algebraMap, map_sub]
      rw [map_div₀, habv_β_eq1, div_one, hdiff_coe]
      exact w.abv_le_one (α - π)
  let q_int : 𝓞 K := ⟨(((α : K) - (c₀ : K)) / (β : K)), hquot_int⟩
  refine ⟨v, π, hv_stage2, hv_span, ⟨q_int, ?_⟩⟩
  apply RingOfIntegers.coe_injective
  have hq_coe : (q_int : K) = ((α : K) - (c₀ : K)) / (β : K) := rfl
  simp only [RingOfIntegers.coe_eq_algebraMap] at hq_coe ⊢
  rw [map_sub, map_mul]
  change (α : K) - (c₀ : K) = (β : K) * (((α : K) - (c₀ : K)) / (β : K))
  field_simp [hβK_ne]

/-- Full Dirichlet Ray-Class Principal Generator Congruence Theorem (`α, β ∈ 𝓞 K`, `β ≠ 0`,
`IsCoprime α β`, covering `α = 0` and unit `β` as well). -/
private lemma exists_stageTwo_prime_generator_congr (K : Type*) [Field K] [NumberField K]
    (hsum : Summable (fun v : TruthMines.Core.NumberTheory.Arith.FinPlace K =>
      (if (Ideal.absNorm v.asIdeal).Prime ∧ (v : HeightOneSpectrum (𝓞 K)) ∉ stageTwoPrimes K
        then (1 : ℝ) else 0) *
        TruthMines.Core.NumberTheory.Arith.PrimeDensity.weight 1 v))
    {α β : 𝓞 K} (hβ_ne : β ≠ 0) (hcop : IsCoprime α β) :
    ∃ (𝔭 : HeightOneSpectrum (𝓞 K)) (π : 𝓞 K),
      𝔭 ∈ stageTwoPrimes K ∧
      𝔭.asIdeal = Ideal.span ({π} : Set (𝓞 K)) ∧
      β ∣ (α - π) := by
  by_cases hα : α = 0
  · subst hα
    rcases hcop with ⟨x, y, hxy⟩
    rw [mul_zero, zero_add] at hxy
    have hβ_unit : IsUnit β := ⟨⟨β, y, by rw [mul_comm, hxy], hxy⟩, rfl⟩
    have h2_ne : (2 : 𝓞 K) ≠ 0 := by
      intro h0
      have : (2 : K) = 0 := by exact_mod_cast congrArg (algebraMap (𝓞 K) K) h0
      norm_num at this
    obtain ⟨𝔭, π, h𝔭2, hspan, _⟩ :=
      exists_stageTwo_prime_generator_congr_aux K hsum one_ne_zero h2_ne
        ⟨1, 0, by ring⟩
    exact ⟨𝔭, π, h𝔭2, hspan, hβ_unit.dvd⟩
  · exact exists_stageTwo_prime_generator_congr_aux K hsum hα hβ_ne hcop

/-! ## Section 4: Stage-Weighted Complexity Measure and Harper's Motzkin Induction -/

/-- Prime-stage weight `wtPrime K v ∈ {5, 6, 7}` encoding `4 * 1 + stage(v)` for `B₁ ⊆ B₂ ⊆ univ`. -/
private def wtPrime (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  if IsUnitSurjectivePrime K v then 5
  else if v ∈ stageTwoPrimes K then 6
  else 7

private lemma wtPrime_ge_five {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 5 ≤ wtPrime K v := by
  dsimp [wtPrime]; split_ifs <;> omega

private lemma wtPrime_le_six_of_stageTwo {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ stageTwoPrimes K) : wtPrime K v ≤ 6 := by
  dsimp [wtPrime]; split_ifs <;> omega

/-- Principal fractional ideal `((Ideal.span {β} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)`. -/
private def fracSpan (K : Type*) [Field K] [NumberField K] (β : 𝓞 K) :
    FractionalIdeal (𝓞 K)⁰ K :=
  ((Ideal.span ({β} : Set (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)

private lemma fracSpan_ne_zero {K : Type*} [Field K] [NumberField K] {β : 𝓞 K} (hβ : β ≠ 0) :
    fracSpan K β ≠ 0 := by
  dsimp [fracSpan]
  exact FractionalIdeal.coeIdeal_ne_zero.mpr (by rwa [ne_eq, Ideal.span_singleton_eq_bot])

/-- Valuation exponent `v(β) : ℕ` of a prime ideal `v` in `(β)`. -/
private def primeExp (K : Type*) [Field K] [NumberField K]
    (β : 𝓞 K) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (FractionalIdeal.count K v (fracSpan K β)).toNat

private lemma primeExp_cast_eq_count {K : Type*} [Field K] [NumberField K]
    {β : 𝓞 K} (hβ : β ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    (primeExp K β v : ℤ) = FractionalIdeal.count K v (fracSpan K β) := by
  dsimp [primeExp, fracSpan]
  have hI_ne : (Ideal.span ({β} : Set (𝓞 K)) : Ideal (𝓞 K)) ≠ 0 := by
    change Ideal.span ({β} : Set (𝓞 K)) ≠ ⊥
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hnn : 0 ≤ FractionalIdeal.count K v
      ((Ideal.span ({β} : Set (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.count_coe K v hI_ne]
    exact Nat.cast_nonneg _
  exact Int.toNat_of_nonneg hnn

private lemma finite_support_primeExp {K : Type*} [Field K] [NumberField K] (β : 𝓞 K) :
    {v : HeightOneSpectrum (𝓞 K) | primeExp K β v ≠ 0}.Finite := by
  have hfin : {v : HeightOneSpectrum (𝓞 K) | FractionalIdeal.count K v (fracSpan K β) ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (fracSpan K β))
  refine hfin.subset fun v hv hcount => hv ?_
  dsimp [primeExp]
  rw [hcount]
  rfl

/-- Stage-weighted prime-factor complexity measure `μ(β) = ∑_v v(β) * wtPrime(v)`. -/
private def stageMeasure (K : Type*) [Field K] [NumberField K] (β : 𝓞 K) : ℕ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), primeExp K β v * wtPrime K v

private lemma hasFiniteSupport_stageTerm {K : Type*} [Field K] [NumberField K] (β : 𝓞 K) :
    Function.HasFiniteSupport (fun v : HeightOneSpectrum (𝓞 K) => primeExp K β v * wtPrime K v) := by
  refine (finite_support_primeExp β).subset fun v hv h0 => hv ?_
  dsimp only
  rw [h0, zero_mul]

private lemma stageMeasure_mul {K : Type*} [Field K] [NumberField K]
    {β₁ β₂ : 𝓞 K} (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0) :
    stageMeasure K (β₁ * β₂) = stageMeasure K β₁ + stageMeasure K β₂ := by
  have hexp_add :
      ∀ v : HeightOneSpectrum (𝓞 K),
        primeExp K (β₁ * β₂) v = primeExp K β₁ v + primeExp K β₂ v := by
    intro v
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, primeExp_cast_eq_count (mul_ne_zero h₁ h₂),
      primeExp_cast_eq_count h₁, primeExp_cast_eq_count h₂]
    have hmul_span : fracSpan K (β₁ * β₂) = fracSpan K β₁ * fracSpan K β₂ := by
      dsimp [fracSpan]
      rw [← Ideal.span_singleton_mul_span_singleton, FractionalIdeal.coeIdeal_mul]
    rw [hmul_span]
    exact FractionalIdeal.count_mul K v (fracSpan_ne_zero h₁) (fracSpan_ne_zero h₂)
  dsimp [stageMeasure]
  have hterm :
      (fun v : HeightOneSpectrum (𝓞 K) => primeExp K (β₁ * β₂) v * wtPrime K v) =
        fun v => primeExp K β₁ v * wtPrime K v + primeExp K β₂ v * wtPrime K v := by
    funext v
    rw [hexp_add v, add_mul]
  rw [hterm, finsum_add_distrib (hasFiniteSupport_stageTerm β₁) (hasFiniteSupport_stageTerm β₂)]

private lemma stageMeasure_of_isUnit {K : Type*} [Field K] [NumberField K]
    {u : 𝓞 K} (hu : IsUnit u) : stageMeasure K u = 0 := by
  have hspan_top : Ideal.span ({u} : Set (𝓞 K)) = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  have hfrac_one : fracSpan K u = 1 := by
    dsimp [fracSpan]
    rw [hspan_top]
    simp
  dsimp [stageMeasure]
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  dsimp [primeExp]
  rw [hfrac_one, FractionalIdeal.count_one]
  simp

private lemma stageMeasure_of_span_eq {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} {π : 𝓞 K}
    (hspan : 𝔭.asIdeal = Ideal.span ({π} : Set (𝓞 K))) :
    stageMeasure K π = wtPrime K 𝔭 := by
  have hfrac : fracSpan K π = (𝔭.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
    dsimp [fracSpan]
    rw [← hspan]
  dsimp [stageMeasure]
  rw [finsum_eq_single _ 𝔭]
  · dsimp [primeExp]
    rw [hfrac, FractionalIdeal.count_maximal, ite_eq_left rfl]
    simp
  · intro v hv
    dsimp [primeExp]
    rw [hfrac, FractionalIdeal.count_maximal, ite_eq_right (Ne.symm hv)]
    simp

/-- Nonzero non-unit dichotomy: either `10 ≤ stageMeasure K β` (composite `β`), or `Ideal.span {β}`
is a prime ideal `𝔭.asIdeal`. -/
private lemma dichotomy_of_not_isUnit {K : Type*} [Field K] [NumberField K]
    {β : 𝓞 K} (hβ : β ≠ 0) (hnu : ¬ IsUnit β) :
    10 ≤ stageMeasure K β ∨
      ∃ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭.asIdeal = Ideal.span ({β} : Set (𝓞 K)) := by
  let S_fin : Finset (HeightOneSpectrum (𝓞 K)) := (finite_support_primeExp β).toFinset
  have hmem_S : ∀ v : HeightOneSpectrum (𝓞 K), v ∈ S_fin ↔ primeExp K β v ≠ 0 :=
    fun v => (finite_support_primeExp β).mem_toFinset
  have hmeas_eq : stageMeasure K β = ∑ v ∈ S_fin, primeExp K β v * wtPrime K v := by
    dsimp [stageMeasure]
    refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
    rw [Finset.mem_coe, hmem_S]
    intro h0
    apply hv
    dsimp only
    rw [h0, zero_mul]
  have hS_nonempty : S_fin.Nonempty := by
    by_contra hempty
    have hS_eq : S_fin = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hcount0 : ∀ v : HeightOneSpectrum (𝓞 K), FractionalIdeal.count K v (fracSpan K β) = 0 := by
      intro v
      rw [← primeExp_cast_eq_count hβ v]
      have hv_not : v ∉ S_fin := by simp [hS_eq]
      have hp0 : primeExp K β v = 0 := not_not.mp ((hmem_S v).not.mp hv_not)
      simp [hp0]
    have hprod := FractionalIdeal.finprod_heightOneSpectrum_factorization' K (fracSpan_ne_zero hβ)
    simp_rw [hcount0, zpow_zero, finprod_one] at hprod
    have hspan_top : Ideal.span ({β} : Set (𝓞 K)) = ⊤ := by
      apply FractionalIdeal.coeIdeal_injective (K := K)
      simpa [fracSpan] using hprod.symm
    exact hnu (Ideal.span_singleton_eq_top.mp hspan_top)
  by_cases hcard2 : 2 ≤ S_fin.card
  · refine Or.inl ?_
    rw [hmeas_eq]
    have hterm_ge5 : ∀ v ∈ S_fin, 5 ≤ primeExp K β v * wtPrime K v := by
      intro v hv
      have hexp1 : 1 ≤ primeExp K β v := Nat.one_le_iff_ne_zero.mpr ((hmem_S v).mp hv)
      exact le_trans (by omega : 5 ≤ 1 * 5) (Nat.mul_le_mul hexp1 (wtPrime_ge_five v))
    calc
      10 ≤ 5 * S_fin.card := by omega
      _ = ∑ _v ∈ S_fin, 5 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S_fin, primeExp K β v * wtPrime K v := Finset.sum_le_sum hterm_ge5
  · have hcard1 : S_fin.card = 1 := by
      have hpos : 1 ≤ S_fin.card := hS_nonempty.card_pos
      omega
    obtain ⟨𝔭, hS_single⟩ := Finset.card_eq_one.mp hcard1
    have h𝔭_mem : 𝔭 ∈ S_fin := by simp [hS_single]
    have hexp_pos : 1 ≤ primeExp K β 𝔭 := Nat.one_le_iff_ne_zero.mpr ((hmem_S 𝔭).mp h𝔭_mem)
    by_cases hexp2 : 2 ≤ primeExp K β 𝔭
    · refine Or.inl ?_
      rw [hmeas_eq, hS_single, Finset.sum_singleton]
      exact le_trans (by norm_num : 10 ≤ 2 * 5) (Nat.mul_le_mul hexp2 (wtPrime_ge_five 𝔭))
    · refine Or.inr ⟨𝔭, ?_⟩
      have hexp1 : primeExp K β 𝔭 = 1 := by omega
      have hcount_all :
          ∀ v : HeightOneSpectrum (𝓞 K),
            FractionalIdeal.count K v (fracSpan K β) = if v = 𝔭 then 1 else 0 := by
        intro v
        rw [← primeExp_cast_eq_count hβ v]
        by_cases hv : v = 𝔭
        · subst hv; simp [hexp1]
        · have hv_not : v ∉ S_fin := by simp [hS_single, hv]
          have hp0 : primeExp K β v = 0 := not_not.mp ((hmem_S v).not.mp hv_not)
          rw [ite_eq_right hv, hp0]; rfl
      have hprod := FractionalIdeal.finprod_heightOneSpectrum_factorization' K (fracSpan_ne_zero hβ)
      simp_rw [hcount_all] at hprod
      rw [finprod_eq_single _ 𝔭] at hprod
      · simp only [↓reduceIte, zpow_one] at hprod
        exact FractionalIdeal.coeIdeal_injective (K := K) hprod
      · intro v hv
        rw [ite_eq_right hv, zpow_zero]

/-- Elementary PID GCD extraction: for any `a, β ∈ R` (`β ≠ 0`), there exist `δ, a', β' ∈ R` with
`δ ≠ 0`, `β' ≠ 0`, `a = δ * a'`, `β = δ * β'`, and `IsCoprime a' β'`. -/
private lemma exists_pid_gcd_decomp {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (a : R) {β : R} (hβ : β ≠ 0) :
    ∃ (δ a' β' : R), δ ≠ 0 ∧ β' ≠ 0 ∧ a = δ * a' ∧ β = δ * β' ∧ IsCoprime a' β' := by
  let I : Ideal R := Ideal.span ({a, β} : Set R)
  let δ : R := Submodule.IsPrincipal.generator I
  have hspan : Ideal.span ({δ} : Set R) = I := Submodule.IsPrincipal.span_singleton_generator I
  have ha_mem : a ∈ Ideal.span ({δ} : Set R) := by
    rw [hspan]; exact Ideal.subset_span (by simp)
  have hβ_mem : β ∈ Ideal.span ({δ} : Set R) := by
    rw [hspan]; exact Ideal.subset_span (by simp)
  rcases Ideal.mem_span_singleton.mp ha_mem with ⟨a', ha'⟩
  rcases Ideal.mem_span_singleton.mp hβ_mem with ⟨β', hβ'⟩
  have hδ_ne : δ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hβ'
    exact hβ hβ'
  have hβ'_ne : β' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hβ'
    exact hβ hβ'
  have hδ_in_I : δ ∈ Ideal.span ({a} : Set R) ⊔ Ideal.span ({β} : Set R) := by
    have hsup : Ideal.span ({a} : Set R) ⊔ Ideal.span ({β} : Set R) = I := by
      dsimp [I]
      rw [← Ideal.span_union, Set.singleton_union]
    rw [hsup, ← hspan]
    exact Ideal.mem_span_singleton_self δ
  rcases Submodule.mem_sup.mp hδ_in_I with ⟨u, hu, v, hv, huv⟩
  rcases Ideal.mem_span_singleton.mp hu with ⟨x, rfl⟩
  rcases Ideal.mem_span_singleton.mp hv with ⟨y, rfl⟩
  have hcop : IsCoprime a' β' := by
    refine ⟨x, y, ?_⟩
    apply mul_left_cancel₀ hδ_ne
    calc
      δ * (x * a' + y * β')
        = (δ * a') * x + (δ * β') * y := by ring
      _ = a * x + β * y := by rw [← ha', ← hβ']
      _ = δ * 1 := by rw [huv, mul_one]
  exact ⟨δ, a', β', hδ_ne, hβ'_ne, ha', hβ', hcop⟩

/-- **The Harper–Murty Euclidean Criterion** (`Harper 2004`, Theorem 1 & Lemma 2;
`Murty–Petersen 2012`, Theorem 1.5):
if `𝓞 K` is a Principal Ideal Domain with `Infinite (𝓞 K)ˣ` and at least `c * x / (Real.log x)^2`
unit-surjective prime ideals of norm `≤ x` for `x ≥ X₀`, then `IsEuclideanDomain (𝓞 K)`. -/
theorem harper_murty_criterion (K : Type*) [Field K] [NumberField K]
    [Infinite (𝓞 K)ˣ] [IsPrincipalIdealRing (𝓞 K)]
    (hdens : ∃ (c : ℝ) (X₀ : ℝ), 0 < c ∧ 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        (unitSurjectivePrimesUpTo K x).Finite ∧
        c * x / (Real.log x) ^ 2 ≤ ((unitSurjectivePrimesUpTo K x).ncard : ℝ)) :
    IsEuclideanDomain (𝓞 K) := by
  rcases hdens with ⟨c, X₀, hc_pos, hX₀, hbound⟩
  have hsum := summable_not_stageTwo_degreeOne K hc_pos hX₀ hbound
  -- Prove `β ∈ motzkinSet (𝓞 K) (stageMeasure K β + 1)` for all nonzero `β` by strong induction
  have hmain :
      ∀ (m : ℕ) (β : 𝓞 K), β ≠ 0 → stageMeasure K β = m → β ∈ motzkinSet (𝓞 K) (m + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro β hβ hm
      refine Set.mem_union_right _ ⟨hβ, fun a => ?_⟩
      obtain ⟨δ, a', β', hδ_ne, hβ'_ne, ha_eq, hβ_eq, hcop⟩ := exists_pid_gcd_decomp a hβ
      have hm_split : m = stageMeasure K δ + stageMeasure K β' := by
        rw [← hm, hβ_eq, stageMeasure_mul hδ_ne hβ'_ne]
      by_cases hβ'_unit : IsUnit β'
      · refine ⟨0, zero_mem_motzkinSet (𝓞 K) m, ?_⟩
        rw [sub_zero, hβ_eq, ha_eq]
        exact mul_dvd_mul_left δ hβ'_unit.dvd
      · rcases dichotomy_of_not_isUnit hβ'_ne hβ'_unit with hcomp10 | ⟨𝔭, hspan_β'⟩
        · -- Composite `β'`: `10 ≤ stageMeasure K β'`, replace `β'` by a stage-2 prime `π`
          obtain ⟨𝔭₂, π₂, h𝔭₂_stage2, hspan_π₂, hdvd_π₂⟩ :=
            exists_stageTwo_prime_generator_congr K hsum hβ'_ne hcop
          have hπ₂_ne : π₂ ≠ 0 := by
            intro h0; apply 𝔭₂.ne_bot; rw [hspan_π₂, h0]; simp
          let r : 𝓞 K := δ * π₂
          have hr_ne : r ≠ 0 := mul_ne_zero hδ_ne hπ₂_ne
          have hr_meas : stageMeasure K r < m := by
            have h1 : stageMeasure K r = stageMeasure K δ + wtPrime K 𝔭₂ := by
              dsimp [r]
              rw [stageMeasure_mul hδ_ne hπ₂_ne, stageMeasure_of_span_eq hspan_π₂]
            have h2 : wtPrime K 𝔭₂ ≤ 6 := wtPrime_le_six_of_stageTwo h𝔭₂_stage2
            omega
          have hr_motz : r ∈ motzkinSet (𝓞 K) m :=
            motzkinSet_mono (Nat.succ_le_of_lt hr_meas) (ih (stageMeasure K r) hr_meas r hr_ne rfl)
          refine ⟨r, hr_motz, ?_⟩
          rw [hβ_eq, ha_eq]
          dsimp [r]
          rw [← mul_sub]
          exact mul_dvd_mul_left δ hdvd_π₂
        · -- Prime `β'`: `𝔭.asIdeal = Ideal.span {β'}`
          have hm_prime : m = stageMeasure K δ + wtPrime K 𝔭 := by
            rw [hm_split, stageMeasure_of_span_eq hspan_β']
          have ha'_not_mem : a' ∉ 𝔭.asIdeal := by
            intro ha'_mem
            have hβ'_mem : β' ∈ 𝔭.asIdeal := by
              rw [hspan_β']; exact Ideal.mem_span_singleton_self β'
            rcases hcop with ⟨x, y, hxy⟩
            have h1 : (1 : 𝓞 K) ∈ 𝔭.asIdeal := by
              rw [← hxy]
              exact 𝔭.asIdeal.add_mem (𝔭.asIdeal.mul_mem_left x ha'_mem)
                (𝔭.asIdeal.mul_mem_left y hβ'_mem)
            exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
          by_cases hsurj : IsUnitSurjectivePrime K 𝔭
          · -- Stage 1 prime (`wtPrime K 𝔭 = 5`): represent `a' mod β'` by a unit `u`
            have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
            let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
            have hqa_ne : Ideal.Quotient.mk 𝔭.asIdeal a' ≠ 0 :=
              mt Ideal.Quotient.eq_zero_iff_mem.mp ha'_not_mem
            obtain ⟨u, hu_eq⟩ := hsurj (Units.mk0 (Ideal.Quotient.mk 𝔭.asIdeal a') hqa_ne)
            have hdvd_u : β' ∣ (a' - (u : 𝓞 K)) := by
              rw [← Ideal.mem_span_singleton, ← hspan_β', ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
              have hval : Ideal.Quotient.mk 𝔭.asIdeal (u : 𝓞 K) = Ideal.Quotient.mk 𝔭.asIdeal a' :=
                congrArg Units.val hu_eq
              rw [hval, sub_self]
            let r : 𝓞 K := δ * (u : 𝓞 K)
            have hr_ne : r ≠ 0 := mul_ne_zero hδ_ne u.ne_zero
            have hr_meas : stageMeasure K r < m := by
              have h1 : stageMeasure K r = stageMeasure K δ := by
                dsimp [r]
                rw [stageMeasure_mul hδ_ne u.ne_zero, stageMeasure_of_isUnit u.isUnit, add_zero]
              have hwt : wtPrime K 𝔭 = 5 := by dsimp [wtPrime]; rw [ite_eq_left hsurj]
              omega
            have hr_motz : r ∈ motzkinSet (𝓞 K) m :=
              motzkinSet_mono (Nat.succ_le_of_lt hr_meas)
                (ih (stageMeasure K r) hr_meas r hr_ne rfl)
            refine ⟨r, hr_motz, ?_⟩
            rw [hβ_eq, ha_eq]; dsimp [r]; rw [← mul_sub]
            exact mul_dvd_mul_left δ hdvd_u
          · by_cases hstage2 : 𝔭 ∈ stageTwoPrimes K
            · -- Stage 2 prime (`wtPrime K 𝔭 = 6`): represent `a' mod β'` by `r₀ ∈ stageOneGenerators K`
              obtain ⟨r₀, hr₀_gen, hr₀_mem⟩ := hstage2 a'
              have hr₀_ne : r₀ ≠ 0 := by
                intro h0
                rw [h0, zero_sub] at hr₀_mem
                exact ha'_not_mem (by simpa using 𝔭.asIdeal.neg_mem hr₀_mem)
              have hdvd_r₀ : β' ∣ (a' - r₀) := by
                rw [← Ideal.mem_span_singleton, ← hspan_β']
                have hneg := 𝔭.asIdeal.neg_mem hr₀_mem
                simpa only [neg_sub] using hneg
              have hr₀_meas : stageMeasure K r₀ ≤ 5 := by
                rcases hr₀_gen with rfl | hu | ⟨𝔭₁, hsurj₁, hspan₁⟩
                · exact False.elim (hr₀_ne rfl)
                · rw [stageMeasure_of_isUnit hu]; omega
                · rw [stageMeasure_of_span_eq hspan₁]
                  dsimp [wtPrime]; rw [ite_eq_left hsurj₁]
              let r : 𝓞 K := δ * r₀
              have hr_ne : r ≠ 0 := mul_ne_zero hδ_ne hr₀_ne
              have hr_meas : stageMeasure K r < m := by
                have h1 : stageMeasure K r = stageMeasure K δ + stageMeasure K r₀ :=
                  stageMeasure_mul hδ_ne hr₀_ne
                have hwt : wtPrime K 𝔭 = 6 := by
                  dsimp [wtPrime]; rw [ite_eq_right hsurj, ite_eq_left hstage2]
                omega
              have hr_motz : r ∈ motzkinSet (𝓞 K) m :=
                motzkinSet_mono (Nat.succ_le_of_lt hr_meas)
                  (ih (stageMeasure K r) hr_meas r hr_ne rfl)
              refine ⟨r, hr_motz, ?_⟩
              rw [hβ_eq, ha_eq]; dsimp [r]; rw [← mul_sub]
              exact mul_dvd_mul_left δ hdvd_r₀
            · -- Stage 3 prime (`wtPrime K 𝔭 = 7`): represent `a' mod β'` by a stage-2 prime `π₂`
              obtain ⟨𝔭₂, π₂, h𝔭₂_stage2, hspan_π₂, hdvd_π₂⟩ :=
                exists_stageTwo_prime_generator_congr K hsum hβ'_ne hcop
              have hπ₂_ne : π₂ ≠ 0 := by
                intro h0; apply 𝔭₂.ne_bot; rw [hspan_π₂, h0]; simp
              let r : 𝓞 K := δ * π₂
              have hr_ne : r ≠ 0 := mul_ne_zero hδ_ne hπ₂_ne
              have hr_meas : stageMeasure K r < m := by
                have h1 : stageMeasure K r = stageMeasure K δ + wtPrime K 𝔭₂ := by
                  dsimp [r]
                  rw [stageMeasure_mul hδ_ne hπ₂_ne, stageMeasure_of_span_eq hspan_π₂]
                have h2 : wtPrime K 𝔭₂ ≤ 6 := wtPrime_le_six_of_stageTwo h𝔭₂_stage2
                have hwt : wtPrime K 𝔭 = 7 := by
                  dsimp [wtPrime]; rw [ite_eq_right hsurj, ite_eq_right hstage2]
                omega
              have hr_motz : r ∈ motzkinSet (𝓞 K) m :=
                motzkinSet_mono (Nat.succ_le_of_lt hr_meas)
                  (ih (stageMeasure K r) hr_meas r hr_ne rfl)
              refine ⟨r, hr_motz, ?_⟩
              rw [hβ_eq, ha_eq]; dsimp [r]; rw [← mul_sub]
              exact mul_dvd_mul_left δ hdvd_π₂
  rw [isEuclideanDomain_ringOfIntegers_iff_forall_mem_motzkinSet K]
  intro a
  by_cases ha : a = 0
  · exact ⟨0, ha ▸ zero_mem_motzkinSet (𝓞 K) 0⟩
  · exact ⟨stageMeasure K a + 1, hmain (stageMeasure K a) a ha rfl⟩

end TruthMines.EuclideanNumberFields
