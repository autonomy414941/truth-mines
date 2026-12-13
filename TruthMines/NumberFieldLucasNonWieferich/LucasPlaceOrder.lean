import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TruthMines.NumberFieldNonWieferich.AdelicHeightAndMasserAbc

/-!
# Lucas Sequences, Rank of Apparition, and Lucas Non-Wieferich Places over Number Fields

For an arbitrary algebraic number field `K` and parameters `P, Q : 𝓞 K`, define the Lucas
sequence of the first kind `lucasU P Q : ℕ → 𝓞 K` by `U₀ = 0`, `U₁ = 1`, `U_{n+2} = P U_{n+1} - Q U_n`,
with discriminant `lucasDisc P Q := P ^ 2 - 4 * Q`.

This module establishes:
1. **Binet's formula** `(α - β) * algebraMap (𝓞 K) (𝓞 L) (lucasU P Q n) = α ^ n - β ^ n` in any
   number field extension `L / K` containing roots `α, β : 𝓞 L` of `X ^ 2 - P * X + Q`, plus
   unconditional existence of such a splitting field `L` (`exists_lucas_roots`).
2. **Homogeneous cyclotomic evaluation** `cyclotomicHomog α β m : 𝓞 L` satisfying
   `∏ d ∈ m.divisors, cyclotomicHomog α β d = α ^ m - β ^ m` and divisibility
   `(α ^ f - β ^ f) * cyclotomicHomog α β m ∣ α ^ m - β ^ m` for `0 < f ∣ m`, `f < m`.
3. **Unconditional Lucas place-order and Frobenius dichotomy (`unitary_lucas_place_order_and_nonWieferich`)**:
   At any finite place `𝔓` of `L` contracting to `𝔭` of `K` with `Q ∉ 𝔭.asIdeal` and
   `lucasDisc P Q ∉ 𝔭.asIdeal`, if `cyclotomicHomog α β m ∈ 𝔓.asIdeal` and
   `α ^ m - β ^ m ∈ 𝔓.asIdeal \ 𝔓.asIdeal ^ 2`, then:
   - `rankOfApparition P Q 𝔭 = m`,
   - `IsLucasNonWieferichPlace P Q 𝔭` (both `lucasU P Q (rankOfApparition P Q 𝔭) ∉ 𝔭.asIdeal ^ 2`
     and the classical Frobenius-index non-Wieferich property
     `lucasU P Q (Ideal.absNorm 𝔭.asIdeal ∓ 1) ∈ 𝔭.asIdeal \ 𝔭.asIdeal ^ 2`), and
   - `m ∣ Ideal.absNorm 𝔭.asIdeal - 1 ∨ m ∣ Ideal.absNorm 𝔭.asIdeal + 1`.
4. **Degenerate finiteness (`finite_lucasNonWieferichPlaces_of_degenerate`)**: if `Q = 0`,
   `lucasDisc P Q = 0`, or `(α : L) / (β : L)` is a root of unity, only finitely many places of `K`
   are Lucas non-Wieferich.
-/

set_option autoImplicit false

namespace TruthMines.NumberFieldLucasNonWieferich

open NumberField IsDedekindDomain Polynomial
open TruthMines.NumberFieldNonWieferich
open TruthMines.Core.NumberTheory.Arith
open scoped Classical BigOperators

section LucasSequence

universe u

/-- Lucas sequence of the first kind `U_n(P, Q)` in `𝓞 K`. -/
def lucasU {K : Type*} [Field K] [NumberField K] (P Q : 𝓞 K) : ℕ → 𝓞 K
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

@[simp]
lemma lucasU_zero {K : Type*} [Field K] [NumberField K] (P Q : 𝓞 K) :
    lucasU P Q 0 = 0 := rfl

@[simp]
lemma lucasU_one {K : Type*} [Field K] [NumberField K] (P Q : 𝓞 K) :
    lucasU P Q 1 = 1 := rfl

lemma lucasU_succ_succ {K : Type*} [Field K] [NumberField K] (P Q : 𝓞 K) (n : ℕ) :
    lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl

/-- Discriminant `Δ = P ^ 2 - 4 * Q` of a Lucas pair `(P, Q)`. -/
def lucasDisc {K : Type*} [Field K] [NumberField K] (P Q : 𝓞 K) : 𝓞 K :=
  P ^ 2 - 4 * Q

/-- **Binet's Formula** in any extension `L / K` containing roots `α, β : 𝓞 L` of
`X ^ 2 - P * X + Q`. -/
theorem binet_lucasU {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q) (n : ℕ) :
    (α - β) * algebraMap (𝓞 K) (𝓞 L) (lucasU P Q n) = α ^ n - β ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      rw [lucasU_succ_succ, map_sub, map_mul, map_mul]
      calc
        (α - β) * (algebraMap (𝓞 K) (𝓞 L) P * algebraMap (𝓞 K) (𝓞 L) (lucasU P Q (k + 1)) -
            algebraMap (𝓞 K) (𝓞 L) Q * algebraMap (𝓞 K) (𝓞 L) (lucasU P Q k))
          = (α + β) * ((α - β) * algebraMap (𝓞 K) (𝓞 L) (lucasU P Q (k + 1))) -
              (α * β) * ((α - β) * algebraMap (𝓞 K) (𝓞 L) (lucasU P Q k)) := by
            rw [hsum, hprod]; ring
        _ = (α + β) * (α ^ (k + 1) - β ^ (k + 1)) - (α * β) * (α ^ k - β ^ k) := by
            rw [hk1, hk0]
        _ = α ^ (k + 2) - β ^ (k + 2) := by ring

lemma sq_sub_eq_lucasDisc {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q) :
    (α - β) ^ 2 = algebraMap (𝓞 K) (𝓞 L) (lucasDisc P Q) := by
  unfold lucasDisc
  rw [map_sub, map_pow, map_mul, map_ofNat, ← hsum, ← hprod]
  ring

/-- Existence of a number field extension `L / K` containing integral roots `α, β : 𝓞 L` of
`X ^ 2 - P * X + Q`. -/
theorem exists_lucas_roots {K : Type u} [Field K] [NumberField K] (P Q : 𝓞 K) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (α β : 𝓞 L),
      α + β = algebraMap (𝓞 K) (𝓞 L) P ∧
      α * β = algebraMap (𝓞 K) (𝓞 L) Q := by
  let f : K[X] := X ^ 2 - C (P : K) * X + C (Q : K)
  let L := f.SplittingField
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  have : NumberField L := NumberField.mk
  have hf_deg : f.natDegree = 2 := by
    have h1 : (X ^ 2 - C (P : K) * X : K[X]).natDegree = 2 := by
      compute_degree!
    have h2 : (C (Q : K) : K[X]).natDegree < 2 := by
      rw [natDegree_C]; omega
    dsimp [f]
    rw [natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2)]
    exact h1
  have hf_monic : f.Monic := by
    rw [Monic, leadingCoeff, hf_deg]
    dsimp [f]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hsplits : (f.map (algebraMap K L)).Splits := SplittingField.splits f
  have hcard : (f.map (algebraMap K L)).roots.card = 2 := by
    rw [hsplits.natDegree_eq_card_roots.symm, natDegree_map, hf_deg]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
  have ha_mem : a ∈ (f.map (algebraMap K L)).roots := by rw [hab]; simp
  have hb_mem : b ∈ (f.map (algebraMap K L)).roots := by rw [hab]; simp
  have hmap_monic : (f.map (algebraMap K L)).Monic := hf_monic.map _
  have hprod_poly : f.map (algebraMap K L) = (X - C a) * (X - C b) := by
    have heq := hsplits.eq_prod_roots_of_monic hmap_monic
    rw [hab] at heq
    simpa [mul_assoc] using heq
  have hf_int : ∀ x : L, (f.map (algebraMap K L)).eval x = 0 → IsIntegral ℤ x := by
    intro x hx
    let g : (𝓞 K)[X] := X ^ 2 - C P * X + C Q
    have hg_monic : g.Monic := by
      have hg_deg : g.natDegree = 2 := by
        have h1 : (X ^ 2 - C P * X : (𝓞 K)[X]).natDegree = 2 := by compute_degree!
        have h2 : (C Q : (𝓞 K)[X]).natDegree < 2 := by rw [natDegree_C]; omega
        dsimp [g]
        rw [natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2)]
        exact h1
      rw [Monic, leadingCoeff, hg_deg]
      dsimp [g]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hg_eval : g.eval₂ (algebraMap (𝓞 K) L) x = 0 := by
      have hmap : f.map (algebraMap K L) = g.map (algebraMap (𝓞 K) L) := by
        dsimp [f, g]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X]
        congr 1
      rw [hmap, eval_map] at hx
      exact hx
    exact isIntegral_trans (A := 𝓞 K) x ⟨g, hg_monic, hg_eval⟩
  have ha_root : (f.map (algebraMap K L)).eval a = 0 :=
    (mem_roots hmap_monic.ne_zero).mp ha_mem
  have hb_root : (f.map (algebraMap K L)).eval b = 0 :=
    (mem_roots hmap_monic.ne_zero).mp hb_mem
  let α : 𝓞 L := ⟨a, hf_int a ha_root⟩
  let β : 𝓞 L := ⟨b, hf_int b hb_root⟩
  have hcoeff1 : (f.map (algebraMap K L)).coeff 1 = -(algebraMap (𝓞 K) L P) := by
    dsimp [f]
    simp only [coeff_add, coeff_sub, coeff_map, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L P]
  have hcoeff0 : (f.map (algebraMap K L)).coeff 0 = algebraMap (𝓞 K) L Q := by
    dsimp [f]
    simp only [coeff_add, coeff_sub, coeff_map, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L Q]
  have hpoly_coeff1 : ((X - C a) * (X - C b)).coeff 1 = -(a + b) := by
    have : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
      simp only [map_add, map_mul]; ring
    rw [this]
    simp [coeff_X_pow]
  have hpoly_coeff0 : ((X - C a) * (X - C b)).coeff 0 = a * b := by
    have : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
      simp only [map_add, map_mul]; ring
    rw [this]
    simp
  refine ⟨L, inferInstance, inferInstance, inferInstance, α, β, ?_, ?_⟩
  · apply Subtype.ext
    have h1 := congrArg (fun p : L[X] => p.coeff 1) hprod_poly
    rw [hcoeff1, hpoly_coeff1] at h1
    have h2 : a + b = algebraMap (𝓞 K) L P := neg_inj.mp h1.symm
    change a + b = algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) P)
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L P]
    exact h2
  · apply Subtype.ext
    have h0 := congrArg (fun p : L[X] => p.coeff 0) hprod_poly
    rw [hcoeff0, hpoly_coeff0] at h0
    change a * b = algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) Q)
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L Q]
    exact h0.symm

end LucasSequence

section HomogeneousCyclotomic

/-- Homogeneous evaluation of `P : ℤ[X]` of degree `d` at `(α, β) ∈ (𝓞 L)²`. -/
def homogEval {R : Type*} [CommRing R] (P : ℤ[X]) (d : ℕ) (α β : R) : R :=
  ∑ i ∈ Finset.range (d + 1), (P.coeff i : R) * α ^ i * β ^ (d - i)

lemma coe_homogEval_eq {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} {d : ℕ} (hdeg : P.natDegree ≤ d) {α β : 𝓞 L} (hβ : (β : L) ≠ 0) :
    ((homogEval P d α β : 𝓞 L) : L) = (β : L) ^ d * Polynomial.aeval ((α : L) / (β : L)) P := by
  unfold homogEval
  push_cast
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : d = i + (d - i) := by omega
  rw [div_pow, zsmul_eq_mul]
  conv_rhs => rw [hsub, pow_add]
  field_simp [hβ]
  simp only [map_intCast]
  ring

/-- Homogeneous cyclotomic evaluation `Φ_m(α, β) ∈ 𝓞 L`. -/
noncomputable def cyclotomicHomog {R : Type*} [CommRing R] (α β : R) (m : ℕ) : R :=
  homogEval (Polynomial.cyclotomic m ℤ) m.totient α β

lemma coe_cyclotomicHomog_eq {L : Type*} [Field L] [NumberField L]
    {α β : 𝓞 L} (hβ : (β : L) ≠ 0) (m : ℕ) :
    ((cyclotomicHomog α β m : 𝓞 L) : L) =
      (β : L) ^ m.totient * Polynomial.aeval ((α : L) / (β : L)) (Polynomial.cyclotomic m ℤ) :=
  coe_homogEval_eq (Polynomial.natDegree_cyclotomic m ℤ).le hβ

theorem prod_cyclotomicHomog_eq_pow_sub_pow {L : Type*} [Field L] [NumberField L]
    {α β : 𝓞 L} (hβ : β ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∏ d ∈ m.divisors, cyclotomicHomog α β d = α ^ m - β ^ m := by
  have hβL : (β : L) ≠ 0 := fun h => hβ (Subtype.ext h)
  apply (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  simp only [map_prod, map_sub, map_pow]
  change ∏ d ∈ m.divisors, ((cyclotomicHomog α β d : 𝓞 L) : L) = (α : L) ^ m - (β : L) ^ m
  have hprod_eval :
      ∏ d ∈ m.divisors, ((cyclotomicHomog α β d : 𝓞 L) : L) =
        (β : L) ^ (∑ d ∈ m.divisors, d.totient) *
          ∏ d ∈ m.divisors, Polynomial.aeval ((α : L) / (β : L)) (Polynomial.cyclotomic d ℤ) := by
    calc
      ∏ d ∈ m.divisors, ((cyclotomicHomog α β d : 𝓞 L) : L)
        = ∏ d ∈ m.divisors, ((β : L) ^ d.totient *
            Polynomial.aeval ((α : L) / (β : L)) (Polynomial.cyclotomic d ℤ)) :=
          Finset.prod_congr rfl fun d _ => coe_cyclotomicHomog_eq hβL d
      _ = (∏ d ∈ m.divisors, (β : L) ^ d.totient) *
            ∏ d ∈ m.divisors, Polynomial.aeval ((α : L) / (β : L)) (Polynomial.cyclotomic d ℤ) :=
          Finset.prod_mul_distrib
      _ = (β : L) ^ (∑ d ∈ m.divisors, d.totient) *
            ∏ d ∈ m.divisors, Polynomial.aeval ((α : L) / (β : L)) (Polynomial.cyclotomic d ℤ) := by
          rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod_eval, Nat.sum_totient m, ← map_prod, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm]
  simp only [map_sub, map_pow, aeval_X, map_one, div_pow]
  field_simp [hβL]

theorem cyclotomicHomog_dvd_pow_sub_pow {L : Type*} [Field L] [NumberField L]
    {α β : 𝓞 L} (hβ : β ≠ 0) {m : ℕ} (hm : 0 < m) :
    cyclotomicHomog α β m ∣ α ^ m - β ^ m := by
  rw [← prod_cyclotomicHomog_eq_pow_sub_pow hβ hm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

theorem pow_sub_pow_mul_cyclotomicHomog_dvd {L : Type*} [Field L] [NumberField L]
    {α β : 𝓞 L} (hβ : β ≠ 0) {f m : ℕ} (hf : 0 < f) (hfm : f ∣ m) (hflt : f < m) :
    (α ^ f - β ^ f) * cyclotomicHomog α β m ∣ α ^ m - β ^ m := by
  have hm : 0 < m := lt_trans hf hflt
  rw [← prod_cyclotomicHomog_eq_pow_sub_pow hβ hm, ← prod_cyclotomicHomog_eq_pow_sub_pow hβ hf]
  have hsub : f.divisors ⊆ m.divisors.erase m := by
    intro d hd
    have hdf : d ∣ f := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_erase.mpr
      ⟨(Nat.le_of_dvd hf hdf |>.trans_lt hflt).ne,
       Nat.mem_divisors.mpr ⟨hdf.trans hfm, hm.ne'⟩⟩
  have hmul := Finset.prod_dvd_prod_of_subset f.divisors (m.divisors.erase m) (cyclotomicHomog α β) hsub
  obtain ⟨q, hq⟩ := hmul
  refine ⟨q, ?_⟩
  have hprod_eq :
      (∏ d ∈ m.divisors.erase m, cyclotomicHomog α β d) * cyclotomicHomog α β m =
        ∏ d ∈ m.divisors, cyclotomicHomog α β d :=
    Finset.prod_erase_mul m.divisors (cyclotomicHomog α β) (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)
  calc
    ∏ d ∈ m.divisors, cyclotomicHomog α β d
      = (∏ d ∈ m.divisors.erase m, cyclotomicHomog α β d) * cyclotomicHomog α β m := hprod_eq.symm
    _ = ((∏ d ∈ f.divisors, cyclotomicHomog α β d) * q) * cyclotomicHomog α β m := by rw [← hq]
    _ = (∏ d ∈ f.divisors, cyclotomicHomog α β d) * cyclotomicHomog α β m * q := by ring

theorem cyclotomicHomog_ne_zero_of_ratio_not_isOfFinOrder {L : Type*} [Field L] [NumberField L]
    {α β : 𝓞 L} (hβ : β ≠ 0) (hord : ¬ IsOfFinOrder ((α : L) / (β : L)))
    {m : ℕ} (hm : 0 < m) :
    cyclotomicHomog α β m ≠ 0 := by
  have hβL : (β : L) ≠ 0 := fun h => hβ (Subtype.ext h)
  intro h0
  have hdvd : cyclotomicHomog α β m ∣ α ^ m - β ^ m := cyclotomicHomog_dvd_pow_sub_pow hβ hm
  rw [h0, zero_dvd_iff, sub_eq_zero] at hdvd
  apply hord
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m hβL)]
  exact congrArg (algebraMap (𝓞 L) L) hdvd

end HomogeneousCyclotomic

section ContractionAndOrder

lemma finPlace_absNorm_pos {K : Type*} [Field K] [NumberField K] (𝔭 : FinPlace K) :
    0 < Ideal.absNorm 𝔭.asIdeal := by
  rw [FinPlace.absNorm_eq]
  exact pow_pos 𝔭.resPrime.property.pos _

/-- Pull back a finite place `𝔓 : FinPlace L` along `𝓞 K →+* 𝓞 L` to `FinPlace K`. -/
def finPlaceUnder {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (𝔓 : FinPlace L) : FinPlace K where
  asIdeal := 𝔓.asIdeal.under (𝓞 K)
  isPrime := Ideal.IsPrime.under (𝓞 K) 𝔓.asIdeal
  ne_bot := by
    have hnorm_pos : 0 < Ideal.absNorm 𝔓.asIdeal := finPlace_absNorm_pos 𝔓
    have hmem_L : ((Ideal.absNorm 𝔓.asIdeal : ℤ) : 𝓞 L) ∈ 𝔓.asIdeal := by
      have := Ideal.absNorm_mem 𝔓.asIdeal
      simpa using this
    have hne : (Ideal.absNorm 𝔓.asIdeal : 𝓞 K) ≠ 0 := by
      exact_mod_cast hnorm_pos.ne'
    intro hbot
    have hmem_K : (Ideal.absNorm 𝔓.asIdeal : 𝓞 K) ∈ 𝔓.asIdeal.under (𝓞 K) := by
      rw [Ideal.mem_under]
      simpa using hmem_L
    rw [hbot, Ideal.mem_bot] at hmem_K
    exact hne hmem_K

@[simp]
lemma mem_finPlaceUnder_iff {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (𝔓 : FinPlace L) (x : 𝓞 K) :
    x ∈ (finPlaceUnder 𝔓).asIdeal ↔ algebraMap (𝓞 K) (𝓞 L) x ∈ 𝔓.asIdeal :=
  Iff.rfl

lemma finPlaceUnder_sq_le {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (𝔓 : FinPlace L) {x : 𝓞 K}
    (hx : x ∈ (finPlaceUnder 𝔓).asIdeal ^ 2) :
    algebraMap (𝓞 K) (𝓞 L) x ∈ 𝔓.asIdeal ^ 2 := by
  have hmap : (finPlaceUnder 𝔓).asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≤ 𝔓.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have hmap2 : ((finPlaceUnder 𝔓).asIdeal ^ 2).map (algebraMap (𝓞 K) (𝓞 L)) ≤ 𝔓.asIdeal ^ 2 := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hmap 2
  exact hmap2 (Ideal.mem_map_of_mem _ hx)

/-- Existence of a positive index `m` with `lucasU P Q m ∈ 𝔭.asIdeal`. -/
def HasLucasRank {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (𝔭 : FinPlace K) : Prop :=
  ∃ m : ℕ, 0 < m ∧ lucasU P Q m ∈ 𝔭.asIdeal

/-- Rank of apparition `ω_U(𝔭)`: the least `m ≥ 1` such that `lucasU P Q m ∈ 𝔭.asIdeal`. -/
noncomputable def rankOfApparition {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (𝔭 : FinPlace K) : ℕ :=
  if h : HasLucasRank P Q 𝔭 then Nat.find h else 0

/-- A finite place `𝔭 : FinPlace K` is **Lucas non-Wieferich** for `(P, Q)` if `Q ∉ 𝔭.asIdeal`,
`lucasDisc P Q ∉ 𝔭.asIdeal`, and `lucasU P Q (rankOfApparition P Q 𝔭) ∉ 𝔭.asIdeal ^ 2`. -/
def IsLucasNonWieferichPlace {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (𝔭 : FinPlace K) : Prop :=
  Q ∉ 𝔭.asIdeal ∧ lucasDisc P Q ∉ 𝔭.asIdeal ∧
    lucasU P Q (rankOfApparition P Q 𝔭) ∉ 𝔭.asIdeal ^ 2

lemma finite_quotient_of_finPlace {K : Type*} [Field K] [NumberField K] (𝔭 : FinPlace K) :
    Finite (𝓞 K ⧸ 𝔭.asIdeal) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  exact (finPlace_absNorm_pos 𝔭).ne'

lemma natCard_quotient_eq_absNorm {K : Type*} [Field K] [NumberField K] (𝔭 : FinPlace K) :
    Nat.card (𝓞 K ⧸ 𝔭.asIdeal) = Ideal.absNorm 𝔭.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- Norm monotonicity under finite-place contraction: `Nm_K(𝔓 ∩ 𝓞_K) ≤ Nm_L(𝔓)` because
`𝓞 K ⧸ 𝔭.asIdeal ↪ 𝓞 L ⧸ 𝔓.asIdeal` is an injective field homomorphism between finite fields. -/
lemma absNorm_finPlaceUnder_le {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (𝔓 : FinPlace L) :
    Ideal.absNorm (finPlaceUnder (K := K) 𝔓).asIdeal ≤ Ideal.absNorm 𝔓.asIdeal := by
  set 𝔭 := finPlaceUnder (K := K) 𝔓
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : 𝔓.asIdeal.IsMaximal := 𝔓.isMaximal
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 L ⧸ 𝔓.asIdeal) := Ideal.Quotient.field 𝔓.asIdeal
  have : Finite (𝓞 L ⧸ 𝔓.asIdeal) := finite_quotient_of_finPlace 𝔓
  let φ : (𝓞 K ⧸ 𝔭.asIdeal) →+* (𝓞 L ⧸ 𝔓.asIdeal) :=
    Ideal.Quotient.lift 𝔭.asIdeal
      ((Ideal.Quotient.mk 𝔓.asIdeal).comp (algebraMap (𝓞 K) (𝓞 L)))
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_finPlaceUnder_iff 𝔓 x).mp hx))
  rw [← natCard_quotient_eq_absNorm 𝔭, ← natCard_quotient_eq_absNorm 𝔓]
  exact Nat.card_le_card_of_injective φ φ.injective

/-- Residue unit in `(𝓞 L ⧸ 𝔓.asIdeal)ˣ` for an element `γ ∉ 𝔓.asIdeal`. -/
noncomputable def lucasResidueUnit {L : Type*} [Field L] [NumberField L]
    {γ : 𝓞 L} {𝔓 : FinPlace L} (hγ : γ ∉ 𝔓.asIdeal) :
    (𝓞 L ⧸ 𝔓.asIdeal)ˣ :=
  have : 𝔓.asIdeal.IsMaximal := 𝔓.isMaximal
  letI : Field (𝓞 L ⧸ 𝔓.asIdeal) := Ideal.Quotient.field 𝔓.asIdeal
  Units.mk0 (Ideal.Quotient.mk 𝔓.asIdeal γ)
    (fun h => hγ (Ideal.Quotient.eq_zero_iff_mem.mp h))

/-- Frobenius dichotomy on the residue field `𝓞 L ⧸ 𝔓.asIdeal`:
if `α, β : 𝓞 L` are roots of `X ^ 2 - P X + Q` with `Q ∉ 𝔭.asIdeal`, and
`q := Ideal.absNorm 𝔭.asIdeal`, then `u := α_bar * β_bar⁻¹` satisfies either
`u ^ (q - 1) = 1` or `u ^ (q + 1) = 1`. -/
theorem frobenius_ratio_pow_dichotomy {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q)
    {𝔓 : FinPlace L}
    (hQ : Q ∉ (finPlaceUnder 𝔓).asIdeal) :
    let 𝔭 := finPlaceUnder (K := K) 𝔓
    have hα : α ∉ 𝔓.asIdeal := fun h => hQ ((mem_finPlaceUnder_iff 𝔓 Q).mpr (by
      rw [← hprod]; exact 𝔓.asIdeal.mul_mem_right β h))
    have hβ : β ∉ 𝔓.asIdeal := fun h => hQ ((mem_finPlaceUnder_iff 𝔓 Q).mpr (by
      rw [← hprod]; exact 𝔓.asIdeal.mul_mem_left α h))
    let u := lucasResidueUnit hα * (lucasResidueUnit hβ)⁻¹
    u ^ (Ideal.absNorm 𝔭.asIdeal - 1) = 1 ∨ u ^ (Ideal.absNorm 𝔭.asIdeal + 1) = 1 := by
  intro 𝔭 hα hβ u
  have : 𝔓.asIdeal.IsMaximal := 𝔓.isMaximal
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 L ⧸ 𝔓.asIdeal) := Ideal.Quotient.field 𝔓.asIdeal
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := finite_quotient_of_finPlace 𝔭
  have : Finite (𝓞 L ⧸ 𝔓.asIdeal) := finite_quotient_of_finPlace 𝔓
  let _ : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  let _ : Fintype (𝓞 L ⧸ 𝔓.asIdeal) := Fintype.ofFinite _
  set q : ℕ := Ideal.absNorm 𝔭.asIdeal
  have hq_pos : 0 < q := finPlace_absNorm_pos 𝔭
  have hchar_K : ringChar (𝓞 K ⧸ 𝔭.asIdeal) = ringChar (𝓞 L ⧸ 𝔓.asIdeal) := by
    let φ : (𝓞 K ⧸ 𝔭.asIdeal) →+* (𝓞 L ⧸ 𝔓.asIdeal) :=
      Ideal.Quotient.lift 𝔭.asIdeal
        ((Ideal.Quotient.mk 𝔓.asIdeal).comp (algebraMap (𝓞 K) (𝓞 L)))
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_finPlaceUnder_iff 𝔓 x).mp hx))
    have : CharP (𝓞 L ⧸ 𝔓.asIdeal) (ringChar (𝓞 L ⧸ 𝔓.asIdeal)) := ringChar.charP _
    have : CharP (𝓞 K ⧸ 𝔭.asIdeal) (ringChar (𝓞 L ⧸ 𝔓.asIdeal)) :=
      (RingHom.charP_iff_charP φ (ringChar (𝓞 L ⧸ 𝔓.asIdeal))).mpr inferInstance
    exact ringChar.eq (𝓞 K ⧸ 𝔭.asIdeal) (ringChar (𝓞 L ⧸ 𝔓.asIdeal))
  -- In `F := 𝓞 L ⧸ 𝔓.asIdeal`, `x ↦ x ^ q` fixes the image of `𝓞 K ⧸ 𝔭.asIdeal`.
  have hpow_q_fixed : ∀ c : 𝓞 K,
      (Ideal.Quotient.mk 𝔓.asIdeal (algebraMap (𝓞 K) (𝓞 L) c)) ^ q =
        Ideal.Quotient.mk 𝔓.asIdeal (algebraMap (𝓞 K) (𝓞 L) c) := by
    intro c
    let xK : 𝓞 K ⧸ 𝔭.asIdeal := Ideal.Quotient.mk 𝔭.asIdeal c
    have hxK : xK ^ q = xK := by
      have hcard_K : Fintype.card (𝓞 K ⧸ 𝔭.asIdeal) = q := by
        rw [← Nat.card_eq_fintype_card, natCard_quotient_eq_absNorm]
      rw [← hcard_K]
      exact FiniteField.pow_card xK
    let φ : (𝓞 K ⧸ 𝔭.asIdeal) →+* (𝓞 L ⧸ 𝔓.asIdeal) :=
      Ideal.Quotient.lift 𝔭.asIdeal
        ((Ideal.Quotient.mk 𝔓.asIdeal).comp (algebraMap (𝓞 K) (𝓞 L)))
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_finPlaceUnder_iff 𝔓 x).mp hx))
    have hφ : φ xK = Ideal.Quotient.mk 𝔓.asIdeal (algebraMap (𝓞 K) (𝓞 L) c) := rfl
    rw [← hφ, ← map_pow, hxK]
  -- Let `a := mk α`, `b := mk β` in `F`.
  set a : 𝓞 L ⧸ 𝔓.asIdeal := Ideal.Quotient.mk 𝔓.asIdeal α
  set b : 𝓞 L ⧸ 𝔓.asIdeal := Ideal.Quotient.mk 𝔓.asIdeal β
  have hsumF : a + b = Ideal.Quotient.mk 𝔓.asIdeal (algebraMap (𝓞 K) (𝓞 L) P) := by
    change Ideal.Quotient.mk 𝔓.asIdeal α + Ideal.Quotient.mk 𝔓.asIdeal β = _
    rw [← map_add, hsum]
  have hprodF : a * b = Ideal.Quotient.mk 𝔓.asIdeal (algebraMap (𝓞 K) (𝓞 L) Q) := by
    change Ideal.Quotient.mk 𝔓.asIdeal α * Ideal.Quotient.mk 𝔓.asIdeal β = _
    rw [← map_mul, hprod]
  -- `x ↦ x ^ q` is additive on `𝓞 L ⧸ 𝔓.asIdeal` because `q = p ^ n` where `p = ringChar`.
  have hq_pow_hom : ∀ x y : 𝓞 L ⧸ 𝔓.asIdeal, (x + y) ^ q = x ^ q + y ^ q := by
    intro x y
    have : CharP (𝓞 L ⧸ 𝔓.asIdeal) (ringChar (𝓞 L ⧸ 𝔓.asIdeal)) := ringChar.charP _
    have hchar_p : (ringChar (𝓞 L ⧸ 𝔓.asIdeal)).Prime :=
      CharP.char_is_prime (𝓞 L ⧸ 𝔓.asIdeal) (ringChar (𝓞 L ⧸ 𝔓.asIdeal))
    have : Fact (ringChar (𝓞 L ⧸ 𝔓.asIdeal)).Prime := ⟨hchar_p⟩
    have : CharP (𝓞 K ⧸ 𝔭.asIdeal) (ringChar (𝓞 K ⧸ 𝔭.asIdeal)) := ringChar.charP _
    obtain ⟨n, hn⟩ := FiniteField.card (𝓞 K ⧸ 𝔭.asIdeal) (ringChar (𝓞 K ⧸ 𝔭.asIdeal))
    have hcard_K : Fintype.card (𝓞 K ⧸ 𝔭.asIdeal) = q := by
      rw [← Nat.card_eq_fintype_card, natCard_quotient_eq_absNorm]
    have hq_eq : q = (ringChar (𝓞 L ⧸ 𝔓.asIdeal)) ^ (n : ℕ) := by
      rw [← hcard_K, hn.2, hchar_K]
    rw [hq_eq]
    induction (n : ℕ) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih,
        add_pow_char (R := 𝓞 L ⧸ 𝔓.asIdeal)]
  -- Since `P_bar ^ q = P_bar` and `Q_bar ^ q = Q_bar`, `a ^ q` and `b ^ q` are roots of `(X - a)(X - b)`.
  have hroot_aq : (a ^ q - a) * (a ^ q - b) = 0 := by
    have heq1 : a ^ 2 + a * b = (a + b) * a := by ring
    have heq2 : (a ^ 2 + a * b) ^ q = ((a + b) * a) ^ q := congrArg (· ^ q) heq1
    rw [hq_pow_hom, ← pow_mul, mul_comm 2 q, pow_mul, mul_pow, ← mul_pow a b q,
      hprodF, hpow_q_fixed Q, ← hprodF, mul_pow, hsumF, hpow_q_fixed P, ← hsumF] at heq2
    calc
      (a ^ q - a) * (a ^ q - b) = (a ^ q) ^ 2 + a * b - (a + b) * a ^ q := by ring
      _ = 0 := sub_eq_zero.mpr heq2
  have haq_or : a ^ q = a ∨ a ^ q = b := by
    rcases mul_eq_zero.mp hroot_aq with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have ha_ne_zero : a ≠ 0 := by
    intro h
    exact hα (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hb_ne_zero : b ≠ 0 := by
    intro h
    exact hβ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hbq_eq : (a ^ q = a → b ^ q = b) ∧ (a ^ q = b → b ^ q = a) := by
    have hprod_q : a ^ q * b ^ q = a * b := by
      rw [← mul_pow, hprodF, hpow_q_fixed Q, ← hprodF]
    refine ⟨fun haq => ?_, fun haq => ?_⟩
    · rw [haq] at hprod_q
      exact mul_left_cancel₀ ha_ne_zero hprod_q
    · rw [haq] at hprod_q
      exact mul_left_cancel₀ hb_ne_zero (by rw [hprod_q, mul_comm])
  -- Convert `a ^ q`, `b ^ q` equations to `u ^ (q - 1) = 1` or `u ^ (q + 1) = 1`.
  have hu_val : (u : 𝓞 L ⧸ 𝔓.asIdeal) = a * b⁻¹ := rfl
  rcases haq_or with haq | haq
  · left
    have hbq := hbq_eq.1 haq
    have huq : u ^ q = u := by
      apply Units.ext
      push_cast
      rw [hu_val, mul_pow, inv_pow, haq, hbq]
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq_pos).symm
    rw [hq1, pow_succ] at huq
    exact mul_right_cancel (by rw [huq, one_mul])
  · right
    have hbq := hbq_eq.2 haq
    have huq : u ^ q = u⁻¹ := by
      apply Units.ext
      push_cast
      rw [hu_val, mul_pow, inv_pow, haq, hbq, mul_inv_rev, inv_inv, mul_comm]
    rw [pow_succ, huq, inv_mul_cancel]

/-- First-order Taylor congruences modulo `I ^ 2` at a maximal ideal `I`:
if `y ∉ I`, `x - y ∈ I \ I ^ 2`, `0 < t`, and `(t : R) ∉ I`, then `x ^ t - y ^ t ∉ I ^ 2`. -/
lemma pow_sub_pow_not_mem_sq_of_not_mem_sq {R : Type*} [CommRing R]
    {I : Ideal R} (hmax : I.IsMaximal)
    {x y : R} (hy : y ∉ I) (hxy : x - y ∈ I) (hxy2 : x - y ∉ I ^ 2)
    {t : ℕ} (ht_pos : 0 < t) (ht : (t : R) ∉ I) :
    x ^ t - y ^ t ∉ I ^ 2 := by
  have hlin : ∀ k : ℕ, (x - y) ^ 2 ∣ (x ^ (k + 1) - y ^ (k + 1)) - ((k + 1 : ℕ) : R) * y ^ k * (x - y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hid :
          (x ^ (k + 2) - y ^ (k + 2)) - ((k + 2 : ℕ) : R) * y ^ (k + 1) * (x - y) =
            x * ((x ^ (k + 1) - y ^ (k + 1)) - ((k + 1 : ℕ) : R) * y ^ k * (x - y)) +
              ((k + 1 : ℕ) : R) * y ^ k * (x - y) ^ 2 := by
        push_cast
        simp only [pow_succ]
        ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right ih x) (dvd_mul_left _ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
  intro hpow2
  obtain ⟨c_rem, hrem⟩ := hlin k
  have hd2 : (x - y) ^ 2 ∈ I ^ 2 := by
    rw [sq, sq]
    exact Ideal.mul_mem_mul hxy hxy
  have hrem_mem : (x ^ (k + 1) - y ^ (k + 1)) - ((k + 1 : ℕ) : R) * y ^ k * (x - y) ∈ I ^ 2 := by
    rw [hrem]
    exact (I ^ 2).mul_mem_right c_rem hd2
  have hv_mul : (((k + 1 : ℕ) : R) * y ^ k) * (x - y) ∈ I ^ 2 := by
    have hsub := (I ^ 2).sub_mem hpow2 hrem_mem
    simpa [sub_sub_cancel] using hsub
  set v : R := ((k + 1 : ℕ) : R) * y ^ k
  have hprime : I.IsPrime := hmax.isPrime
  have hyk : y ^ k ∉ I := by
    intro hmem
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact hprime.ne_top (I.eq_top_iff_one.mpr (by simpa using hmem))
    · exact hy (hprime.mem_of_pow_mem k hmem)
  have hv_not_mem : v ∉ I := fun h =>
    (hprime.mem_or_mem h).elim ht hyk
  have : Ideal.IsMaximal I := hmax
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  have hv0 : Ideal.Quotient.mk I v ≠ 0 := fun h => hv_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I v)⁻¹
  have h1cv : 1 - c * v ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_one, map_mul, hc, inv_mul_cancel₀ hv0, sub_self])
  apply hxy2
  have hid2 : x - y = (1 - c * v) * (x - y) + c * (v * (x - y)) := by ring
  rw [hid2]
  refine (I ^ 2).add_mem ?_ ((I ^ 2).mul_mem_left c hv_mul)
  rw [sq]
  exact Ideal.mul_mem_mul h1cv hxy

/-- **Unconditional Lucas place-order and Frobenius dichotomy**:
At any finite place `𝔓` of `L` contracting to `𝔭` of `K` with `Q ∉ 𝔭.asIdeal` and
`lucasDisc P Q ∉ 𝔭.asIdeal`, if `cyclotomicHomog α β m ∈ 𝔓.asIdeal` and
`α ^ m - β ^ m ∉ 𝔓.asIdeal ^ 2`, then:
1. `rankOfApparition P Q 𝔭 = m`,
2. `IsLucasNonWieferichPlace P Q 𝔭`, and
3. Either `m ∣ Nm_K(𝔭) - 1` with `lucasU P Q (Nm_K(𝔭) - 1) ∈ 𝔭 \ 𝔭²`, or
   `m ∣ Nm_K(𝔭) + 1` with `lucasU P Q (Nm_K(𝔭) + 1) ∈ 𝔭 \ 𝔭²`. -/
theorem unitary_lucas_place_order_and_nonWieferich {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q)
    {m : ℕ} (hm : 0 < m)
    {𝔓 : FinPlace L}
    (hQ : Q ∉ (finPlaceUnder 𝔓).asIdeal)
    (hΔ : lucasDisc P Q ∉ (finPlaceUnder 𝔓).asIdeal)
    (hΦ : cyclotomicHomog α β m ∈ 𝔓.asIdeal)
    (hunit : α ^ m - β ^ m ∉ 𝔓.asIdeal ^ 2) :
    let 𝔭 := finPlaceUnder (K := K) 𝔓
    rankOfApparition P Q 𝔭 = m ∧
      IsLucasNonWieferichPlace P Q 𝔭 ∧
      ((m ∣ Ideal.absNorm 𝔭.asIdeal - 1 ∧
          lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∈ 𝔭.asIdeal ∧
          lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∉ 𝔭.asIdeal ^ 2) ∨
        (m ∣ Ideal.absNorm 𝔭.asIdeal + 1 ∧
          lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∈ 𝔭.asIdeal ∧
          lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∉ 𝔭.asIdeal ^ 2)) := by
  intro 𝔭
  have hα : α ∉ 𝔓.asIdeal := fun h => hQ ((mem_finPlaceUnder_iff 𝔓 Q).mpr (by
    rw [← hprod]; exact 𝔓.asIdeal.mul_mem_right β h))
  have hβ : β ∉ 𝔓.asIdeal := fun h => hQ ((mem_finPlaceUnder_iff 𝔓 Q).mpr (by
    rw [← hprod]; exact 𝔓.asIdeal.mul_mem_left α h))
  have hβ_ne : β ≠ 0 := fun h => hβ (h ▸ 𝔓.asIdeal.zero_mem)
  have hdiff_not_mem : α - β ∉ 𝔓.asIdeal := by
    intro h
    apply hΔ
    rw [mem_finPlaceUnder_iff (K := K), ← sq_sub_eq_lucasDisc hsum hprod, sq]
    exact 𝔓.asIdeal.mul_mem_left _ h
  -- `α ^ m - β ^ m ∈ 𝔓.asIdeal` because `cyclotomicHomog α β m ∣ α ^ m - β ^ m`.
  have hpow_m_mem : α ^ m - β ^ m ∈ 𝔓.asIdeal := by
    obtain ⟨q, hq⟩ := cyclotomicHomog_dvd_pow_sub_pow hβ_ne hm
    rw [hq]
    exact 𝔓.asIdeal.mul_mem_right q hΦ
  -- For any `k`, `α ^ k - β ^ k ∈ 𝔓.asIdeal ↔ lucasU P Q k ∈ 𝔭.asIdeal`.
  have hmem_iff : ∀ k : ℕ, α ^ k - β ^ k ∈ 𝔓.asIdeal ↔ lucasU P Q k ∈ 𝔭.asIdeal := by
    intro k
    rw [mem_finPlaceUnder_iff (K := K), ← binet_lucasU hsum hprod k]
    constructor
    · intro h
      rcases 𝔓.isPrime.mem_or_mem h with h1 | h2
      · exact False.elim (hdiff_not_mem h1)
      · exact h2
    · intro h
      exact 𝔓.asIdeal.mul_mem_left _ h
  have hUm_mem : lucasU P Q m ∈ 𝔭.asIdeal := (hmem_iff m).mp hpow_m_mem
  have hhas : HasLucasRank P Q 𝔭 := ⟨m, hm, hUm_mem⟩
  set r : ℕ := rankOfApparition P Q 𝔭
  have hr_spec : 0 < r ∧ lucasU P Q r ∈ 𝔭.asIdeal := by
    simpa [r, rankOfApparition, hhas] using Nat.find_spec hhas
  have hr_le : r ≤ m := by
    simpa [r, rankOfApparition, hhas] using Nat.find_min' hhas ⟨hm, hUm_mem⟩
  -- Let `u := lucasResidueUnit hα * (lucasResidueUnit hβ)⁻¹` in `(𝓞 L ⧸ 𝔓.asIdeal)ˣ`.
  have : 𝔓.asIdeal.IsMaximal := 𝔓.isMaximal
  let u := lucasResidueUnit hα * (lucasResidueUnit hβ)⁻¹
  have hu_pow_iff : ∀ k : ℕ, u ^ k = 1 ↔ α ^ k - β ^ k ∈ 𝔓.asIdeal := by
    intro k
    constructor
    · intro hk
      have hk' : (lucasResidueUnit hα) ^ k = (lucasResidueUnit hβ) ^ k := by
        have := congrArg (· * (lucasResidueUnit hβ) ^ k) hk
        simpa [u, mul_pow, inv_pow, mul_assoc] using this
      have hk'' : (Ideal.Quotient.mk 𝔓.asIdeal α) ^ k = (Ideal.Quotient.mk 𝔓.asIdeal β) ^ k := by
        exact congrArg Units.val hk'
      rw [← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub] at hk''
      exact Ideal.Quotient.eq_zero_iff_mem.mp hk''
    · intro hk
      have hk'' : Ideal.Quotient.mk 𝔓.asIdeal (α ^ k - β ^ k) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hk
      rw [map_sub, sub_eq_zero, map_pow, map_pow] at hk''
      have hk' : (lucasResidueUnit hα) ^ k = (lucasResidueUnit hβ) ^ k := Units.ext hk''
      rw [mul_pow, inv_pow, hk', mul_inv_cancel]
  have hum : u ^ m = 1 := (hu_pow_iff m).mpr hpow_m_mem
  have hur : u ^ r = 1 := (hu_pow_iff r).mpr ((hmem_iff r).mpr hr_spec.2)
  have hord_dvd_r : orderOf u ∣ r := orderOf_dvd_iff_pow_eq_one.mpr hur
  have hord_pos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hum⟩)
  have hr_dvd_ord : r ≤ orderOf u := by
    have hUord : lucasU P Q (orderOf u) ∈ 𝔭.asIdeal :=
      (hmem_iff (orderOf u)).mp ((hu_pow_iff (orderOf u)).mp (pow_orderOf_eq_one u))
    simpa [r, rankOfApparition, hhas] using Nat.find_min' hhas ⟨hord_pos, hUord⟩
  have hr_eq_ord : r = orderOf u := le_antisymm hr_dvd_ord (Nat.le_of_dvd hr_spec.1 hord_dvd_r)
  have hr_dvd_m : r ∣ m := hr_eq_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hum
  -- Rule out `r < m`: if `r < m`, `(α ^ r - β ^ r) * Φ_m(α, β) ∣ α ^ m - β ^ m` puts `α ^ m - β ^ m ∈ 𝔓^2`.
  have hr_eq_m : r = m := by
    by_contra hne
    have hr_lt : r < m := lt_of_le_of_ne hr_le hne
    obtain ⟨q, hq⟩ := pow_sub_pow_mul_cyclotomicHomog_dvd hβ_ne hr_spec.1 hr_dvd_m hr_lt
    apply hunit
    rw [hq, sq]
    exact (𝔓.asIdeal * 𝔓.asIdeal).mul_mem_right q
      (Ideal.mul_mem_mul ((hmem_iff r).mpr hr_spec.2) hΦ)
  have hβm_not_mem : β ^ m ∉ 𝔓.asIdeal := fun h => hβ (𝔓.isPrime.mem_of_pow_mem m h)
  have hq_gt1 : 1 < Ideal.absNorm 𝔭.asIdeal := one_lt_absNorm_of_finPlace 𝔭
  have hq_mem_K : ((Ideal.absNorm 𝔭.asIdeal : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal := by
    simpa using Ideal.absNorm_mem 𝔭.asIdeal
  refine ⟨hr_eq_m, ⟨hQ, hΔ, ?_⟩, ?_⟩
  · intro hUm_sq
    apply hunit
    rw [← hr_eq_m, ← binet_lucasU hsum hprod r]
    exact (𝔓.asIdeal ^ 2).mul_mem_left _ (finPlaceUnder_sq_le 𝔓 hUm_sq)
  · have hm_eq_ord : m = orderOf u := hr_eq_m ▸ hr_eq_ord
    rcases frobenius_ratio_pow_dichotomy hsum hprod hQ with h | h
    · left
      have hdvd : m ∣ Ideal.absNorm 𝔭.asIdeal - 1 := by
        rw [hm_eq_ord]
        exact orderOf_dvd_iff_pow_eq_one.mpr h
      have hU_mem : lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∈ 𝔭.asIdeal :=
        (hmem_iff _).mp ((hu_pow_iff _).mp h)
      have ⟨t, ht_eq⟩ := hdvd
      have ht_pos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · omega
        · exact hpos
      have ht_not_mem : (t : 𝓞 L) ∉ 𝔓.asIdeal := by
        intro ht_mem
        have ht_K : (t : 𝓞 K) ∈ 𝔭.asIdeal := by
          rw [mem_finPlaceUnder_iff (K := K), map_natCast]
          exact ht_mem
        have h1_eq : (m : 𝓞 K) * (t : 𝓞 K) + 1 = (Ideal.absNorm 𝔭.asIdeal : 𝓞 K) := by
          have hnat : m * t + 1 = Ideal.absNorm 𝔭.asIdeal := by omega
          exact_mod_cast hnat
        have h1_mem : (1 : 𝓞 K) ∈ 𝔭.asIdeal := by
          have : (Ideal.absNorm 𝔭.asIdeal : 𝓞 K) - (m : 𝓞 K) * (t : 𝓞 K) ∈ 𝔭.asIdeal :=
            𝔭.asIdeal.sub_mem hq_mem_K (𝔭.asIdeal.mul_mem_left _ ht_K)
          rwa [← h1_eq, add_sub_cancel_left] at this
        exact 𝔭.isPrime.ne_top (𝔭.asIdeal.eq_top_iff_one.mpr h1_mem)
      have hpow_not_sq : α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - β ^ (Ideal.absNorm 𝔭.asIdeal - 1) ∉ 𝔓.asIdeal ^ 2 := by
        rw [ht_eq, pow_mul, pow_mul]
        exact pow_sub_pow_not_mem_sq_of_not_mem_sq 𝔓.isMaximal hβm_not_mem hpow_m_mem hunit ht_pos ht_not_mem
      refine ⟨hdvd, hU_mem, fun hUsq => hpow_not_sq ?_⟩
      rw [← binet_lucasU hsum hprod]
      exact (𝔓.asIdeal ^ 2).mul_mem_left _ (finPlaceUnder_sq_le 𝔓 hUsq)
    · right
      have hdvd : m ∣ Ideal.absNorm 𝔭.asIdeal + 1 := by
        rw [hm_eq_ord]
        exact orderOf_dvd_iff_pow_eq_one.mpr h
      have hU_mem : lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∈ 𝔭.asIdeal :=
        (hmem_iff _).mp ((hu_pow_iff _).mp h)
      have ⟨t, ht_eq⟩ := hdvd
      have ht_pos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · omega
        · exact hpos
      have ht_not_mem : (t : 𝓞 L) ∉ 𝔓.asIdeal := by
        intro ht_mem
        have ht_K : (t : 𝓞 K) ∈ 𝔭.asIdeal := by
          rw [mem_finPlaceUnder_iff (K := K), map_natCast]
          exact ht_mem
        have h1_eq : (m : 𝓞 K) * (t : 𝓞 K) = (Ideal.absNorm 𝔭.asIdeal : 𝓞 K) + 1 := by
          have hnat : m * t = Ideal.absNorm 𝔭.asIdeal + 1 := ht_eq.symm
          exact_mod_cast hnat
        have h1_mem : (1 : 𝓞 K) ∈ 𝔭.asIdeal := by
          have : (m : 𝓞 K) * (t : 𝓞 K) - (Ideal.absNorm 𝔭.asIdeal : 𝓞 K) ∈ 𝔭.asIdeal :=
            𝔭.asIdeal.sub_mem (𝔭.asIdeal.mul_mem_left _ ht_K) hq_mem_K
          rwa [h1_eq, add_sub_cancel_left] at this
        exact 𝔭.isPrime.ne_top (𝔭.asIdeal.eq_top_iff_one.mpr h1_mem)
      have hpow_not_sq : α ^ (Ideal.absNorm 𝔭.asIdeal + 1) - β ^ (Ideal.absNorm 𝔭.asIdeal + 1) ∉ 𝔓.asIdeal ^ 2 := by
        rw [ht_eq, pow_mul, pow_mul]
        exact pow_sub_pow_not_mem_sq_of_not_mem_sq 𝔓.isMaximal hβm_not_mem hpow_m_mem hunit ht_pos ht_not_mem
      refine ⟨hdvd, hU_mem, fun hUsq => hpow_not_sq ?_⟩
      rw [← binet_lucasU hsum hprod]
      exact (𝔓.asIdeal ^ 2).mul_mem_left _ (finPlaceUnder_sq_le 𝔓 hUsq)

/-- **Degenerate Lucas pairs have only finitely many Lucas non-Wieferich places**:
if `Q = 0`, `lucasDisc P Q = 0`, or `(α : L) / (β : L)` is a root of unity, then
`{𝔭 : FinPlace K | IsLucasNonWieferichPlace P Q 𝔭}` is finite. -/
theorem finite_lucasNonWieferichPlaces_of_degenerate {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q)
    (hdeg : Q = 0 ∨ lucasDisc P Q = 0 ∨ IsOfFinOrder ((α : L) / (β : L))) :
    {𝔭 : FinPlace K | IsLucasNonWieferichPlace P Q 𝔭}.Finite := by
  rcases hdeg with rfl | hΔ0 | hord
  · have hempty : {𝔭 : FinPlace K | IsLucasNonWieferichPlace P (0 : 𝓞 K) 𝔭} = ∅ := by
      ext 𝔭
      simp [IsLucasNonWieferichPlace]
    rw [hempty]
    exact Set.finite_empty
  · have hempty : {𝔭 : FinPlace K | IsLucasNonWieferichPlace P Q 𝔭} = ∅ := by
      ext 𝔭
      simp [IsLucasNonWieferichPlace, hΔ0]
    rw [hempty]
    exact Set.finite_empty
  · by_cases hQ0 : Q = 0
    · subst hQ0
      have hempty : {𝔭 : FinPlace K | IsLucasNonWieferichPlace P (0 : 𝓞 K) 𝔭} = ∅ := by
        ext 𝔭; simp [IsLucasNonWieferichPlace]
      rw [hempty]; exact Set.finite_empty
    by_cases hΔ : lucasDisc P Q = 0
    · have hempty : {𝔭 : FinPlace K | IsLucasNonWieferichPlace P Q 𝔭} = ∅ := by
        ext 𝔭; simp [IsLucasNonWieferichPlace, hΔ]
      rw [hempty]; exact Set.finite_empty
    have hβL : (β : L) ≠ 0 := by
      intro h0
      have hQL : algebraMap (𝓞 K) (𝓞 L) Q = 0 := by
        rw [← hprod]
        apply Subtype.ext
        change (α : L) * (β : L) = 0
        rw [h0, mul_zero]
      exact hQ0 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) (by simpa using hQL))
    obtain ⟨d, hd_pos, hd_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hord
    have hpow_eq : α ^ d = β ^ d := by
      apply Subtype.ext
      change (α : L) ^ d = (β : L) ^ d
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero d hβL)] at hd_pow
      exact hd_pow
    have hUd0 : lucasU P Q d = 0 := by
      have hbin : (α - β) * algebraMap (𝓞 K) (𝓞 L) (lucasU P Q d) = 0 := by
        rw [binet_lucasU hsum hprod d, hpow_eq, sub_self]
      have hdiff_ne : α - β ≠ 0 := by
        intro h0
        apply hΔ
        have h0' : algebraMap (𝓞 K) (𝓞 L) (lucasDisc P Q) = 0 := by
          rw [← sq_sub_eq_lucasDisc hsum hprod, h0, zero_pow two_ne_zero]
        exact FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) (by simpa using h0')
      have hmap0 : algebraMap (𝓞 K) (𝓞 L) (lucasU P Q d) = 0 :=
        (mul_eq_zero.mp hbin).resolve_left hdiff_ne
      exact FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) (by simpa using hmap0)
    -- Every `𝔭` in the set has `1 ≤ r ≤ d` with `lucasU P Q r ≠ 0` and `lucasU P Q r ∈ 𝔭.asIdeal`.
    have hsub :
        {𝔭 : FinPlace K | IsLucasNonWieferichPlace P Q 𝔭} ⊆
          ⋃ r ∈ (Finset.Icc 1 d).filter (fun r => lucasU P Q r ≠ 0),
            {𝔭 : FinPlace K | lucasU P Q r ∈ 𝔭.asIdeal} := by
      intro 𝔭 h𝔭
      have hhas : HasLucasRank P Q 𝔭 := ⟨d, hd_pos, by rw [hUd0]; exact 𝔭.asIdeal.zero_mem⟩
      set r := rankOfApparition P Q 𝔭
      have hr_spec : 0 < r ∧ lucasU P Q r ∈ 𝔭.asIdeal := by
        simpa [r, rankOfApparition, hhas] using Nat.find_spec hhas
      have hr_le : r ≤ d := by
        simpa [r, rankOfApparition, hhas] using Nat.find_min' hhas ⟨hd_pos, by rw [hUd0]; exact 𝔭.asIdeal.zero_mem⟩
      have hUr_ne : lucasU P Q r ≠ 0 := by
        intro h0
        apply h𝔭.2.2
        change lucasU P Q r ∈ 𝔭.asIdeal ^ 2
        rw [h0]
        exact (𝔭.asIdeal ^ 2).zero_mem
      refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨?_, hr_spec.2⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_spec.1, hr_le⟩, hUr_ne⟩)
    refine Set.Finite.subset ?_ hsub
    refine Finset.finite_toSet _ |>.biUnion fun r hr => ?_
    have hUr_ne : lucasU P Q r ≠ 0 := (Finset.mem_filter.mp hr).2
    have hUrK_ne : ((lucasU P Q r : 𝓞 K) : K) ≠ 0 := fun h => hUr_ne (Subtype.ext h)
    have hfin_supp : {v : Place K | v.abv (lucasU P Q r : K) ≠ 1}.Finite :=
      Filter.eventually_cofinite.mp (Place.eventually_one hUrK_ne)
    refine (hfin_supp.preimage (fun _ _ _ _ h => Place.fin.inj h)).subset ?_
    intro 𝔭 hmem
    change (Place.fin 𝔭).abv (lucasU P Q r : K) ≠ 1
    rw [Place.abv_fin]
    exact ((FinPlace.abv_lt_one_iff 𝔭 _).mpr hmem).ne

end ContractionAndOrder

end TruthMines.NumberFieldLucasNonWieferich
