import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TruthMines.NumberFieldNonWieferich.Arith.Place.Budget

/-!
# Cyclotomic Multiplicative Order and Non-Wieferich Places over Arbitrary Number Fields

For an arbitrary algebraic number field `K` (`[Field K] [NumberField K]`, with **no** Galois or
unramifiedness hypotheses) and an algebraic integer `α : 𝓞 K`, a finite place
`𝔭 : FinPlace K` (`HeightOneSpectrum (𝓞 K)`) coprime to `α` (`α ∉ 𝔭.asIdeal`) satisfies Fermat's
little congruence `α ^ (Ideal.absNorm 𝔭.asIdeal - 1) ≡ 1 (mod 𝔭.asIdeal)`. The place `𝔭` is:

* **Wieferich in base `α`** (`IsWieferichPlace α 𝔭`) if `α ∉ 𝔭.asIdeal` and
  `α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∈ 𝔭.asIdeal ^ 2`;
* **non-Wieferich in base `α`** (`IsNonWieferichPlace α 𝔭`) if `α ∉ 𝔭.asIdeal` and
  `α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∉ 𝔭.asIdeal ^ 2`.

This module proves two unconditional structural theorems over every number field `K`:

1. **Unramified-free Unitary Cyclotomic Order & Non-Wieferich Theorem
   (`unitary_cyclotomic_place_order_and_nonWieferich`)**:
   Whenever `m ≥ 1`, `cyclotomicEval α m ∈ 𝔭.asIdeal`, `α ^ m - 1 ∈ 𝔭.asIdeal`, and
   `α ^ m - 1 ∉ 𝔭.asIdeal ^ 2`, the residue of `α` in `(𝓞 K ⧸ 𝔭.asIdeal)ˣ` is a unit of exact
   multiplicative order `m`, `m ∣ Ideal.absNorm 𝔭.asIdeal - 1`, and `IsNonWieferichPlace α 𝔭`
   holds (including at ramified primes `𝔭`, via `FinPlace.absNorm_eq`, `FinPlace.natCast_mem`,
   and maximal-ideal Bézout coprimality).
2. **Unconditional Finiteness for Zero and Roots of Unity
   (`finite_nonWieferichPlaces_of_zero_or_isOfFinOrder`)**:
   If `α = 0` or `IsOfFinOrder α`, then `{𝔭 : FinPlace K | IsNonWieferichPlace α 𝔭}` is finite.
-/

set_option autoImplicit false

namespace TruthMines.NumberFieldNonWieferich

open NumberField Polynomial
open TruthMines.NumberFieldNonWieferich.Arith
open scoped Classical BigOperators

section Definitions

variable {K : Type*} [Field K]

/-- A finite place `𝔭 : FinPlace K` is **Wieferich in base `α`** (`α : 𝓞 K`) if `α ∉ 𝔭.asIdeal`
and `α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∈ 𝔭.asIdeal ^ 2`. -/
def IsWieferichPlace [NumberField K] (α : 𝓞 K) (𝔭 : FinPlace K) : Prop :=
  α ∉ 𝔭.asIdeal ∧ α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∈ 𝔭.asIdeal ^ 2

/-- A finite place `𝔭 : FinPlace K` is **non-Wieferich in base `α`** (`α : 𝓞 K`) if `α ∉ 𝔭.asIdeal`
and `α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∉ 𝔭.asIdeal ^ 2`. -/
def IsNonWieferichPlace [NumberField K] (α : 𝓞 K) (𝔭 : FinPlace K) : Prop :=
  α ∉ 𝔭.asIdeal ∧ α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∉ 𝔭.asIdeal ^ 2

lemma IsNonWieferichPlace.not_mem_asIdeal [NumberField K] {α : 𝓞 K} {𝔭 : FinPlace K}
    (h : IsNonWieferichPlace α 𝔭) : α ∉ 𝔭.asIdeal :=
  h.1

lemma IsNonWieferichPlace.pow_sub_one_not_mem_sq [NumberField K] {α : 𝓞 K} {𝔭 : FinPlace K}
    (h : IsNonWieferichPlace α 𝔭) :
    α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∉ 𝔭.asIdeal ^ 2 :=
  h.2

lemma IsNonWieferichPlace.not_isWieferichPlace [NumberField K] {α : 𝓞 K} {𝔭 : FinPlace K}
    (h : IsNonWieferichPlace α 𝔭) : ¬ IsWieferichPlace α 𝔭 :=
  fun hw => h.2 hw.2

/-- Valuation characterization of `IsNonWieferichPlace` via the normalized place absolute value
`FinPlace.abv` and uniformizer step `FinPlace.step`. -/
lemma isNonWieferichPlace_iff_abv [NumberField K] {α : 𝓞 K} {𝔭 : FinPlace K} :
    IsNonWieferichPlace α 𝔭 ↔
      𝔭.abv (α : K) = 1 ∧
        𝔭.step ^ (-(2 : ℤ)) <
          𝔭.abv (((α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 : 𝓞 K) : K)) := by
  rw [IsNonWieferichPlace, ← FinPlace.abv_eq_one_iff, FinPlace.mem_pow_iff, not_le]
  norm_num

/-- Value of the `m`-th cyclotomic polynomial `Φ_m(X) ∈ ℤ[X]` at `α : 𝓞 K`. -/
noncomputable def cyclotomicEval (α : 𝓞 K) (m : ℕ) : 𝓞 K :=
  Polynomial.aeval α (Polynomial.cyclotomic m ℤ)

lemma prod_cyclotomicEval_eq_pow_sub_one {m : ℕ} (hm : 0 < m) (α : 𝓞 K) :
    ∏ r ∈ m.divisors, cyclotomicEval α r = α ^ m - 1 := by
  have hpoly := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℤ
  have heval := congrArg (Polynomial.aeval α) hpoly
  simpa [cyclotomicEval, map_prod, map_sub, map_pow] using heval

lemma cyclotomicEval_ne_zero_of_not_isOfFinOrder [NumberField K] {α : 𝓞 K}
    (hord : ¬ IsOfFinOrder α) {m : ℕ} (hm : 0 < m) :
    cyclotomicEval α m ≠ 0 := by
  have hpow_ne : α ^ m - 1 ≠ 0 := by
    intro hsub
    have hpow : α ^ m = 1 := sub_eq_zero.mp hsub
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩)
  rw [← prod_cyclotomicEval_eq_pow_sub_one hm α] at hpow_ne
  intro hzero
  apply hpow_ne
  exact Finset.prod_eq_zero (Nat.mem_divisors_self m hm.ne') hzero

/-- Proper-divisor product identity `(α ^ f - 1) * Φ_m(α) * Q = α ^ m - 1` whenever `f ∣ m` and
`1 ≤ f < m`. -/
lemma pow_sub_one_mul_cyclotomicEval_dvd_pow_sub_one (α : 𝓞 K) {f m : ℕ}
    (hf : 0 < f) (hdvd : f ∣ m) (hlt : f < m) :
    ∃ q : 𝓞 K, (α ^ f - 1) * cyclotomicEval α m * q = α ^ m - 1 := by
  have hm : 0 < m := hf.trans hlt
  have hsub_div : f.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' hdvd
  have hm_mem : m ∈ m.divisors := Nat.mem_divisors_self m hm.ne'
  have hm_not_f : m ∉ f.divisors := by
    intro hmem
    have hle : m ≤ f := Nat.le_of_dvd hf (Nat.dvd_of_mem_divisors hmem)
    omega
  have hins_sub : insert m f.divisors ⊆ m.divisors :=
    Finset.insert_subset_iff.mpr ⟨hm_mem, hsub_div⟩
  refine ⟨∏ r ∈ m.divisors \ insert m f.divisors, cyclotomicEval α r, ?_⟩
  have hsplit := (Finset.prod_sdiff hins_sub (f := fun r => cyclotomicEval α r)).symm
  rw [Finset.prod_insert hm_not_f, prod_cyclotomicEval_eq_pow_sub_one hf α,
    prod_cyclotomicEval_eq_pow_sub_one hm α] at hsplit
  rw [hsplit]
  ring

end Definitions

section ResidueOrderAndNonWieferich

variable {K : Type*} [Field K] [NumberField K]

noncomputable local instance instFieldResidueOfPlace (𝔭 : FinPlace K) :
    Field (𝓞 K ⧸ 𝔭.asIdeal) :=
  Ideal.Quotient.field 𝔭.asIdeal

lemma finite_quotient_of_finPlace (𝔭 : FinPlace K) : Finite (𝓞 K ⧸ 𝔭.asIdeal) := by
  have hpos : 0 < Ideal.absNorm 𝔭.asIdeal := by
    rw [𝔭.absNorm_eq]
    exact pow_pos 𝔭.resPrime.property.pos _
  exact (Ideal.absNorm_ne_zero_iff 𝔭.asIdeal).mp hpos.ne'

lemma natCard_quotient_eq_absNorm (𝔭 : FinPlace K) :
    Nat.card (𝓞 K ⧸ 𝔭.asIdeal) = Ideal.absNorm 𝔭.asIdeal :=
  rfl

/-- Unit in `(𝓞 K ⧸ 𝔭.asIdeal)ˣ` attached to `α ∉ 𝔭.asIdeal`. -/
noncomputable def residueUnit {α : 𝓞 K} {𝔭 : FinPlace K} (hα : α ∉ 𝔭.asIdeal) :
    (𝓞 K ⧸ 𝔭.asIdeal)ˣ :=
  Units.mk0 (Ideal.Quotient.mk 𝔭.asIdeal α) fun h0 =>
    hα (Ideal.Quotient.eq_zero_iff_mem.mp h0)

lemma residueUnit_pow_eq_one_iff {α : 𝓞 K} {𝔭 : FinPlace K} (hα : α ∉ 𝔭.asIdeal) (n : ℕ) :
    residueUnit hα ^ n = 1 ↔ α ^ n - 1 ∈ 𝔭.asIdeal := by
  rw [Units.ext_iff]
  have hval : ((residueUnit hα ^ n : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) : 𝓞 K ⧸ 𝔭.asIdeal) =
      (Ideal.Quotient.mk 𝔭.asIdeal) (α ^ n) := by
    rw [Units.val_pow_eq_pow_val, residueUnit, Units.val_mk0, map_pow]
  rw [hval, Units.val_one, ← map_one (Ideal.Quotient.mk 𝔭.asIdeal), Ideal.Quotient.eq]

lemma natCard_residueUnits (𝔭 : FinPlace K) :
    Nat.card (𝓞 K ⧸ 𝔭.asIdeal)ˣ = Ideal.absNorm 𝔭.asIdeal - 1 := by
  have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) := finite_quotient_of_finPlace 𝔭
  let e : Option (𝓞 K ⧸ 𝔭.asIdeal)ˣ ≃ (𝓞 K ⧸ 𝔭.asIdeal) :=
    { toFun := fun o => Option.elim o 0 fun u => (u : 𝓞 K ⧸ 𝔭.asIdeal)
      invFun := fun x => if hx : x = 0 then none else some (Units.mk0 x hx)
      left_inv := fun o => by
        cases o with
        | none => simp
        | some u => simp [u.ne_zero]
      right_inv := fun x => by
        by_cases hx : x = 0 <;> simp [hx] }
  have hcard_opt : Nat.card (Option (𝓞 K ⧸ 𝔭.asIdeal)ˣ) = Ideal.absNorm 𝔭.asIdeal := by
    rw [Nat.card_congr e, natCard_quotient_eq_absNorm]
  let _ : Fintype (𝓞 K ⧸ 𝔭.asIdeal)ˣ := Fintype.ofFinite (𝓞 K ⧸ 𝔭.asIdeal)ˣ
  have hopt : Nat.card (Option (𝓞 K ⧸ 𝔭.asIdeal)ˣ) = Nat.card (𝓞 K ⧸ 𝔭.asIdeal)ˣ + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  omega

/-- In any commutative ring `R`, if `I` is a maximal ideal, `t ∉ I`, and `t * ξ ∈ I ^ 2` with
`ξ ∈ I`, then `ξ ∈ I ^ 2`. -/
lemma mem_sq_of_not_mem_of_mul_mem_sq {R : Type*} [CommRing R] {I : Ideal R} [hI : I.IsMaximal]
    {t ξ : R} (ht : t ∉ I) (hξ : ξ ∈ I) (hmul : t * ξ ∈ I ^ 2) :
    ξ ∈ I ^ 2 := by
  have hsup : I ⊔ Ideal.span ({t} : Set R) = ⊤ := by
    by_contra hne
    have heq : I = I ⊔ Ideal.span ({t} : Set R) := hI.eq_of_le hne le_sup_left
    have ht_mem : t ∈ I ⊔ Ideal.span ({t} : Set R) :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self t)
    rw [← heq] at ht_mem
    exact ht ht_mem
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have h1 : ξ = u * ξ + r * (t * ξ) := by
    calc
      ξ = (u + t * r) * ξ := by rw [huv, one_mul]
      _ = u * ξ + r * (t * ξ) := by ring
  rw [h1]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ r hmul)
  rw [sq]
  exact Ideal.mul_mem_mul hu hξ

/-- Binomial congruence `(1 + ξ) ^ t - 1 - (t : R) * ξ ∈ I ^ 2` whenever `ξ ∈ I`. -/
lemma one_add_pow_sub_one_sub_nsmul_mem_sq {R : Type*} [CommRing R] {I : Ideal R}
    {ξ : R} (hξ : ξ ∈ I) (t : ℕ) :
    (1 + ξ) ^ t - 1 - (t : R) * ξ ∈ I ^ 2 := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hpow : (1 + ξ) ^ t - 1 ∈ I := by
      have hgeom : (∑ j ∈ Finset.range t, (1 + ξ) ^ j) * ((1 + ξ) - 1) = (1 + ξ) ^ t - 1 :=
        geom_sum_mul (1 + ξ) t
      rw [← hgeom, add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ hξ
    have hrew :
        (1 + ξ) ^ (t + 1) - 1 - ((t + 1 : ℕ) : R) * ξ =
          ((1 + ξ) ^ t - 1 - (t : R) * ξ) + ((1 + ξ) ^ t - 1) * ξ := by
      rw [pow_succ]
      push_cast
      ring
    rw [hrew]
    refine Ideal.add_mem _ ih ?_
    rw [sq]
    exact Ideal.mul_mem_mul hpow hξ

/-- **Unramified-free & Galois-free Unitary Cyclotomic Order & Non-Wieferich Theorem**:
Over any number field `K`, if `m ≥ 1` and a finite place `𝔭 : FinPlace K` satisfies
`cyclotomicEval α m ∈ 𝔭.asIdeal`, `α ^ m - 1 ∈ 𝔭.asIdeal`, and `α ^ m - 1 ∉ 𝔭.asIdeal ^ 2`, then:
1. `α ∉ 𝔭.asIdeal`,
2. the residue `residueUnit hα` in `(𝓞 K ⧸ 𝔭.asIdeal)ˣ` has exact multiplicative order `m`,
3. `m ∣ Ideal.absNorm 𝔭.asIdeal - 1`, and
4. `IsNonWieferichPlace α 𝔭` holds. -/
theorem unitary_cyclotomic_place_order_and_nonWieferich {α : 𝓞 K} {m : ℕ} (hm : 0 < m)
    {𝔭 : FinPlace K} (hcyc : cyclotomicEval α m ∈ 𝔭.asIdeal)
    (hmem : α ^ m - 1 ∈ 𝔭.asIdeal) (hnotsq : α ^ m - 1 ∉ 𝔭.asIdeal ^ 2) :
    ∃ hα : α ∉ 𝔭.asIdeal,
      orderOf (residueUnit hα) = m ∧
      m ∣ Ideal.absNorm 𝔭.asIdeal - 1 ∧
      IsNonWieferichPlace α 𝔭 := by
  have hα : α ∉ 𝔭.asIdeal := by
    intro hα_mem
    have hpow_mem : α ^ m ∈ 𝔭.asIdeal := Ideal.pow_mem_of_mem 𝔭.asIdeal hα_mem m hm
    have hone_mem : (1 : 𝓞 K) ∈ 𝔭.asIdeal := by
      have h1 : (1 : 𝓞 K) = α ^ m - (α ^ m - 1) := by ring
      rw [h1]
      exact Ideal.sub_mem _ hpow_mem hmem
    exact 𝔭.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hone_mem isUnit_one)
  set u := residueUnit hα
  have hu_pow : u ^ m = 1 := (residueUnit_pow_eq_one_iff hα m).mpr hmem
  have hdvd_m : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_pos : 0 < orderOf u :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hu_pow⟩)
  have hord_eq : orderOf u = m := by
    by_contra hne
    have hlt : orderOf u < m := lt_of_le_of_ne (Nat.le_of_dvd hm hdvd_m) hne
    have hf_mem : α ^ orderOf u - 1 ∈ 𝔭.asIdeal :=
      (residueUnit_pow_eq_one_iff hα (orderOf u)).mp (pow_orderOf_eq_one u)
    obtain ⟨q, hq⟩ := pow_sub_one_mul_cyclotomicEval_dvd_pow_sub_one α hord_pos hdvd_m hlt
    apply hnotsq
    rw [← hq]
    refine Ideal.mul_mem_right q _ ?_
    rw [sq]
    exact Ideal.mul_mem_mul hf_mem hcyc
  have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) := finite_quotient_of_finPlace 𝔭
  have hdvd_N : m ∣ Ideal.absNorm 𝔭.asIdeal - 1 := by
    have hdvd_card : orderOf u ∣ Nat.card (𝓞 K ⧸ 𝔭.asIdeal)ˣ := orderOf_dvd_natCard u
    rwa [hord_eq, natCard_residueUnits] at hdvd_card
  refine ⟨hα, hord_eq, hdvd_N, ⟨hα, ?_⟩⟩
  obtain ⟨t, ht_eq⟩ := hdvd_N
  have ht_not_mem : (t : 𝓞 K) ∉ 𝔭.asIdeal := by
    rw [FinPlace.natCast_mem]
    intro hp_dvd_t
    set p := 𝔭.resPrime.val
    have hp_prime : p.Prime := 𝔭.resPrime.property
    have hp_dvd_N : p ∣ Ideal.absNorm 𝔭.asIdeal := by
      rw [𝔭.absNorm_eq]
      exact dvd_pow_self p 𝔭.f_pos.ne'
    have hN_gt1 : 1 < Ideal.absNorm 𝔭.asIdeal := by
      rw [𝔭.absNorm_eq]
      exact one_lt_pow₀ hp_prime.one_lt 𝔭.f_pos.ne'
    have hp_dvd_N1 : p ∣ Ideal.absNorm 𝔭.asIdeal - 1 := by
      rw [ht_eq]
      exact dvd_mul_of_dvd_right hp_dvd_t m
    have hp_dvd_one : p ∣ 1 := by
      have hsub : Ideal.absNorm 𝔭.asIdeal - (Ideal.absNorm 𝔭.asIdeal - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp_dvd_N hp_dvd_N1
    exact hp_prime.not_dvd_one hp_dvd_one
  intro hwief
  rw [ht_eq, pow_mul] at hwief
  set ξ : 𝓞 K := α ^ m - 1
  have h1ξ : α ^ m = 1 + ξ := by dsimp only [ξ]; ring
  rw [h1ξ] at hwief
  have hbinom := one_add_pow_sub_one_sub_nsmul_mem_sq hmem t
  have hmul_sq : (t : 𝓞 K) * ξ ∈ 𝔭.asIdeal ^ 2 := by
    have hdiff : (t : 𝓞 K) * ξ = ((1 + ξ) ^ t - 1) - ((1 + ξ) ^ t - 1 - (t : 𝓞 K) * ξ) := by
      ring
    rw [hdiff]
    exact Ideal.sub_mem _ hwief hbinom
  exact hnotsq (mem_sq_of_not_mem_of_mul_mem_sq ht_not_mem hmem hmul_sq)

end ResidueOrderAndNonWieferich

section RootOfUnityFiniteness

variable {K : Type*} [Field K]

/-- For an element `a` of a field `K` of exact finite multiplicative order `m ≥ 1`,
`∏ j ∈ Finset.Ico 1 m, (1 - a ^ j) = (m : K)`. -/
lemma prod_one_sub_pow_eq_natCast_of_orderOf {a : K} {m : ℕ} (hm : 0 < m)
    (hord : orderOf a = m) :
    ∏ j ∈ Finset.Ico 1 m, (1 - a ^ j) = (m : K) := by
  have ha_pow : a ^ m = 1 := hord ▸ pow_orderOf_eq_one a
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at ha_pow
    exact zero_ne_one ha_pow
  have hpow_eq_one : ∀ {i j : ℕ}, i ≤ j → j < m → a ^ i = a ^ j → i = j := by
    intro i j hle hj hij
    have hdiff : a ^ (j - i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i ha_ne)
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one, ← hij]
    have hdvd : m ∣ j - i := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hdiff
    by_cases heq : j - i = 0
    · omega
    · have hge : m ≤ j - i := Nat.le_of_dvd (Nat.pos_of_ne_zero heq) hdvd
      omega
  have hinj : Set.InjOn (fun j : ℕ => a ^ j) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp only at hij
    rcases le_total i j with hle | hle
    · exact hpow_eq_one hle hj hij
    · exact (hpow_eq_one hle hi hij.symm).symm
  let P : K[X] := X ^ m - 1
  let Q : K[X] := ∏ j ∈ Finset.range m, (X - C (a ^ j))
  have hP_monic : P.Monic := monic_X_pow_sub_C (1 : K) hm.ne'
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hP_deg : P.natDegree = m := natDegree_X_pow_sub_C
  have hQ_deg : Q.natDegree = m := by
    dsimp only [Q]
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    have hdeg1 : ∀ j ∈ Finset.range m, (X - C (a ^ j)).natDegree = 1 :=
      fun j _ => natDegree_X_sub_C (a ^ j)
    rw [Finset.sum_congr rfl hdeg1]
    simp
  have hQ_dvd_P : Q ∣ P := by
    have hprod_img :
        (∏ x ∈ (Finset.range m).image (fun j => a ^ j), (X - C x)) = Q :=
      Finset.prod_image hinj
    rw [← hprod_img]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro x _ y _ hxy
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [dvd_iff_isRoot, IsRoot.def]
      dsimp only [P]
      rw [eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, ha_pow, one_pow,
        sub_self]
  obtain ⟨R_poly, hP_eq⟩ := hQ_dvd_P
  have hR_eq_one : R_poly = 1 := by
    have hR_ne : R_poly ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hP_eq
      exact hP_monic.ne_zero hP_eq
    have hdeg_sum : P.natDegree = Q.natDegree + R_poly.natDegree := by
      rw [hP_eq, natDegree_mul hQ_monic.ne_zero hR_ne]
    have hR_deg : R_poly.natDegree = 0 := by omega
    have hR_monic : R_poly.Monic := by
      have hm1 : (Q * R_poly).Monic := hP_eq ▸ hP_monic
      rwa [Monic.def, leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul, ← Monic.def] at hm1
    exact eq_one_of_monic_natDegree_zero hR_monic hR_deg
  rw [hR_eq_one, mul_one] at hP_eq
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 m := by simp
  have hQ_split : Q = (X - 1) * ∏ j ∈ Finset.Ico 1 m, (X - C (a ^ j)) := by
    dsimp only [Q]
    rw [hrange, Finset.prod_insert h0_not, pow_zero, map_one]
  have hP_split : P = (X - 1) * ∑ j ∈ Finset.range m, X ^ j := by
    dsimp only [P]
    rw [mul_comm, geom_sum_mul]
  have hX1_ne : (X - 1 : K[X]) ≠ 0 := (monic_X_sub_C (1 : K)).ne_zero
  have hquot_eq :
      (∑ j ∈ Finset.range m, (X : K[X]) ^ j) = ∏ j ∈ Finset.Ico 1 m, (X - C (a ^ j)) := by
    apply mul_left_cancel₀ hX1_ne
    rw [← hP_split, ← hQ_split, hP_eq]
  have heval := congrArg (Polynomial.eval (1 : K)) hquot_eq
  simpa [eval_finsetSum, eval_prod] using heval.symm

/-- **Unconditional Finiteness for Zero and Roots of Unity**:
Over any number field `K`, if `α = 0` or `IsOfFinOrder α`, then the set of base-`α` non-Wieferich
places `{𝔭 : FinPlace K | IsNonWieferichPlace α 𝔭}` is finite. -/
theorem finite_nonWieferichPlaces_of_zero_or_isOfFinOrder [NumberField K] {α : 𝓞 K}
    (h : α = 0 ∨ IsOfFinOrder α) :
    {𝔭 : FinPlace K | IsNonWieferichPlace α 𝔭}.Finite := by
  rcases h with rfl | hfin
  · have hemp : {𝔭 : FinPlace K | IsNonWieferichPlace (0 : 𝓞 K) 𝔭} = ∅ := by
      ext 𝔭
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hw
      exact hw.1 (Ideal.zero_mem _)
    rw [hemp]
    exact Set.finite_empty
  · set m := orderOf α
    have hm : 0 < m := orderOf_pos_iff.mpr hfin
    have hord_K : orderOf (α : K) = m := by
      have hinj : Function.Injective (algebraMap (𝓞 K) K).toMonoidHom :=
        FaithfulSMul.algebraMap_injective (𝓞 K) K
      simpa [RingOfIntegers.coe_eq_algebraMap, m] using
        orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom hinj α
    have hprod_K : ∏ j ∈ Finset.Ico 1 m, (1 - (α : K) ^ j) = (m : K) :=
      prod_one_sub_pow_eq_natCast_of_orderOf hm hord_K
    have hprod_OK : ∏ j ∈ Finset.Ico 1 m, (1 - α ^ j) = (m : 𝓞 K) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      simpa only [← RingOfIntegers.coe_eq_algebraMap, map_prod, map_sub, map_one, map_pow,
        map_natCast] using hprod_K
    have hsub :
        {𝔭 : FinPlace K | IsNonWieferichPlace α 𝔭} ⊆
          {𝔭 : FinPlace K | Real.log ((Place.fin 𝔭).abv (m : K)) ≠ 0} := by
      intro 𝔭 h𝔭
      rw [Set.mem_ofPred_eq] at h𝔭 ⊢
      have hm_mem : (m : 𝓞 K) ∈ 𝔭.asIdeal := by
        by_contra hm_not
        have hα_not : α ∉ 𝔭.asIdeal := h𝔭.1
        set u := residueUnit hα_not
        have hu_pow : u ^ m = 1 := by
          rw [residueUnit_pow_eq_one_iff, pow_orderOf_eq_one, sub_self]
          exact Ideal.zero_mem _
        have hdvd_m : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hu_pow
        have hu_ord_pos : 0 < orderOf u :=
          orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hu_pow⟩)
        have hu_ord_eq : orderOf u = m := by
          by_contra hne
          have hlt : orderOf u < m := lt_of_le_of_ne (Nat.le_of_dvd hm hdvd_m) hne
          have hj_mem : orderOf u ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hu_ord_pos, hlt⟩
          have hfac_mem : 1 - α ^ orderOf u ∈ 𝔭.asIdeal := by
            have h1 : α ^ orderOf u - 1 ∈ 𝔭.asIdeal :=
              (residueUnit_pow_eq_one_iff hα_not (orderOf u)).mp (pow_orderOf_eq_one u)
            have h2 : 1 - α ^ orderOf u = -(α ^ orderOf u - 1) := by ring
            rw [h2]
            exact 𝔭.asIdeal.neg_mem h1
          apply hm_not
          rw [← hprod_OK, ← Finset.mul_prod_erase _ _ hj_mem]
          exact Ideal.mul_mem_right _ _ hfac_mem
        have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) := finite_quotient_of_finPlace 𝔭
        have hdvd_N : m ∣ Ideal.absNorm 𝔭.asIdeal - 1 := by
          have hd : orderOf u ∣ Nat.card (𝓞 K ⧸ 𝔭.asIdeal)ˣ := orderOf_dvd_natCard u
          rwa [hu_ord_eq, natCard_residueUnits] at hd
        obtain ⟨t, ht_eq⟩ := hdvd_N
        apply h𝔭.2
        rw [ht_eq, pow_mul, pow_orderOf_eq_one, one_pow, sub_self]
        exact Ideal.zero_mem _
      have hlt1 : 𝔭.abv ((m : 𝓞 K) : K) < 1 := (FinPlace.abv_lt_one_iff 𝔭 (m : 𝓞 K)).mpr hm_mem
      have hmK_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hpos : 0 < 𝔭.abv (m : K) := 𝔭.abv.pos hmK_ne
      have hlt1' : 𝔭.abv (m : K) < 1 := by simpa using hlt1
      simp only [Place.abv_fin]
      exact (Real.log_neg hpos hlt1').ne
    have hfin_sup :
        {v : Place K | Real.log (v.abv (m : K)) ≠ 0}.Finite :=
      Place.hasFiniteSupport_log (m : K)
    exact (hfin_sup.preimage Place.fin_injective.injOn).subset hsub

end RootOfUnityFiniteness

end TruthMines.NumberFieldNonWieferich
