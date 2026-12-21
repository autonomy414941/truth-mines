module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import TruthMines.EuclideanNumberFields.Defs

/-!
# Motzkin's Euclidean Filtration Criterion for Integral Domains and Rings of Integers

This module proves Motzkin's characterization of Euclidean domains (`Motzkin 1949`, `Samuel 1971`)
and establishes the equivalence between:
1. the existence of a Mathlib `EuclideanDomain R` structure compatible with `R`'s `CommRing`
   instance (`∃ E : EuclideanDomain R, E.toCommRing = ‹CommRing R›`),
2. the textbook `ℕ`-valued Euclidean function predicate `IsEuclideanDomain R`, and
3. full coverage `∀ a : R, ∃ n : ℕ, a ∈ motzkinSet R n` by Motzkin's filtration,
for any integral domain `R` whose nonzero principal ideals have finite quotient rings (and in
particular for the ring of integers `𝓞 K` of any algebraic number field `K`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EuclideanNumberFields

open scoped Classical
open NumberField

@[simp]
lemma mem_motzkinSet_zero {R : Type*} [CommRing R] {x : R} :
    x ∈ motzkinSet R 0 ↔ x = 0 :=
  Set.mem_singleton_iff

lemma zero_mem_motzkinSet (R : Type*) [CommRing R] (n : ℕ) :
    (0 : R) ∈ motzkinSet R n := by
  induction n with
  | zero => simp [motzkinSet]
  | succ n ih => exact Set.mem_union_left _ ih

lemma motzkinSet_subset_succ (R : Type*) [CommRing R] (n : ℕ) :
    motzkinSet R n ⊆ motzkinSet R (n + 1) :=
  Set.subset_union_left

lemma motzkinSet_mono {R : Type*} [CommRing R] {m n : ℕ} (hmn : m ≤ n) :
    motzkinSet R m ⊆ motzkinSet R n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact ih.trans (motzkinSet_subset_succ R (m + k))

/-- Step 1 of Motzkin's filtration in a nontrivial commutative ring consists of `0` and the units:
`motzkinSet R 1 = {0} ∪ {u : R | IsUnit u}`. -/
lemma mem_motzkinSet_one_iff {R : Type*} [CommRing R] [Nontrivial R] {b : R} :
    b ∈ motzkinSet R 1 ↔ b = 0 ∨ IsUnit b := by
  simp only [motzkinSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨_, hdiv⟩)
    · exact Or.inl rfl
    · obtain ⟨r, hr0, hdvd⟩ := hdiv 1
      rw [hr0, sub_zero] at hdvd
      exact Or.inr (isUnit_of_dvd_one hdvd)
  · rintro (rfl | hu)
    · exact Or.inl rfl
    · exact Or.inr ⟨hu.ne_zero, fun a => ⟨0, rfl, by simpa using hu.dvd⟩⟩

/-- In an integral domain `R`, Motzkin's sets are closed under taking left divisors of nonzero
multiples: if `b ≠ 0` and `a * b ∈ motzkinSet R n`, then `a ∈ motzkinSet R n`. -/
lemma mem_motzkinSet_of_mul_right {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} (hb : b ≠ 0) :
    ∀ {n : ℕ}, a * b ∈ motzkinSet R n → a ∈ motzkinSet R n
  | 0, h => by
    have hab : a * b = 0 := mem_motzkinSet_zero.mp h
    rcases mul_eq_zero.mp hab with rfl | h0
    · exact mem_motzkinSet_zero.mpr rfl
    · exact False.elim (hb h0)
  | n + 1, h => by
    rcases h with hprev | ⟨hab_ne, hrep⟩
    · exact Set.mem_union_left _ (mem_motzkinSet_of_mul_right hb hprev)
    · have ha_ne : a ≠ 0 := left_ne_zero_of_mul hab_ne
      refine Set.mem_union_right _ ⟨ha_ne, fun x => ?_⟩
      obtain ⟨r, hr, hdvd⟩ := hrep x
      exact ⟨r, hr, (dvd_mul_right a b).trans hdvd⟩

/-- If an integral domain `R` is covered by `⋃ n, motzkinSet R n`, then `R` admits a compatible
Mathlib `EuclideanDomain R` structure whose norm is Motzkin's minimal level `φ(a) = Nat.find`. -/
theorem exists_euclideanDomain_of_forall_mem_motzkinSet {R : Type*} [inst : CommRing R] [IsDomain R]
    (hcover : ∀ a : R, ∃ n : ℕ, a ∈ motzkinSet R n) :
    ∃ E : EuclideanDomain R, E.toCommRing = inst := by
  let φ : R → ℕ := fun a => Nat.find (hcover a)
  have hφ_mem : ∀ a : R, a ∈ motzkinSet R (φ a) := fun a => Nat.find_spec (hcover a)
  have hφ_le : ∀ {a : R} {n : ℕ}, a ∈ motzkinSet R n → φ a ≤ n :=
    fun h => Nat.find_min' (hcover _) h
  have hφ_pos : ∀ {b : R}, b ≠ 0 → 1 ≤ φ b := by
    intro b hb
    by_contra hlt
    have h0 : φ b = 0 := by omega
    have hb0 : b ∈ motzkinSet R 0 := h0 ▸ hφ_mem b
    exact hb (mem_motzkinSet_zero.mp hb0)
  have hdiv_step :
      ∀ (a : R) {b : R}, b ≠ 0 → ∃ q r : R, b * q + r = a ∧ φ r < φ b := by
    intro a b hb
    have hpos : 1 ≤ φ b := hφ_pos hb
    set k : ℕ := φ b - 1
    have hk : φ b = k + 1 := by omega
    have hmem : b ∈ motzkinSet R (k + 1) := hk ▸ hφ_mem b
    have hnot : b ∉ motzkinSet R k := by
      intro hink
      have hle := hφ_le hink
      omega
    rcases hmem with hink | ⟨_, hrep⟩
    · exact False.elim (hnot hink)
    · obtain ⟨r, hr_mem, q, hq⟩ := hrep a
      refine ⟨q, r, ?_, ?_⟩
      · linear_combination -hq
      · have hr_le : φ r ≤ k := hφ_le hr_mem
        omega
  let quotFn : R → R → R := fun a b =>
    if hb : b = 0 then 0 else (hdiv_step a hb).choose
  let remFn : R → R → R := fun a b =>
    if hb : b = 0 then a else (hdiv_step a hb).choose_spec.choose
  refine ⟨
    { toCommRing := inst
      quotient := quotFn
      quotient_zero := fun a => by simp [quotFn]
      remainder := remFn
      quotient_mul_add_remainder_eq := fun a b => by
        by_cases hb : b = 0
        · simp [quotFn, remFn, hb]
        · simp only [quotFn, remFn, hb, ↓reduceDIte]
          exact (hdiv_step a hb).choose_spec.choose_spec.1
      r := fun x y => φ x < φ y
      r_wellFounded := InvImage.wf φ wellFounded_lt
      remainder_lt := fun a {b} hb => by
        simp only [remFn, hb, ↓reduceDIte]
        exact (hdiv_step a hb).choose_spec.choose_spec.2
      mul_left_not_lt := fun a {b} hb => by
        have ha_mem : a ∈ motzkinSet R (φ (a * b)) :=
          mem_motzkinSet_of_mul_right hb (hφ_mem (a * b))
        exact not_lt.mpr (hφ_le ha_mem) },
    rfl⟩

/-- Any compatible Mathlib `EuclideanDomain R` instance satisfies `IsEuclideanDomain R` once
principal ideal quotients are finite (or directly via Motzkin's level). Conversely, any
`IsEuclideanDomain R` with finite principal ideal quotients covers `R` by `motzkinSet R`. -/
theorem forall_mem_motzkinSet_of_isEuclideanDomain {R : Type*} [CommRing R]
    (hfin : ∀ b : R, b ≠ 0 → Finite (R ⧸ Ideal.span ({b} : Set R)))
    (hE : IsEuclideanDomain R) :
    ∀ a : R, ∃ n : ℕ, a ∈ motzkinSet R n := by
  rcases hE with ⟨_, φ, hdiv⟩
  have hwf : WellFounded (fun x y : R => x = 0 ∧ y ≠ 0 ∨ x ≠ 0 ∧ y ≠ 0 ∧ φ x < φ y) := by
    let ψ : R → ℕ := fun x => if x = 0 then 0 else φ x + 1
    refine Subrelation.wf (r := InvImage (· < ·) ψ) ?_ (InvImage.wf ψ wellFounded_lt)
    intro x y hxy
    rcases hxy with ⟨rfl, hy⟩ | ⟨hx, hy, hlt⟩
    · simp [InvImage, ψ, hy]
    · simp only [InvImage, ψ, hx, hy, ↓reduceIte]
      omega
  intro a
  refine hwf.induction (C := fun x => ∃ n : ℕ, x ∈ motzkinSet R n) a ?_
  intro b ih
  by_cases hb : b = 0
  · exact ⟨0, hb ▸ zero_mem_motzkinSet R 0⟩
  · have : Finite (R ⧸ Ideal.span ({b} : Set R)) := hfin b hb
    let _ : Fintype (R ⧸ Ideal.span ({b} : Set R)) := Fintype.ofFinite _
    have hcoset :
        ∀ c : R ⧸ Ideal.span ({b} : Set R),
          ∃ n : ℕ, ∃ r ∈ motzkinSet R n, Ideal.Quotient.mk (Ideal.span ({b} : Set R)) r = c := by
      intro c
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨q, r, hxeq, hr_lt⟩ := hdiv x b hb
      have hrel : r = 0 ∧ b ≠ 0 ∨ r ≠ 0 ∧ b ≠ 0 ∧ φ r < φ b := by
        by_cases hr0 : r = 0
        · exact Or.inl ⟨hr0, hb⟩
        · exact Or.inr ⟨hr0, hb, hr_lt.resolve_left hr0⟩
      obtain ⟨n, hn⟩ := ih r hrel
      refine ⟨n, r, hn, ?_⟩
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-q, by linear_combination -hxeq⟩
    choose lvl hlvl using hcoset
    let N : ℕ := Finset.univ.sup lvl
    refine ⟨N + 1, Set.mem_union_right _ ⟨hb, fun x => ?_⟩⟩
    let c : R ⧸ Ideal.span ({b} : Set R) := Ideal.Quotient.mk _ x
    obtain ⟨r, hr_mem, hr_eq⟩ := hlvl c
    have hle : lvl c ≤ N := Finset.le_sup (Finset.mem_univ c)
    refine ⟨r, motzkinSet_mono hle hr_mem, ?_⟩
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hr_eq.symm)

/-- Conversely, in any `EuclideanDomain` `R` whose nonzero principal ideals have finite quotient
rings `R ⧸ Ideal.span {b}`, every element belongs to some `motzkinSet R n`. -/
theorem forall_mem_motzkinSet_of_euclideanDomain {R : Type*} [E : EuclideanDomain R]
    (hfin : ∀ b : R, b ≠ 0 → Finite (R ⧸ Ideal.span ({b} : Set R))) :
    ∀ a : R, ∃ n : ℕ, a ∈ motzkinSet R n := by
  intro a
  refine (EuclideanDomain.r_wellFounded (R := R)).induction
    (C := fun x => ∃ n : ℕ, x ∈ motzkinSet R n) a ?_
  intro b ih
  by_cases hb : b = 0
  · exact ⟨0, hb ▸ zero_mem_motzkinSet R 0⟩
  · have : Finite (R ⧸ Ideal.span ({b} : Set R)) := hfin b hb
    let _ : Fintype (R ⧸ Ideal.span ({b} : Set R)) := Fintype.ofFinite _
    have hcoset :
        ∀ c : R ⧸ Ideal.span ({b} : Set R),
          ∃ n : ℕ, ∃ r ∈ motzkinSet R n, Ideal.Quotient.mk (Ideal.span ({b} : Set R)) r = c := by
      intro c
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
      let r : R := EuclideanDomain.remainder x b
      let q : R := EuclideanDomain.quotient x b
      have hdiv : b * q + r = x := EuclideanDomain.quotient_mul_add_remainder_eq x b
      have hr_lt : EuclideanDomain.r r b := EuclideanDomain.remainder_lt x hb
      obtain ⟨n, hn⟩ := ih r hr_lt
      refine ⟨n, r, hn, ?_⟩
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-q, by linear_combination hdiv⟩
    choose lvl hlvl using hcoset
    let N : ℕ := Finset.univ.sup lvl
    refine ⟨N + 1, Set.mem_union_right _ ⟨hb, fun x => ?_⟩⟩
    let c : R ⧸ Ideal.span ({b} : Set R) := Ideal.Quotient.mk _ x
    obtain ⟨r, hr_mem, hr_eq⟩ := hlvl c
    have hle : lvl c ≤ N := Finset.le_sup (Finset.mem_univ c)
    refine ⟨r, motzkinSet_mono hle hr_mem, ?_⟩
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hr_eq.symm)

/-- If an integral domain `R` is covered by `⋃ n, motzkinSet R n`, then `IsEuclideanDomain R`. -/
theorem isEuclideanDomain_of_forall_mem_motzkinSet {R : Type*} [CommRing R] [IsDomain R]
    (hcover : ∀ a : R, ∃ n : ℕ, a ∈ motzkinSet R n) :
    IsEuclideanDomain R := by
  let φ : R → ℕ := fun x => Nat.find (hcover x)
  refine ⟨inferInstance, φ, fun a b hb => ?_⟩
  have hφ_mem : ∀ x : R, x ∈ motzkinSet R (φ x) := fun x => Nat.find_spec (hcover x)
  have hφ_le : ∀ {x : R} {n : ℕ}, x ∈ motzkinSet R n → φ x ≤ n :=
    fun h => Nat.find_min' (hcover _) h
  have hpos : 1 ≤ φ b := by
    by_contra hlt
    have h0 : φ b = 0 := by omega
    exact hb (mem_motzkinSet_zero.mp (h0 ▸ hφ_mem b))
  set k : ℕ := φ b - 1
  have hk : φ b = k + 1 := by omega
  rcases (hk ▸ hφ_mem b) with hink | ⟨_, hrep⟩
  · have := hφ_le hink; omega
  · obtain ⟨r, hr_mem, q, hq⟩ := hrep a
    refine ⟨q, r, by linear_combination hq, Or.inr ?_⟩
    have hr_le : φ r ≤ k := hφ_le hr_mem
    omega

/-- **Motzkin's Criterion** for integral domains with finite principal ideal quotients. -/
theorem exists_euclideanDomain_iff_forall_mem_motzkinSet {R : Type*} [inst : CommRing R] [IsDomain R]
    (hfin : ∀ b : R, b ≠ 0 → Finite (R ⧸ Ideal.span ({b} : Set R))) :
    (∃ E : EuclideanDomain R, E.toCommRing = inst) ↔ ∀ a : R, ∃ n : ℕ, a ∈ motzkinSet R n := by
  constructor
  · rintro ⟨E, hcomm⟩
    subst hcomm
    exact @forall_mem_motzkinSet_of_euclideanDomain R E hfin
  · exact exists_euclideanDomain_of_forall_mem_motzkinSet

/-- Equivalence between `IsEuclideanDomain R` and `∃ E : EuclideanDomain R, E.toCommRing = inst`
for integral domains with finite principal ideal quotients. -/
theorem isEuclideanDomain_iff_exists_euclideanDomain {R : Type*} [inst : CommRing R] [IsDomain R]
    (hfin : ∀ b : R, b ≠ 0 → Finite (R ⧸ Ideal.span ({b} : Set R))) :
    IsEuclideanDomain R ↔ ∃ E : EuclideanDomain R, E.toCommRing = inst := by
  rw [exists_euclideanDomain_iff_forall_mem_motzkinSet hfin]
  exact ⟨forall_mem_motzkinSet_of_isEuclideanDomain hfin,
    isEuclideanDomain_of_forall_mem_motzkinSet⟩

/-- Every compatible `EuclideanDomain R` structure implies `IsPrincipalIdealRing R`. -/
lemma isPrincipalIdealRing_of_exists_euclideanDomain {R : Type*} [inst : CommRing R]
    (hE : ∃ E : EuclideanDomain R, E.toCommRing = inst) :
    IsPrincipalIdealRing R := by
  rcases hE with ⟨E, hcomm⟩
  subst hcomm
  let _ : EuclideanDomain R := E
  infer_instance

/-- Every nonzero principal ideal in the ring of integers `𝓞 K` of an algebraic number field `K`
has a finite quotient ring. -/
lemma finite_quotient_span_singleton_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    (b : 𝓞 K) (hb : b ≠ 0) :
    Finite (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K))) := by
  have hne : Ideal.span ({b} : Set (𝓞 K)) ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  exact Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span ({b} : Set (𝓞 K))) hne

/-- **Motzkin's Criterion for Rings of Algebraic Integers**: for any number field `K`, `𝓞 K` is a
Euclidean domain if and only if `𝓞 K = ⋃ n, motzkinSet (𝓞 K) n`. -/
theorem isEuclideanDomain_ringOfIntegers_iff_forall_mem_motzkinSet
    (K : Type*) [Field K] [NumberField K] :
    IsEuclideanDomain (𝓞 K) ↔ ∀ a : 𝓞 K, ∃ n : ℕ, a ∈ motzkinSet (𝓞 K) n := by
  rw [isEuclideanDomain_iff_exists_euclideanDomain finite_quotient_span_singleton_ringOfIntegers,
    exists_euclideanDomain_iff_forall_mem_motzkinSet finite_quotient_span_singleton_ringOfIntegers]

/-- Equivalence on `𝓞 K` between `IsEuclideanDomain (𝓞 K)` and the existence of a `EuclideanDomain`
instance extending the canonical `CommRing (𝓞 K)`. -/
theorem isEuclideanDomain_ringOfIntegers_iff_exists_euclideanDomain
    (K : Type*) [Field K] [NumberField K] :
    IsEuclideanDomain (𝓞 K) ↔
      ∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K)) :=
  isEuclideanDomain_iff_exists_euclideanDomain finite_quotient_span_singleton_ringOfIntegers

end TruthMines.EuclideanNumberFields
