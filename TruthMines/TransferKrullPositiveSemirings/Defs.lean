import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Real.Basic

/-!
# Definitions for Krull and Transfer Krull Positive Semirings

This file defines positive semirings, their nonzero multiplicative monoids, divisor homomorphisms,
divisor theories, Krull monoids, transfer homomorphisms, transfer Krull monoids, reduced monoids,
atomic monoids, and half-factorial monoids, matching Section 2 and Section 6 of
Bilakanti, Gotti, Kandasamy, and Polo (*On the bi-Krull property in positive semirings*,
`arXiv:2611.38692v1`).

It also proves the basic bridge lemmas showing that:
- any monoid isomorphic to a free commutative monoid `Multiplicative (P →₀ ℕ)` has a divisor
  theory and is therefore Krull;
- `Multiplicative ℕ` is a Krull monoid;
- any commutative monoid admitting a surjective length homomorphism `θ : M →* Multiplicative ℕ`
  whose kernel is the unit group and in which every element of length at least two splits into two
  nonunits is half-factorial and transfer Krull.
-/

set_option autoImplicit false

namespace TransferKrullPositiveSemirings

universe u

/-- A positive semiring is a subsemiring of `ℝ` contained in `[0, ∞)`. -/
def IsPositiveSemiring (S : Subsemiring ℝ) : Prop :=
  ∀ x ∈ S, (0 : ℝ) ≤ x

/-- The nonzero multiplicative monoid `S^• = S \ {0}` of a subsemiring `S` of `ℝ`. -/
def NonzeroMonoid (S : Subsemiring ℝ) : Type :=
  { x : S // (x : ℝ) ≠ 0 }

namespace NonzeroMonoid

variable {S : Subsemiring ℝ}

@[ext]
theorem ext {a b : NonzeroMonoid S} (hab : (a.val : ℝ) = (b.val : ℝ)) : a = b := by
  cases a with
  | mk aval ha =>
    cases b with
    | mk bval hb =>
      congr
      exact Subtype.ext hab

instance : One (NonzeroMonoid S) where
  one := ⟨1, one_ne_zero⟩

instance : Mul (NonzeroMonoid S) where
  mul a b := ⟨a.val * b.val, mul_ne_zero a.property b.property⟩

@[simp]
theorem val_one : ((1 : NonzeroMonoid S).val : ℝ) = 1 :=
  rfl

@[simp]
theorem val_mul (a b : NonzeroMonoid S) : ((a * b).val : ℝ) = (a.val : ℝ) * (b.val : ℝ) :=
  rfl

instance : CommMonoid (NonzeroMonoid S) where
  mul_assoc a b c := ext (mul_assoc (a.val : ℝ) (b.val : ℝ) (c.val : ℝ))
  one_mul a := ext (one_mul (a.val : ℝ))
  mul_one a := ext (mul_one (a.val : ℝ))
  mul_comm a b := ext (mul_comm (a.val : ℝ) (b.val : ℝ))

instance : IsCancelMul (NonzeroMonoid S) where
  mul_left_cancel a b c hmul := by
    apply ext
    have hreal : (a.val : ℝ) * (b.val : ℝ) = (a.val : ℝ) * (c.val : ℝ) :=
      congrArg (fun z : NonzeroMonoid S => (z.val : ℝ)) hmul
    exact mul_left_cancel₀ a.property hreal
  mul_right_cancel a b c hmul := by
    apply ext
    have hreal : (b.val : ℝ) * (a.val : ℝ) = (c.val : ℝ) * (a.val : ℝ) :=
      congrArg (fun z : NonzeroMonoid S => (z.val : ℝ)) hmul
    exact mul_right_cancel₀ a.property hreal

end NonzeroMonoid

/-- A monoid homomorphism `φ : M →* Multiplicative (P →₀ ℕ)` from a cancellative commutative monoid
is a divisor homomorphism if coordinatewise inequality `φ a ≤ φ b` implies divisibility `a ∣ b`
in `M`. -/
def IsDivisorHom {M P : Type*} [CommMonoid M] [IsCancelMul M]
    (φ : M →* Multiplicative (P →₀ ℕ)) : Prop :=
  ∀ a b : M, (∀ p : P, Multiplicative.toAdd (φ a) p ≤ Multiplicative.toAdd (φ b) p) → a ∣ b

/-- A divisor theory is a divisor homomorphism such that every vector in `P →₀ ℕ` is the
coordinatewise greatest common divisor (infimum) of a finite nonempty family in the image. -/
def IsDivisorTheory {M P : Type*} [CommMonoid M] [IsCancelMul M]
    (φ : M →* Multiplicative (P →₀ ℕ)) : Prop :=
  IsDivisorHom φ ∧
    ∀ v : P →₀ ℕ, ∃ (s : Finset M) (hs : s.Nonempty),
      ∀ p : P, v p = s.inf' hs (fun a => Multiplicative.toAdd (φ a) p)

/-- A cancellative commutative monoid has a divisor theory if it admits a divisor theory into some
free commutative monoid `Multiplicative (P →₀ ℕ)`. -/
def HasDivisorTheory (M : Type u) [CommMonoid M] [IsCancelMul M] : Prop :=
  ∃ (P : Type u) (φ : M →* Multiplicative (P →₀ ℕ)), IsDivisorTheory φ

/-- A cancellative commutative monoid is Krull if it admits a divisor homomorphism into a free
commutative monoid. -/
def IsKrullMonoid (M : Type u) [CommMonoid M] [IsCancelMul M] : Prop :=
  ∃ (P : Type u) (φ : M →* Multiplicative (P →₀ ℕ)), IsDivisorHom φ

theorem HasDivisorTheory.isKrullMonoid {M : Type u} [CommMonoid M] [IsCancelMul M]
    (hdt : HasDivisorTheory M) : IsKrullMonoid M := by
  rcases hdt with ⟨P, φ, hdiv, _⟩
  exact ⟨P, φ, hdiv⟩

/-- A transfer homomorphism `θ : M →* N` between cancellative commutative monoids, following
Bilakanti–Gotti–Kandasamy–Polo (`arXiv:2611.38692v1`, Section 6). -/
def IsTransferHom {M N : Type*} [CommMonoid M] [IsCancelMul M] [CommMonoid N] [IsCancelMul N]
    (θ : M →* N) : Prop :=
  (∀ y : N, ∃ x : M, ∃ u : Nˣ, y = θ x * (u : N)) ∧
  (∀ x : M, IsUnit (θ x) ↔ IsUnit x) ∧
  (∀ (u : M) (b c : N), θ u = b * c →
    ∃ v w : M, u = v * w ∧
      (∃ ub : Nˣ, θ v = b * (ub : N)) ∧
      (∃ uc : Nˣ, θ w = c * (uc : N)))

/-- A cancellative commutative monoid is transfer Krull if it admits a transfer homomorphism into a
cancellative commutative Krull monoid. -/
def IsTransferKrull (M : Type u) [CommMonoid M] [IsCancelMul M] : Prop :=
  ∃ (N : Type u) (_ : CommMonoid N) (_ : IsCancelMul N),
    IsKrullMonoid N ∧ ∃ θ : M →* N, IsTransferHom θ

/-- A monoid is reduced if its only unit is `1`. -/
def IsReducedMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ u : M, IsUnit u → u = 1

/-- A cancellative commutative monoid is atomic if every nonunit is a finite product of irreducibles
(atoms). -/
def IsAtomicMonoid (M : Type*) [CommMonoid M] [IsCancelMul M] : Prop :=
  ∀ x : M, ¬ IsUnit x → ∃ l : List M, (∀ a ∈ l, Irreducible a) ∧ l.prod = x

/-- A cancellative commutative monoid is half-factorial if it is atomic and any two factorizations
of the same element into irreducibles have the same length. -/
def IsHalfFactorial (M : Type*) [CommMonoid M] [IsCancelMul M] : Prop :=
  IsAtomicMonoid M ∧
    ∀ (lA lB : List M),
      (∀ a ∈ lA, Irreducible a) →
      (∀ b ∈ lB, Irreducible b) →
      lA.prod = lB.prod →
      lA.length = lB.length

/-- Any cancellative commutative monoid isomorphic to a free commutative monoid
`Multiplicative (P →₀ ℕ)` admits a divisor theory. -/
theorem hasDivisorTheory_of_mulEquiv_free {M P : Type u} [CommMonoid M] [IsCancelMul M]
    (e : M ≃* Multiplicative (P →₀ ℕ)) : HasDivisorTheory M := by
  refine ⟨P, e.toMonoidHom, ?_, ?_⟩
  · intro a b hle
    let diff : P →₀ ℕ := Multiplicative.toAdd (e b) - Multiplicative.toAdd (e a)
    refine ⟨e.symm (Multiplicative.ofAdd diff), ?_⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_ofAdd]
    ext p
    exact (Nat.add_sub_of_le (hle p)).symm
  · intro v
    refine ⟨{e.symm (Multiplicative.ofAdd v)}, Finset.singleton_nonempty _, ?_⟩
    intro p
    simp [Finset.inf'_singleton]

/-- Any cancellative commutative monoid isomorphic to a free commutative monoid is Krull. -/
theorem isKrullMonoid_of_mulEquiv_free {M P : Type u} [CommMonoid M] [IsCancelMul M]
    (e : M ≃* Multiplicative (P →₀ ℕ)) : IsKrullMonoid M :=
  (hasDivisorTheory_of_mulEquiv_free e).isKrullMonoid

/-- `Multiplicative ℕ` is a Krull monoid (being free on a singleton). -/
theorem isKrullMonoid_multiplicative_nat : IsKrullMonoid (Multiplicative ℕ) := by
  let equiv : Multiplicative ℕ ≃* Multiplicative (Unit →₀ ℕ) :=
    { toFun := fun n => Multiplicative.ofAdd (Finsupp.single () (Multiplicative.toAdd n))
      invFun := fun f => Multiplicative.ofAdd (Multiplicative.toAdd f ())
      left_inv := fun n => by simp
      right_inv := fun f => by
        apply Multiplicative.toAdd.injective
        ext
        simp
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        simp [Finsupp.single_add] }
  exact isKrullMonoid_of_mulEquiv_free equiv

private theorem isUnit_multiplicative_nat_iff (y : Multiplicative ℕ) :
    IsUnit y ↔ y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : Multiplicative.toAdd (u.val) + Multiplicative.toAdd (u.inv) = 0 := by
      rw [← toAdd_mul]
      simp
    have hzero : Multiplicative.toAdd u.val = 0 :=
      (Nat.add_eq_zero_iff.mp hmul).left
    exact Multiplicative.toAdd.injective hzero
  · rintro rfl
    exact isUnit_one

/-- If `θ : M →* Multiplicative ℕ` has kernel equal to the units and every element of `θ`-value
at least `2` splits into two nonunits, then `Irreducible a ↔ toAdd (θ a) = 1`. -/
theorem irreducible_iff_length_eq_one {M : Type*} [CommMonoid M]
    (θ : M →* Multiplicative ℕ)
    (hunit : ∀ x : M, θ x = 1 ↔ IsUnit x)
    (hsplit : ∀ x : M, 2 ≤ Multiplicative.toAdd (θ x) →
      ∃ a b : M, x = a * b ∧
        1 ≤ Multiplicative.toAdd (θ a) ∧ 1 ≤ Multiplicative.toAdd (θ b))
    {a : M} : Irreducible a ↔ Multiplicative.toAdd (θ a) = 1 := by
  constructor
  · intro hirr
    have hne : Multiplicative.toAdd (θ a) ≠ 0 := by
      intro hzero
      apply hirr.not_isUnit
      exact (hunit a).mp (Multiplicative.toAdd.injective hzero)
    by_contra hnotone
    have hge : 2 ≤ Multiplicative.toAdd (θ a) := by omega
    rcases hsplit a hge with ⟨b, c, habc, hb, hc⟩
    rcases hirr.isUnit_or_isUnit habc with hbu | hcu
    · have hbzero : Multiplicative.toAdd (θ b) = 0 := by
        simpa using congrArg Multiplicative.toAdd ((hunit b).mpr hbu)
      omega
    · have hczero : Multiplicative.toAdd (θ c) = 0 := by
        simpa using congrArg Multiplicative.toAdd ((hunit c).mpr hcu)
      omega
  · intro hone
    refine ⟨?_, ?_⟩
    · intro hau
      have hazero : Multiplicative.toAdd (θ a) = 0 := by
        simpa using congrArg Multiplicative.toAdd ((hunit a).mpr hau)
      omega
    · intro b c habc
      have hsum : Multiplicative.toAdd (θ b) + Multiplicative.toAdd (θ c) = 1 := by
        rw [← toAdd_mul, ← map_mul, ← habc, hone]
      by_cases hbzero : Multiplicative.toAdd (θ b) = 0
      · exact Or.inl ((hunit b).mp (Multiplicative.toAdd.injective hbzero))
      · have hczero : Multiplicative.toAdd (θ c) = 0 := by omega
        exact Or.inr ((hunit c).mp (Multiplicative.toAdd.injective hczero))

private theorem length_list_prod {M : Type*} [CommMonoid M]
    (θ : M →* Multiplicative ℕ)
    (l : List M) (hl : ∀ a ∈ l, Multiplicative.toAdd (θ a) = 1) :
    Multiplicative.toAdd (θ l.prod) = l.length := by
  induction l with
  | nil => simp
  | cons head tail ih =>
    have hhead : Multiplicative.toAdd (θ head) = 1 := hl head List.mem_cons_self
    have htail : Multiplicative.toAdd (θ tail.prod) = tail.length :=
      ih (fun a ha => hl a (List.mem_cons_of_mem head ha))
    simp only [List.prod_cons, map_mul, toAdd_mul, hhead, htail, List.length_cons]
    omega

private theorem exists_irreducible_list_of_pos_length {M : Type*} [CommMonoid M]
    (θ : M →* Multiplicative ℕ)
    (hunit : ∀ x : M, θ x = 1 ↔ IsUnit x)
    (hsplit : ∀ x : M, 2 ≤ Multiplicative.toAdd (θ x) →
      ∃ a b : M, x = a * b ∧
        1 ≤ Multiplicative.toAdd (θ a) ∧ 1 ≤ Multiplicative.toAdd (θ b)) :
    ∀ (k : ℕ) (x : M), 1 ≤ k → Multiplicative.toAdd (θ x) = k →
      ∃ l : List M, (∀ a ∈ l, Irreducible a) ∧ l.prod = x ∧ l.length = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hkpos hxlen
    by_cases hkone : k = 1
    · subst hkone
      refine ⟨[x], ?_, by simp, by simp⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact (irreducible_iff_length_eq_one θ hunit hsplit).mpr hxlen
    · have hge : 2 ≤ Multiplicative.toAdd (θ x) := by omega
      rcases hsplit x hge with ⟨a, b, hxab, hapos, hbpos⟩
      have hsum : Multiplicative.toAdd (θ a) + Multiplicative.toAdd (θ b) = k := by
        rw [← toAdd_mul, ← map_mul, ← hxab, hxlen]
      have halt : Multiplicative.toAdd (θ a) < k := by omega
      have hblt : Multiplicative.toAdd (θ b) < k := by omega
      rcases ih (Multiplicative.toAdd (θ a)) halt a hapos rfl with ⟨lA, hlAirr, hlAprod, hlAlen⟩
      rcases ih (Multiplicative.toAdd (θ b)) hblt b hbpos rfl with ⟨lB, hlBirr, hlBprod, hlBlen⟩
      refine ⟨lA ++ lB, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hcA | hcB
        · exact hlAirr c hcA
        · exact hlBirr c hcB
      · rw [List.prod_append, hlAprod, hlBprod, hxab]
      · rw [List.length_append, hlAlen, hlBlen, hsum]

/-- If `θ : M →* Multiplicative ℕ` is surjective, has kernel equal to the unit group, and every
element of length at least `2` splits into two nonunits, then `M` is half-factorial, `θ` is a
transfer homomorphism, and `M` is transfer Krull. -/
theorem isHalfFactorial_and_isTransferKrull_of_length_hom {M : Type} [CommMonoid M] [IsCancelMul M]
    (θ : M →* Multiplicative ℕ)
    (hsurj : Function.Surjective θ)
    (hunit : ∀ x : M, θ x = 1 ↔ IsUnit x)
    (hsplit : ∀ x : M, 2 ≤ Multiplicative.toAdd (θ x) →
      ∃ a b : M, x = a * b ∧
        1 ≤ Multiplicative.toAdd (θ a) ∧ 1 ≤ Multiplicative.toAdd (θ b)) :
    IsHalfFactorial M ∧ IsTransferHom θ ∧ IsTransferKrull M := by
  have hhf : IsHalfFactorial M := by
    refine ⟨?_, ?_⟩
    · intro x hxnu
      have hpos : 1 ≤ Multiplicative.toAdd (θ x) := by
        by_contra hnotpos
        have hzero : Multiplicative.toAdd (θ x) = 0 := by omega
        exact hxnu ((hunit x).mp (Multiplicative.toAdd.injective hzero))
      rcases exists_irreducible_list_of_pos_length θ hunit hsplit
        (Multiplicative.toAdd (θ x)) x hpos rfl with ⟨l, hlirr, hlprod, _⟩
      exact ⟨l, hlirr, hlprod⟩
    · intro lA lB hlA hlB hprod
      have hlenA : Multiplicative.toAdd (θ lA.prod) = lA.length :=
        length_list_prod θ lA fun a ha =>
          (irreducible_iff_length_eq_one θ hunit hsplit).mp (hlA a ha)
      have hlenB : Multiplicative.toAdd (θ lB.prod) = lB.length :=
        length_list_prod θ lB fun b hb =>
          (irreducible_iff_length_eq_one θ hunit hsplit).mp (hlB b hb)
      rw [← hlenA, hprod, hlenB]
  have htr : IsTransferHom θ := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      rcases hsurj y with ⟨x, rfl⟩
      exact ⟨x, 1, by simp⟩
    · intro x
      rw [isUnit_multiplicative_nat_iff, hunit]
    · intro u b c hubc
      by_cases hb : Multiplicative.toAdd b = 0
      · have hbeq : b = 1 := Multiplicative.toAdd.injective hb
        refine ⟨1, u, (one_mul u).symm, ⟨1, by simp [hbeq]⟩, ⟨1, by simp [hubc, hbeq]⟩⟩
      · by_cases hc : Multiplicative.toAdd c = 0
        · have hceq : c = 1 := Multiplicative.toAdd.injective hc
          refine ⟨u, 1, (mul_one u).symm, ⟨1, by simp [hubc, hceq]⟩, ⟨1, by simp [hceq]⟩⟩
        · have hsum : Multiplicative.toAdd (θ u) =
              Multiplicative.toAdd b + Multiplicative.toAdd c := by
            rw [hubc, toAdd_mul]
          have hupos : 1 ≤ Multiplicative.toAdd (θ u) := by omega
          rcases exists_irreducible_list_of_pos_length θ hunit hsplit
            (Multiplicative.toAdd (θ u)) u hupos rfl with ⟨l, hlirr, hlprod, hllen⟩
          let nb : ℕ := Multiplicative.toAdd b
          let lLeft : List M := l.take nb
          let lRight : List M := l.drop nb
          refine ⟨lLeft.prod, lRight.prod, ?_, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
          · rw [← List.prod_append, List.take_append_drop, hlprod]
          · simp only [Units.val_one, mul_one]
            apply Multiplicative.toAdd.injective
            rw [length_list_prod θ lLeft (fun a ha =>
              (irreducible_iff_length_eq_one θ hunit hsplit).mp
                (hlirr a (List.mem_of_mem_take ha)))]
            have hle : nb ≤ l.length := by omega
            simp [lLeft, List.length_take, hle, nb]
          · simp only [Units.val_one, mul_one]
            apply Multiplicative.toAdd.injective
            rw [length_list_prod θ lRight (fun a ha =>
              (irreducible_iff_length_eq_one θ hunit hsplit).mp
                (hlirr a (List.mem_of_mem_drop ha)))]
            simp only [lRight, List.length_drop, hllen, hsum, nb]
            omega
  exact ⟨hhf, htr, ⟨Multiplicative ℕ, inferInstance, inferInstance,
    isKrullMonoid_multiplicative_nat, θ, htr⟩⟩

end TransferKrullPositiveSemirings
