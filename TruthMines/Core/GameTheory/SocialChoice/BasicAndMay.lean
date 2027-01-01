/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.RelClasses
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Finset
import Mathlib.SetTheory.Cardinal.Order

set_option autoImplicit false

/-!
# Social Choice Theory: Preference Profiles, Axioms, and May's Theorem

This module establishes the foundational definitions for social choice theory over an electorate
`V` and alternative set `A`, together with **May's Theorem (1952)** characterizing simple majority
rule on two alternatives.

## Preference convention

Following `LinearOrder` and `TruthMines.Core.GameTheory.StableMatching`, higher elements are more
preferred: `r.lt a b` means "`b` is strictly preferred to `a`", and `r.le a b` means "`b` is weakly
preferred to `a`" (consistent with utility representation `u a < u b`).

## Main definitions and results

1. **Preference rankings**:
   - `StrictRanking A`: extensional strict total preference orders on `A` (no ties), with bridges
     `ofLinearOrder` / `toLinearOrder`, existence `nonempty` on any type `A` via `WellOrderingRel`,
     duality `dual`, pullback `comap`, permutation action `map`, restriction `restrict`, top-element
     insertion `pushTop`, and subset lifting `liftSubset`.
   - `WeakRanking A`: extensional weak preference orders (complete, transitive binary relations) on
     `A`, allowing indifference, with strict part `lt`, negative transitivity `lt_neg_trans`,
     bottom insertion `pushBottom`, and faithful embedding `StrictRanking.toWeakRanking`.
2. **Aggregation rules and standard axioms**:
   - `Profile`, `WeakProfile`, `SWF`, `WeakSWF`, `FullWeakSWF`, `SCF`.
   - Weak Pareto (unanimity), Independence of Irrelevant Alternatives (IIA), Dictatorship,
     Anonymity, Neutrality, Positive Responsiveness, Strong (Maskin) Monotonicity,
     Strategy-Proofness (incentive compatibility), and Surjectivity (citizen sovereignty).
3. **May's Theorem (1952)**:
   - `mays_theorem`: on a finite electorate `V`, a two-alternative decision rule allowing ties and
     individual indifference (`BinaryRule V := (V → Ordering) → Ordering`) satisfies anonymity,
     neutrality, and positive responsiveness if and only if it is `simpleMajority`.
   - `mays_theorem_strict`: the corresponding characterization for strict individual ballots
     (`StrictBinaryRule V := (V → Bool) → Ordering`).
   - `mays_theorem_odd`: for an odd finite electorate, a strict two-alternative rule
     `OddBinaryRule V := (V → Bool) → Bool` satisfies anonymity, neutrality, and monotonicity if
     and only if it is `oddSimpleMajority` (ties never occur).
   - `mays_theorem_two_alternatives`: the odd-electorate corollary lifted directly to `SWF V A`
     for any alternative set `A` with `Fintype.card A = 2`.

## References

* K. O. May, *A set of independent necessary and sufficient conditions for simple majority
  decision*, Econometrica 20(4) (1952), 680–684.
* A. Mas-Colell, M. D. Whinston, and J. R. Green, *Microeconomic Theory*, Oxford University Press
  (1995), Chapter 21.
* N. Nisan, T. Roughgarden, É. Tardos, and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press (2007), Chapter 9.
-/

@[expose] public section

namespace TruthMines.Core.GameTheory.SocialChoice

/-! ## Strict and Weak Preference Rankings -/

/-- A strict total preference order on an alternative set `A` (no ties).
`r.lt a b` means "`b` is strictly preferred to `a`" (higher is better). -/
@[ext]
structure StrictRanking (A : Type*) where
  /-- Strict preference relation (`r.lt a b` means `b` is strictly preferred to `a`). -/
  lt : A → A → Prop
  /-- Strict preference is irreflexive. -/
  irrefl : ∀ a, ¬ lt a a
  /-- Strict preference is transitive. -/
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- Any two alternatives are comparable (trichotomy). -/
  trichotomous : ∀ a b, lt a b ∨ a = b ∨ lt b a

namespace StrictRanking

variable {A B : Type*}

/-- Associated weak preference relation (`b` is at least as good as `a`). -/
def le (r : StrictRanking A) (a b : A) : Prop := r.lt a b ∨ a = b

theorem asymm (r : StrictRanking A) {a b : A} (h : r.lt a b) : ¬ r.lt b a :=
  fun hba => r.irrefl a (r.trans h hba)

theorem ne_of_lt (r : StrictRanking A) {a b : A} (h : r.lt a b) : a ≠ b :=
  fun hab => r.irrefl a (hab ▸ h)

theorem lt_of_ne_of_not_lt (r : StrictRanking A) {a b : A} (hne : a ≠ b) (h : ¬ r.lt b a) :
    r.lt a b := by
  rcases r.trichotomous a b with hab | rfl | hba
  · exact hab
  · exact absurd rfl hne
  · exact absurd hba h

theorem lt_iff_not_lt (r : StrictRanking A) {a b : A} (hne : a ≠ b) :
    r.lt a b ↔ ¬ r.lt b a :=
  ⟨r.asymm, r.lt_of_ne_of_not_lt hne⟩

theorem not_lt_iff_le (r : StrictRanking A) {a b : A} : ¬ r.lt a b ↔ r.le b a := by
  constructor
  · intro h
    rcases r.trichotomous a b with hab | rfl | hba
    · exact absurd hab h
    · exact Or.inr rfl
    · exact Or.inl hba
  · rintro (hba | rfl)
    · exact r.asymm hba
    · exact r.irrefl _

theorem lt_iff_not_le (r : StrictRanking A) {a b : A} : r.lt a b ↔ ¬ r.le b a := by
  rw [← r.not_lt_iff_le, not_not]

/-- Every `StrictRanking` satisfies Mathlib's `IsStrictTotalOrder`. -/
theorem isStrictTotalOrder (r : StrictRanking A) : IsStrictTotalOrder A r.lt where
  irrefl := r.irrefl
  trans _ _ _ h₁ h₂ := r.trans h₁ h₂
  trichotomous a b h₁ h₂ := by
    rcases r.trichotomous a b with h | h | h
    · exact absurd h h₁
    · exact h
    · exact absurd h h₂

/-- Construct a `StrictRanking` from a Mathlib `LinearOrder`. -/
def ofLinearOrder (L : LinearOrder A) : StrictRanking A :=
  letI : LinearOrder A := L
  { lt := (· < ·)
    irrefl := lt_irrefl
    trans := fun h₁ h₂ => lt_trans h₁ h₂
    trichotomous := lt_trichotomy }

/-- Construct a Mathlib `LinearOrder` from a `StrictRanking` using classical decidability. -/
@[instance_reducible]
noncomputable def toLinearOrder (r : StrictRanking A) : LinearOrder A := by
  classical
  haveI : IsStrictTotalOrder A r.lt := r.isStrictTotalOrder
  exact linearOrderOfSTO r.lt

@[simp]
theorem ofLinearOrder_lt (L : LinearOrder A) (a b : A) :
    (ofLinearOrder L).lt a b ↔ L.lt a b := Iff.rfl

/-- Every type admits at least one strict total ranking (via Mathlib's well-ordering theorem). -/
theorem nonempty (A : Type*) : Nonempty (StrictRanking A) :=
  let ⟨L, _⟩ := exists_wellFoundedLT A
  ⟨ofLinearOrder L⟩

/-- Reversed strict ranking (`b` is preferred to `a` iff `a` was preferred to `b`). -/
def dual (r : StrictRanking A) : StrictRanking A where
  lt a b := r.lt b a
  irrefl a := r.irrefl a
  trans h₁ h₂ := r.trans h₂ h₁
  trichotomous a b := by
    rcases r.trichotomous b a with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)

@[simp]
theorem dual_lt (r : StrictRanking A) (a b : A) : r.dual.lt a b ↔ r.lt b a := Iff.rfl

@[simp]
theorem dual_dual (r : StrictRanking A) : r.dual.dual = r := by
  ext a b; rfl

/-- Pullback of a strict ranking along an embedding `e : B ↪ A`. -/
def comap (r : StrictRanking A) (e : B ↪ A) : StrictRanking B where
  lt x y := r.lt (e x) (e y)
  irrefl x := r.irrefl (e x)
  trans h₁ h₂ := r.trans h₁ h₂
  trichotomous x y := by
    rcases r.trichotomous (e x) (e y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (e.injective h))
    · exact Or.inr (Or.inr h)

@[simp]
theorem comap_lt (r : StrictRanking A) (e : B ↪ A) (x y : B) :
    (r.comap e).lt x y ↔ r.lt (e x) (e y) := Iff.rfl

/-- Pushforward of a strict ranking along an equivalence `π : A ≃ B`. -/
def map (π : A ≃ B) (r : StrictRanking A) : StrictRanking B :=
  r.comap π.symm.toEmbedding

@[simp]
theorem map_lt (π : A ≃ B) (r : StrictRanking A) (x y : B) :
    (r.map π).lt x y ↔ r.lt (π.symm x) (π.symm y) := Iff.rfl

@[simp]
theorem map_lt_apply (π : A ≃ B) (r : StrictRanking A) (x y : A) :
    (r.map π).lt (π x) (π y) ↔ r.lt x y := by
  simp [map]

/-- Restriction of a strict ranking on `A` to a subset `S : Set A`. -/
def restrict (r : StrictRanking A) (S : Set A) : StrictRanking S :=
  r.comap (Function.Embedding.subtype (· ∈ S))

@[simp]
theorem restrict_lt (r : StrictRanking A) (S : Set A) (x y : S) :
    (r.restrict S).lt x y ↔ r.lt x.1 y.1 := Iff.rfl

/-- Predicate stating that `a` is the unique top-ranked (most preferred) alternative of `r`. -/
def IsTop (r : StrictRanking A) (a : A) : Prop :=
  ∀ x, x ≠ a → r.lt x a

theorem IsTop.unique {r : StrictRanking A} {a b : A} (ha : r.IsTop a) (hb : r.IsTop b) : a = b := by
  by_contra hne
  exact r.asymm (ha b (Ne.symm hne)) (hb a hne)

/-- Promote a single alternative `a` to the very top of `r`, keeping the relative order of all
other alternatives unchanged. -/
def pushTop (a : A) (r : StrictRanking A) : StrictRanking A where
  lt x y := (x ≠ a ∧ y = a) ∨ (x ≠ a ∧ y ≠ a ∧ r.lt x y)
  irrefl x h := by
    rcases h with ⟨hxa, rfl⟩ | ⟨_, _, hxx⟩
    · exact hxa rfl
    · exact r.irrefl x hxx
  trans := by
    rintro x y z (⟨hxa, rfl⟩ | ⟨hxa, hya, hxy⟩) (⟨hyz, rfl⟩ | ⟨hyz, hza, hyz'⟩)
    · exact absurd rfl hyz
    · exact absurd rfl hyz
    · exact Or.inl ⟨hxa, rfl⟩
    · exact Or.inr ⟨hxa, hza, r.trans hxy hyz'⟩
  trichotomous x y := by
    by_cases hxa : x = a
    · by_cases hya : y = a
      · exact Or.inr (Or.inl (hxa.trans hya.symm))
      · exact Or.inr (Or.inr (Or.inl ⟨hya, hxa⟩))
    · by_cases hya : y = a
      · exact Or.inl (Or.inl ⟨hxa, hya⟩)
      · rcases r.trichotomous x y with h | rfl | h
        · exact Or.inl (Or.inr ⟨hxa, hya, h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨hya, hxa, h⟩))

@[simp]
theorem pushTop_lt_self (a : A) (r : StrictRanking A) {x : A} (hx : x ≠ a) :
    (r.pushTop a).lt x a :=
  Or.inl ⟨hx, rfl⟩

@[simp]
theorem not_pushTop_lt_of_eq (a : A) (r : StrictRanking A) (y : A) :
    ¬ (r.pushTop a).lt a y := by
  rintro (⟨h, _⟩ | ⟨h, _, _⟩) <;> exact h rfl

theorem pushTop_lt_of_ne (a : A) (r : StrictRanking A) {x y : A} (hx : x ≠ a) (hy : y ≠ a) :
    (r.pushTop a).lt x y ↔ r.lt x y := by
  constructor
  · rintro (⟨_, rfl⟩ | ⟨_, _, h⟩)
    · exact absurd rfl hy
    · exact h
  · intro h
    exact Or.inr ⟨hx, hy, h⟩

theorem isTop_pushTop (a : A) (r : StrictRanking A) : (r.pushTop a).IsTop a :=
  fun _ hx => pushTop_lt_self a r hx

/-- Lift a subset `S : Set A` strictly above its complement, using `rS` to rank elements of `S`
and `base` to rank elements of `Sᶜ`. -/
def liftSubset (base : StrictRanking A) (S : Set A) (rS : StrictRanking S) : StrictRanking A where
  lt x y :=
    (x ∉ S ∧ y ∈ S) ∨
    (∃ (hx : x ∈ S) (hy : y ∈ S), rS.lt ⟨x, hx⟩ ⟨y, hy⟩) ∨
    (x ∉ S ∧ y ∉ S ∧ base.lt x y)
  irrefl x h := by
    rcases h with ⟨hxn, hxs⟩ | ⟨hx, _, hlt⟩ | ⟨_, _, hlt⟩
    · exact hxn hxs
    · exact rS.irrefl ⟨x, hx⟩ hlt
    · exact base.irrefl x hlt
  trans := by
    rintro x y z
      (⟨hxn, hys⟩ | ⟨hxs, hys, hxy⟩ | ⟨hxn, hyn, hxy⟩)
      (⟨hyn', hzs⟩ | ⟨hys', hzs, hyz⟩ | ⟨hyn', hzn, hyz⟩)
    · exact absurd hys hyn'
    · exact Or.inl ⟨hxn, hzs⟩
    · exact absurd hys hyn'
    · exact absurd hys hyn'
    · exact Or.inr (Or.inl ⟨hxs, hzs, rS.trans hxy hyz⟩)
    · exact absurd hys hyn'
    · exact Or.inl ⟨hxn, hzs⟩
    · exact absurd hys' hyn
    · exact Or.inr (Or.inr ⟨hxn, hzn, base.trans hxy hyz⟩)
  trichotomous x y := by
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · rcases rS.trichotomous ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
        · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, h⟩))
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, hx, h⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨hy, hx⟩))
    · by_cases hy : y ∈ S
      · exact Or.inl (Or.inl ⟨hx, hy⟩)
      · rcases base.trichotomous x y with h | rfl | h
        · exact Or.inl (Or.inr (Or.inr ⟨hx, hy, h⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy, hx, h⟩)))

theorem liftSubset_lt_of_notMem_mem (base : StrictRanking A) {S : Set A} (rS : StrictRanking S)
    {x y : A} (hx : x ∉ S) (hy : y ∈ S) : (liftSubset base S rS).lt x y :=
  Or.inl ⟨hx, hy⟩

theorem liftSubset_lt_iff_of_mem (base : StrictRanking A) {S : Set A} (rS : StrictRanking S)
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    (liftSubset base S rS).lt x y ↔ rS.lt ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro (⟨hxn, _⟩ | ⟨_, _, h⟩ | ⟨hxn, _, _⟩)
    · exact absurd hx hxn
    · exact h
    · exact absurd hx hxn
  · intro h
    exact Or.inr (Or.inl ⟨hx, hy, h⟩)

theorem liftSubset_lt_iff_of_notMem (base : StrictRanking A) {S : Set A} (rS : StrictRanking S)
    {x y : A} (hx : x ∉ S) (hy : y ∉ S) :
    (liftSubset base S rS).lt x y ↔ base.lt x y := by
  constructor
  · rintro (⟨_, hys⟩ | ⟨hxs, _, _⟩ | ⟨_, _, h⟩)
    · exact absurd hys hy
    · exact absurd hxs hx
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨hx, hy, h⟩)

theorem not_liftSubset_lt_of_mem_notMem (base : StrictRanking A) {S : Set A} (rS : StrictRanking S)
    {x y : A} (hx : x ∈ S) (hy : y ∉ S) : ¬ (liftSubset base S rS).lt x y :=
  (liftSubset base S rS).asymm (liftSubset_lt_of_notMem_mem base rS hy hx)

end StrictRanking

/-- A weak preference ranking (complete, transitive binary relation / total preorder) on `A`,
allowing indifference between distinct alternatives.
`r.le a b` means "`b` is at least as good as `a`" (higher is better). -/
@[ext]
structure WeakRanking (A : Type*) where
  /-- Weak preference relation (`r.le a b` means `b` is weakly preferred to `a`). -/
  le : A → A → Prop
  /-- Completeness (totality): every pair of alternatives is comparable. -/
  total : ∀ a b, le a b ∨ le b a
  /-- Transitivity of weak preference. -/
  trans : ∀ {a b c}, le a b → le b c → le a c

namespace WeakRanking

variable {A : Type*}

theorem refl (r : WeakRanking A) (a : A) : r.le a a := by
  rcases r.total a a with h | h <;> exact h

/-- Strict part of a weak ranking: `b` is strictly preferred to `a`. -/
def lt (r : WeakRanking A) (a b : A) : Prop := r.le a b ∧ ¬ r.le b a

/-- Indifference part of a weak ranking. -/
def indiff (r : WeakRanking A) (a b : A) : Prop := r.le a b ∧ r.le b a

theorem lt_iff_not_le (r : WeakRanking A) {a b : A} : r.lt a b ↔ ¬ r.le b a := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases r.total a b with hab | hba
    · exact hab
    · exact absurd hba h

theorem lt_irrefl (r : WeakRanking A) (a : A) : ¬ r.lt a a :=
  fun h => h.2 (r.refl a)

theorem lt_asymm (r : WeakRanking A) {a b : A} (h : r.lt a b) : ¬ r.lt b a :=
  fun hba => h.2 hba.1

theorem lt_trans (r : WeakRanking A) {a b c : A} (hab : r.lt a b) (hbc : r.lt b c) :
    r.lt a c :=
  ⟨r.trans hab.1 hbc.1, fun hca => hbc.2 (r.trans hca hab.1)⟩

/-- Negative transitivity of the strict part of a total preorder: if `a < c`, then for any `b`
either `a < b` or `b < c`. -/
theorem lt_neg_trans (r : WeakRanking A) {a c : A} (b : A) (hac : r.lt a c) :
    r.lt a b ∨ r.lt b c := by
  by_cases hab : r.lt a b
  · exact Or.inl hab
  · right
    rw [lt_iff_not_le] at hab ⊢
    rw [not_not] at hab
    intro hcb
    exact hac.2 (r.trans hcb hab)

theorem lt_of_lt_of_le (r : WeakRanking A) {a b c : A} (hab : r.lt a b) (hbc : r.le b c) :
    r.lt a c :=
  ⟨r.trans hab.1 hbc, fun hca => hab.2 (r.trans hbc hca)⟩

theorem lt_of_le_of_lt (r : WeakRanking A) {a b c : A} (hab : r.le a b) (hbc : r.lt b c) :
    r.lt a c :=
  ⟨r.trans hab hbc.1, fun hca => hbc.2 (r.trans hca hab)⟩

/-- Demote a single alternative `c` strictly below all other alternatives, preserving `r` on
`{x | x ≠ c}`. -/
def pushBottom (c : A) (r : WeakRanking A) : WeakRanking A where
  le x y := x = c ∨ (y ≠ c ∧ r.le x y)
  total x y := by
    by_cases hxc : x = c
    · exact Or.inl (Or.inl hxc)
    · by_cases hyc : y = c
      · exact Or.inr (Or.inl hyc)
      · rcases r.total x y with h | h
        · exact Or.inl (Or.inr ⟨hyc, h⟩)
        · exact Or.inr (Or.inr ⟨hxc, h⟩)
  trans := by
    rintro x y z (rfl | ⟨hyc, hxy⟩) (hy | ⟨hzc, hyz⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact absurd hy hyc
    · exact Or.inr ⟨hzc, r.trans hxy hyz⟩

theorem pushBottom_lt_of_ne (c : A) (r : WeakRanking A) {x : A} (hx : x ≠ c) :
    (r.pushBottom c).lt c x := by
  rw [lt_iff_not_le]
  rintro (h | ⟨h, _⟩)
  · exact hx h
  · exact h rfl

theorem pushBottom_le_iff_of_ne (c : A) (r : WeakRanking A) {x y : A} (hx : x ≠ c) (hy : y ≠ c) :
    (r.pushBottom c).le x y ↔ r.le x y := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd h hx
    · exact h
  · intro h
    exact Or.inr ⟨hy, h⟩

end WeakRanking

/-- Embed a `StrictRanking` faithfully as a `WeakRanking` with no nontrivial ties. -/
def StrictRanking.toWeakRanking {A : Type*} (r : StrictRanking A) : WeakRanking A where
  le := r.le
  total a b := by
    rcases r.trichotomous a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  trans := by
    rintro a b c (hab | rfl) (hbc | rfl)
    · exact Or.inl (r.trans hab hbc)
    · exact Or.inl hab
    · exact Or.inl hbc
    · exact Or.inr rfl

@[simp]
theorem StrictRanking.toWeakRanking_le {A : Type*} (r : StrictRanking A) (a b : A) :
    r.toWeakRanking.le a b ↔ r.le a b := Iff.rfl

@[simp]
theorem StrictRanking.toWeakRanking_lt {A : Type*} (r : StrictRanking A) (a b : A) :
    r.toWeakRanking.lt a b ↔ r.lt a b := by
  rw [WeakRanking.lt_iff_not_le, toWeakRanking_le, r.lt_iff_not_le]

/-! ## Profiles, Aggregation Rules, and Standard Axioms -/

/-- A strict preference profile assigning a `StrictRanking A` to each voter `i : V`. -/
abbrev Profile (V A : Type*) := V → StrictRanking A

/-- A weak preference profile assigning a `WeakRanking A` to each voter `i : V`. -/
abbrev WeakProfile (V A : Type*) := V → WeakRanking A

/-- A strict Social Welfare Function (SWF) mapping strict profiles to strict social rankings. -/
abbrev SWF (V A : Type*) := Profile V A → StrictRanking A

/-- A Social Welfare Function mapping strict profiles to weak social rankings (allowing ties). -/
abbrev WeakSWF (V A : Type*) := Profile V A → WeakRanking A

/-- Arrow's full-domain Social Welfare Function mapping weak profiles to weak social rankings. -/
abbrev FullWeakSWF (V A : Type*) := WeakProfile V A → WeakRanking A

/-- A Social Choice Function (SCF) selecting a single winning alternative from each strict
preference profile. -/
abbrev SCF (V A : Type*) := Profile V A → A

namespace WeakSWF

variable {V A : Type*}

/-- Weak Pareto (unanimity): if every voter strictly prefers `b` to `a`, society strictly prefers
`b` to `a`. -/
def WeakPareto (F : WeakSWF V A) : Prop :=
  ∀ (P : Profile V A) (a b : A), (∀ i, (P i).lt a b) → (F P).lt a b

/-- Independence of Irrelevant Alternatives (IIA): the weak social ranking of `(a, b)` depends
only on individual rankings of `(a, b)`. -/
def IIA (F : WeakSWF V A) : Prop :=
  ∀ (P Q : Profile V A) (a b : A),
    (∀ i, (P i).lt a b ↔ (Q i).lt a b) → ((F P).le a b ↔ (F Q).le a b)

/-- Strict Independence of Irrelevant Alternatives: the strict social ranking of distinct `(a, b)`
depends only on individual rankings of `(a, b)`. -/
def StrictIIA (F : WeakSWF V A) : Prop :=
  ∀ (P Q : Profile V A) (a b : A), a ≠ b →
    (∀ i, (P i).lt a b ↔ (Q i).lt a b) → ((F P).lt a b ↔ (F Q).lt a b)

theorem IIA.strictIIA {F : WeakSWF V A} (hIIA : IIA F) : StrictIIA F := by
  intro P Q a b hab hPQ
  rw [WeakRanking.lt_iff_not_le, WeakRanking.lt_iff_not_le]
  have hPQ' : ∀ i, (P i).lt b a ↔ (Q i).lt b a := by
    intro i
    rw [(P i).lt_iff_not_lt hab.symm, (Q i).lt_iff_not_lt hab.symm, hPQ i]
  exact not_congr (hIIA P Q b a hPQ')

/-- Voter `d` is a dictator for `F` if whenever `d` strictly prefers `b` to `a`, society strictly
prefers `b` to `a`. -/
def IsDictator (F : WeakSWF V A) (d : V) : Prop :=
  ∀ (P : Profile V A) (a b : A), (P d).lt a b → (F P).lt a b

/-- `F` is dictatorial if it has a dictator. -/
def Dictatorial (F : WeakSWF V A) : Prop :=
  ∃ d : V, IsDictator F d

end WeakSWF

namespace SWF

variable {V A : Type*}

/-- View a strict SWF as a `WeakSWF` via `StrictRanking.toWeakRanking`. -/
def toWeakSWF (F : SWF V A) : WeakSWF V A :=
  fun P => (F P).toWeakRanking

/-- Weak Pareto (unanimity) for a strict SWF. -/
def WeakPareto (F : SWF V A) : Prop :=
  ∀ (P : Profile V A) (a b : A), (∀ i, (P i).lt a b) → (F P).lt a b

/-- Independence of Irrelevant Alternatives (IIA) for a strict SWF. -/
def IIA (F : SWF V A) : Prop :=
  ∀ (P Q : Profile V A) (a b : A),
    (∀ i, (P i).lt a b ↔ (Q i).lt a b) → ((F P).lt a b ↔ (F Q).lt a b)

/-- Voter `d` is a dictator for a strict SWF `F` if `F P = P d` for every profile `P`. -/
def IsDictator (F : SWF V A) (d : V) : Prop :=
  ∀ P : Profile V A, F P = P d

/-- A strict SWF is dictatorial if it has a dictator. -/
def Dictatorial (F : SWF V A) : Prop :=
  ∃ d : V, IsDictator F d

/-- Anonymity: permuting voters does not change the social ranking. -/
def Anonymous (F : SWF V A) : Prop :=
  ∀ (P : Profile V A) (σ : Equiv.Perm V), F (P ∘ σ) = F P

/-- Neutrality: relabeling alternatives commutes with social aggregation. -/
def Neutral (F : SWF V A) : Prop :=
  ∀ (P : Profile V A) (π : Equiv.Perm A), F (fun i => (P i).map π) = (F P).map π

theorem toWeakSWF_weakPareto {F : SWF V A} (h : WeakPareto F) :
    WeakSWF.WeakPareto F.toWeakSWF := by
  intro P a b hall
  rw [toWeakSWF, StrictRanking.toWeakRanking_lt]
  exact h P a b hall

theorem toWeakSWF_strictIIA {F : SWF V A} (h : IIA F) :
    WeakSWF.StrictIIA F.toWeakSWF := by
  intro P Q a b _ hPQ
  simp only [toWeakSWF, StrictRanking.toWeakRanking_lt]
  exact h P Q a b hPQ

end SWF

namespace FullWeakSWF

variable {V A : Type*}

/-- Weak Pareto (unanimity) on the full weak-preference domain. -/
def WeakPareto (F : FullWeakSWF V A) : Prop :=
  ∀ (P : WeakProfile V A) (a b : A), (∀ i, (P i).lt a b) → (F P).lt a b

/-- Independence of Irrelevant Alternatives (IIA) on the full weak-preference domain. -/
def IIA (F : FullWeakSWF V A) : Prop :=
  ∀ (P Q : WeakProfile V A) (a b : A),
    (∀ i, ((P i).le a b ↔ (Q i).le a b) ∧ ((P i).le b a ↔ (Q i).le b a)) →
    ((F P).le a b ↔ (F Q).le a b)

/-- Voter `d` is a dictator on the full weak-preference domain if strict preferences of `d` always
become strict social preferences. -/
def IsDictator (F : FullWeakSWF V A) (d : V) : Prop :=
  ∀ (P : WeakProfile V A) (a b : A), (P d).lt a b → (F P).lt a b

/-- `F` is dictatorial on the full weak-preference domain. -/
def Dictatorial (F : FullWeakSWF V A) : Prop :=
  ∃ d : V, IsDictator F d

end FullWeakSWF

namespace SCF

variable {V A : Type*}

/-- Citizen sovereignty (surjectivity / onto): every alternative is chosen at some profile. -/
def Surjective (f : SCF V A) : Prop :=
  Function.Surjective f

/-- Weak Pareto efficiency for a social choice function: no unanimously dominated alternative
is chosen. -/
def WeakPareto (f : SCF V A) : Prop :=
  ∀ (P : Profile V A) (a b : A), a ≠ b → (∀ i, (P i).lt b a) → f P ≠ b

/-- Strong (Maskin / Muller–Satterthwaite) monotonicity: if `f P` does not fall relative to any
alternative in any voter's ranking when moving from `P` to `Q`, then `f Q = f P`. -/
def StrongMonotone (f : SCF V A) : Prop :=
  ∀ (P Q : Profile V A),
    (∀ i x, (P i).lt x (f P) → (Q i).lt x (f P)) → f Q = f P

theorem strongMonotone_iff_upper (f : SCF V A) :
    StrongMonotone f ↔
      ∀ (P Q : Profile V A),
        (∀ i x, (Q i).lt (f P) x → (P i).lt (f P) x) → f Q = f P := by
  constructor
  · intro hf P Q hQ
    apply hf P Q
    intro i x hlt
    have hne : x ≠ f P := (P i).ne_of_lt hlt
    by_contra hnot
    have hQlt : (Q i).lt (f P) x := (Q i).lt_of_ne_of_not_lt hne.symm hnot
    exact (P i).asymm hlt (hQ i x hQlt)
  · intro hf P Q hP
    apply hf P Q
    intro i x hlt
    have hne : x ≠ f P := ((Q i).ne_of_lt hlt).symm
    by_contra hnot
    have hPlt : (P i).lt x (f P) := (P i).lt_of_ne_of_not_lt hne hnot
    exact (Q i).asymm hlt (hP i x hPlt)

/-- Strategy-proofness (dominant-strategy incentive compatibility): no voter can obtain a
strictly more preferred outcome by misreporting their ranking. -/
def StrategyProof [DecidableEq V] (f : SCF V A) : Prop :=
  ∀ (P : Profile V A) (i : V) (r' : StrictRanking A),
    ¬ (P i).lt (f P) (f (Function.update P i r'))

/-- Anonymity for a social choice function. -/
def Anonymous (f : SCF V A) : Prop :=
  ∀ (P : Profile V A) (σ : Equiv.Perm V), f (P ∘ σ) = f P

/-- Neutrality for a social choice function. -/
def Neutral (f : SCF V A) : Prop :=
  ∀ (P : Profile V A) (π : Equiv.Perm A), f (fun i => (P i).map π) = π (f P)

/-- Voter `d` is a dictator on `Set.range f` if `f P` is always `d`'s strictly most preferred
alternative within `Set.range f`. -/
def IsRangeDictator (f : SCF V A) (d : V) : Prop :=
  ∀ (P : Profile V A), ∀ x ∈ Set.range f, x ≠ f P → (P d).lt x (f P)

/-- `f` is dictatorial on its range. -/
def RangeDictatorial (f : SCF V A) : Prop :=
  ∃ d : V, IsRangeDictator f d

/-- Voter `d` is a dictator for `f` if `f P` is always `d`'s globally top-ranked alternative. -/
def IsDictator (f : SCF V A) (d : V) : Prop :=
  ∀ (P : Profile V A), (P d).IsTop (f P)

/-- `f` is dictatorial. -/
def Dictatorial (f : SCF V A) : Prop :=
  ∃ d : V, IsDictator f d

theorem isRangeDictator_iff_isDictator {f : SCF V A} (hsurj : Surjective f) (d : V) :
    IsRangeDictator f d ↔ IsDictator f d := by
  constructor
  · intro hd P x hx
    exact hd P x (hsurj x) hx
  · intro hd P x _ hx
    exact hd P x hx

end SCF

/-! ## May's Theorem (1952) -/

section May

variable {V A : Type*}

/-- Integer score of a binary vote (`lt ↦ -1`, `eq ↦ 0`, `gt ↦ 1`), matching May (1952). -/
def voteScore : Ordering → ℤ
  | .lt => -1
  | .eq => 0
  | .gt => 1

@[simp]
theorem voteScore_swap (o : Ordering) : voteScore o.swap = -voteScore o := by
  cases o <;> rfl

/-- A two-alternative group decision function allowing individual indifference and social ties
(`Ordering`: `.gt` = prefers first alternative, `.eq` = tie/indifference, `.lt` = prefers second).
-/
abbrev BinaryRule (V : Type*) := (V → Ordering) → Ordering

namespace BinaryRule

variable {V : Type*}

/-- Anonymity: permuting voters leaves the decision unchanged. -/
def Anonymous (g : BinaryRule V) : Prop :=
  ∀ (p : V → Ordering) (σ : Equiv.Perm V), g (p ∘ σ) = g p

/-- Neutrality (duality): reversing every voter's preference reverses the social decision. -/
def Neutral (g : BinaryRule V) : Prop :=
  ∀ p : V → Ordering, g (fun i => (p i).swap) = (g p).swap

/-- Positive responsiveness (May 1952): if every voter moves weakly in favor of `.gt`, at least
one voter moves strictly in favor of `.gt`, and the initial outcome is not `.lt`, then the new
outcome is strictly `.gt`. -/
def PositivelyResponsive (g : BinaryRule V) : Prop :=
  ∀ (p q : V → Ordering),
    (∀ i, voteScore (p i) ≤ voteScore (q i)) →
    (∃ i, voteScore (p i) < voteScore (q i)) →
    (g p = .eq ∨ g p = .gt) →
    g q = .gt

end BinaryRule

/-- Simple majority rule on a finite electorate `V` with individual abstentions/indifference:
compares the number of `.gt` votes with the number of `.lt` votes. -/
def simpleMajority [Fintype V] : BinaryRule V :=
  fun p =>
    compare (Finset.univ.filter (fun i => p i = .gt)).card
      (Finset.univ.filter (fun i => p i = .lt)).card

private theorem compare_nat_def (a b : ℕ) :
    compare a b = if a < b then .lt else if a = b then .eq else .gt := rfl

private theorem compare_nat_swap (a b : ℕ) : (compare a b).swap = compare b a := by
  rw [compare_nat_def, compare_nat_def]
  split_ifs <;> first | rfl | omega

private theorem compare_nat_eq_lt {a b : ℕ} (h : a < b) : compare a b = .lt := by
  rw [compare_nat_def]; simp [h]

private theorem compare_nat_eq_eq {a b : ℕ} (h : a = b) : compare a b = .eq := by
  rw [compare_nat_def]; split_ifs <;> first | rfl | omega

private theorem compare_nat_eq_gt {a b : ℕ} (h : b < a) : compare a b = .gt := by
  rw [compare_nat_def]; split_ifs <;> first | rfl | omega

private theorem le_of_compare_nat_eq_or_gt {a b : ℕ} (h : compare a b = .eq ∨ compare a b = .gt) :
    b ≤ a := by
  rw [compare_nat_def] at h
  split_ifs at h <;> first | omega | simp at h

private theorem card_filter_comp_perm [Fintype V] (p : V → Ordering) (o : Ordering)
    (σ : Equiv.Perm V) :
    (Finset.univ.filter (fun i => p (σ i) = o)).card =
      (Finset.univ.filter (fun i => p i = o)).card := by
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨σ.symm j, by simp [hj], σ.apply_symm_apply j⟩

/-- Construct an involution on `V` swapping two disjoint finsets of equal cardinality and fixing
all elements outside their union. -/
private noncomputable def swapDisjointFinsets [DecidableEq V] {s t : Finset V}
    (hd : Disjoint s t) (hcard : s.card = t.card) : Equiv.Perm V := by
  classical
  let e : s ≃ t := Fintype.equivOfCardEq (by simp [hcard])
  refine
    { toFun := fun x =>
        if hx : x ∈ s then (e ⟨x, hx⟩).1
        else if ht : x ∈ t then (e.symm ⟨x, ht⟩).1
        else x
      invFun := fun x =>
        if hx : x ∈ s then (e ⟨x, hx⟩).1
        else if ht : x ∈ t then (e.symm ⟨x, ht⟩).1
        else x
      left_inv := ?_
      right_inv := ?_ }
  all_goals
    intro x
    by_cases hx : x ∈ s
    · have h1 : (e ⟨x, hx⟩).1 ∈ t := (e ⟨x, hx⟩).2
      have h2 : (e ⟨x, hx⟩).1 ∉ s := Finset.disjoint_right.mp hd h1
      simp [hx, h1, h2]
    · by_cases ht : x ∈ t
      · have h1 : (e.symm ⟨x, ht⟩).1 ∈ s := (e.symm ⟨x, ht⟩).2
        simp [hx, ht, h1]
      · simp [hx, ht]

private theorem swapDisjointFinsets_mem_left [DecidableEq V] {s t : Finset V}
    (hd : Disjoint s t) (hcard : s.card = t.card) {x : V} (hx : x ∈ s) :
    swapDisjointFinsets hd hcard x ∈ t := by
  unfold swapDisjointFinsets
  simp [hx]

private theorem swapDisjointFinsets_mem_right [DecidableEq V] {s t : Finset V}
    (hd : Disjoint s t) (hcard : s.card = t.card) {x : V} (hx : x ∈ t) :
    swapDisjointFinsets hd hcard x ∈ s := by
  have hns : x ∉ s := Finset.disjoint_right.mp hd hx
  unfold swapDisjointFinsets
  simp [hns, hx]

private theorem swapDisjointFinsets_notMem [DecidableEq V] {s t : Finset V}
    (hd : Disjoint s t) (hcard : s.card = t.card) {x : V} (hns : x ∉ s) (hnt : x ∉ t) :
    swapDisjointFinsets hd hcard x = x := by
  unfold swapDisjointFinsets
  simp [hns, hnt]

theorem simpleMajority_anonymous [Fintype V] : BinaryRule.Anonymous (simpleMajority (V := V)) := by
  intro p σ
  simp only [simpleMajority, Function.comp_apply, card_filter_comp_perm]

theorem simpleMajority_neutral [Fintype V] : BinaryRule.Neutral (simpleMajority (V := V)) := by
  intro p
  simp only [simpleMajority]
  have h1 : Finset.univ.filter (fun i => (p i).swap = .gt) =
      Finset.univ.filter (fun i => p i = .lt) := by
    ext i; cases p i <;> simp
  have h2 : Finset.univ.filter (fun i => (p i).swap = .lt) =
      Finset.univ.filter (fun i => p i = .gt) := by
    ext i; cases p i <;> simp
  rw [h1, h2, compare_nat_swap]

theorem simpleMajority_positivelyResponsive [Fintype V] :
    BinaryRule.PositivelyResponsive (simpleMajority (V := V)) := by
  intro p q hle ⟨i₀, hlt⟩ hp
  let pGt := Finset.univ.filter (fun i => p i = .gt)
  let qGt := Finset.univ.filter (fun i => q i = .gt)
  let pLt := Finset.univ.filter (fun i => p i = .lt)
  let qLt := Finset.univ.filter (fun i => q i = .lt)
  have hGt_sub : pGt ⊆ qGt := by
    intro i hi
    simp only [pGt, qGt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h := hle i
    rw [hi] at h
    cases hqi : q i <;> simp [hqi, voteScore] at h ⊢
  have hLt_sub : qLt ⊆ pLt := by
    intro i hi
    simp only [pLt, qLt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h := hle i
    rw [hi] at h
    cases hpi : p i <;> simp [hpi, voteScore] at h ⊢
  have hGt_le : pGt.card ≤ qGt.card := Finset.card_le_card hGt_sub
  have hLt_le : qLt.card ≤ pLt.card := Finset.card_le_card hLt_sub
  have hp_ge : pLt.card ≤ pGt.card := le_of_compare_nat_eq_or_gt hp
  have hstrict : qLt.card < qGt.card := by
    cases hpi : p i₀ <;> cases hqi : q i₀ <;> simp [hpi, hqi, voteScore] at hlt
    · have hss : qLt ⊂ pLt := Finset.ssubset_iff_subset_ne.mpr ⟨hLt_sub, fun heq => by
        have hmem : i₀ ∈ qLt := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩
        simp [qLt, hqi] at hmem⟩
      have := Finset.card_lt_card hss
      omega
    · have hss : pGt ⊂ qGt := Finset.ssubset_iff_subset_ne.mpr ⟨hGt_sub, fun heq => by
        have hmem : i₀ ∈ pGt := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩
        simp [pGt, hpi] at hmem⟩
      have := Finset.card_lt_card hss
      omega
    · have hss : pGt ⊂ qGt := Finset.ssubset_iff_subset_ne.mpr ⟨hGt_sub, fun heq => by
        have hmem : i₀ ∈ pGt := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩
        simp [pGt, hpi] at hmem⟩
      have := Finset.card_lt_card hss
      omega
  exact compare_nat_eq_gt hstrict

private theorem may_eq_of_card_eq [Fintype V] {g : BinaryRule V}
    (hanon : g.Anonymous) (hneut : g.Neutral) (p : V → Ordering)
    (hcard : (Finset.univ.filter (fun i => p i = .gt)).card =
      (Finset.univ.filter (fun i => p i = .lt)).card) :
    g p = .eq := by
  classical
  let s := Finset.univ.filter (fun i => p i = .gt)
  let t := Finset.univ.filter (fun i => p i = .lt)
  have hd : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro i his hit
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at his hit
    rw [his] at hit
    exact Ordering.noConfusion hit
  let σ := swapDisjointFinsets hd hcard
  have hcomp : p ∘ σ = fun i => (p i).swap := by
    funext i
    simp only [Function.comp_apply]
    cases hpi : p i
    · have hit : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩
      have hσ : σ i ∈ s := swapDisjointFinsets_mem_right hd hcard hit
      exact (Finset.mem_filter.mp hσ).2
    · have hns : i ∉ s := by simp [s, hpi]
      have hnt : i ∉ t := by simp [t, hpi]
      rw [swapDisjointFinsets_notMem hd hcard hns hnt, hpi]
      rfl
    · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩
      have hσ : σ i ∈ t := swapDisjointFinsets_mem_left hd hcard his
      exact (Finset.mem_filter.mp hσ).2
  have hswap : (g p).swap = g p := by
    rw [← hneut p, ← hcomp, hanon p σ]
  cases hgp : g p <;> simp [hgp] at hswap ⊢

private theorem may_gt_of_card_gt [Fintype V] {g : BinaryRule V}
    (hanon : g.Anonymous) (hneut : g.Neutral) (hpr : g.PositivelyResponsive)
    (p : V → Ordering)
    (hgt : (Finset.univ.filter (fun i => p i = .lt)).card <
      (Finset.univ.filter (fun i => p i = .gt)).card) :
    g p = .gt := by
  classical
  let s := Finset.univ.filter (fun i => p i = .gt)
  let t := Finset.univ.filter (fun i => p i = .lt)
  have hst : t.card < s.card := hgt
  have hle : s.card - t.card ≤ s.card := Nat.sub_le _ _
  obtain ⟨u, hus, hucard⟩ := Finset.exists_subset_card_eq hle
  let p₀ : V → Ordering := fun i => if i ∈ u then .eq else p i
  have hcard₀ : (Finset.univ.filter (fun i => p₀ i = .gt)).card =
      (Finset.univ.filter (fun i => p₀ i = .lt)).card := by
    have h1 : Finset.univ.filter (fun i => p₀ i = .gt) = s \ u := by
      ext i
      simp only [p₀, s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hi : i ∈ u <;> simp [hi]
    have h2 : Finset.univ.filter (fun i => p₀ i = .lt) = t := by
      ext i
      simp only [p₀, t, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ u
      · have his : p i = .gt := (Finset.mem_filter.mp (hus hi)).2
        simp [hi, his]
      · simp [hi]
    rw [h1, h2, Finset.card_sdiff_of_subset hus, hucard]
    omega
  have hg₀ : g p₀ = .eq := may_eq_of_card_eq hanon hneut p₀ hcard₀
  have hmon : ∀ i, voteScore (p₀ i) ≤ voteScore (p i) := by
    intro i
    by_cases hi : i ∈ u
    · have his : p i = .gt := (Finset.mem_filter.mp (hus hi)).2
      simp [p₀, hi, his, voteScore]
    · simp [p₀, hi]
  have hne : u.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  have hstrict : ∃ i, voteScore (p₀ i) < voteScore (p i) := by
    refine ⟨i₀, ?_⟩
    have his : p i₀ = .gt := (Finset.mem_filter.mp (hus hi₀)).2
    simp [p₀, hi₀, his, voteScore]
  exact hpr p₀ p hmon hstrict (Or.inl hg₀)

/-- **May's Theorem (1952)**: over a finite electorate `V`, a two-alternative group decision rule
allowing ties and individual indifference satisfies anonymity, neutrality, and positive
responsiveness if and only if it is simple majority rule. -/
theorem mays_theorem [Fintype V] (g : BinaryRule V) :
    (g.Anonymous ∧ g.Neutral ∧ g.PositivelyResponsive) ↔ g = simpleMajority := by
  constructor
  · rintro ⟨hanon, hneut, hpr⟩
    funext p
    let nGt := (Finset.univ.filter (fun i => p i = .gt)).card
    let nLt := (Finset.univ.filter (fun i => p i = .lt)).card
    change g p = compare nGt nLt
    rcases lt_trichotomy nGt nLt with hlt | heq | hgt
    · have hswap_gt : (Finset.univ.filter (fun i => (p i).swap = .lt)).card <
          (Finset.univ.filter (fun i => (p i).swap = .gt)).card := by
        have h1 : Finset.univ.filter (fun i => (p i).swap = .gt) =
            Finset.univ.filter (fun i => p i = .lt) := by
          ext i; cases p i <;> simp
        have h2 : Finset.univ.filter (fun i => (p i).swap = .lt) =
            Finset.univ.filter (fun i => p i = .gt) := by
          ext i; cases p i <;> simp
        rw [h1, h2]
        exact hlt
      have hgp' : g (fun i => (p i).swap) = .gt :=
        may_gt_of_card_gt hanon hneut hpr _ hswap_gt
      rw [hneut p] at hgp'
      have hgp : g p = .lt := by cases h : g p <;> simp [h] at hgp' ⊢
      rw [hgp, compare_nat_eq_lt hlt]
    · rw [may_eq_of_card_eq hanon hneut p heq, compare_nat_eq_eq heq]
    · rw [may_gt_of_card_gt hanon hneut hpr p hgt, compare_nat_eq_gt hgt]
  · rintro rfl
    exact ⟨simpleMajority_anonymous, simpleMajority_neutral, simpleMajority_positivelyResponsive⟩

/-! ### Strict-Ballot May's Theorem and Odd-Electorate Corollary -/

/-- A two-alternative decision rule on strict individual ballots (`V → Bool`), allowing social
ties (`Ordering`). -/
abbrev StrictBinaryRule (V : Type*) := (V → Bool) → Ordering

namespace StrictBinaryRule

variable {V : Type*}

/-- Anonymity for a strict-ballot binary rule. -/
def Anonymous (g : StrictBinaryRule V) : Prop :=
  ∀ (p : V → Bool) (σ : Equiv.Perm V), g (p ∘ σ) = g p

/-- Neutrality for a strict-ballot binary rule. -/
def Neutral (g : StrictBinaryRule V) : Prop :=
  ∀ p : V → Bool, g (fun i => !p i) = (g p).swap

/-- Positive responsiveness for a strict-ballot binary rule. -/
def PositivelyResponsive (g : StrictBinaryRule V) : Prop :=
  ∀ (p q : V → Bool),
    (∀ i, p i = true → q i = true) →
    (∃ i, p i = false ∧ q i = true) →
    (g p = .eq ∨ g p = .gt) →
    g q = .gt

end StrictBinaryRule

/-- Simple majority rule on strict binary ballots (`V → Bool`). -/
def strictSimpleMajority [Fintype V] : StrictBinaryRule V :=
  fun p =>
    compare (Finset.univ.filter (fun i => p i = true)).card
      (Finset.univ.filter (fun i => p i = false)).card

private theorem card_true_add_card_false [Fintype V] (p : V → Bool) :
    (Finset.univ.filter (fun i => p i = true)).card +
      (Finset.univ.filter (fun i => p i = false)).card = Fintype.card V := by
  classical
  have hd : Disjoint (Finset.univ.filter (fun i => p i = true))
      (Finset.univ.filter (fun i => p i = false)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Finset.univ.filter (fun i => p i = true) ∪
      Finset.univ.filter (fun i => p i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases p i <;> simp
  rw [← Finset.card_union_of_disjoint hd, hunion, Finset.card_univ]

private theorem strict_eq_of_same_card [Fintype V] {g : StrictBinaryRule V}
    (hanon : g.Anonymous) {p q : V → Bool}
    (hcard : (Finset.univ.filter (fun i => p i = true)).card =
      (Finset.univ.filter (fun i => q i = true)).card) :
    g p = g q := by
  classical
  let s₁ := Finset.univ.filter (fun i => p i = true)
  let s₂ := Finset.univ.filter (fun i => q i = true)
  let t₁ := Finset.univ.filter (fun i => p i = false)
  let t₂ := Finset.univ.filter (fun i => q i = false)
  have hcard_s : s₁.card = s₂.card := hcard
  have hcard_f : t₁.card = t₂.card := by
    have hp : s₁.card + t₁.card = Fintype.card V := card_true_add_card_false p
    have hq : s₂.card + t₂.card = Fintype.card V := card_true_add_card_false q
    omega
  let eT : s₁ ≃ s₂ := Fintype.equivOfCardEq (by simp [hcard_s])
  let eF : t₁ ≃ t₂ := Fintype.equivOfCardEq (by simp [hcard_f])
  let σ : Equiv.Perm V :=
    { toFun := fun x =>
        if hx : x ∈ s₁ then (eT ⟨x, hx⟩).1
        else (eF ⟨x, by
          simp only [s₁, t₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          cases hpx : p x <;> simp [hpx] at hx ⊢⟩).1
      invFun := fun x =>
        if hx : x ∈ s₂ then (eT.symm ⟨x, hx⟩).1
        else (eF.symm ⟨x, by
          simp only [s₂, t₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          cases hqx : q x <;> simp [hqx] at hx ⊢⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ s₁
        · have hmem : (eT ⟨x, hx⟩).1 ∈ s₂ := (eT ⟨x, hx⟩).2
          simp [hx, hmem]
        · have hxt : x ∈ t₁ := by
            simp only [s₁, t₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            cases hpx : p x <;> simp [hpx] at hx ⊢
          have hmem : (eF ⟨x, hxt⟩).1 ∈ t₂ := (eF ⟨x, hxt⟩).2
          have hns : (eF ⟨x, hxt⟩).1 ∉ s₂ := by
            simp only [s₂, t₂, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
            simp [hmem]
          simp [hx, hns]
      right_inv := fun x => by
        by_cases hx : x ∈ s₂
        · have hmem : (eT.symm ⟨x, hx⟩).1 ∈ s₁ := (eT.symm ⟨x, hx⟩).2
          simp [hx, hmem]
        · have hxt : x ∈ t₂ := by
            simp only [s₂, t₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            cases hqx : q x <;> simp [hqx] at hx ⊢
          have hmem : (eF.symm ⟨x, hxt⟩).1 ∈ t₁ := (eF.symm ⟨x, hxt⟩).2
          have hns : (eF.symm ⟨x, hxt⟩).1 ∉ s₁ := by
            simp only [s₁, t₁, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
            simp [hmem]
          simp [hx, hns] }
  have hcomp : q ∘ σ = p := by
    funext x
    simp only [Function.comp_apply, σ, Equiv.coe_fn_mk]
    by_cases hx : x ∈ s₁
    · have hpx : p x = true := (Finset.mem_filter.mp hx).2
      have hqx : q (eT ⟨x, hx⟩).1 = true := (Finset.mem_filter.mp (eT ⟨x, hx⟩).2).2
      simp [hx, hpx, hqx]
    · have hpx : p x = false := by
        simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases h : p x <;> simp [h] at hx ⊢
      have hxt : x ∈ t₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx⟩
      have hqx : q (eF ⟨x, hxt⟩).1 = false := (Finset.mem_filter.mp (eF ⟨x, hxt⟩).2).2
      simp [hx, hpx, hqx]
  rw [← hcomp, hanon q σ]

private theorem strict_may_gt_of_card_gt [Fintype V] {g : StrictBinaryRule V}
    (hanon : g.Anonymous) (hneut : g.Neutral) (hpr : g.PositivelyResponsive)
    (p : V → Bool)
    (hgt : (Finset.univ.filter (fun i => p i = false)).card <
      (Finset.univ.filter (fun i => p i = true)).card) :
    g p = .gt := by
  classical
  let s := Finset.univ.filter (fun i => p i = true)
  let t := Finset.univ.filter (fun i => p i = false)
  have hst : t.card < s.card := hgt
  have htot : s.card + t.card = Fintype.card V := card_true_add_card_false p
  by_cases heven : Even (Fintype.card V)
  · obtain ⟨m, hm⟩ := heven
    have hsub : s.card - m ≤ s.card := Nat.sub_le _ _
    obtain ⟨u, hus, hucard⟩ := Finset.exists_subset_card_eq hsub
    let p₀ : V → Bool := fun i => if i ∈ u then false else p i
    have hcard₀ : (Finset.univ.filter (fun i => p₀ i = true)).card = m := by
      have h1 : Finset.univ.filter (fun i => p₀ i = true) = s \ u := by
        ext i; simp only [p₀, s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        by_cases hi : i ∈ u <;> simp [hi]
      rw [h1, Finset.card_sdiff_of_subset hus, hucard]
      omega
    have hcard₀_neg : (Finset.univ.filter (fun i => (!p₀ i) = true)).card = m := by
      have htot₀ := card_true_add_card_false p₀
      have hneg : Finset.univ.filter (fun i => (!p₀ i) = true) =
          Finset.univ.filter (fun i => p₀ i = false) := by
        ext i; cases p₀ i <;> simp
      rw [hneg]; omega
    have hswap : (g p₀).swap = g p₀ := by
      rw [← hneut p₀]
      exact strict_eq_of_same_card hanon (hcard₀_neg.trans hcard₀.symm)
    have hg₀ : g p₀ = .eq := by cases h : g p₀ <;> simp [h] at hswap ⊢
    have hne : u.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    refine hpr p₀ p ?_ ⟨i₀, by simp [p₀, hi₀], (Finset.mem_filter.mp (hus hi₀)).2⟩ (Or.inl hg₀)
    intro i hi
    by_cases hiu : i ∈ u
    · simp [p₀, hiu] at hi
    · simpa [p₀, hiu] using hi
  · have hodd : Odd (Fintype.card V) := Nat.not_even_iff_odd.mp heven
    obtain ⟨m, hm⟩ := hodd
    have hs_ge : m + 1 ≤ s.card := by omega
    obtain ⟨u₁, hu₁s, hu₁card⟩ :=
      Finset.exists_subset_card_eq (show s.card - (m + 1) ≤ s.card from Nat.sub_le _ _)
    let p₁ : V → Bool := fun i => if i ∈ u₁ then false else p i
    have hs₁ : Finset.univ.filter (fun i => p₁ i = true) = s \ u₁ := by
      ext i; simp only [p₁, s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hi : i ∈ u₁ <;> simp [hi]
    have hcard₁ : (Finset.univ.filter (fun i => p₁ i = true)).card = m + 1 := by
      rw [hs₁, Finset.card_sdiff_of_subset hu₁s, hu₁card]; omega
    have hne₁ : (Finset.univ.filter (fun i => p₁ i = true)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hne₁
    have hj₀_p₁ : p₁ j₀ = true := (Finset.mem_filter.mp hj₀).2
    let p₀ : V → Bool := Function.update p₁ j₀ false
    have hcard₀ : (Finset.univ.filter (fun i => p₀ i = true)).card = m := by
      have h1 : Finset.univ.filter (fun i => p₀ i = true) =
          (Finset.univ.filter (fun i => p₁ i = true)).erase j₀ := by
        ext i
        simp only [p₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hij : i = j₀
        · subst hij; simp
        · simp [hij]
      rw [h1, Finset.card_erase_of_mem hj₀, hcard₁]
      omega
    have hcard₀_neg : (Finset.univ.filter (fun i => (!p₀ i) = true)).card = m + 1 := by
      have htot₀ := card_true_add_card_false p₀
      have hneg : Finset.univ.filter (fun i => (!p₀ i) = true) =
          Finset.univ.filter (fun i => p₀ i = false) := by
        ext i; cases p₀ i <;> simp
      rw [hneg]; omega
    have hswap₁ : g p₁ = (g p₀).swap := by
      rw [← hneut p₀]
      exact strict_eq_of_same_card hanon (hcard₁.trans hcard₀_neg.symm)
    have hp₀_le_p₁ : ∀ i, p₀ i = true → p₁ i = true := by
      intro i hi
      by_cases hij : i = j₀
      · subst hij; simp [p₀] at hi
      · simpa [p₀, hij] using hi
    have hg₀_lt : g p₀ = .lt := by
      cases h : g p₀
      · rfl
      · have h1 := hpr p₀ p₁ hp₀_le_p₁ ⟨j₀, by simp [p₀], hj₀_p₁⟩ (Or.inl h)
        rw [hswap₁, h] at h1
        exact Ordering.noConfusion h1
      · have h1 := hpr p₀ p₁ hp₀_le_p₁ ⟨j₀, by simp [p₀], hj₀_p₁⟩ (Or.inr h)
        rw [hswap₁, h] at h1
        exact Ordering.noConfusion h1
    have hg₁ : g p₁ = .gt := by rw [hswap₁, hg₀_lt]; rfl
    by_cases hu₁_empty : u₁ = ∅
    · have hp_eq : p₁ = p := by
        funext i; simp [p₁, hu₁_empty]
      rwa [← hp_eq]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hu₁_empty
      refine hpr p₁ p ?_ ⟨i₀, by simp [p₁, hi₀], (Finset.mem_filter.mp (hu₁s hi₀)).2⟩ (Or.inr hg₁)
      intro i hi
      by_cases hiu : i ∈ u₁
      · simp [p₁, hiu] at hi
      · simpa [p₁, hiu] using hi

/-- **May's Theorem (1952), strict-ballot version**: on strict binary ballots `V → Bool` with
possible social ties (`Ordering`), anonymity, neutrality, and positive responsiveness hold if and
only if the rule is simple majority. -/
theorem mays_theorem_strict [Fintype V] (g : StrictBinaryRule V) :
    (g.Anonymous ∧ g.Neutral ∧ g.PositivelyResponsive) ↔ g = strictSimpleMajority := by
  constructor
  · rintro ⟨hanon, hneut, hpr⟩
    funext p
    let nT := (Finset.univ.filter (fun i => p i = true)).card
    let nF := (Finset.univ.filter (fun i => p i = false)).card
    change g p = compare nT nF
    rcases lt_trichotomy nT nF with hlt | heq | hgt
    · have hswap_gt : (Finset.univ.filter (fun i => (!p i) = false)).card <
          (Finset.univ.filter (fun i => (!p i) = true)).card := by
        have h1 : Finset.univ.filter (fun i => (!p i) = true) =
            Finset.univ.filter (fun i => p i = false) := by
          ext i; cases p i <;> simp
        have h2 : Finset.univ.filter (fun i => (!p i) = false) =
            Finset.univ.filter (fun i => p i = true) := by
          ext i; cases p i <;> simp
        rw [h1, h2]
        exact hlt
      have hgp' := strict_may_gt_of_card_gt hanon hneut hpr (fun i => !p i) hswap_gt
      rw [hneut p] at hgp'
      have hgp : g p = .lt := by cases h : g p <;> simp [h] at hgp' ⊢
      rw [hgp, compare_nat_eq_lt hlt]
    · have hcard_neg : (Finset.univ.filter (fun i => (!p i) = true)).card = nT := by
        have h1 : Finset.univ.filter (fun i => (!p i) = true) =
            Finset.univ.filter (fun i => p i = false) := by
          ext i; cases p i <;> simp
        rw [h1]; exact heq.symm
      have hswap : (g p).swap = g p := by
        rw [← hneut p]
        exact strict_eq_of_same_card hanon hcard_neg
      have hgp : g p = .eq := by cases h : g p <;> simp [h] at hswap ⊢
      rw [hgp, compare_nat_eq_eq heq]
    · rw [strict_may_gt_of_card_gt hanon hneut hpr p hgt, compare_nat_eq_gt hgt]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro p σ
      simp only [strictSimpleMajority, Function.comp_apply]
      have hcard : ∀ b : Bool,
          (Finset.univ.filter (fun i => p (σ i) = b)).card =
            (Finset.univ.filter (fun i => p i = b)).card := by
        intro b
        refine Finset.card_bij (fun i _ => σ i) ?_ (fun _ _ _ _ h => σ.injective h) ?_
        · intro i hi; simpa using hi
        · intro j hj; exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩
      rw [hcard true, hcard false]
    · intro p
      simp only [strictSimpleMajority]
      have h1 : Finset.univ.filter (fun i => (!p i) = true) =
          Finset.univ.filter (fun i => p i = false) := by
        ext i; cases p i <;> simp
      have h2 : Finset.univ.filter (fun i => (!p i) = false) =
          Finset.univ.filter (fun i => p i = true) := by
        ext i; cases p i <;> simp
      rw [h1, h2, compare_nat_swap]
    · intro p q hle ⟨i₀, hp₀, hq₀⟩ hp
      let pT := Finset.univ.filter (fun i => p i = true)
      let qT := Finset.univ.filter (fun i => q i = true)
      let pF := Finset.univ.filter (fun i => p i = false)
      let qF := Finset.univ.filter (fun i => q i = false)
      have hsub : pT ⊆ qT := fun i hi => by
        simp only [pT, qT, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hle i hi
      have hss : pT ⊂ qT := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
        have hmem : i₀ ∈ pT := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀⟩
        simp [pT, hp₀] at hmem⟩
      have hltT : pT.card < qT.card := Finset.card_lt_card hss
      have htotP : pT.card + pF.card = Fintype.card V := card_true_add_card_false p
      have htotQ : qT.card + qF.card = Fintype.card V := card_true_add_card_false q
      have hp_ge : pF.card ≤ pT.card := le_of_compare_nat_eq_or_gt hp
      exact compare_nat_eq_gt (show qF.card < qT.card by omega)

/-- A strict two-alternative decision rule `(V → Bool) → Bool` (no ties in input or output). -/
abbrev OddBinaryRule (V : Type*) := (V → Bool) → Bool

namespace OddBinaryRule

variable {V : Type*}

/-- Anonymity for a strict binary rule. -/
def Anonymous (g : OddBinaryRule V) : Prop :=
  ∀ (p : V → Bool) (σ : Equiv.Perm V), g (p ∘ σ) = g p

/-- Neutrality for a strict binary rule. -/
def Neutral (g : OddBinaryRule V) : Prop :=
  ∀ p : V → Bool, g (fun i => !p i) = !g p

/-- Monotonicity (nonnegative responsiveness) for a strict binary rule: shifting votes toward
`true` preserves a `true` outcome. -/
def Monotone (g : OddBinaryRule V) : Prop :=
  ∀ (p q : V → Bool), (∀ i, p i = true → q i = true) → g p = true → g q = true

end OddBinaryRule

/-- Strict simple majority rule on `V → Bool`: returns `true` iff strictly more voters vote
`true` than `false`. -/
def oddSimpleMajority [Fintype V] : OddBinaryRule V :=
  fun p => decide ((Finset.univ.filter (fun i => p i = false)).card <
    (Finset.univ.filter (fun i => p i = true)).card)

/-- **May's Theorem (1952), odd-electorate strict corollary**: when `Fintype.card V` is odd,
ties cannot occur, and a strict binary rule `g : (V → Bool) → Bool` satisfies anonymity,
neutrality, and monotonicity if and only if it is strict simple majority. -/
theorem mays_theorem_odd [Fintype V] (hodd : Odd (Fintype.card V)) (g : OddBinaryRule V) :
    (g.Anonymous ∧ g.Neutral ∧ g.Monotone) ↔ g = oddSimpleMajority := by
  let g' : StrictBinaryRule V := fun p => if g p then .gt else .lt
  have hiff : (g.Anonymous ∧ g.Neutral ∧ g.Monotone) ↔
      (g'.Anonymous ∧ g'.Neutral ∧ g'.PositivelyResponsive) := by
    constructor
    · rintro ⟨hanon, hneut, hmon⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p σ; simp [g', hanon p σ]
      · intro p; simp only [g', hneut p]; cases g p <;> rfl
      · intro p q hle _ hp
        have hgp : g p = true := by
          cases h : g p <;> simp [g', h] at hp ⊢
        simp [g', hmon p q hle hgp]
    · rintro ⟨hanon, hneut, hpr⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p σ
        have h := hanon p σ
        simp only [g'] at h
        cases h1 : g (p ∘ σ) <;> cases h2 : g p <;> simp [h1, h2] at h ⊢
      · intro p
        have h := hneut p
        simp only [g'] at h
        cases h1 : g (fun i => !p i) <;> cases h2 : g p <;> simp [h1, h2] at h ⊢
      · intro p q hle hgp
        by_cases hpq : p = q
        · rwa [← hpq]
        · have hex : ∃ i, p i = false ∧ q i = true := by
            by_contra hall
            push Not at hall
            apply hpq
            funext i
            cases hpi : p i
            · exact (Bool.eq_false_iff.mpr (hall i hpi)).symm
            · exact (hle i hpi).symm
          have h := hpr p q hle hex (Or.inr (by simp [g', hgp]))
          cases hgq : g q <;> simp [g', hgq] at h ⊢
  rw [hiff, mays_theorem_strict]
  constructor
  · intro hg'
    funext p
    have hp := congrFun hg' p
    simp only [g', strictSimpleMajority] at hp
    have hne : (Finset.univ.filter (fun i => p i = true)).card ≠
        (Finset.univ.filter (fun i => p i = false)).card := by
      have htot := card_true_add_card_false p
      obtain ⟨m, hm⟩ := hodd
      omega
    simp only [oddSimpleMajority]
    rcases lt_trichotomy
        (Finset.univ.filter (fun i => p i = true)).card
        (Finset.univ.filter (fun i => p i = false)).card with hlt | heq | hgt
    · rw [compare_nat_eq_lt hlt] at hp
      have hgp : g p = false := by cases h : g p <;> simp [h] at hp ⊢
      rw [hgp, decide_eq_false (by omega)]
    · exact absurd heq hne
    · rw [compare_nat_eq_gt hgt] at hp
      have hgp : g p = true := by cases h : g p <;> simp [h] at hp ⊢
      rw [hgp, decide_eq_true hgt]
  · rintro rfl
    funext p
    simp only [g', oddSimpleMajority, strictSimpleMajority]
    have hne : (Finset.univ.filter (fun i => p i = true)).card ≠
        (Finset.univ.filter (fun i => p i = false)).card := by
      have htot := card_true_add_card_false p
      obtain ⟨m, hm⟩ := hodd
      omega
    rcases lt_trichotomy
        (Finset.univ.filter (fun i => p i = true)).card
        (Finset.univ.filter (fun i => p i = false)).card with hlt | heq | hgt
    · rw [compare_nat_eq_lt hlt]; simp [Nat.not_lt.mpr (Nat.le_of_lt hlt)]
    · exact absurd heq hne
    · rw [compare_nat_eq_gt hgt]; simp [hgt]

/-- Monotonicity for a strict SWF: if every voter who preferred `b` to `a` in `P` still prefers
`b` to `a` in `Q`, and society preferred `b` to `a` in `P`, then society still prefers `b` to `a`
in `Q`. -/
def SWF.Monotone {V A : Type*} (F : SWF V A) : Prop :=
  ∀ (P Q : Profile V A) (a b : A),
    (∀ i, (P i).lt a b → (Q i).lt a b) → (F P).lt a b → (F Q).lt a b

/-- Pairwise simple majority SWF on a two-alternative set `A` with an odd finite electorate `V`:
`b` beats `a` iff strictly more voters rank `a < b` than `b < a`. -/
noncomputable def twoAltMajoritySWF [Fintype V] [Fintype A] (hodd : Odd (Fintype.card V))
    (hA : Fintype.card A = 2) : SWF V A := by
  classical
  exact fun P =>
    { lt := fun a b =>
        a ≠ b ∧
          (Finset.univ.filter (fun i => (P i).lt b a)).card <
            (Finset.univ.filter (fun i => (P i).lt a b)).card
      irrefl := fun a h => h.1 rfl
      trans := by
        rintro a b c ⟨hab, h1⟩ ⟨hbc, h2⟩
        have hac : a ≠ c := by
          intro rfl
          omega
        exfalso
        have hcard3 : 2 < Fintype.card A :=
          Fintype.two_lt_card_iff.mpr ⟨a, b, c, hab, hac, hbc⟩
        omega
      trichotomous := by
        intro a b
        by_cases hab : a = b
        · exact Or.inr (Or.inl hab)
        · have hd : Disjoint (Finset.univ.filter (fun i => (P i).lt a b))
              (Finset.univ.filter (fun i => (P i).lt b a)) := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact (P i).asymm h1 h2
          have hunion : Finset.univ.filter (fun i => (P i).lt a b) ∪
              Finset.univ.filter (fun i => (P i).lt b a) = Finset.univ := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rcases (P i).trichotomous a b with h | h | h
            · exact Or.inl h
            · exact absurd h hab
            · exact Or.inr h
          have htot :
              (Finset.univ.filter (fun i => (P i).lt a b)).card +
                (Finset.univ.filter (fun i => (P i).lt b a)).card = Fintype.card V := by
            rw [← Finset.card_union_of_disjoint hd, hunion, Finset.card_univ]
          obtain ⟨m, hm⟩ := hodd
          rcases lt_trichotomy
              (Finset.univ.filter (fun i => (P i).lt b a)).card
              (Finset.univ.filter (fun i => (P i).lt a b)).card with hlt | heq | hgt
          · exact Or.inl ⟨hab, hlt⟩
          · omega
          · exact Or.inr (Or.inr ⟨Ne.symm hab, hgt⟩) }

/-- **May's Theorem (1952) for two-alternative Social Welfare Functions (odd electorate)**:
when `Fintype.card A = 2` and `Fintype.card V` is odd, a strict SWF `F : SWF V A` satisfies
anonymity, neutrality, and monotonicity if and only if `F` is pairwise simple majority
(`twoAltMajoritySWF`). -/
theorem mays_theorem_two_alternatives [Fintype V] [Fintype A]
    (hodd : Odd (Fintype.card V)) (hA : Fintype.card A = 2) (F : SWF V A) :
    (F.Anonymous ∧ F.Neutral ∧ F.Monotone) ↔ F = twoAltMajoritySWF hodd hA := by
  classical
  have hex : ∃ a b : A, a ≠ b ∧ ∀ x : A, x = a ∨ x = b := by
    have hgt : 1 < Fintype.card A := by omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hgt
    refine ⟨a, b, hab, fun x => ?_⟩
    by_contra h
    push Not at h
    have h3 : 2 < Fintype.card A :=
      Fintype.two_lt_card_iff.mpr ⟨a, b, x, hab, Ne.symm h.1, Ne.symm h.2⟩
    omega
  obtain ⟨a₀, b₀, hab₀, hcover⟩ := hex
  let rTrue : StrictRanking A := (Classical.choice (StrictRanking.nonempty A)).pushTop b₀
  let rFalse : StrictRanking A := (Classical.choice (StrictRanking.nonempty A)).pushTop a₀
  have hrTrue_lt : rTrue.lt a₀ b₀ := StrictRanking.pushTop_lt_self b₀ _ hab₀
  have hrFalse_lt : rFalse.lt b₀ a₀ := StrictRanking.pushTop_lt_self a₀ _ hab₀.symm
  have hrank_eq : ∀ (r : StrictRanking A),
      r = if decide (r.lt a₀ b₀) then rTrue else rFalse := by
    intro r
    by_cases h : r.lt a₀ b₀
    · simp only [decide_eq_true h, ↓reduceIte]
      ext x y
      rcases hcover x with rfl | rfl <;> rcases hcover y with rfl | rfl
      · simp [StrictRanking.irrefl]
      · exact ⟨fun _ => hrTrue_lt, fun _ => h⟩
      · exact ⟨fun hba => absurd hba (r.asymm h), fun hba => absurd hba (rTrue.asymm hrTrue_lt)⟩
      · simp [StrictRanking.irrefl]
    · have hba : r.lt b₀ a₀ := r.lt_of_ne_of_not_lt hab₀.symm h
      simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      ext x y
      rcases hcover x with rfl | rfl <;> rcases hcover y with rfl | rfl
      · simp [StrictRanking.irrefl]
      · exact ⟨fun hab => absurd hab h, fun hab => absurd hab (rFalse.asymm hrFalse_lt)⟩
      · exact ⟨fun _ => hrFalse_lt, fun _ => hba⟩
      · simp [StrictRanking.irrefl]
  let enc : (V → Bool) → Profile V A := fun p i => if p i then rTrue else rFalse
  let dec : Profile V A → (V → Bool) := fun P i => decide ((P i).lt a₀ b₀)
  have henc_dec : ∀ P : Profile V A, enc (dec P) = P := by
    intro P; funext i; exact (hrank_eq (P i)).symm
  let g : OddBinaryRule V := fun p => decide ((F (enc p)).lt a₀ b₀)
  let swapAB : Equiv.Perm A := Equiv.swap a₀ b₀
  have hmap_rTrue : rTrue.map swapAB = rFalse := by
    have hlt : ¬ (rTrue.map swapAB).lt a₀ b₀ := by
      simp [swapAB, rTrue.asymm hrTrue_lt]
    rw [hrank_eq (rTrue.map swapAB), decide_eq_false hlt]
    rfl
  have hmap_rFalse : rFalse.map swapAB = rTrue := by
    have hlt : (rFalse.map swapAB).lt a₀ b₀ := by
      simp [swapAB, hrFalse_lt]
    rw [hrank_eq (rFalse.map swapAB), decide_eq_true hlt]
    rfl
  constructor
  · rintro ⟨hanon, hneut, hmon⟩
    have hg_anon : g.Anonymous := by
      intro p σ
      simp only [g]
      have hcomp : enc (p ∘ σ) = (enc p) ∘ σ := rfl
      rw [hcomp, hanon]
    have hg_neut : g.Neutral := by
      intro p
      simp only [g]
      have hswap_enc : enc (fun i => !p i) = fun i => (enc p i).map swapAB := by
        funext i
        cases hpi : p i <;> simp [enc, hpi, hmap_rTrue, hmap_rFalse]
      rw [hswap_enc, hneut (enc p) swapAB]
      simp only [StrictRanking.map_lt, Equiv.symm_swap, swapAB, Equiv.swap_apply_left,
        Equiv.swap_apply_right, (F (enc p)).lt_iff_not_lt hab₀.symm]
      by_cases h : (F (enc p)).lt a₀ b₀ <;> simp [h]
    have hg_mon : g.Monotone := by
      intro p q hle hgp
      simp only [g, decide_eq_true_eq] at hgp ⊢
      refine hmon (enc p) (enc q) a₀ b₀ ?_ hgp
      intro i hi
      cases hpi : p i
      · simp [enc, hpi, rFalse.asymm hrFalse_lt] at hi
      · have hqi := hle i hpi
        simp [enc, hqi, hrTrue_lt]
    have hg_eq : g = oddSimpleMajority :=
      (mays_theorem_odd hodd g).mp ⟨hg_anon, hg_neut, hg_mon⟩
    have hiff_ab : ∀ P : Profile V A,
        (F P).lt a₀ b₀ ↔ (twoAltMajoritySWF hodd hA P).lt a₀ b₀ := by
      intro P
      have hgp := congrFun hg_eq (dec P)
      simp only [g, henc_dec, oddSimpleMajority, decide_eq_decide] at hgp
      have h1 : Finset.univ.filter (fun i => dec P i = true) =
          Finset.univ.filter (fun i => (P i).lt a₀ b₀) := by
        ext i; simp [dec]
      have h2 : Finset.univ.filter (fun i => dec P i = false) =
          Finset.univ.filter (fun i => (P i).lt b₀ a₀) := by
        ext i; simp [dec, (P i).lt_iff_not_lt hab₀.symm]
      rw [h1, h2] at hgp
      change (F P).lt a₀ b₀ ↔ a₀ ≠ b₀ ∧
        (Finset.univ.filter (fun i => (P i).lt b₀ a₀)).card <
          (Finset.univ.filter (fun i => (P i).lt a₀ b₀)).card
      exact hgp.trans ⟨fun h => ⟨hab₀, h⟩, fun h => h.2⟩
    funext P
    ext x y
    rcases hcover x with rfl | rfl <;> rcases hcover y with rfl | rfl
    · simp [StrictRanking.irrefl, twoAltMajoritySWF]
    · exact hiff_ab P
    · rw [(F P).lt_iff_not_lt hab₀.symm, (twoAltMajoritySWF hodd hA P).lt_iff_not_lt hab₀.symm]
      exact not_congr (hiff_ab P)
    · simp [StrictRanking.irrefl, twoAltMajoritySWF]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro P σ
      ext x y
      simp only [twoAltMajoritySWF]
      have hcard : ∀ u v : A,
          (Finset.univ.filter (fun i => (P (σ i)).lt u v)).card =
            (Finset.univ.filter (fun i => (P i).lt u v)).card := by
        intro u v
        refine Finset.card_bij (fun i _ => σ i) ?_ (fun _ _ _ _ h => σ.injective h) ?_
        · intro i hi; simpa using hi
        · intro j hj; exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩
      simp only [Function.comp_apply]
      rw [hcard y x, hcard x y]
    · intro P π
      ext x y
      simp only [twoAltMajoritySWF, StrictRanking.map_lt]
      simp [π.symm.injective.ne_iff]
    · intro P Q x y hle hlt
      simp only [twoAltMajoritySWF] at hlt ⊢
      refine ⟨hlt.1, ?_⟩
      have hsub : Finset.univ.filter (fun i => (P i).lt x y) ⊆
          Finset.univ.filter (fun i => (Q i).lt x y) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hle i hi
      have hle_xy := Finset.card_le_card hsub
      have hsub_rev : Finset.univ.filter (fun i => (Q i).lt y x) ⊆
          Finset.univ.filter (fun i => (P i).lt y x) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [(P i).lt_iff_not_lt hlt.1.symm]
        intro hPxy
        exact (Q i).asymm (hle i hPxy) hi
      have hle_yx := Finset.card_le_card hsub_rev
      omega

end May

end TruthMines.Core.GameTheory.SocialChoice
