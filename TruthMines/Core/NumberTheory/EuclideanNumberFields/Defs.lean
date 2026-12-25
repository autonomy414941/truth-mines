module

public import Mathlib.Algebra.EuclideanDomain.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Definitions for Euclidean Rings of Algebraic Integers

This module defines the core algebraic and arithmetic predicates used in the formalization of
Motzkin's Euclidean filtration (Motzkin 1949; Samuel 1971), Harper's Euclidean criterion
(Harper 2004), and the Weinberger–Lenstra classification of Euclidean rings of algebraic integers
(Weinberger 1973; Lenstra 1977):

* `IsEuclideanDomain R`: a commutative ring `R` is an integral domain admitting a `ℕ`-valued
  Euclidean division function `φ : R → ℕ` (`∀ a b, b ≠ 0 → ∃ q r, a = b * q + r ∧ (r = 0 ∨ φ r < φ b)`),
  shown in `MotzkinFiltration.lean` to be equivalent on rings with finite principal ideal quotients
  (and in particular on `𝓞 K`) to `∃ E : EuclideanDomain R, E.toCommRing = ‹CommRing R›`.
* `motzkinSet R n`: Motzkin's inductive Euclidean filtration on a commutative ring `R`, with
  `motzkinSet R 0 = {0}` and `motzkinSet R (n + 1)` extending `motzkinSet R n` by all nonzero
  `b ∈ R` every residue class modulo which has a representative in `motzkinSet R n`.
* `unitQuotientMap R I`: the canonical unit-reduction homomorphism `Rˣ →* (R ⧸ I)ˣ`.
* `IsUnitSurjectivePrime K 𝔭`: the primitive-root unit-surjectivity predicate
  `Function.Surjective (unitQuotientMap (𝓞 K) 𝔭.asIdeal)` on a nonzero prime ideal `𝔭` of `𝓞 K`.
* `unitSurjectivePrimesUpTo K x`: the set `B₁(x)` of unit-surjective nonzero prime ideals `𝔭` of
  `𝓞 K` with `(Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EuclideanNumberFields

open NumberField IsDedekindDomain

/-- A commutative ring `R` is a *Euclidean domain* (with respect to its given ring structure) if `R`
is an integral domain and admits a Euclidean function `φ : R → ℕ` such that for all `a b : R` with
`b ≠ 0`, there exist `q r : R` satisfying `a = b * q + r` and `r = 0 ∨ φ r < φ b`. -/
def IsEuclideanDomain (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧
    ∃ φ : R → ℕ, ∀ a b : R, b ≠ 0 → ∃ q r : R, a = b * q + r ∧ (r = 0 ∨ φ r < φ b)

/-- Motzkin's inductive filtration on a commutative ring `R` (Motzkin 1949; Samuel 1971):
`motzkinSet R 0 = {0}`, and `motzkinSet R (n + 1)` consists of `motzkinSet R n` together with all
nonzero `b ∈ R` such that every element `a ∈ R` is congruent modulo `b` to some element
`r ∈ motzkinSet R n`. -/
def motzkinSet (R : Type*) [CommRing R] : ℕ → Set R
  | 0 => {0}
  | n + 1 =>
      motzkinSet R n ∪ {b : R | b ≠ 0 ∧ ∀ a : R, ∃ r ∈ motzkinSet R n, b ∣ (a - r)}

/-- The canonical unit-reduction homomorphism `Rˣ →* (R ⧸ I)ˣ` modulo an ideal `I` of `R`. -/
def unitQuotientMap (R : Type*) [CommRing R] (I : Ideal R) : Rˣ →* (R ⧸ I)ˣ :=
  Units.map (Ideal.Quotient.mk I).toMonoidHom

/-- A nonzero prime ideal `𝔭` of the ring of integers `𝓞 K` is *unit-surjective* if the global unit
group `(𝓞 K)ˣ` maps surjectively onto the multiplicative group `(𝓞 K ⧸ 𝔭.asIdeal)ˣ` of nonzero
residue classes modulo `𝔭` (Weinberger 1973; Lenstra 1977; Harper 2004; Murty–Petersen 2013, Conjecture 1.2). -/
def IsUnitSurjectivePrime (K : Type*) [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) : Prop :=
  Function.Surjective (unitQuotientMap (𝓞 K) 𝔭.asIdeal)

/-- The set `B₁(x)` of unit-surjective nonzero prime ideals `𝔭` of `𝓞 K` of absolute norm at most
`x` (`(Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x`). -/
def unitSurjectivePrimesUpTo (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 : HeightOneSpectrum (𝓞 K) | IsUnitSurjectivePrime K 𝔭 ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x}

end TruthMines.Core.NumberTheory.EuclideanNumberFields
