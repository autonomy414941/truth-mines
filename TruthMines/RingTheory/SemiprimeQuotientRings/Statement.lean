/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Order.SupIndep
public import Mathlib.Order.WellFounded
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Defs

set_option autoImplicit false

/-!
# Semiprime Quotient Rings (Goldie's Theorems) — Statement

Formal statements of Goldie's classical structure theorems characterizing
semiprime and prime left Goldie rings via their classical left rings of
quotients, aligned with Mathlib's left-ideal (`Ideal R`) and left-Ore
(`OreLocalization`) conventions:

1. **Goldie's Regular Element Characterization**
   (`Claim.goldie_regular_iff_essential_ideal`; Goldie 1960;
   Goodearl & Warfield 2004, Proposition 6.13; Lam 1999, Theorem 11.13):
   in a semiprime left Goldie ring `R`, a left ideal is essential if and only
   if it contains a regular element (`c ∈ nonZeroDivisors R`).
2. **Goldie's Theorem for Semiprime Rings**
   (`Claim.goldie_semiprime_quotient_ring_theorem`; Goldie 1960;
   Goodearl & Warfield 2004, Theorem 6.15; Lam 1999, Theorem 11.13):
   a ring `R` is a semiprime left Goldie ring if and only if
   `nonZeroDivisors R` satisfies the left Ore condition (`OreLocalization.OreSet`)
   and the classical left quotient ring `OreLocalization (nonZeroDivisors R) R`
   is semisimple Artinian.
3. **Goldie–Lesieur–Croisot Theorem for Prime Rings**
   (`Claim.goldie_prime_quotient_ring_theorem`; Goldie 1958;
   Lesieur & Croisot 1959, pp. 162, 179, Theorem 11;
   Goodearl & Warfield 2004, Theorem 6.18):
   a ring `R` is a prime left Goldie ring if and only if
   `nonZeroDivisors R` satisfies the left Ore condition (`OreLocalization.OreSet`)
   and the classical left quotient ring `OreLocalization (nonZeroDivisors R) R`
   is simple Artinian. (Goldie 1958 originally assumed two-sided hypotheses;
   Lesieur & Croisot 1959 introduced the one-sided hypotheses formalized here.)

## Conventions, Edge Cases, and Mathlib Comparison

- **Left convention**: Mathlib's `Ideal R` represents left ideals (`Submodule R R`),
  `OreLocalization.OreSet` is the left Ore condition (`s' * r = r' * s`),
  `OreLocalization S R` forms left fractions `s⁻¹ * r`, and `IsSemisimpleRing` /
  `IsArtinianRing` are defined on `R` as a left `R`-module. These theorems are
  therefore the left-handed mirror images of the right-Goldie textbook statements
  in Goodearl & Warfield (2004) and Lam (1999), aligning natively with Mathlib
  without opposite-ring wrappers.
- **Zero-ring edge case**: In the trivial ring (`Subsingleton R`), `IsSemiprimeRing R`
  and `IsLeftGoldieRing R` hold vacuously, `nonZeroDivisors R` is a trivial left
  Ore set, and `OreLocalization (nonZeroDivisors R) R` is subsingleton (hence
  semisimple Artinian), so `Claim.goldie_regular_iff_essential_ideal` and
  `Claim.goldie_semiprime_quotient_ring_theorem` hold unconditionally without a
  `[Nontrivial R]` side condition. In `Claim.goldie_prime_quotient_ring_theorem`,
  `IsPrimeRing R` requires `Nontrivial R`, matching `IsSimpleRing` (which requires
  `IsSimpleOrder (TwoSidedIdeal R)` and therefore nontriviality).
- **Artinian conjunct**: In Mathlib, `IsSemisimpleRing Q` implies
  `IsArtinianRing Q`, whereas `IsSimpleRing Q` does not. Both quotient-ring
  theorems state `IsArtinianRing` explicitly to match the classical statements.
- **Local definitions**: `nonZeroDivisors`, `OreLocalization`, `OreLocalization.OreSet`,
  `Ideal`, `iSupIndep`, `WellFoundedGT`, `IsSemisimpleRing`, `IsSimpleRing`, and
  `IsArtinianRing` are reused directly from Mathlib. Only the Goldie-specific
  predicates (`IsSemiprimeRing`, `IsPrimeRing`, `IsEssentialLeftIdeal`,
  `IsLeftAnnihilator`, `HasACCOnLeftAnnihilators`, `HasFiniteLeftUniformDim`,
  and `IsLeftGoldieRing`), which have no Mathlib counterparts, are defined
  transparently below.
-/

@[expose] public section

namespace TruthMines.RingTheory.SemiprimeQuotientRings

universe u

/-- A ring `R` is **semiprime** if `a * R * a = 0` implies `a = 0` for all `a : R`. -/
def IsSemiprimeRing (R : Type u) [Ring R] : Prop :=
  ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0

/-- A ring `R` is **prime** if it is nontrivial and `a * R * b = 0` implies
`a = 0` or `b = 0` for all `a b : R`. -/
def IsPrimeRing (R : Type u) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0

/-- A left ideal `I` of `R` is **essential** if it intersects every nonzero left
ideal of `R` nontrivially. -/
def IsEssentialLeftIdeal {R : Type u} [Ring R] (I : Ideal R) : Prop :=
  ∀ J : Ideal R, J ≠ ⊥ → I ⊓ J ≠ ⊥

/-- A left ideal `I` of `R` is a **left annihilator** if it is the set of all
elements left-annihilating some subset `S ⊆ R`. -/
def IsLeftAnnihilator {R : Type u} [Ring R] (I : Ideal R) : Prop :=
  ∃ S : Set R, (I : Set R) = { x : R | ∀ s ∈ S, x * s = 0 }

/-- A ring `R` satisfies the **ascending chain condition on left annihilators**
if the strict reverse inclusion order on left annihilators is well-founded. -/
def HasACCOnLeftAnnihilators (R : Type u) [Ring R] : Prop :=
  WellFoundedGT { I : Ideal R // IsLeftAnnihilator I }

/-- A ring `R` has **finite left uniform dimension** (finite left Goldie rank)
if it contains no infinite independent family of nonzero left ideals. -/
def HasFiniteLeftUniformDim (R : Type u) [Ring R] : Prop :=
  ∀ f : ℕ → Ideal R, iSupIndep f → ∃ n : ℕ, f n = ⊥

/-- A ring `R` is a **left Goldie ring** if it satisfies the ascending chain
condition on left annihilators and has finite left uniform dimension. -/
def IsLeftGoldieRing (R : Type u) [Ring R] : Prop :=
  HasACCOnLeftAnnihilators R ∧ HasFiniteLeftUniformDim R

namespace Claim

/-- **Goldie's Regular Element Characterization** (Goldie 1960; Goodearl & Warfield
2004, Proposition 6.13; Lam 1999, Theorem 11.13): in a semiprime left Goldie
ring `R`, a left ideal `I` is essential if and only if `I` contains a regular
element (`c ∈ nonZeroDivisors R`). -/
def goldie_regular_iff_essential_ideal : Prop :=
  ∀ (R : Type u) [Ring R],
    IsSemiprimeRing R → IsLeftGoldieRing R →
      ∀ I : Ideal R, IsEssentialLeftIdeal I ↔ ∃ c ∈ I, c ∈ nonZeroDivisors R

/-- **Goldie's Theorem for Semiprime Rings** (Goldie 1960; Goodearl & Warfield
2004, Theorem 6.15; Lam 1999, Theorem 11.13): a ring `R` is a semiprime left
Goldie ring if and only if `nonZeroDivisors R` satisfies the left Ore condition
and the classical left ring of quotients `OreLocalization (nonZeroDivisors R) R`
is semisimple Artinian. -/
def goldie_semiprime_quotient_ring_theorem : Prop :=
  ∀ (R : Type u) [Ring R],
    (IsSemiprimeRing R ∧ IsLeftGoldieRing R) ↔
      ∃ (_ : OreLocalization.OreSet (nonZeroDivisors R)),
        IsSemisimpleRing (OreLocalization (nonZeroDivisors R) R) ∧
        IsArtinianRing (OreLocalization (nonZeroDivisors R) R)

/-- **Goldie–Lesieur–Croisot Theorem for Prime Rings** (Goldie 1958;
Lesieur & Croisot 1959, pp. 162, 179, Theorem 11; Goodearl & Warfield 2004,
Theorem 6.18): a ring `R` is a prime left Goldie ring if and only if
`nonZeroDivisors R` satisfies the left Ore condition and the classical left ring
of quotients `OreLocalization (nonZeroDivisors R) R` is simple Artinian. -/
def goldie_prime_quotient_ring_theorem : Prop :=
  ∀ (R : Type u) [Ring R],
    (IsPrimeRing R ∧ IsLeftGoldieRing R) ↔
      ∃ (_ : OreLocalization.OreSet (nonZeroDivisors R)),
        IsSimpleRing (OreLocalization (nonZeroDivisors R) R) ∧
        IsArtinianRing (OreLocalization (nonZeroDivisors R) R)

end Claim

end TruthMines.RingTheory.SemiprimeQuotientRings
