/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteNormDivisor
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Mathlib.RingTheory.Localization.Finiteness

/-! # The semilocal branches are exactly the points over a prime

For a finite algebra over an arbitrary commutative ring, localizing the
base at a prime gives a semilocal algebra. Its maximal ideals are in
bijection with the genuine spectrum fibre. This does not assume that
either ring is a Dedekind domain or that the prime was already maximal.
-/

@[expose] public noncomputable section

open Algebra Ideal IsLocalRing

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

/-- The actual localized algebra, not a product of its residues. -/
abbrev finiteFiberOrder (B : Type*) [CommRing B] [Algebra A B] (p : Ideal A) [p.IsPrime] :=
  Localization (algebraMapSubmonoid B p.primeCompl)

variable (p : Ideal A) [p.IsPrime]

/-- Every local maximal ideal contracts to a prime lying over the original
base point. -/
def finiteFiberPoint (m : MaximalSpectrum (finiteFiberOrder B p)) : p.primesOver B := by
  let T := finiteFiberOrder B p
  let := maximal_liesOver (A := Localization.AtPrime p) m
  exact ⟨m.asIdeal.under B,Ideal.IsPrime.under B _,
    IsLocalization.AtPrime.liesOver_comap_of_liesOver p (Localization.AtPrime p) m.asIdeal⟩

/-- Extend a prime in the original fibre to a maximal ideal of the semilocal algebra. -/
def fiberMaximal (q : p.primesOver B) : MaximalSpectrum (finiteFiberOrder B p) := by
  let T := finiteFiberOrder B p
  let := Ideal.primesOver.isPrime p q
  let := Ideal.primesOver.liesOver p q
  let := IsLocalization.AtPrime.isPrime_map_of_liesOver B p T q.1
  let := IsLocalization.AtPrime.liesOver_map_of_liesOver p (Localization.AtPrime p) T q.1
  exact ⟨q.1.map (algebraMap B T),
    Ideal.IsMaximal.of_liesOver_isMaximal _ (maximalIdeal (Localization.AtPrime p))⟩

/-- A fibre can be indexed either by its original points or by the maximal
ideals of its localized algebra. Nonreduced fibres and inseparable residue
extensions are allowed. -/
def finiteFiberEquiv : MaximalSpectrum (finiteFiberOrder B p) ≃ p.primesOver B where
  toFun := finiteFiberPoint p
  invFun := fiberMaximal p
  left_inv m := MaximalSpectrum.ext <| IsLocalization.map_under (algebraMapSubmonoid B p.primeCompl)
    (finiteFiberOrder B p) m.asIdeal
  right_inv q := by
    let := Ideal.primesOver.isPrime p q
    let := Ideal.primesOver.liesOver p q
    exact Subtype.ext <| IsLocalization.under_map_of_isPrime_disjoint
      (algebraMapSubmonoid B p.primeCompl) (finiteFiberOrder B p) (Ideal.primesOver.isPrime p q)
        (Ideal.disjoint_primeCompl_of_liesOver q.1 p)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
