/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineResidueDegree
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDivisorFiber
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedCyclePush
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

/-! # Compatibility of the actual residue degrees with localization -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Algebra Ideal IsLocalRing

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u

private theorem localization_inertia_one {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    (M : Submonoid A) [IsLocalization M S] (q : PrimeSpectrum S) : q.asIdeal.inertiaDeg A = 1 := by
  let := IsPreimmersion.of_isLocalization (S := S) M
  rw [← spec_residueDegree_eq_inertiaDeg]
  apply residueDegree_of_surjective_stalk

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  (p : Ideal A) [p.IsPrime]

/-- Localizing at any prime does not change its branch residue degrees.
The weights of the finite semilocal norm formula are thus the actual
residue degrees on the original affine scheme, even at nonclosed points. -/
theorem finiteFiber_branchDegree (m : MaximalSpectrum (finiteFiberOrder B p)) :
    branchDegree (A := Localization.AtPrime p) m = (finiteFiberPoint p m).1.inertiaDeg A := by
  let R := Localization.AtPrime p
  let T := finiteFiberOrder B p
  let := maximal_liesOver (A := R) m
  let q : Ideal B := m.asIdeal.under B
  let : Ideal.LiesOver m.asIdeal q := ⟨rfl⟩
  have a := Ideal.inertiaDeg_tower (R := A) (maximalIdeal R) m.asIdeal
  have b := Ideal.inertiaDeg_tower (R := A) q m.asIdeal
  have c := localization_inertia_one p.primeCompl
    (⟨maximalIdeal R,inferInstance⟩ : PrimeSpectrum R)
  have d := localization_inertia_one (algebraMapSubmonoid B p.primeCompl) m.toPrimeSpectrum
  rw [show (maximalIdeal R).inertiaDeg A = 1 from c,one_mul] at a
  rw [show m.asIdeal.inertiaDeg B = 1 from d,mul_one] at b
  calc
    _ = m.asIdeal.inertiaDeg R := (Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal R) m.asIdeal).symm
    _ = m.asIdeal.inertiaDeg A := a.symm
    _ = q.inertiaDeg A := b

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
