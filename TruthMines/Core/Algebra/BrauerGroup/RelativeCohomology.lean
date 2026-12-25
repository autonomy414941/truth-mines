/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.RelativeCrossedClass

/-!
# The finite Galois relative Brauer group is H²

Every class killed by scalar extension has a full-degree representative
containing the Galois field. Its homogeneous implementing units give
a genuine factor set. Conversely the crossed product determines that
cohomology class uniquely, and its tensor product law is realized by
an actual matrix stabilization. This proves the full group isomorphism
of the finite relative Brauer group with native second group cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory groupCohomology Module
open TruthMines.Core.Algebra.CentralSimple
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem factorSet_surjective : Function.Surjective (H2π (factorRep K L)) := by
  intro x
  induction x using H2_induction_on with
  | h z => exact ⟨z,rfl⟩

/-- Send a native second cohomology class to the class of its crossed
product. The representative is immaterial. -/
def relativeBrauerMap (x : H2 (factorRep K L)) : relativeBrauerGroup K L :=
  crossedRelativeClass (Classical.choose (factorSet_surjective (K := K) (L := L) x))

@[simp] theorem relativeBrauerMap_π (z : FactorSet K L) :
    relativeBrauerMap (H2π (factorRep K L) z) = crossedRelativeClass z := by
  apply (crossedRelativeClass_eq_iff _ _).2
  exact Classical.choose_spec (factorSet_surjective (K := K) (L := L) (H2π (factorRep K L) z))

theorem relativeBrauerMap_add (x y : H2 (factorRep K L)) :
    relativeBrauerMap (x+y) = relativeBrauerMap x * relativeBrauerMap y := by
  obtain ⟨z,rfl⟩ := factorSet_surjective (K := K) (L := L) x
  obtain ⟨t,rfl⟩ := factorSet_surjective (K := K) (L := L) y
  rw [← map_add,relativeBrauerMap_π,relativeBrauerMap_π,relativeBrauerMap_π,crossedRelativeClass_add]

theorem relativeBrauerMap_zero :
    relativeBrauerMap (0 : H2 (factorRep K L)) = 1 := by
  have h := relativeBrauerMap_add (0 : H2 (factorRep K L)) 0
  rw [zero_add] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

/-- The native cohomology-to-relative-Brauer homomorphism, with
additive cohomology read multiplicatively. -/
def relativeBrauerH2Hom : Multiplicative ↥(H2 (factorRep K L)) →* relativeBrauerGroup K L where
  toFun x := relativeBrauerMap (Multiplicative.toAdd x)
  map_one' := relativeBrauerMap_zero
  map_mul' x y := relativeBrauerMap_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)

theorem relativeBrauerMap_injective : Function.Injective (relativeBrauerMap (K := K) (L := L)) := by
  intro x y h
  obtain ⟨z,rfl⟩ := factorSet_surjective (K := K) (L := L) x
  obtain ⟨t,rfl⟩ := factorSet_surjective (K := K) (L := L) y
  rw [relativeBrauerMap_π,relativeBrauerMap_π] at h
  exact (crossedRelativeClass_eq_iff z t).1 h

theorem relativeBrauerMap_surjective : Function.Surjective (relativeBrauerMap (K := K) (L := L)) := by
  intro x
  obtain ⟨A,hA⟩ := Quotient.exists_rep x.val
  have hx : brauerBaseChange (K := K) (L := L) (Quotient.mk _ A) = 1 := by
    rw [hA]
    exact x.prop
  obtain ⟨B,hB,hd,⟨j⟩⟩ := (relative_brauerClass_iff_embedded_representative A).1 hx
  obtain ⟨z,e,he⟩ := exists_crossedProduct_equiv j hd
  refine ⟨H2π (factorRep K L) z,?_⟩
  rw [relativeBrauerMap_π]
  apply Subtype.ext
  change (Quotient.mk _ (crossedCSA z) : _root_.BrauerGroup.{u,u} K) = x.val
  calc
    _ = Quotient.mk _ B := Quotient.sound (brauerEquivalent_of_algEquiv e)
    _ = Quotient.mk _ A := (Quotient.sound hB).symm
    _ = _ := hA

/-- Knapp, *Advanced Algebra*, Chapter III §3, Theorem 3.14: for any
finite Galois extension L/K the native relative Brauer group is
isomorphic to H²(Gal(L/K), Lˣ), via crossed products. The scalar
ring of the unit representation is the universe-lifted integers. -/
def relativeBrauerH2Equiv :
    Multiplicative ↥(H2 (factorRep K L)) ≃* relativeBrauerGroup K L :=
  MulEquiv.ofBijective (relativeBrauerH2Hom (K := K) (L := L))
    ⟨relativeBrauerMap_injective,relativeBrauerMap_surjective⟩

/-- The equivalence is precisely the classical crossed-product map. -/
@[simp] theorem relativeBrauerH2Equiv_π (z : FactorSet K L) :
    relativeBrauerH2Equiv (Multiplicative.ofAdd (H2π (factorRep K L) z)) = crossedRelativeClass z :=
  relativeBrauerMap_π z

end TruthMines.Core.Algebra.BrauerGroup
