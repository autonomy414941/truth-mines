/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductRestriction
public import TruthMines.Core.Algebra.BrauerGroup.RelativeCohomology

/-!
# Naturality of the finite relative Brauer isomorphism under restriction

The scalar extension of the genuine crossed-product algebra to any
intermediate field is the matrix stabilization of the crossed product
of the actual restricted factor set. Thus the native relative
Brauer/second cohomology isomorphism commutes with restriction in
the base field, including nonnormal intermediate extensions.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open CategoryTheory groupCohomology Module
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K E L : Type u} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]

/-- The actual scalar-extension map on the relative Brauer groups. -/
def relativeBrauerRestriction : relativeBrauerGroup K L →* relativeBrauerGroup E L where
  toFun x := ⟨brauerBaseChange (K := K) (L := E) x.val, by
    change ((brauerBaseChange (K := E) (L := L)).comp
      (brauerBaseChange (K := K) (L := E))) x.val = 1
    rw [brauerBaseChange_comp]
    exact x.prop⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

@[simp] theorem relativeBrauerRestriction_val (x : relativeBrauerGroup K L) :
    (relativeBrauerRestriction (E := E) x).val =
      brauerBaseChange (K := K) (L := E) x.val := rfl

variable [FiniteDimensional K L] [FiniteDimensional K E] [FiniteDimensional E L]
  [IsGalois K L] [IsGalois E L]
local instance relativeRestrictionFintype1 : Fintype Gal(L/K) := Fintype.ofFinite _
local instance relativeRestrictionDecidableEq1 : DecidableEq Gal(L/K) := Classical.decEq _
local instance relativeRestrictionFintype2 : Fintype Gal(L/E) := Fintype.ofFinite _
local instance relativeRestrictionDecidableEq2 : DecidableEq Gal(L/E) := Classical.decEq _
variable (z : FactorSet K L)

/-- The actual scalar-extended crossed product is the matrix algebra
over the actual restricted crossed product. Matrix size [E:K] is exact. -/
theorem exists_restrictedCrossedMatrixEquiv :
    Nonempty (E ⊗[K] algebra z ≃ₐ[E] Matrix (Fin (Module.finrank K E))
      (Fin (Module.finrank K E)) (algebra (restrictFactorSet (E := E) z))) := by
  let : IsSimpleRing (algebra z) := (centralSimple z).2.1
  let : Algebra.IsCentral K (algebra z) := (centralSimple z).1
  obtain ⟨e,he⟩ := exists_restrictedCrossedCentralizerEquiv (E := E) z
  exact ⟨(fieldCentralizerMatrixEquiv (crossedIntermediateEmbedding (E := E) z)).trans
    e.symm.mapMatrix⟩

/-- Scalar extension of a genuine crossed-product class equals the
class corresponding to the restricted native factor set. -/
theorem crossedRelativeClass_restriction :
    relativeBrauerRestriction (E := E) (crossedRelativeClass z) =
      crossedRelativeClass (restrictFactorSet (E := E) z) := by
  apply Subtype.ext
  change (Quotient.mk _ (baseChangeCSA (L := E) (crossedCSA z)) :
    _root_.BrauerGroup.{u,u} E) = Quotient.mk _ (crossedCSA (restrictFactorSet (E := E) z))
  apply Quotient.sound
  let e₀ : Matrix (Fin 1) (Fin 1) (baseChangeCSA (L := E) (crossedCSA z)) ≃ₐ[E]
      E ⊗[K] algebra z := by
    convert (Matrix.uniqueAlgEquiv (m := Fin 1) (R := E) (A := E ⊗[K] algebra z)) using 1 <;>
      congr <;> apply Subsingleton.elim
  obtain ⟨e⟩ := exists_restrictedCrossedMatrixEquiv (E := E) z
  exact ⟨1,Module.finrank K E,one_ne_zero,ne_of_gt Module.finrank_pos,⟨e₀.trans e⟩⟩

/-- The finite-relative comparison map is natural under restriction
along any actual intermediate field of a finite Galois extension. -/
theorem relativeBrauerMap_restriction (x : H2 (factorRep K L)) :
    relativeBrauerRestriction (E := E) (relativeBrauerMap x) =
      relativeBrauerMap (factorRepH2Restriction (E := E) x) := by
  obtain ⟨t,rfl⟩ := factorSet_surjective (K := K) (L := L) x
  rw [factorRepH2Restriction_π,relativeBrauerMap_π,relativeBrauerMap_π]
  exact crossedRelativeClass_restriction (E := E) t

/-- Gille–Szamuely, Theorem 4.4.7, naturality square for the
finite-relative Brauer comparison and actual subgroup restriction. -/
theorem relativeBrauerH2Equiv_restriction (x : Multiplicative ↥(H2 (factorRep K L))) :
    relativeBrauerRestriction (E := E) (relativeBrauerH2Equiv x) =
      relativeBrauerH2Equiv (Multiplicative.ofAdd (factorRepH2Restriction (E := E) x.toAdd)) :=
  relativeBrauerMap_restriction (E := E) x.toAdd

end TruthMines.Core.Algebra.BrauerGroup
