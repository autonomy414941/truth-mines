/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.FixedDegree
public import TruthMines.Core.Algebra.BrauerGroup.SplittingRepresentative
public import TruthMines.Core.Algebra.CentralSimple.GaloisCrossedRepresentative
public import TruthMines.Core.Algebra.CentralSimple.CrossedTensorProduct

/-!
# The relative class of a crossed product

Forget the marking of the embedded Galois field using Skolem--Noether.
At fixed degree the Brauer equivalence relation is already algebra
isomorphism. The tensor-product theorem realizes addition of the
native factor sets as multiplication of the actual relative classes.
-/

@[expose] public noncomputable section

open CategoryTheory groupCohomology Module
open scoped TensorProduct
open TruthMines.Core.Algebra.CentralSimple
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _
variable (z t : FactorSet K L)

/-- The relative Brauer group is the actual kernel of scalar extension
on native Brauer classes. -/
abbrev relativeBrauerGroup (K L : Type u) [Field K] [Field L] [Algebra K L] :=
  (brauerBaseChange (K := K) (L := L)).ker

/-- The crossed product as an object in the native Brauer quotient. -/
def crossedCSA : CSA.{u,u} K where
  toAlgCat := AlgCat.of K (algebra z)
  isCentral := (centralSimple z).1
  isSimple := (centralSimple z).2.1
  fin_dim := (centralSimple z).2.2

/-- The class of a crossed product belongs to the genuine relative
Brauer group of the Galois extension. -/
def crossedRelativeClass : relativeBrauerGroup K L :=
  ⟨Quotient.mk _ (crossedCSA z),
    (relative_brauerClass_iff_embedded_representative (crossedCSA z)).2
      ⟨crossedCSA z,brauerEquivalent_of_algEquiv (AlgEquiv.refl),finrank_algebra z,
        ⟨fieldEmbedding z⟩⟩⟩

/-- The marked-field condition can be dropped from the classification:
Skolem--Noether conjugates any transported embedding to the marked one. -/
theorem H2_eq_iff_unmarked_algEquiv :
    H2π (factorRep K L) z = H2π (factorRep K L) t ↔ Nonempty (algebra z ≃ₐ[K] algebra t) := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := exists_algEquiv_of_H2_eq z t h
    exact ⟨e⟩
  · rintro ⟨e⟩
    let : Algebra.IsCentral K (algebra t) := (centralSimple t).1
    let : IsSimpleRing (algebra t) := (centralSimple t).2.1
    obtain ⟨v,hv⟩ := skolemNoether (e.toAlgHom.comp (fieldEmbedding z)) (fieldEmbedding t)
    apply H2_eq_of_algEquiv z t (e.trans (unitConjugationHom K (algebra t) v))
    intro a
    exact (hv a).symm

/-- Two crossed-product relative classes coincide exactly when the
two native second cohomology classes coincide. -/
theorem crossedRelativeClass_eq_iff :
    crossedRelativeClass z = crossedRelativeClass t ↔ H2π (factorRep K L) z = H2π (factorRep K L) t := by
  constructor
  · intro h
    have he : (Quotient.mk _ (crossedCSA z) : _root_.BrauerGroup.{u,u} K) = Quotient.mk _ (crossedCSA t) :=
      congrArg Subtype.val h
    obtain ⟨e⟩ := exists_algEquiv_of_brauerEquivalent_finrank_eq (crossedCSA z) (crossedCSA t)
      (Quotient.exact he) ((finrank_algebra z).trans (finrank_algebra t).symm)
    exact (H2_eq_iff_unmarked_algEquiv z t).2 ⟨e⟩
  · intro h
    obtain ⟨e⟩ := (H2_eq_iff_unmarked_algEquiv z t).1 h
    apply Subtype.ext
    exact Quotient.sound (brauerEquivalent_of_algEquiv e)

/-- Tensoring crossed products adds their native cocycles on the
actual relative Brauer group. -/
theorem crossedRelativeClass_add :
    crossedRelativeClass (z+t) = crossedRelativeClass z * crossedRelativeClass t := by
  apply Subtype.ext
  change (Quotient.mk _ (crossedCSA (z+t)) : _root_.BrauerGroup.{u,u} K) =
    Quotient.mk _ (crossedCSA z) * Quotient.mk _ (crossedCSA t)
  rw [← brauerClass_tensor]
  apply Quotient.sound
  let n := Fintype.card Gal(L/K)
  have hn : n ≠ 0 := Fintype.card_ne_zero
  let e₀ : Matrix (Fin n) (Fin n) (algebra (z+t)) ≃ₐ[K] Matrix Gal(L/K) Gal(L/K) (algebra (z+t)) :=
    Matrix.reindexAlgEquiv K _ (Fintype.equivFin Gal(L/K)).symm
  let e₁ : Matrix (Fin 1) (Fin 1) (tensorCSA (crossedCSA z) (crossedCSA t)) ≃ₐ[K]
      tensorCSA (crossedCSA z) (crossedCSA t) := by
    convert (Matrix.uniqueAlgEquiv (m := Fin 1) (R := K) (A := tensorCSA (crossedCSA z) (crossedCSA t))) using 1 <;>
      congr <;> apply Subsingleton.elim
  exact ⟨n,1,hn,one_ne_zero,⟨e₀.trans ((tensorProductEquiv z t).trans e₁.symm)⟩⟩

end TruthMines.Core.Algebra.BrauerGroup
