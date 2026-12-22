import CasselsIdeleClassH90Scratch
import TruthMines.Core.NumberTheory.Arith.CFT.HasseNorm
import TruthMines.Core.NumberTheory.Arith.Herbrand
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.GroupTheory.GroupAction.Quotient

set_option autoImplicit false
noncomputable section

namespace CasselsActualIdeleSequenceScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsIdeleClassH90Scratch
open CategoryTheory ShortComplex Rep
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

abbrev Classes := IdeleClasses

abbrev projection := classProjection

theorem projection_eq_one_iff (x : Idele L) :
    projection L x = 1 ↔ x ∈ (Idele.diag (K := L)).range :=
  QuotientGroup.eq_one_iff _

abbrev classAction (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] : MulDistribMulAction Gal(L/K) (Classes L) :=
  inferInstance

theorem projection_smul (g : Gal(L/K)) (x : Idele L) :
    projection L (g • x) = g • projection L x := rfl

abbrev ideleRep (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] :=
  Rep.ofMulDistribMulAction Gal(L/K) (Idele L)

abbrev classRep := ideleClassRep

def principalRepMap : Rep.ofAlgebraAutOnUnits K L ⟶ ideleRep K L :=
  Rep.ofHom ⟨(Idele.diag (K := L)).toAdditive.toIntLinearMap, fun g => by
    apply LinearMap.ext
    intro a
    exact (Idele.smul_diag g (Additive.toMul a)).symm⟩

def classRepMap : ideleRep K L ⟶ classRep K L :=
  Rep.ofHom ⟨(projection L).toAdditive.toIntLinearMap, fun g => by
    apply LinearMap.ext
    intro x
    exact projection_smul g (Additive.toMul x)⟩

/-- The standard actual sequence of principal ideles, ideles and classes,
as a short complex in the native representation category. -/
def ideleShortComplex : ShortComplex (Rep ℤ Gal(L/K)) :=
  ShortComplex.mk (principalRepMap (K := K) (L := L)) (classRepMap (K := K) (L := L)) (by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    exact (projection_eq_one_iff (Idele.diag (Additive.toMul a))).2 ⟨_,rfl⟩)

theorem ideleShortExact : (ideleShortComplex (K := K) (L := L)).ShortExact := by
  let S := ideleShortComplex (K := K) (L := L)
  refine ShortExact.mk' ((forget₂ (Rep ℤ Gal(L/K)) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_)
    ?_ ?_
  · apply (ShortExact.moduleCat_exact_iff_function_exact _).2
    intro x
    exact projection_eq_one_iff (Additive.toMul x)
  · exact (Rep.mono_iff_injective _).2 Idele.diag_injective
  · apply (Rep.epi_iff_surjective _).2
    intro x
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range (Additive.toMul x)
    exact ⟨Additive.ofMul y,hy⟩

#print axioms ideleShortExact

end CasselsActualIdeleSequenceScratch
