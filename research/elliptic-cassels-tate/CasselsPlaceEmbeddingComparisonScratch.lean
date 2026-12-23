import CasselsNormalEmbeddingComparisonScratch
import CasselsWeierstrassCompletionTwistScratch
import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite

set_option autoImplicit false
noncomputable section

namespace CasselsPlaceEmbeddingComparisonScratch

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open CasselsNormalEmbeddingComparisonScratch CasselsWeierstrassCompletionTwistScratch
open MulAction
open scoped Classical

variable {K C : Type} [Field K] [Field C] [NumberField K] [NumberField C]
    [Algebra K C] [IsGalois K C]
variable {v : Place K} {w : Place C} (h : w.comap (algebraMap K C) = v)

local notation "Fv" => v.Completion
local notation "Ew" => w.Completion
local notation "T" => AlgebraicClosure Fv
local notation "Gv" => Field.absoluteGaloisGroup Fv

theorem placeTower :
    letI := completionAlg (K := K) w
    letI := Place.mapAlgebra (algebraMap K C) h
    IsScalarTower K Fv Ew := by
  letI := completionAlg (K := K) w
  letI := Place.mapAlgebra (algebraMap K C) h
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap C Ew (algebraMap K C x) =
    Place.map (algebraMap K C) h (algebraMap K Fv x)
  exact (Place.map_algebraMap (algebraMap K C) h x).symm

/-- Extend the given upper-place inclusion into the actual absolute
completion model using an algebraic embedding over the base
completion. No analytic identification of its algebraic closure is
needed for this transport. -/
def upperCompletionEmbedding :
    letI := Place.mapAlgebra (algebraMap K C) h
    Ew →ₐ[Fv] T :=
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := Place.mapAlgebra_finite (algebraMap K C) h
  IsAlgClosed.lift

def upperStabilizerMap :
    Gv →* stabilizer Gal(C/K) w :=
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := Place.mapAlgebra_isGalois h
  (Place.stabilizerEquiv h).symm.toMonoidHom.comp (restrictAlong (upperCompletionEmbedding h))

theorem upperStabilizerMap_surjective :
    Function.Surjective (upperStabilizerMap h) :=
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := Place.mapAlgebra_isGalois h
  (Place.stabilizerEquiv h).symm.surjective.comp (restrictAlong_surjective (upperCompletionEmbedding h))

def placeUpperEmbedding : C →ₐ[K] T :=
  letI := completionAlg (K := K) w
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := placeTower h
  ((upperCompletionEmbedding h).restrictScalars K).comp (completionInclusion w)

theorem upperStabilizerMap_commutes (s : Gv) (x : C) :
    placeUpperEmbedding h ((upperStabilizerMap h s).val x) =
      absAutOver K Fv s (placeUpperEmbedding h x) := by
  letI := completionAlg (K := K) w
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := placeTower h
  letI := Place.mapAlgebra_isGalois h
  let j := upperCompletionEmbedding h
  let g := upperStabilizerMap h s
  let e := Place.stabilizerEquiv h
  have hg : e g = restrictAlong j s := e.apply_symm_apply _
  have hE : e g (algebraMap C Ew x) = algebraMap C Ew (g.val x) := by
    rw [Place.stabilizerEquiv_apply,Place.map_algebraMap]
    rfl
  change j (algebraMap C Ew (g.val x)) = (show Gal(T/Fv) from s) (j (algebraMap C Ew x))
  exact (congrArg j hE.symm).trans
    ((congrArg (fun a : Gal(Ew/Fv) => j (a (algebraMap C Ew x))) hg).trans
      (restrictAlong_commutes j s (algebraMap C Ew x)))

def upperCompletionRestrictedEmbedding :
    letI := completionAlg (K := K) w
    Ew →ₐ[K] T :=
  letI := completionAlg (K := K) w
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := placeTower h
  (upperCompletionEmbedding h).restrictScalars K

theorem upperCompletionRestricted_comp :
    letI := completionAlg (K := K) w
    (upperCompletionRestrictedEmbedding h).comp (completionInclusion w) = placeUpperEmbedding h :=
  rfl

private theorem completionAutHom_compare (s : stabilizer Gal(C/K) w) :
    letI := completionAlg (K := K) w
    letI := Place.mapAlgebra (algebraMap K C) h
    letI := placeTower h
    letI := Place.mapAlgebra_isGalois h
    completionAutHom w s = (Place.stabilizerEquiv h s).restrictScalars K := by
  letI := completionAlg (K := K) w
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := placeTower h
  letI := Place.mapAlgebra_isGalois h
  apply AlgEquiv.ext
  intro x
  change Place.map (s.val : C →+* C) (Place.stabilizer_comap s) x = Place.stabilizerEquiv h s x
  exact (Place.stabilizerEquiv_apply h s x).symm

theorem upperCompletionRestricted_equivariant (s : Gv) :
    letI := completionAlg (K := K) w
    (upperCompletionRestrictedEmbedding h).comp (completionAutHom w (upperStabilizerMap h s)).toAlgHom =
      (absAutOver K Fv s).toAlgHom.comp (upperCompletionRestrictedEmbedding h) := by
  letI := completionAlg (K := K) w
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := placeTower h
  letI := Place.mapAlgebra_isGalois h
  let j := upperCompletionEmbedding h
  let e := Place.stabilizerEquiv h
  let g := upperStabilizerMap h s
  have hg : e g = restrictAlong j s := e.apply_symm_apply _
  rw [completionAutHom_compare h g]
  apply AlgHom.ext
  intro x
  change j (e g x) = (show Gal(T/Fv) from s) (j x)
  exact (congrArg (fun a : Gal(Ew/Fv) => j (a x)) hg).trans (restrictAlong_commutes j s x)

theorem upperStabilizerMap_of_embedding_kernel (s : Gv) :
    letI := Place.mapAlgebra (algebraMap K C) h
    letI := Place.mapAlgebra_isGalois h
    restrictAlong (upperCompletionEmbedding h) s = 1 → upperStabilizerMap h s = 1 := by
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := Place.mapAlgebra_isGalois h
  intro hs
  change (Place.stabilizerEquiv h).symm (restrictAlong (upperCompletionEmbedding h) s) = _
  rw [hs,map_one]

/-- The two actual finite embeddings differ by a single conjugator
from the global Galois group. Their corresponding restriction
homomorphisms intertwine through exactly that conjugator. -/
theorem completion_restriction_conjugate (e : C →ₐ[K] T)
    (r : Gv → Gal(C/K))
    (hr : ∀ s x, e (r s x) = absAutOver K Fv s (e x)) :
    ∃ g : Gal(C/K), e.comp g.toAlgHom = placeUpperEmbedding h ∧
      ∀ s : Gv, r s * g = g * (upperStabilizerMap h s).val := by
  obtain ⟨g,hg⟩ := exists_source_conjugate e (placeUpperEmbedding h)
  refine ⟨g,hg,fun s => AlgEquiv.ext fun x => e.injective ?_⟩
  have he (x : C) : e (g x) = placeUpperEmbedding h x := DFunLike.congr_fun hg x
  change e (r s (g x)) = e (g ((upperStabilizerMap h s).val x))
  rw [hr,he,he,upperStabilizerMap_commutes]

#print axioms completion_restriction_conjugate

end CasselsPlaceEmbeddingComparisonScratch
