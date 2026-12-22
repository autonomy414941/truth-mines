import CasselsGlobalIdeleClassH1Scratch
import CasselsIdeleH2DetectionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRelativeBrauerDetectionScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdeleSequenceScratch CasselsGlobalIdeleClassH1Scratch CasselsIdeleH2DetectionScratch
open CategoryTheory Rep groupCohomology MulAction

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

/-- Native localization at an actual place above a base place; the
target has the genuine completion-field Galois action on units. -/
def relativeBrauerLocalization (w : Place L) :
    let v := w.comap (algebraMap K L)
    letI := Place.mapAlgebra (algebraMap K L) (w := w) (v := v) rfl
    H2 (Rep.ofAlgebraAutOnUnits K L) ⟶ H2 (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) := by
  let v := w.comap (algebraMap K L)
  letI := Place.mapAlgebra (algebraMap K L) (w := w) (v := v) rfl
  exact (groupCohomology.functor ℤ Gal(L/K) 2).map (principalRepMap (K := K) (L := L)) ≫
    localize w ≫ (completionH2Iso (K := K) (L := L) (w := w) (v := v) rfl).hom

/-- A relative Brauer class of any finite Galois extension of number
fields is zero when its native localizations are zero. This is only the
injectivity direction; it makes no reciprocity-sum assertion. -/
theorem relativeBrauer_detected_at_completions (x : H2 (Rep.ofAlgebraAutOnUnits K L))
    (hx : ∀ w : Place L, relativeBrauerLocalization (K := K) w x = 0) : x = 0 := by
  let f := (groupCohomology.functor ℤ Gal(L/K) 2).map (principalRepMap (K := K) (L := L))
  let r (v : Place K) : Place.Above (algebraMap K L) v := Classical.ofNonempty
  apply relative_brauer_injects_ideles (K := K) (L := L)
  change f x = f 0
  rw [map_zero]
  apply ideleH2_zero_of_localize_zero (K := K) r
  intro v
  let w := (r v).val
  let v' := w.comap (algebraMap K L)
  letI := Place.mapAlgebra (algebraMap K L) (w := w) (v := v') rfl
  let E := completionH2Iso (K := K) (L := L) (w := w) (v := v') rfl
  apply (ModuleCat.mono_iff_injective E.hom).1 inferInstance
  rw [map_zero]
  exact hx w

#print axioms relativeBrauerLocalization
#print axioms relativeBrauer_detected_at_completions

end CasselsRelativeBrauerDetectionScratch
