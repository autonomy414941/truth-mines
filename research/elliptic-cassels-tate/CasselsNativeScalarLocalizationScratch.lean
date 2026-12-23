import CasselsCompletionScalarInflationScratch
import CasselsBrauerCompletionBaseChangeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeScalarLocalizationScratch

open TruthMines.Core.NumberTheory.Arith
open CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassCompletionTwistScratch CasselsGeometricLocalResidualScratch
open CasselsPlaceEmbeddingComparisonScratch CasselsCompletionScalarInflationScratch
open CasselsRelativeLocalCharacterScratch CasselsBrauerCompletionBaseChangeScratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (w : Place L)
local notation "G" => Gal(L/K)
local notation "D" => stabilizer G w
local notation "A" => Rep.ofAlgebraAutOnUnits K L

attribute [local instance] completionAlg

/-- Restriction to the actual decomposition group with scalar
extension to the ordinary upper completion. -/
def scalarCompletionCoeff :
    res (stabilizer G w).subtype A ⟶ scalarUnitRep (completionAutHom (K := K) w) := by
  let i := completionInclusion (K := K) w
  refine Rep.ofHom ⟨(Units.map i.toMonoidHom).toAdditive.toIntLinearMap,?_⟩
  intro s
  apply LinearMap.ext
  intro x
  apply congrArg Additive.ofMul
  apply Units.ext
  change i (s.val (show Additive Lˣ from x).toMul.val) =
    completionAutHom w s (i (show Additive Lˣ from x).toMul.val)
  exact DFunLike.congr_fun (completionInclusion_equivariant (K := K) w s) _

private def scalarIsoCoeff {v : Place K} (h : w.comap (algebraMap K L) = v) :
    letI := Place.mapAlgebra (algebraMap K L) h
    res (Place.stabilizerEquiv h).symm.toMonoidHom
      (scalarUnitRep (completionAutHom (K := K) w)) ⟶ Rep.ofAlgebraAutOnUnits v.Completion w.Completion := by
  let a := Place.mapAlgebra (algebraMap K L) h
  let e := Place.stabilizerEquiv h
  refine Rep.ofHom ⟨LinearMap.id,?_⟩
  intro s
  apply LinearMap.ext
  intro x
  apply congrArg Additive.ofMul
  apply Units.ext
  change completionAutHom w (e.symm s) (show Additive w.Completionˣ from x).toMul.val =
    s (show Additive w.Completionˣ from x).toMul.val
  exact (Place.stabilizerEquiv_apply h (e.symm s) _).symm.trans
    (congrArg (fun g : Gal(w.Completion/v.Completion) => g (show Additive w.Completionˣ from x).toMul.val)
      (e.apply_symm_apply s))

/-- The native localization in a descent datum is precisely the
ordinary completion localization after its actual change of group. -/
theorem localization_to_native {v : Place K} (h : w.comap (algebraMap K L) = v) :
    letI := Place.mapAlgebra (algebraMap K L) h
    relativeLocalizationAt w v h ≫ (completionScalarTransport h).inv =
      groupCohomology.map (stabilizer G w).subtype (scalarCompletionCoeff w) 2 := by
  subst v
  let h : w.comap (algebraMap K L) = w.comap (algebraMap K L) := rfl
  let a := Place.mapAlgebra (algebraMap K L) h
  let e := completionScalarTransport h
  let f := groupCohomology.map (stabilizer G w).subtype (scalarCompletionCoeff w) 2
  have he : e.hom = groupCohomology.map (Place.stabilizerEquiv h).symm.toMonoidHom
      (scalarIsoCoeff w h) 2 := rfl
  have hb : f ≫ e.hom = relativeLocalizationAt w (w.comap (algebraMap K L)) h := by
    change groupCohomology.map (stabilizer G w).subtype (scalarCompletionCoeff w) 2 ≫
      e.hom = groupCohomology.map _ _ 2
    rw [he,← groupCohomology.map_comp]
    apply groupCohomology.map_congr rfl
    apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Units.ext
    exact (completionUnitCoeffAt_val w (w.comap (algebraMap K L)) h x).symm
  exact (congrArg (fun z => z ≫ e.inv) hb).symm.trans
    (by rw [Category.assoc,e.hom_inv_id,Category.comp_id])

#print axioms localization_to_native

end CasselsNativeScalarLocalizationScratch
