import CasselsCompletionScalarInflationScratch
import CasselsScalarBrauerFiniteSupportScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCompletionScalarUnitVanishingScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsWeierstrassCompletionTwistScratch CasselsGeometricLocalResidualScratch
open CasselsCompletionScalarInflationScratch CasselsRelativeLocalCharacterScratch
open CasselsScalarBrauerFiniteSupportScratch CasselsUnitInflationScratch
open CasselsRelativeH2FieldTransportScratch CasselsAbsoluteFiniteH2InflationScratch
open CategoryTheory Rep groupCohomology MulAction

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (w : FinPlace L)

local notation "P" => Place.fin w
local notation "F" => Place.Completion (Place.fin w)
local notation "v" => FinPlace.comap (algebraMap K L) w
local notation "B" => Place.Completion (Place.fin v)

private abbrev over : (P).comap (algebraMap K L) = Place.fin v :=
  FinPlace.over (i := algebraMap K L) (w := w) rfl

attribute [local instance] completionAlg

private abbrev S := scalarUnitRep (completionAutHom (K := K) P)

private def decompositionTransportCoeff :
    letI := Place.mapAlgebra (algebraMap K L) (over (K := K) w)
    res (Place.stabilizerEquiv (over (K := K) w)).symm.toMonoidHom
      (S (K := K) w) ⟶ localRep (over (K := K) w) := by
  let h := over (K := K) w
  letI := Place.mapAlgebra (algebraMap K L) h
  let e := Place.stabilizerEquiv h
  refine Rep.ofHom ⟨LinearMap.id, fun s => ?_⟩
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  change completionAutHom P (e.symm s) (show Additive Fˣ from a).toMul.val =
    s (show Additive Fˣ from a).toMul.val
  exact (Place.stabilizerEquiv_apply h (e.symm s) _).symm.trans
    (congrArg (fun t : Gal(F/B) => t (show Additive Fˣ from a).toMul.val)
      (e.apply_symm_apply s))

/-- A unit-valued representative on the actual decomposition group
gives zero in the absolute Brauer group of the base completion at an
unramified place. -/
theorem completionAbsoluteInflation_unit_zero
    (he : w.relE (algebraMap K L) = 1) (z : cocycles₂ (S (K := K) w))
    (hz : ∀ g h, w.ord (show Additive Fˣ from z (g,h)).toMul = 0) :
    completionAbsoluteInflation (over (K := K) w) (H2π (S (K := K) w) z) = 0 := by
  let h := over (K := K) w
  letI := Place.mapAlgebra (algebraMap K L) h
  let e := Place.stabilizerEquiv h
  let j := e.symm.toMonoidHom
  let c := decompositionTransportCoeff (K := K) w
  let zv := mapCocycles₂ j c z
  have hv (g k : Gal(F/B)) :
      w.ord (show Additive Fˣ from zv (g,k)).toMul = 0 := hz (j g) (j k)
  have heq : (completionScalarTransport h).hom (H2π (S (K := K) w) z) =
      H2π (localRep h) zv :=
    H2π_comp_map_apply j c z
  have hzero : (completionScalarTransport h).hom (H2π (S (K := K) w) z) = 0 :=
    heq.trans (unramified_class_zero_of_unit_cocycle w he zv hv)
  change stageH2Inflation (actualCompletionStage h)
    ((relativeH2FieldIso (completionStageIso h)).hom ((completionScalarTransport h).hom (H2π _ z))) = 0
  rw [hzero,map_zero,map_zero]

#print axioms completionAbsoluteInflation_unit_zero

end CasselsCompletionScalarUnitVanishingScratch
