import CasselsTateLeftGlobalClassScratch
import CasselsTateNativeResidualFamilyScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeLeftDataScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch CasselsGeometricLocalResidualScratch
open CasselsTateRightAdditivityScratch CasselsTateLeftGlobalClassScratch
open CasselsTateNativeResidualFamilyScratch CasselsRelativeLocalCharacterScratch CasselsCompletionScalarInflationScratch

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable [Algebra K F] [IsGalois K F]

abbrev NativeLineCochains (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (u : PointCocycle W (MonoidHom.id Gal(F/K))) : Type :=
  (cocycles₂ (twistUnitRep W (MonoidHom.id Gal(F/K)) u)).carrier

/-- Three genuine completed residue classes with their single global
scalar defect. -/
structure NativeLeftData (W : WeierstrassCurve.Affine K) [W.IsElliptic] (w : Place F)
    (a c : PointCocycle W (MonoidHom.id Gal(F/K))) where
  sumCocycle : PointCocycle W (MonoidHom.id Gal(F/K))
  eqSum : sumCocycle = addPointCocycle W (MonoidHom.id Gal(F/K)) a c
  total : NativeLineCochains W sumCocycle
  first : NativeLineCochains W a
  second : NativeLineCochains W c
  scalar : H2 (scalarUnitRep (MonoidHom.id Gal(F/K)))
  r : placeScalarSource (K := K) (w := w)
  r₀ : placeScalarSource (K := K) (w := w)
  r₁ : placeScalarSource (K := K) (w := w)
  total_residue : IsResidualAt (K := K) (L := F) W sumCocycle total w r
  first_residue : IsResidualAt (K := K) (L := F) W a first w r₀
  second_residue : IsResidualAt (K := K) (L := F) W c second w r₁
  defect : LeftClassScalar W (MonoidHom.id Gal(F/K)) a c
    (cast (congrArg (NativeLineCochains W) eqSum) total) first second scalar

#print axioms NativeLeftData

end CasselsNativeLeftDataScratch
