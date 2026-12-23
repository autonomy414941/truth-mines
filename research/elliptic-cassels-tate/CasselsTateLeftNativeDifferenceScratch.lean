import CasselsTateLeftLocalResidualScratch
import CasselsTateNativeResidualFamilyScratch
import CasselsTateNativeScalarSubtractionScratch
import CasselsTateSameStagePairingScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateLeftNativeDifferenceScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsGeometricLocalResidualScratch
open CasselsTateRightAdditivityScratch CasselsTateLeftGlobalClassScratch
open CasselsTateLeftProductNaturalityScratch CasselsTateLeftLocalResidualScratch
open CasselsTateNativeResidualFamilyScratch CasselsTateNativeScalarSubtractionScratch
open CasselsActualCompletionLineClassScratch CasselsLocalScalarFiniteDescentScratch
open CasselsCompletionScalarInflationScratch CasselsNativeLineScalarNaturalityScratch
open CasselsTateSameStagePairingScratch CasselsRelativeLocalCharacterScratch
open scoped Classical
attribute [local instance] completionAlg

variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F] [CharZero F]
variable [Algebra K F] [IsGalois K F] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (w : Place F)
local notation "G" => Gal(F/K)
local notation "D" => stabilizer G w
local notation "q" => (Subgroup.subtype (stabilizer G w))
local notation "i" => (completionInclusion (K := K) w)
local notation "σ" => (MonoidHom.id G)
local notation "τ" => (completionAutHom (K := K) w)
local notation "hv" => (completionInclusion_equivariant (K := K) w)

variable (a c : PointCocycle W σ)
local notation "a₀" => (localCocycle W a w)
local notation "c₀" => (localCocycle W c w)
local notation "s" => (addPointCocycle W σ a c)
local notation "s₀" => (localCocycle W s w)
local notation "s₁" => (addPointCocycle W τ a₀ c₀)


omit [CharZero F] in
theorem completionResidue_class (v : PointCocycle W σ)
    (f : cocycles₂ (twistUnitRep W σ v))
    (r : placeScalarSource (K := K) (w := w)) (hr : IsResidualAt W v f w r) :
    IsPushResidue W σ τ q i hv v (H2π (twistUnitRep W σ v) f) r :=
  hr.trans (H2π_comp_map_apply q (completionLineCoeff W w v) f).symm

#print axioms completionResidue_class

end CasselsTateLeftNativeDifferenceScratch
