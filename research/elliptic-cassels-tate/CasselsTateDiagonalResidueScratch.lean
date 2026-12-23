import CasselsTateActualShaResiduesScratch
import CasselsTateDiagonalLineScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateDiagonalResidueScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassCompletionTwistScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsGeometricLocalResidualScratch CasselsActualCompletionLineClassScratch
open CasselsCompletionScalarInflationScratch CasselsTateNativeResidualFamilyScratch
open CasselsTateDiagonalLineScratch
open scoped WeierstrassCurve.Affine

attribute [local instance] completionAlg

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local notation "G" => Gal(L/K)

/-- A zero global rational class has zero scalar residue at every
place possessing an actual point on the first twist. -/
theorem residual_zero_of_H2_zero (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
    (hf : H2π _ f = 0) (w : Place L) (ha : hasLocalTwistedPoint W a w)
    (r : placeScalarSource (K := K) (w := w)) (hr : IsResidualAt W a f w r) :
    r = 0 := by
  obtain ⟨Q,hQ⟩ := ha
  let aw := localCocycle W a w
  let σ := completionAutHom (K := K) w
  let C := twistUnitRep W σ aw
  let d := stabilizer G w
  let k := completionLineCoeff W w a
  let F₀ := completionLineCocycle W w a f
  let j : placeScalarSource (K := K) (w := w) ⟶ H2 C :=
    (groupCohomology.functor ℤ d 2).map (scalarCoefficient W σ aw)
  let P := groupCohomology.map d.subtype k 2
  have hF : H2π C F₀ = P (H2π _ f) := (H2π_comp_map_apply d.subtype k f).symm
  have hZ : P (H2π _ f) = 0 := (congrArg (fun x => P x) hf).trans P.hom.map_zero
  apply scalarH2_injective W σ aw Q hQ
  exact (hr.trans (hF.trans hZ)).trans j.hom.map_zero.symm

#print axioms residual_zero_of_H2_zero

end CasselsTateDiagonalResidueScratch
