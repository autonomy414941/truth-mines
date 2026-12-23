import CasselsNativeLeftDataScratch
import CasselsTateLeftNativeDifferenceScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeLeftGlueScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open TruthMines.Core.NumberTheory.Arith
open CasselsNativeLeftDataScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsWeierstrassCompletionTwistScratch CasselsGeometricLocalResidualScratch
open CasselsTateRightAdditivityScratch CasselsTateLeftGlobalClassScratch
open CasselsTateLeftLocalResidualScratch CasselsTateLeftNativeDifferenceScratch
open CasselsTateNativeScalarSubtractionScratch CasselsNativeLineScalarNaturalityScratch
open CasselsCompletionScalarInflationScratch CasselsRelativeLocalCharacterScratch

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable [Algebra K F] [IsGalois K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (w : Place F)
variable (a c : PointCocycle W (MonoidHom.id Gal(F/K)))

set_option maxHeartbeats 365000 in
/-- The difference at a genuine completion for left addition is the
restriction of the common scalar correction of the three line classes. -/
theorem native_left_residual_difference
    (ha : hasLocalTwistedPoint (K := K) (L := F) W a w)
    (hc : hasLocalTwistedPoint (K := K) (L := F) W c w)
    (d : NativeLeftData (K := K) (F := F) W w a c) :
    d.r - (d.r₀ + d.r₁) = restrictScalarAt (K := K) (L := F) w d.scalar := by
  letI := completionAlg (K := K) w
  obtain ⟨u,hu,f,f₀,f₁,x,r,r₀,r₁,hr,hr₀,hr₁,hx⟩ := d
  subst u
  obtain ⟨P,hP⟩ := ha
  obtain ⟨Q,hQ⟩ := hc
  let σ := MonoidHom.id Gal(F/K)
  let τ := completionAutHom (K := K) w
  let q := (stabilizer Gal(F/K) w).subtype
  let i := completionInclusion (K := K) w
  let ev := completionInclusion_equivariant (K := K) w
  let s := addPointCocycle W σ a c
  let z := H2π (twistUnitRep W σ s) f
  let z₀ := H2π (twistUnitRep W σ a) f₀
  let z₁ := H2π (twistUnitRep W σ c) f₁
  have h := completionResidue_class (K := K) (F := F) W w s f r hr
  have h₀ := completionResidue_class (K := K) (F := F) W w a f₀ r₀ hr₀
  have h₁ := completionResidue_class (K := K) (F := F) W w c f₁ r₁ hr₁
  have hs := sumResidueOfPush (K := K) (F := F) (T := w.Completion)
    W σ τ q i ev a c z r h
  have e := leftResidual_difference (K := K) (F := F) (T := w.Completion)
    W σ τ q i ev a c P Q hP hQ x z z₀ z₁ r r₀ r₁ hx hs h₀ h₁
  rw [scalarOnCover_completion_eq] at e
  exact e

#print axioms native_left_residual_difference

end CasselsNativeLeftGlueScratch
