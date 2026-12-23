import CasselsTateNativeGaugeTransportScratch
import CasselsTateNativeResidualFamilyScratch
import CasselsNativeLineScalarNaturalityScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateGaugeResidueScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassAnyTranslationScratch
open CasselsWeierstrassAnyTranslationNaturalityScratch
open CasselsTateGaugeTranslationScratch CasselsTateFiniteGaugeScalarScratch CasselsTateNativeGaugeTransportScratch
open CasselsActualCompletionLineClassScratch CasselsGeometricLocalResidualScratch
open CasselsTateNativeResidualFamilyScratch CasselsCompletionScalarInflationScratch
open CasselsNativeLineScalarNaturalityScratch
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (w : Place L)
variable (a : PointCocycle W (MonoidHom.id Gal(L/K))) (Q : (W.baseChange L).Point)

attribute [local instance] completionAlg
local notation "G" => Gal(L/K)
local notation "D" => stabilizer G w
local notation "j" => (completionInclusion (K := K) w)
local notation "σ" => (completionAutHom (K := K) w)
local notation "Qw" => (Point.map (W' := W) j Q)
local notation "aw" => (localCocycle W a w)
local notation "a'" => (translatedCocycle W (MonoidHom.id G) a Q)
local notation "aw'" => (localCocycle W a' w)

set_option maxHeartbeats 310000 in
/-- The same chosen scalar residue survives change of the first point
representative by an actual translation. -/
theorem residualAt_translated (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
    (f' : cocycles₂ (twistUnitRep W (MonoidHom.id G) a'))
    (hF : H2π (twistUnitRep W (MonoidHom.id G) a') f' =
      (groupCohomology.functor ℤ G 2).map (translatedTwistCoefficient W (MonoidHom.id G) a Q)
        (H2π (twistUnitRep W (MonoidHom.id G) a) f))
    (r : placeScalarSource (K := K) (w := w)) (hr : IsResidualAt (K := K) (L := L) W a f w r) :
    IsResidualAt (K := K) (L := L) W a' f' w r := by
  let B := twistUnitRep W (MonoidHom.id G) a
  let B' := twistUnitRep W (MonoidHom.id G) a'
  let C := twistUnitRep W σ aw
  let C' := twistUnitRep W σ aw'
  let x := H2π B f
  let j₀ := translatedTwistCoefficient W (MonoidHom.id G) a Q
  let d := (stabilizer G w).subtype
  let k := localTranslationCoeff W w a Q
  let m : H2 C ⟶ H2 C' := (groupCohomology.functor ℤ D 2).map k
  let t : H2 B ⟶ H2 B' := (groupCohomology.functor ℤ G 2).map j₀
  let P := groupCohomology.map d (completionLineCoeff W w a) 2
  let P' := groupCohomology.map d (completionLineCoeff W w a') 2
  let I := (groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ aw)
  let I' := (groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ aw')
  have h₀ : I r = P x := hr.trans (H2π_comp_map_apply d (completionLineCoeff W w a) f).symm
  have hs : I' r = m (I r) :=
    (congrArg (fun z : placeScalarSource (K := K) (w := w) ⟶ H2 C' => z r)
      (localTranslation_scalar_square W w a Q)).symm
  have ht : m (P x) = P' (t x) :=
    (congrArg (fun z : H2 B ⟶ H2 C' => z x) (completion_translate_H2_square W w a Q)).symm
  have hx : t x = H2π B' f' := hF.symm
  change I' r = H2π C' (completionLineCocycle W w a' f')
  have hm := congrArg (fun z : H2 C => m z) h₀
  have hf := congrArg (fun z : H2 B' => P' z) hx
  exact hs.trans (hm.trans (ht.trans (hf.trans
    (H2π_comp_map_apply d (completionLineCoeff W w a') f'))))

private theorem H2π_coeff_apply {Γ : Type} [Group Γ] {B C : Rep.{0,0,0} ℤ Γ}
    (k : B ⟶ C) (x : cocycles₂ B) :
    (groupCohomology.functor ℤ Γ 2).map k (H2π B x) =
      H2π C (mapCocycles₂ (MonoidHom.id Γ) k x) :=
  H2π_comp_map_apply (MonoidHom.id Γ) k x

theorem H2π_translatedLineCocycle (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) :
    H2π (twistUnitRep W (MonoidHom.id G) a') (translatedLineCocycle W a Q f) =
      (groupCohomology.functor ℤ G 2).map (translatedTwistCoefficient W (MonoidHom.id G) a Q)
        (H2π (twistUnitRep W (MonoidHom.id G) a) f) :=
  by
    let B := twistUnitRep W (MonoidHom.id G) a
    let C := twistUnitRep W (MonoidHom.id G) a'
    let k : B ⟶ C := translatedTwistCoefficient W (MonoidHom.id G) a Q
    have h : translatedLineCocycle W a Q f = mapCocycles₂ (MonoidHom.id G) k f := rfl
    have e := congrArg (fun u : cocycles₂ C => H2π C u) h
    exact e.trans (H2π_coeff_apply k f).symm

theorem residualAt_translatedLine (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
    (r : placeScalarSource (K := K) (w := w)) (hr : IsResidualAt (K := K) (L := L) W a f w r) :
    IsResidualAt (K := K) (L := L) W a' (translatedLineCocycle W a Q f) w r :=
  residualAt_translated W w a Q f (translatedLineCocycle W a Q f) (H2π_translatedLineCocycle W a Q f) r hr

#print axioms residualAt_translatedLine

#print axioms residualAt_translated

end CasselsTateGaugeResidueScratch
