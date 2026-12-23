import CasselsTateNativeResidualFamilyScratch
import CasselsNativeLineScalarNaturalityScratch
import CasselsCorrectedLineScalarDifferenceScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateNativeScalarSubtractionScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassCompletionTwistScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsGeometricLocalResidualScratch CasselsActualCompletionLineClassScratch
open CasselsTateNativeResidualFamilyScratch CasselsNativeLineScalarNaturalityScratch
open CasselsNativeScalarLocalizationScratch CasselsTateScalarChoiceInvarianceScratch
open CasselsGlobalBrauerReciprocityScratch CasselsCorrectedLineScalarDifferenceScratch
open CasselsRelativeBrauerSemilinearScratch CasselsDirectPadicBrauerLocalizationScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsRelativeLocalCharacterScratch
open CasselsCompletionScalarInflationScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsPadicRelativeModelInvariantScratch CasselsDirectFiniteBrauerInvariantScratch
open CasselsArchBrauerCanonicalEvaluationScratch CasselsRationalCircleTorsionScratch
open CasselsTwistedLineCochainScratch
open scoped BigOperators

attribute [local instance] completionAlg

section DifferenceAt

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (w : Place L)

local notation "G" => Gal(L/K)
local notation "D" => stabilizer G w
local notation "A" => Rep.ofAlgebraAutOnUnits K L

def restrictScalarAt (w₀ : Place L) : H2 A ⟶ placeScalarSource (K := K) (w := w₀) :=
  groupCohomology.map (stabilizer G w₀).subtype (scalarCompletionCoeff (K := K) w₀) 2

theorem transport_restrictScalarAt (w₀ : Place L) {v : Place K}
    (h : w₀.comap (algebraMap K L) = v) (x : H2 A) :
    letI := Place.mapAlgebra (algebraMap K L) h
    (completionScalarTransport h).hom (restrictScalarAt w₀ x) = relativeLocalizationAt w₀ v h x := by
  letI := Place.mapAlgebra (algebraMap K L) h
  exact congrArg (fun (m : H2 A ⟶ relativeH2 v.Completion w₀.Completion) => m x)
    (nativeRestriction_then_transport w₀ h)

def IsGlobalScalarDifference (a : PointCocycle W (MonoidHom.id G))
    (f f' : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (x : relativeH2 K L) : Prop :=
  let B := twistUnitRep W (MonoidHom.id G) a
  H2π B f' - H2π B f =
    ((groupCohomology.functor ℤ G 2).map (scalarCoefficient W (MonoidHom.id G) a)) x

theorem native_residual_sub (a : PointCocycle W (MonoidHom.id G))
    (f f' : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
    (r s : placeScalarSource (K := K) (w := w))
    (hr : IsResidualAt W a f w r) (hs : IsResidualAt W a f' w s)
    (ha : hasLocalTwistedPoint W a w)
    (x : H2 A)
    (hx : IsGlobalScalarDifference W a f f' x) :
    s - r = restrictScalarAt w x := by
  obtain ⟨Q,hQ⟩ := ha
  let aw := localCocycle W a w
  let σ := completionAutHom (K := K) w
  let B₀ := twistUnitRep W σ aw
  let j : placeScalarSource (K := K) (w := w) ⟶ H2 B₀ :=
    (groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ aw)
  let i := (groupCohomology.functor ℤ G 2).map (scalarCoefficient W (MonoidHom.id G) a)
  let c := (stabilizer G w).subtype
  let k := completionLineCoeff W w a
  let P := groupCohomology.map c k 2
  let C := groupCohomology.map c (scalarCompletionCoeff (K := K) w) 2
  let B := twistUnitRep W (MonoidHom.id G) a
  have hs₀ : j s = P (H2π B f') := hs.trans (H2π_comp_map_apply c k f').symm
  have hr₀ : j r = P (H2π B f) := hr.trans (H2π_comp_map_apply c k f).symm
  have hM : P (i x) = j (C x) := by
    have H := completion_H2_scalar_square w W a
    exact congrArg (fun (z : H2 A ⟶ H2 B₀) => z x) H
  apply scalarH2_injective W σ aw Q hQ
  calc
    _ = j s - j r := j.hom.map_sub s r
    _ = P (H2π B f') - P (H2π B f) := congrArg₂ (· - ·) hs₀ hr₀
    _ = P (H2π B f' - H2π B f) := (P.hom.map_sub (H2π B f') (H2π B f)).symm
    _ = P (i x) := congrArg P hx
    _ = _ := hM

theorem global_line_correction_scalar (a b : PointCocycle W (MonoidHom.id G)) :
    let B := twistUnitRep W (MonoidHom.id G) a
    let Spec (t : G → G → Lˣ) (f : cocycles₂ B) :=
      ∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
        Units.map (algebraMap L (W.baseChange L).FunctionField).toMonoidHom (t g h))
    ∀ (f f' : cocycles₂ B) (t t' : G → G → Lˣ), Spec t f → Spec t' f' →
      ∃ x : H2 A, H2π B f' - H2π B f =
        ((groupCohomology.functor ℤ G 2).map (scalarCoefficient W (MonoidHom.id G) a)) x := by
  intro B Spec f f' t t' hf hf'
  obtain ⟨c,hc⟩ := corrected_line_difference W (MonoidHom.id G) a b f f' t t' hf hf'
  let i := scalarCoefficient W (MonoidHom.id G) a
  have he : mapCocycles₂ (MonoidHom.id G) i c = f' - f :=
    cocycles₂_ext hc
  refine ⟨H2π A c,?_⟩
  calc
    _ = H2π B (f'-f) := (by rw [map_sub])
    _ = H2π B (mapCocycles₂ (MonoidHom.id G) i c) := congrArg (fun (d : cocycles₂ B) => H2π B d) he.symm
    _ = _ := (H2π_comp_map_apply (MonoidHom.id G) i c).symm

end DifferenceAt

#print axioms native_residual_sub
#print axioms global_line_correction_scalar

end CasselsTateNativeScalarSubtractionScratch
