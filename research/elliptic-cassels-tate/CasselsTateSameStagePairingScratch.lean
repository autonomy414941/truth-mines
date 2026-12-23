import CasselsTateActualScalarChoicesScratch
import CasselsTateDiagonalResidueScratch
import CasselsTateRightAdditivityScratch
import CasselsTateCoboundaryScalarScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateSameStagePairingScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTwistedLineCochainScratch CasselsGeometricLocalResidualScratch
open CasselsActualCompletionLineClassScratch CasselsCompletionScalarInflationScratch
open CasselsGlobalBrauerReciprocityScratch CasselsTateNativeResidualFamilyScratch
open CasselsTateNativeScalarSubtractionScratch CasselsTateActualScalarChoicesScratch
open CasselsTateDiagonalLineScratch CasselsTateRightAdditivityScratch
open CasselsTateCoboundaryScalarScratch CasselsRelativeLocalCharacterScratch

set_option linter.style.haveILetI false
open scoped Classical WeierstrassCurve.Affine BigOperators

attribute [local instance] completionAlg qbAlg

section FixedStage

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(L/K)

def IsCorrectedLine (a b : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Lˣ) : Prop :=
  ∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
    Units.map (algebraMap L (W.baseChange L).FunctionField).toMonoidHom (t g h))

theorem native_residual_add (a : PointCocycle W (MonoidHom.id G))
    (f₀ f₁ : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (w : Place L)
    (r₀ r₁ : placeScalarSource (K := K) (w := w))
    (h₀ : IsResidualAt W a f₀ w r₀) (h₁ : IsResidualAt W a f₁ w r₁) :
    IsResidualAt W a (f₀+f₁) w (r₀+r₁) := by
  let D := stabilizer G w
  let aw := localCocycle W a w
  let σ := completionAutHom (K := K) w
  let A := placeScalarSource (K := K) (w := w)
  let B := twistUnitRep W (MonoidHom.id G) a
  let C := twistUnitRep W σ aw
  let j : A ⟶ H2 C := (groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ aw)
  let k := completionLineCoeff W w a
  let P := groupCohomology.map D.subtype k 2
  have hs₀ : j r₀ = P (H2π B f₀) := h₀.trans (H2π_comp_map_apply D.subtype k f₀).symm
  have hs₁ : j r₁ = P (H2π B f₁) := h₁.trans (H2π_comp_map_apply D.subtype k f₁).symm
  change j (r₀+r₁) = H2π C (completionLineCocycle W w a (f₀+f₁))
  calc
    _ = j r₀ + j r₁ := j.hom.map_add r₀ r₁
    _ = P (H2π B f₀) + P (H2π B f₁) := congrArg₂ (· + ·) hs₀ hs₁
    _ = P (H2π B f₀ + H2π B f₁) := (P.hom.map_add (H2π B f₀) (H2π B f₁)).symm
    _ = P (H2π B (f₀+f₁)) := by simp only [map_add]
    _ = _ := H2π_comp_map_apply D.subtype k (f₀+f₁)

theorem zero_residual_of_zero_class (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (w : Place L)
    (hf : H2π _ f = 0) :
    IsResidualAt W a f w (0 : placeScalarSource (K := K) (w := w)) := by
  let D := stabilizer G w
  let aw := localCocycle W a w
  let σ := completionAutHom (K := K) w
  let A := placeScalarSource (K := K) (w := w)
  let C := twistUnitRep W σ aw
  let j : A ⟶ H2 C := (groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ aw)
  let k := completionLineCoeff W w a
  let P := groupCohomology.map D.subtype k 2
  change j 0 = H2π C (completionLineCocycle W w a f)
  calc
    _ = 0 := j.hom.map_zero
    _ = P (H2π _ f) := ((congrArg (fun x => P x) hf).trans P.hom.map_zero).symm
    _ = _ := H2π_comp_map_apply D.subtype k f

end FixedStage

section Evaluation

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (j : K ≤ L) [(GKrel K L).Normal] (lift : ArchLift j)

def lineSum (r : NativeScalarFamily j lift) : CasselsRationalCircleTorsionScratch.rationalModIntegers :=
  ∑ᶠ v : Place K, nativeValues j lift r v

/-- The sum at a fixed finite stage is independent of both the
choice of rational scalar correction and the local witnesses. -/
theorem corrected_line_sum_independent (r s : NativeScalarFamily j lift) :
    letI := incAlg j
    letI := galoisRel j
    let G := Gal(L/K)
    ∀ (a b : PointCocycle W (MonoidHom.id G)),
      (∀ w : Place L, hasLocalTwistedPoint W a w) →
      ∀ (f f' : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t t' : G → G → Lˣ),
        IsCorrectedLine W a b f t → IsCorrectedLine W a b f' t' →
        IsResidualFamily j lift W a f r → IsResidualFamily j lift W a f' s →
        lineSum j lift s = lineSum j lift r := by
  letI := incAlg j
  letI := galoisRel j
  intro G a b ha f f' t t' hf hf' hr hs
  obtain ⟨x,hx⟩ := global_line_correction_scalar W a b f f' t t' hf hf'
  exact actual_residual_sum_unchanged_by_scalar j lift W r s x a f f' hx ha hr hs

theorem zero_lineSum : lineSum j lift (fun _ => 0) = 0 := by
  have h : nativeValues j lift (fun _ => 0) = 0 := by
    funext v
    exact (normalizeNative j lift v).map_zero
  rw [lineSum,h]
  exact finsum_zero

/-- The sum for a diagonal pair on any stage admitting its local
points is zero for every actual scalar correction. -/
theorem corrected_diagonal_lineSum_zero (r : NativeScalarFamily j lift) :
    letI := incAlg j
    letI := galoisRel j
    let G := Gal(L/K)
    ∀ (a : PointCocycle W (MonoidHom.id G)),
      (∀ w : Place L, hasLocalTwistedPoint W a w) →
      ∀ (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Lˣ),
        IsCorrectedLine W a a f t → IsResidualFamily j lift W a f r →
        lineSum j lift r = 0 := by
  letI := incAlg j
  letI := galoisRel j
  letI := tower_qb j
  letI : IsGalois K qbar := IsGalois.tower_top_of_isGalois ℚ _ _
  intro G a ha f t hf hr
  let ν := IsScalarTower.toAlgHom K L qbar
  obtain ⟨u,f₀,hf₀,h₀⟩ := exists_diagonal_line_coboundary W ν a
  let s : NativeScalarFamily j lift := fun _ => 0
  have hs : IsResidualFamily j lift W a f₀ s :=
    fun v => zero_residual_of_zero_class W a f₀ (nativeUpperPlace j lift v) h₀
  exact (corrected_line_sum_independent W j lift s r a a ha f₀ f u t hf₀ hf hs hr).trans
    (zero_lineSum j lift)

#print axioms corrected_line_sum_independent
#print axioms corrected_diagonal_lineSum_zero

end Evaluation

end CasselsTateSameStagePairingScratch
