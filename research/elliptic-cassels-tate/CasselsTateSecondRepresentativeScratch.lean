import CasselsTateSameStageRightScratch
import CasselsTateGaugeTranslationScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateSecondRepresentativeScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateRightAdditivityScratch CasselsTateSameStagePairingScratch CasselsTateSameStageRightScratch
open CasselsRelativeLocalCharacterScratch CasselsTateNativeResidualFamilyScratch
open CasselsTateNativeScalarSubtractionScratch CasselsTateActualScalarChoicesScratch
open CasselsGlobalBrauerReciprocityScratch CasselsTateCoboundaryScalarScratch
open CasselsTateGaugeTranslationScratch CasselsGeometricLocalResidualScratch
open CasselsWeierstrassTwistScratch (pointCoeff)

open scoped Classical BigOperators
attribute [local instance] completionAlg qbAlg

section Algebra

variable {K F G : Type} [Field K] [Field F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (σ : G →* Gal(F/K))
local notation "E" => Affine.Point (W.baseChange F)

def zeroPointCocycle : PointCocycle W σ :=
  ⟨fun _ => 0, fun _ _ => by rw [map_zero,zero_add]⟩

def pointCoboundary (Q : E) : PointCocycle W σ :=
  translatedCocycle W σ (zeroPointCocycle W σ) Q

theorem pointCoboundary_fixed (Q : E) (g : G) :
    (pointCoboundary W σ Q).toFun g + pointCoeff W (σ g) Q = Q := by
  change (0 + Q - pointCoeff W (σ g) Q) + pointCoeff W (σ g) Q = Q
  abel

theorem add_pointCoboundary (b : PointCocycle W σ) (Q : E) :
    addPointCocycle W σ b (pointCoboundary W σ Q) = translatedCocycle W σ b Q := by
  have h (g : G) : b.toFun g + (0 + Q - pointCoeff W (σ g) Q) =
      b.toFun g + Q - pointCoeff W (σ g) Q := by abel
  cases b
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext h

end Algebra

section Scalar

variable {K L T : Type} [Field K] [Field L] [Field T]
variable [Algebra K L] [IsGalois K L] [Algebra K T] [IsGalois K T] [IsAlgClosed T] [CharZero L] [CharZero T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(L/K)

private theorem globalDifferenceOfTrivialRight (ν : L →ₐ[K] T)
    (a b : PointCocycle W (MonoidHom.id G)) (Q : (W.baseChange L).Point)
    (hQ : ∀ g, b.toFun g + pointCoeff W g Q = Q)
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Lˣ)
    (hf : IsCorrectedLine W a b f t) :
    ∃ x : relativeH2 K L, IsGlobalScalarDifference W a 0 f x := by
  obtain ⟨x,hx⟩ := second_coboundary_global_scalar W ν a b Q hQ f t hf
  let B := twistUnitRep W (MonoidHom.id G) a
  let P := H2π B
  have e : P f - P 0 = P f := by rw [map_zero,sub_zero]
  exact ⟨x,e.trans hx.symm⟩

end Scalar

section Evaluation

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (j : K ≤ L) [(GKrel K L).Normal] (lift : ArchLift j)
local instance (priority := 2000) evaluationDecEq : DecidableEq L := Classical.decEq L

set_option maxHeartbeats 280000 in
/-- If the second point cocycle has a global point on the actual
twist, its full local sum is zero at this finite stage. -/
theorem corrected_second_coboundary_zero (r : NativeScalarFamily j lift) :
    letI := incAlg j
    letI := galoisRel j
    let G := Gal(L/K)
    ∀ (a b : PointCocycle W (MonoidHom.id G)) (Q : (W.baseChange L).Point),
      (∀ w : Place L, hasLocalTwistedPoint W a w) →
      (∀ g, b.toFun g + pointCoeff W g Q = Q) →
      ∀ (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Lˣ),
        IsCorrectedLine W a b f t → IsResidualFamily j lift W a f r →
        lineSum j lift r = 0 := by
  letI := incAlg j
  letI := galoisRel j
  letI := tower_qb j
  letI : IsGalois K qbar := IsGalois.tower_top_of_isGalois ℚ _ _
  intro G a b Q ha hQ f t hf hr
  let ν := IsScalarTower.toAlgHom K L qbar
  let z : cocycles₂ (twistUnitRep W (MonoidHom.id G) a) := 0
  obtain ⟨x,hx⟩ := globalDifferenceOfTrivialRight W ν a b Q hQ f t hf
  let s : NativeScalarFamily j lift := fun _ => 0
  have Hz : H2π _ z = 0 := map_zero _
  have hs : IsResidualFamily j lift W a z s :=
    fun v => zero_residual_of_zero_class W a z (nativeUpperPlace j lift v) Hz
  have h := actual_residual_sum_unchanged_by_scalar j lift W s r x a z f hx ha hs hr
  exact h.trans (zero_lineSum j lift)

#print axioms corrected_second_coboundary_zero

end Evaluation

end CasselsTateSecondRepresentativeScratch
