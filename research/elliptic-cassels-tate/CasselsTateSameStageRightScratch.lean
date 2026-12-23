import CasselsTateSameStagePairingScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateSameStageRightScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateRightAdditivityScratch CasselsTateSameStagePairingScratch
open CasselsRelativeLocalCharacterScratch CasselsTateNativeResidualFamilyScratch
open CasselsGlobalBrauerReciprocityScratch
open CasselsTateNativeScalarSubtractionScratch CasselsTateActualScalarChoicesScratch
open CasselsRationalCircleTorsionScratch CasselsGeometricLocalResidualScratch

open scoped Classical BigOperators
attribute [local instance] qbAlg

section Algebra

variable {K L T : Type} [Field K] [Field L] [Field T]
variable [NumberField K] [NumberField L]
variable [Algebra K L] [IsGalois K L] [Algebra K T] [IsGalois K T] [IsAlgClosed T] [CharZero T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(L/K)

theorem rightAddition_scalarDifference (ν : L →ₐ[K] T)
    (a b c : PointCocycle W (MonoidHom.id G))
    (f f₀ f₁ : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t t₀ t₁ : G → G → Lˣ)
    (hf : IsCorrectedLine W a (addPointCocycle W (MonoidHom.id G) b c) f t)
    (hf₀ : IsCorrectedLine W a b f₀ t₀) (hf₁ : IsCorrectedLine W a c f₁ t₁) :
    ∃ x : relativeH2 K L, IsGlobalScalarDifference W a (f₀ + f₁) f x := by
  obtain ⟨x,hx⟩ := rightAddition_global_scalar W ν a b c f f₀ f₁ t t₀ t₁ hf hf₀ hf₁
  let B := twistUnitRep W (MonoidHom.id G) a
  let P := H2π B
  have hh : P (f - (f₀ + f₁)) = P f - P (f₀ + f₁) := P.hom.map_sub _ _
  exact ⟨x,hh.symm.trans hx.symm⟩

end Algebra

section Evaluation

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (j : K ≤ L) [(GKrel K L).Normal] (lift : ArchLift j)

private theorem nativeValues_sum (r₀ r₁ : NativeScalarFamily j lift)
    (h₀ : (Function.support (nativeValues j lift r₀)).Finite)
    (h₁ : (Function.support (nativeValues j lift r₁)).Finite) :
    lineSum j lift (fun v => r₀ v + r₁ v) = lineSum j lift r₀ + lineSum j lift r₁ := by
  have hb : nativeValues j lift (fun v => r₀ v + r₁ v) =
      nativeValues j lift r₀ + nativeValues j lift r₁ :=
    funext fun v => (normalizeNative j lift v).map_add (r₀ v) (r₁ v)
  unfold lineSum
  rw [hb]
  exact finsum_add_distrib h₀ h₁

set_option maxHeartbeats 360000 in
private theorem sumFromScalarDiff (r r₀ r₁ : NativeScalarFamily j lift)
    (x : letI := incAlg j; relativeH2 K L) :
    letI := incAlg j
    letI := galoisRel j
    ∀ (a : PointCocycle W (MonoidHom.id Gal(L/K)))
      (f f₀ f₁ : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(L/K)) a)),
      IsGlobalScalarDifference W a (f₀+f₁) f x →
      (∀ w : Place L, hasLocalTwistedPoint W a w) →
      IsResidualFamily j lift W a f r →
      IsResidualFamily j lift W a f₀ r₀ → IsResidualFamily j lift W a f₁ r₁ →
      lineSum j lift r = lineSum j lift r₀ + lineSum j lift r₁ := by
  letI := incAlg j
  letI := galoisRel j
  intro a f f₀ f₁ hx ha hr hr₀ hr₁
  let s : NativeScalarFamily j lift := fun v => r₀ v + r₁ v
  have hs : IsResidualFamily j lift W a (f₀+f₁) s :=
    fun v => native_residual_add W a f₀ f₁ (nativeUpperPlace j lift v)
      (r₀ v) (r₁ v) (hr₀ v) (hr₁ v)
  have hfin₀ := actual_residual_normalization_finite_support j lift W r₀ a f₀ hr₀
  have hfin₁ := actual_residual_normalization_finite_support j lift W r₁ a f₁ hr₁
  have hSum := actual_residual_sum_unchanged_by_scalar j lift W s r x a (f₀+f₁) f hx ha hs hr
  exact hSum.trans (nativeValues_sum j lift r₀ r₁ hfin₀ hfin₁)

set_option maxHeartbeats 320000 in
/-- Right additivity for genuine line evaluations on the same finite
stage. The global scalar discrepancy has zero all-place sum. -/
theorem corrected_right_lineSum_add (r r₀ r₁ : NativeScalarFamily j lift) :
    letI := incAlg j
    letI := galoisRel j
    let G := Gal(L/K)
    ∀ (a b c : PointCocycle W (MonoidHom.id G)),
      (∀ w : Place L, hasLocalTwistedPoint W a w) →
      ∀ (f f₀ f₁ : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t t₀ t₁ : G → G → Lˣ),
        IsCorrectedLine W a (addPointCocycle W (MonoidHom.id G) b c) f t →
        IsCorrectedLine W a b f₀ t₀ → IsCorrectedLine W a c f₁ t₁ →
        IsResidualFamily j lift W a f r →
        IsResidualFamily j lift W a f₀ r₀ → IsResidualFamily j lift W a f₁ r₁ →
        lineSum j lift r = lineSum j lift r₀ + lineSum j lift r₁ := by
  letI := incAlg j
  letI := galoisRel j
  letI := tower_qb j
  letI : IsGalois K qbar := IsGalois.tower_top_of_isGalois ℚ _ _
  intro G a b c ha f f₀ f₁ t t₀ t₁ hf hf₀ hf₁ hr hr₀ hr₁
  let ν := IsScalarTower.toAlgHom K L qbar
  obtain ⟨x,hx⟩ := rightAddition_scalarDifference W ν a b c f f₀ f₁ t t₀ t₁ hf hf₀ hf₁
  exact sumFromScalarDiff W j lift r r₀ r₁ x a f f₀ f₁ hx ha hr hr₀ hr₁

#print axioms rightAddition_scalarDifference
#print axioms corrected_right_lineSum_add

end Evaluation

end CasselsTateSameStageRightScratch
