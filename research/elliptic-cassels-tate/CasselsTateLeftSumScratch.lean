import CasselsNativeLeftGlueScratch
import CasselsTateLeftNativeDifferenceScratch
import CasselsTateActualScalarChoicesScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateLeftSumScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateNativeResidualFamilyScratch CasselsTateNativeScalarSubtractionScratch
open CasselsTateActualScalarChoicesScratch CasselsTateSameStagePairingScratch
open CasselsTateRightAdditivityScratch CasselsTateLeftGlobalClassScratch
open CasselsTateLeftNativeDifferenceScratch CasselsRationalCircleTorsionScratch CasselsNativeLeftDataScratch
open CasselsGeometricLocalResidualScratch CasselsTateLeftLocalResidualScratch
open CasselsActualCompletionLineClassScratch CasselsNativeLineScalarNaturalityScratch
open CasselsCompletionScalarInflationScratch CasselsLocalScalarFiniteDescentScratch
open CasselsRelativeLocalCharacterScratch CasselsGlobalBrauerReciprocityScratch
open scoped Classical BigOperators
attribute [local instance] completionAlg qbAlg

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (j : K ≤ L) [(GKrel K L).Normal] (lift : ArchLift j)

private theorem sum_of_scalarDifference
    (r r₀ r₁ : NativeScalarFamily j lift) (s₀ : (Function.support (nativeValues j lift r₀)).Finite)
    (s₁ : (Function.support (nativeValues j lift r₁)).Finite)
    (x : letI := incAlg j; relativeH2 K L)
    (h : ∀ v, r v - (r₀ v + r₁ v) = nativeScalarRestriction j lift v x) :
    lineSum j lift r = lineSum j lift r₀ + lineSum j lift r₁ := by
  let a := nativeValues j lift r₀
  let b := nativeValues j lift r₁
  let c := scalarInvariantFamily j lift x
  have hs : nativeValues j lift r = (a+b)+c := by
    funext v
    let N := normalizeNative j lift v
    have hr : r v = (r₀ v + r₁ v) + nativeScalarRestriction j lift v x :=
      (sub_eq_iff_eq_add.mp (h v)).trans (add_comm _ _)
    have hc : N (nativeScalarRestriction j lift v x) = c v :=
      native_normalize_scalar_restriction j lift v x
    change N (r v) = (N (r₀ v)+N (r₁ v))+c v
    rw [hr,map_add,map_add,hc]
  have hab : (Function.support (a+b)).Finite := by
    refine (s₀.union s₁).subset ?_
    intro v hv
    by_contra hn
    have h₀ : a v = 0 := by
      by_contra hh
      exact hn (Or.inl hh)
    have h₁ : b v = 0 := by
      by_contra hh
      exact hn (Or.inr hh)
    change a v+b v ≠ 0 at hv
    rw [h₀,h₁,zero_add] at hv
    exact hv rfl
  calc
    lineSum j lift r = ∑ᶠ v : Place K, ((a+b) v + c v) :=
      congrArg (fun f : Place K → rationalModIntegers => ∑ᶠ v, f v) hs
    _ = (∑ᶠ v : Place K, (a+b) v) + (∑ᶠ v : Place K, c v) :=
      finsum_add_distrib hab (scalarInvariantFamily_finite_support j lift x)
    _ = (lineSum j lift r₀ + lineSum j lift r₁) + 0 :=
      congrArg₂ (·+·) (finsum_add_distrib s₀ s₁) (scalarInvariantFamily_sum_zero j lift x)
    _ = _ := add_zero _

set_option diagnostics true in
set_option maxHeartbeats 415000 in
/-- Left additivity on a true finite Galois stage, retaining the
full local normalization in both arguments. -/
theorem corrected_left_lineSum_add (r r₀ r₁ : NativeScalarFamily j lift) :
    letI := incAlg j
    letI := galoisRel j
    let G := Gal(L/K)
    ∀ (a b c : PointCocycle W (MonoidHom.id G)),
      (∀ w : Place L, hasLocalTwistedPoint W a w) →
      (∀ w : Place L, hasLocalTwistedPoint W c w) →
      ∀ (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) (addPointCocycle W (MonoidHom.id G) a c)))
        (f₀ : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
        (f₁ : cocycles₂ (twistUnitRep W (MonoidHom.id G) c))
        (t t₀ t₁ : G → G → Lˣ),
        IsCorrectedLine W (addPointCocycle W (MonoidHom.id G) a c) b f t →
        IsCorrectedLine W a b f₀ t₀ → IsCorrectedLine W c b f₁ t₁ →
        IsResidualFamily j lift W (addPointCocycle W (MonoidHom.id G) a c) f r →
        IsResidualFamily j lift W a f₀ r₀ → IsResidualFamily j lift W c f₁ r₁ →
        lineSum j lift r = lineSum j lift r₀ + lineSum j lift r₁ := by
  letI := incAlg j
  letI := galoisRel j
  intro G a b c ha hc f f₀ f₁ t t₀ t₁ hf hf₀ hf₁ hr hr₀ hr₁
  obtain ⟨x,hx⟩ := leftAddition_global_H2 W (MonoidHom.id G) a b c f f₀ f₁ t t₀ t₁ hf hf₀ hf₁
  have hh (v : Place K) :
      r v - (r₀ v + r₁ v) = nativeScalarRestriction j lift v x := by
    let w := nativeUpperPlace j lift v
    let packet : NativeLeftData (K := K) (F := L) W w a c :=
      ⟨addPointCocycle W (MonoidHom.id G) a c,rfl,f,f₀,f₁,x,r v,r₀ v,r₁ v,
        hr v,hr₀ v,hr₁ v,hx⟩
    exact CasselsNativeLeftGlueScratch.native_left_residual_difference (K := K) (F := L) W w a c (ha w) (hc w) packet
  exact sum_of_scalarDifference j lift r r₀ r₁
    (actual_residual_normalization_finite_support j lift W r₀ a f₀ hr₀)
    (actual_residual_normalization_finite_support j lift W r₁ c f₁ hr₁) x hh

#print axioms corrected_left_lineSum_add

end CasselsTateLeftSumScratch
