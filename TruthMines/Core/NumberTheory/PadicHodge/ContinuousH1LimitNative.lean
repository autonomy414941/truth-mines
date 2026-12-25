module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousH1LimitExact

/-!
# Native continuous cohomology commutes with inverse limits in degree one

For a sequential system of finite discrete modules with surjective
transition maps, the canonical map induced by the coordinate
projections is an isomorphism in native continuous cohomology.
For profinite groups the classical inverse-limit statement in degree one is
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, Corollary 2.7.6
(from Theorem 2.7.5). Here the direct cocycle proof handles the stated
continuous-action and surjective-transition hypotheses without requiring
that the acting topological group itself be profinite.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Equivalence

variable {k : Type} [CommRing k]
variable {M N : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
  [∀ n, AddCommGroup (N n)] [∀ n, Module k (N n)]
variable {q : ∀ n, M (n+1) →ₗ[k] M n} {r : ∀ n, N (n+1) →ₗ[k] N n}

/-- A compatible family of linear equivalences induces an equivalence on inverse limits. -/
def compatibleSequenceEquiv (e : ∀ n, M n ≃ₗ[k] N n)
    (he : ∀ n (a : M (n+1)), e n (q n a) = r n (e (n+1) a)) :
    compatibleSequences M q ≃ₗ[k] compatibleSequences N r where
  toFun x := ⟨fun n => e n (x.val n), fun n => by rw [← he, x.prop n]⟩
  invFun x := ⟨fun n => (e n).symm (x.val n), fun n => by
    apply (e n).injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, x.prop n]⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    exact (e n).symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    funext n
    exact (e n).apply_symm_apply _
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add (e n) _ _
  map_smul' a x := by
    apply Subtype.ext
    funext n
    exact map_smul (e n) _ _

@[simp] theorem compatibleSequenceEquiv_apply (e : ∀ n, M n ≃ₗ[k] N n)
    (he : ∀ n (a : M (n+1)), e n (q n a) = r n (e (n+1) a))
    (x : compatibleSequences M q) (n : ℕ) :
    (compatibleSequenceEquiv e he x).val n = e n (x.val n) := rfl

@[simp] theorem compatibleSequenceEquiv_symm_apply (e : ∀ n, M n ≃ₗ[k] N n)
    (he : ∀ n (a : M (n+1)), e n (q n a) = r n (e (n+1) a))
    (x : compatibleSequences N r) (n : ℕ) :
    ((compatibleSequenceEquiv e he).symm x).val n = (e n).symm (x.val n) := rfl

end Equivalence

section Native

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : ℕ → Rep k G) (q : ∀ n, A (n+1) ⟶ A n)

/-- The inverse limit of the native continuous H¹ modules. -/
abbrev nativeStageLimit :=
  compatibleSequences (fun n => (nativeH1 (A n) : Type))
    (fun n => (nativeCoeffMap (q n)).hom.toLinearMap)

variable (horbit : ∀ n (a : A n), IsLocallyConstant (fun g : G => (A n).ρ g a))

/-- The stage comparisons assemble to a comparison on inverse limits. -/
def nativeStageClassComparison : nativeStageLimit A q ≃ₗ[k] stageClassLimit A q :=
  compatibleSequenceEquiv
    (fun n => topologicalH1Comparison (discreteStage A n)
      (discreteTopRep_action_continuous _ (horbit n)))
    (fun n x => topologicalH1Comparison_natural (ContinuousMonoidHom.id G) (stageHom A q n)
      (discreteTopRep_action_continuous _ (horbit (n+1)))
      (discreteTopRep_action_continuous _ (horbit n)) x)

/-- The general native continuous degree-one inverse-limit comparison. -/
def nativeH1LimitEquiv [∀ n, Finite (A n)]
    (hq : ∀ n, Function.Surjective (q n).hom) :
    continuousCohomology 1 (limitTopRep A q) ≃ₗ[k] nativeStageLimit A q :=
  (topologicalH1Comparison _ (limitTopRep_action_continuous A q horbit)).trans
    ((LinearEquiv.ofBijective (limitClassMap A q)
      ⟨limitClassMap_injective A q, limitClassMap_surjective A q horbit hq⟩).trans
      (nativeStageClassComparison A q horbit).symm)

/-- The inverse-limit equivalence is exactly the map on native continuous
cohomology induced by projection to each stage. -/
theorem nativeH1LimitEquiv_apply [∀ n, Finite (A n)]
    (hq : ∀ n, Function.Surjective (q n).hom)
    (x : continuousCohomology 1 (limitTopRep A q)) (n : ℕ) :
    (nativeH1LimitEquiv A q horbit hq x).val n =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.id G) (limitTopProjection A q n) 1 x := by
  apply (topologicalH1Comparison (discreteStage A n)
    (discreteTopRep_action_continuous _ (horbit n))).injective
  rw [topologicalH1Comparison_natural (ContinuousMonoidHom.id G) (limitTopProjection A q n)
    (limitTopRep_action_continuous A q horbit)]
  change (nativeStageClassComparison A q horbit (nativeH1LimitEquiv A q horbit hq x)).val n = _
  rw [show nativeStageClassComparison A q horbit (nativeH1LimitEquiv A q horbit hq x) =
       limitClassMap A q (topologicalH1Comparison _ (limitTopRep_action_continuous A q horbit) x)
       from by simp [nativeH1LimitEquiv]]
  exact limitClassMap_apply A q _ n

end Native

end TruthMines.Core.NumberTheory.PadicHodge
