module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
/-!
# Simultaneous refinement over a general finite morphism

On an affine pointed neighborhood of an arbitrary base scheme, apply the affine
descent result to the base-changed finite map. Its descended stage is an étale
neighborhood of the original base point, and every specified upstairs point is
prolonged over the same stage. In particular the set of actual geometric lifts is
finite, without a separability condition on the finite map.
-/

@[expose] public section
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteAffineNeighborhoods TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
noncomputable section
universe u
set_option maxHeartbeats 50000
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImageNeighborhoods
variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (f : Y ⟶ X) [IsFinite f]

section Refine
variable {V : X.Etale} [IsAffine V.left] (v : (Φ s).fiber.obj V)
attribute [local instance] localFinite localSourceAffine
local instance affineForgetV : IsAffine ((Etale.forget X).obj V).left := ‹IsAffine V.left›

theorem prolongPointed (W : Y.Etale) [IsAffine W.left] (a : W ⟶ (etaleBase f).obj V)
    (w : ∀ z : Lift s f, (Φ z.left).fiber.obj W)
    (ha : ∀ z, (Φ z.left).fiber.map a (w z) = baseLift s f v z) :
    ∃ (U : X.Etale) (h : U ⟶ V) (u : (Φ s).fiber.obj U)
      (g : (etaleBase f).obj U ⟶ W),
      (Φ s).fiber.map h u = v ∧
      g ≫ a = (etaleBase f).map h ∧
      ∀ z, (Φ z.left).fiber.map g (baseLift s f u z) = w z := by
  let f₀ := localF (V:=V) f
  letI : IsAffine (pullback V.hom f) := localSourceAffine (V:=V) f
  letI : IsFinite f₀ := localFinite (V:=V) f
  letI hEtale : Etale a.left := inferInstance
  let w₀ (z₀ : Lift v.left f₀) : Spec (.of Ω) ⟶ W.left :=
    (w (globallyLift s f v z₀)).left
  have hw₀ (z₀ : Lift v.left f₀) : w₀ z₀ ≫ a.left = z₀.left := by
    have hz := congrArg (fun t => t.left) (ha (globallyLift s f v z₀))
    have hzz := congrArg (fun t => t.left) (locallyLift_globallyLift s f v z₀)
    exact hz.trans hzz
  obtain ⟨P,m,hm,he⟩ :=
    @affineNeighborhoodDescentRaw V.left (pullback V.hom f) Ω inferInstance inferInstance inferInstance
      v.left f₀ (show IsAffine V.left from inferInstance) (localSourceAffine (V:=V) f)
      (localFinite (V:=V) f) W.left (show IsAffine W.left from inferInstance) a.left hEtale w₀ hw₀
  let U := refinedBase s v P
  let h := refinedArrow s v P
  let u := refinedPoint s v P
  let E := refinedPullbackIso s f v P
  have hEa : m ≫ a.left = E.hom ≫ ((etaleBase f).map h).left :=
    hm.trans (refinedPullbackIso_map s f v P).symm
  have hab : a.left ≫ pullback.snd V.hom f = W.hom := MorphismProperty.Over.w a
  have hY : (E.inv ≫ m) ≫ W.hom = pullback.snd U.hom f := by
    have h₁ := Category.assoc E.inv m W.hom
    have h₂ := congrArg (fun t => E.inv ≫ m ≫ t) hab.symm
    have h₃ := congrArg (fun t => E.inv ≫ t)
      ((Category.assoc m a.left (pullback.snd V.hom f)).symm.trans
        (congrArg (fun t => t ≫ pullback.snd V.hom f) hm))
    have h₄ := congrArg (fun t => E.inv ≫ t) (refinedPullbackIso_snd s f v P).symm
    have h₅ := Iso.inv_hom_id_assoc E (pullback.snd U.hom f)
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  let g : (etaleBase f).obj U ⟶ W := MorphismProperty.Over.homMk (E.inv ≫ m) hY
  refine ⟨U,h,u,g,refinedPoint_map s v P,?_,?_⟩
  · apply MorphismProperty.Over.Hom.ext
    change (E.inv ≫ m) ≫ a.left = ((etaleBase f).map h).left
    exact (Category.assoc E.inv m a.left).trans
      ((congrArg (fun t => E.inv ≫ t) hEa).trans (Iso.inv_hom_id_assoc E _))
  · intro z
    let z₀ := locallyLift s f v z
    let α := Spec.map (localLimitPoint s f v z)
    let β := Spec.map (stageMapToLimit v.left f₀ P)
    have hp : α ≫ β ≫ E.hom = (baseLift s f u z).left :=
      refinedPointToStage s f v P z
    apply Over.OverMorphism.ext
    change (baseLift s f u z).left ≫ (E.inv ≫ m) = (w z).left
    have h₁ := congrArg (fun t => t ≫ E.inv ≫ m) hp.symm
    have h₂ := (Category.assoc α (β ≫ E.hom) (E.inv ≫ m)).trans
      (congrArg (fun t => α ≫ t) (Category.assoc β E.hom (E.inv ≫ m)))
    have h₃ := congrArg (fun t => α ≫ β ≫ t) (Iso.hom_inv_id_assoc E m)
    have h₄ : α ≫ β ≫ m = w₀ z₀ := he z₀
    let k : Lift s f → (Spec (.of Ω) ⟶ W.left) := fun t => (w t).left
    have h₅ : w₀ z₀ = (w z).left := by
      change k (globallyLift s f v z₀) = k z
      exact congrArg k (globallyLift_locallyLift s f v z)
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
end Refine

theorem finiteGlobalLifts : Finite (Lift s f) := by
  let T : pointed s := (Φ s).fiber.elementsMk (terminalEtale X) (terminalPoint s)
  obtain ⟨P,-⟩ := affineInclusion_exists s T
  let V := stageScheme s (op P)
  letI : IsAffine V.left := stageAffine s (op P)
  let v := P.val
  letI : IsAffine ((Etale.forget X).obj V).left := ‹IsAffine V.left›
  let f₀ := localF (V:=V) f
  letI : IsFinite f₀ := localFinite (V:=V) f
  letI : IsAffine (pullback V.hom f) := localSourceAffine (V:=V) f
  letI : Finite (Lift v.left f₀) :=
    @finiteAffineLifts V.left Ω inferInstance inferInstance v.left (pullback V.hom f)
      f₀ (show IsAffine V.left from inferInstance) (localSourceAffine (V:=V) f)
      (localFinite (V:=V) f) inferInstance
  exact Finite.of_surjective (globallyLift s f v) (fun z => ⟨locallyLift s f v z,globallyLift_locallyLift s f v z⟩)
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImageNeighborhoods
