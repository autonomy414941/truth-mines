module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Lifting cochains through discrete coefficient quotients

For a surjective equivariant map onto a discrete coefficient module,
every continuous function in the native iterated resolution admits
a continuous lift. To lift an invariant homogeneous cochain, evaluate
at the identity in its outer coinduced variable, lift the remaining
function, and reconstruct the actual equivariant orbit map. The
needed joint continuity is proved on every resolution term.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory TopRep ContRepresentation ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section UniverseGeneral

universe u v w
variable {k : Type u} {G : Type v} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The joint action on every term of the genuine iterated resolution
is continuous if the coefficient action is jointly continuous. -/
theorem resolutionJointAction_continuous (X : TopRep.{max v w} k G)
    (hX : Continuous (fun z : G × X => X.ρ z.1 z.2)) (n : ℕ) :
    Continuous (fun z : G × resolutionX X n => (resolutionX X n).ρ z.1 z.2) := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    change Continuous (fun z : G × C(G, resolutionX X n) =>
      (resolutionX X n).ρ.coind₁ z.1 z.2)
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (G × C(G, resolutionX X n)) × G =>
      (resolutionX X n).ρ z.1.1 (z.1.2 (z.1.1⁻¹ * z.2)))
    have h1 : Continuous (fun z : (G × C(G, resolutionX X n)) × G => z.1.1) :=
      continuous_fst.comp continuous_fst
    have hf : Continuous (fun z : (G × C(G, resolutionX X n)) × G => z.1.2) :=
      continuous_snd.comp continuous_fst
    exact ih.comp (h1.prodMk (continuous_eval.comp (hf.prodMk (h1.inv.mul continuous_snd))))

end UniverseGeneral

variable {k G : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

variable {X Y : TopRep k G} (f : X ⟶ Y)

omit [LocallyCompactSpace G] in
/-- The native same-group resolution map acts by postcomposition. -/
@[simp] theorem sameGroupResolutionMap_succ_apply (n : ℕ)
    (u : resolutionX X (n+1)) (g : G) :
    (resolutionMap (ContinuousMonoidHom.id G) f (n+1)).hom u g =
      (resolutionMap (ContinuousMonoidHom.id G) f n).hom (u g) := rfl

/-- Surjective maps with discrete target lift any continuous family
in any term of the actual resolution. -/
theorem resolutionMap_lift_family [DiscreteTopology (Y : Type)]
    (hf : Function.Surjective f.hom) (n : ℕ) (D : Type) [TopologicalSpace D]
    (u : D → resolutionX Y n) (hu : Continuous u) :
    ∃ v : D → resolutionX X n, Continuous v ∧ ∀ d,
      (resolutionMap (ContinuousMonoidHom.id G) f n).hom (v d) = u d := by
  induction n generalizing D with
  | zero =>
      let s : Y → X := fun y => Classical.choose (hf y)
      exact ⟨s ∘ u, (continuous_of_discreteTopology (f := s)).comp hu,
        fun d => Classical.choose_spec (hf (u d))⟩
  | succ n ih =>
      let F : D × G → resolutionX Y n := fun z => u z.1 z.2
      have hF : Continuous F := continuous_eval.comp
        ((hu.comp continuous_fst).prodMk continuous_snd)
      obtain ⟨v,hv,he⟩ := ih (D × G) F hF
      let cv : C(D,C(G,resolutionX X n)) := (⟨v,hv⟩ : C(D × G,resolutionX X n)).curry
      refine ⟨cv,cv.continuous,fun d => ?_⟩
      apply ContinuousMap.ext
      intro g
      exact he (d,g)

/-- A surjective coefficient map onto a discrete module induces a
surjection on every native invariant homogeneous cochain module. -/
theorem cochainsMap_surjective_of_discrete [DiscreteTopology (Y : Type)]
    (hf : Function.Surjective f.hom)
    (hX : Continuous (fun z : G × X => X.ρ z.1 z.2)) (n : ℕ) :
    Function.Surjective ((cochainsMap (ContinuousMonoidHom.id G) f).f n) := by
  intro y
  obtain ⟨v,_,hv⟩ := resolutionMap_lift_family f hf n Unit
    (fun _ => y.val 1) continuous_const
  let x0 := v ()
  have hx0 : (resolutionMap (ContinuousMonoidHom.id G) f n).hom x0 = y.val 1 := hv ()
  let x : resolutionX X (n+1) :=
    ⟨fun g => (resolutionX X n).ρ g x0,
      (resolutionJointAction_continuous X hX n).comp
        (continuous_id.prodMk continuous_const)⟩
  refine ⟨⟨x,?_⟩,?_⟩
  · intro g
    apply ContinuousMap.ext
    intro h
    change (resolutionX X n).ρ g ((resolutionX X n).ρ (g⁻¹*h) x0) =
      (resolutionX X n).ρ h x0
    change (((resolutionX X n).ρ g) * ((resolutionX X n).ρ (g⁻¹*h))) x0 = _
    rw [← map_mul, mul_inv_cancel_left]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    change (resolutionMap (ContinuousMonoidHom.id G) f n).hom ((resolutionX X n).ρ g x0) =
      y.val g
    have hmap := (resolutionMap (ContinuousMonoidHom.id G) f n).hom.isIntertwining g x0
    have hy := congrArg (fun z : resolutionX Y (n+1) => z g) (y.prop g)
    change (resolutionX Y n).ρ g (y.val (g⁻¹*g)) = y.val g at hy
    rw [inv_mul_cancel] at hy
    exact hmap.trans ((congrArg (fun z : resolutionX Y n => (resolutionX Y n).ρ g z) hx0).trans hy)

end TruthMines.Core.NumberTheory.PadicHodge
