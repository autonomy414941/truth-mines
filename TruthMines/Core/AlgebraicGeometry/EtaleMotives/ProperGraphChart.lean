/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.JointAffineCoordinates

/-! # The chartwise monomorphism in Chow's graph construction
On the inverse image of an affine chart the corresponding projective
coordinates agree as scheme morphisms, not merely at closed points.
Jointly monic coordinates make the graph projection itself monic there.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u v
set_option backward.isDefEq.respectTransparency false

private theorem restricted_graph_coordinate
    {B X U P G T V : Scheme.{u}} [IsReduced G] (s : X ⟶ B) (t : P ⟶ B)
    (p : G ⟶ X) (q : G ⟶ P) (hpq : p ≫ s = q ≫ t) (i : U ⟶ X) [IsOpenImmersion i]
    (a : T ⟶ G) [IsDominant a] (e : T ⟶ U) (ha : a ≫ p = e ≫ i)
    (b : V ⟶ B) [IsSeparated b] (π : P ⟶ V) (hπ : π ≫ b = t)
    (c : U ⟶ V) (hc : c ≫ b = i ≫ s) (he : a ≫ q ≫ π = e ≫ c) :
    pullback.fst p i ≫ q ≫ π = pullback.snd p i ≫ c := by
  let h := pullback.lift a e ha
  have : IsDominant (h ≫ pullback.fst p i) := by simpa [h] using (inferInstance : IsDominant a)
  have : IsDominant h := IsDominant.of_comp_of_isOpenImmersion h (pullback.fst p i)
  have : IsReduced (pullback p i) := isReduced_of_isOpenImmersion (pullback.fst p i)
  refine ext_of_isDominant_of_isSeparated b ?_ h ?_
  · simp only [Category.assoc,hπ,hc,← hpq]
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ s) pullback.condition).trans (Category.assoc ..))
  · simpa [h] using he

/-- After recording all coordinates of an affine chart inside the proper
parameter scheme, the projection of the generic graph is monic on that
chart's inverse image. This includes scheme-valued points over nonreduced
rings; set-theoretic separation of closed points would not suffice. -/
theorem restricted_graph_projection_mono {K : Type u} [Field K] {X U P G T : Scheme.{u}}
    [IsReduced G] (s : X ⟶ Spec (.of K)) (t : P ⟶ Spec (.of K))
    (j : G ⟶ pullback s t) [Mono j] (a : T ⟶ G) [IsDominant a] (i : U ⟶ X) [IsOpenImmersion i]
    (e : T ⟶ U) (ha : a ≫ j ≫ pullback.fst s t = e ≫ i)
    {I : Type v} (c : I → (U ⟶ ProjectiveLine.lineScheme K))
    (hc : ∀ l, c l ≫ ProjectiveLine.toBase K = i ≫ s)
    (hjoint : ∀ {Z : Scheme.{u}} (f g : Z ⟶ U), f ≫ i ≫ s = g ≫ i ≫ s →
      (∀ l, f ≫ c l = g ≫ c l) → f = g)
    (π : I → (P ⟶ ProjectiveLine.lineScheme K)) (hπ : ∀ l, π l ≫ ProjectiveLine.toBase K = t)
    (he : ∀ l, a ≫ j ≫ pullback.snd s t ≫ π l = e ≫ c l) :
    Mono (pullback.fst (j ≫ pullback.fst s t) i ≫ j ≫ pullback.snd s t) := by
  let p := j ≫ pullback.fst s t
  let q := j ≫ pullback.snd s t
  let ρ := pullback.fst p i
  let τ := pullback.snd p i
  have hpq : p ≫ s = q ≫ t := by simp [p,q,pullback.condition]
  have hρ : ρ ≫ p = τ ≫ i := pullback.condition
  have hC (l : I) : ρ ≫ q ≫ π l = τ ≫ c l :=
    restricted_graph_coordinate s t p q hpq i a e ha (ProjectiveLine.toBase K) (π l) (hπ l)
      (c l) (hc l) (by simpa [q] using he l)
  change Mono (ρ ≫ q)
  constructor
  intro Z f g H
  have hτ (l : I) : (f ≫ τ) ≫ c l = (g ≫ τ) ≫ c l := by
    simp only [Category.assoc,← hC]
    simpa only [Category.assoc] using congrArg (· ≫ π l) H
  have hh : τ ≫ i ≫ s = ρ ≫ q ≫ t := by
    rw [← Category.assoc,← hρ,Category.assoc,hpq]
  have hτ' : f ≫ τ = g ≫ τ := hjoint _ _ (by
    simp only [Category.assoc,hh]
    simpa only [Category.assoc] using congrArg (· ≫ t) H) hτ
  apply pullback.hom_ext _ hτ'
  apply (cancel_mono j).mp
  apply pullback.hom_ext
  · change ((f ≫ ρ) ≫ j) ≫ pullback.fst s t = ((g ≫ ρ) ≫ j) ≫ pullback.fst s t
    have h := congrArg (· ≫ i) hτ'
    simpa only [Category.assoc,← hρ,p] using h
  · simpa only [Category.assoc,q] using H

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
