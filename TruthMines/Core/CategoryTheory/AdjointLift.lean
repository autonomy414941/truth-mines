module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj

/-!
# A lift to the bicategory of adjunctions

For a pseudofunctor and a chosen adjunction for each image 1-morphism,
lift the pseudofunctor to Mathlib's `Bicategory.Adj` by taking the right
mates of the 2-morphisms. Forgetting the right adjoints recovers the
original pseudofunctor, including its coherence isomorphisms.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w u' v' w'

noncomputable section

namespace TruthMines.Core.CategoryTheory.AdjointLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {B : Type u} [Bicategory.{w,v} B] {C : Type u'} [Bicategory.{w',v'} C]
variable (F : B ⥤ᵖ C) (R : ∀ {a b : B}, (a ⟶ b) → (F.obj b ⟶ F.obj a))
variable (A : ∀ {a b : B} (f : a ⟶ b), Bicategory.Adjunction (F.map f) (R f))

/-- Lifts an individual isomorphism of left adjoints by its genuine right mate. -/
def adjIsoOfLeft {x y : Adj C} {α β : x ⟶ y} (e : α.l ≅ β.l) : α ≅ β :=
  Adj.iso₂Mk e (Bicategory.conjugateIsoEquiv β.adj α.adj e) rfl

/-- Remember the specified adjunctions without changing the given left
pseudofunctor. Coherence follows from faithfulness on two-cells. -/
def liftAdjoints : B ⥤ᵖ Adj C where
  obj x := ⟨F.obj x⟩
  map f := Adj.Hom.mk (A f)
  map₂ {a b f g} η :=
    ⟨F.map₂ η, Bicategory.conjugateEquiv (A g) (A f) (F.map₂ η), rfl⟩
  mapId x := adjIsoOfLeft (F.mapId x)
  mapComp f g := adjIsoOfLeft (F.mapComp f g)
  map₂_id f := Adj.hom₂_ext (F.map₂_id f)
  map₂_comp η θ := Adj.hom₂_ext (F.map₂_comp η θ)
  map₂_whisker_left f g h η := Adj.hom₂_ext (F.map₂_whisker_left f η)
  map₂_whisker_right η h := Adj.hom₂_ext (F.map₂_whisker_right η h)
  map₂_associator f g h := Adj.hom₂_ext (F.map₂_associator f g h)
  map₂_left_unitor f := Adj.hom₂_ext (F.map₂_left_unitor f)
  map₂_right_unitor f := Adj.hom₂_ext (F.map₂_right_unitor f)


theorem liftAdjoints_forget : (liftAdjoints F R A).comp Adj.forget₁ = F := by
  cases F
  simp [Pseudofunctor.comp, liftAdjoints, adjIsoOfLeft, Adj.forget₁,
    PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp]
  constructor
  · funext a
    apply Iso.ext
    rfl
  · funext a b c f g
    apply Iso.ext
    rfl


end TruthMines.Core.CategoryTheory.AdjointLift
