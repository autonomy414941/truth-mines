/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.GradedTwistDiagram

/-! # Strict evaluation of a reindexed twisting diagram after a functor

Objects and arrows are evaluated on the specified chart before the outer
functor. This is the original diagram, not an abstractly isomorphic substitute.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite HomogeneousIdeal
namespace TruthMines.Core.Geometry.EtaleMotives.ProjTwist
universe u
variable {I L : Type u} [Preorder I] [Preorder L] {Y : Scheme.{u}}
variable (R σ : I → Type u) [∀ i, CommRing (R i)] [∀ i, SetLike (σ i) (R i)]
  [∀ i, AddSubgroupClass (σ i) (R i)] (G : ∀ i, ℕ → σ i) [∀ i, GradedRing (G i)]
  (r : ∀ {i j}, i ≤ j → G j →+*ᵍ G i)
  (hr : ∀ {i j} (a : i ≤ j), irrelevant (G i) ≤ (irrelevant (G j)).map (r a))
  (y : ∀ i, Proj (G i) ⟶ Y)
  (yr : ∀ {i k} (a : i ≤ k), Proj.map (r a) (hr a) ≫ y k = y i)
  (ri : ∀ i, r (le_refl i) = GradedRingHom.id (G i))
  (rc : ∀ {i k l} (a : i ≤ k) (b : k ≤ l), r (a.trans b) = (r a).comp (r b))
variable (a : L ⥤ I) {D : Type*} [Category* D] (P : Y.Modules ⥤ D)

def evaluatedDiagram (n : ℕ) : Lᵒᵖ ⥤ D where
  obj l := P.obj ((Scheme.Modules.pushforward (y (a.obj l.unop))).obj (moduleSheaf (G (a.obj l.unop)) n))
  map {l k} v := P.map (pushedMap (r (leOfHom (a.map v.unop))) (hr (leOfHom (a.map v.unop)))
    n (y (a.obj l.unop)) (y (a.obj k.unop)) (yr (leOfHom (a.map v.unop))))
  map_id l := (((a.op ⋙ chartDiagram R σ G r hr y yr ri rc n) ⋙ P).map_id l)
  map_comp u v := (((a.op ⋙ chartDiagram R σ G r hr y yr ri rc n) ⋙ P).map_comp u v)

theorem evaluatedDiagram_eq (n : ℕ) : evaluatedDiagram R σ G r hr y yr ri rc a P n =
    (a.op ⋙ chartDiagram R σ G r hr y yr ri rc n) ⋙ P := rfl

/-- The comparison has identity components before any specialization of
the outer functor. -/
def evaluatedIso (n : ℕ) : evaluatedDiagram R σ G r hr y yr ri rc a P n ≅
    (a.op ⋙ chartDiagram R σ G r hr y yr ri rc n) ⋙ P :=
  eqToIso (evaluatedDiagram_eq R σ G r hr y yr ri rc a P n)

@[simp] theorem evaluatedIso_hom_app (n : ℕ) (l : Lᵒᵖ) :
    (evaluatedIso R σ G r hr y yr ri rc a P n).hom.app l = 𝟙 _ := rfl

@[simp] theorem evaluatedIso_inv_app (n : ℕ) (l : Lᵒᵖ) :
    (evaluatedIso R σ G r hr y yr ri rc a P n).inv.app l = 𝟙 _ := rfl

end TruthMines.Core.Geometry.EtaleMotives.ProjTwist
