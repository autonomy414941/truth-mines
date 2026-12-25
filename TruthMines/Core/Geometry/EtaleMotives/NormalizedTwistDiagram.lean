/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.GradedTwistDiagram
public import TruthMines.Core.Geometry.EtaleMotives.TwistPostcomposition

/-! # Strict evaluation of a reindexed twisting diagram after a functor

Objects and arrows are evaluated on the specified chart before the outer
functor. This is the original diagram, not an abstractly isomorphic substitute.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite HomogeneousIdeal
namespace TruthMines.Core.Geometry.EtaleMotives.ProjTwist
universe u
/-- Assemble a functor using specified object and morphism families. -/
def fromEntries {J C : Type*} [Category* J] [Category* C] (O : J → C)
    (A : ∀ {j k : J}, (j ⟶ k) → (O j ⟶ O k))
    (hi : ∀ j, A (𝟙 j) = 𝟙 (O j))
    (hc : ∀ {j k l : J} (a : j ⟶ k) (b : k ⟶ l), A (a ≫ b) = A a ≫ A b) : J ⥤ C where
  obj := O
  map := A
  map_id := hi
  map_comp := hc

/-- Assemble the transformation from its evaluated squares before projecting
the morphisms back out of the chart diagrams. -/
def fromEntrySquares {J C : Type*} [Category* J] [Category* C] (O T : J → C)
    (A : ∀ {j k : J}, (j ⟶ k) → (O j ⟶ O k))
    (B : ∀ {j k : J}, (j ⟶ k) → (T j ⟶ T k))
    (hi : ∀ j, A (𝟙 j) = 𝟙 (O j)) (ki : ∀ j, B (𝟙 j) = 𝟙 (T j))
    (hc : ∀ {j k l : J} (a : j ⟶ k) (b : k ⟶ l), A (a ≫ b) = A a ≫ A b)
    (kc : ∀ {j k l : J} (a : j ⟶ k) (b : k ⟶ l), B (a ≫ b) = B a ≫ B b)
    (x : ∀ j, O j ⟶ T j) (h : ∀ {j k : J} (v : j ⟶ k), A v ≫ x k = x j ≫ B v) :
    fromEntries O A hi hc ⟶ fromEntries T B ki kc := ⟨x, fun {_ _} v ↦ h v⟩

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

/-- The arrow on indexed entries; its object type agrees literally with
the corresponding chart after applying the outer functor. -/
def indexedArrow (n : ℕ) {l k : Lᵒᵖ} (v : l ⟶ k) :
    entryImage (y (a.obj l.unop)) P n ⟶ entryImage (y (a.obj k.unop)) P n :=
  entryArrow (r (leOfHom (a.map v.unop))) (hr (leOfHom (a.map v.unop)))
    (y (a.obj l.unop)) (y (a.obj k.unop)) (yr (leOfHom (a.map v.unop))) P n

theorem indexedArrow_apply (n : ℕ) {l k : Lᵒᵖ} (v : l ⟶ k) :
    indexedArrow R σ G r hr y yr a P n v =
      entryArrow (r (leOfHom (a.map v.unop))) (hr (leOfHom (a.map v.unop)))
        (y (a.obj l.unop)) (y (a.obj k.unop)) (yr (leOfHom (a.map v.unop))) P n := rfl

include ri rc in
theorem indexedArrow_id (n : ℕ) (l : Lᵒᵖ) : indexedArrow R σ G r hr y yr a P n (𝟙 l) =
    𝟙 (entryImage (y (a.obj l.unop)) P n) :=
  (((a.op ⋙ chartDiagram R σ G r hr y yr ri rc n) ⋙ P).map_id l)

include ri rc in
theorem indexedArrow_comp (n : ℕ) {l k j : Lᵒᵖ} (u : l ⟶ k) (v : k ⟶ j) :
    indexedArrow R σ G r hr y yr a P n (u ≫ v) =
    indexedArrow R σ G r hr y yr a P n u ≫ indexedArrow R σ G r hr y yr a P n v :=
  (((a.op ⋙ chartDiagram R σ G r hr y yr ri rc n) ⋙ P).map_comp u v)

def evaluatedDiagram (n : ℕ) : Lᵒᵖ ⥤ D :=
  fromEntries
    (fun l : Lᵒᵖ ↦ entryImage (y (a.obj l.unop)) P n)
    (fun v ↦ indexedArrow R σ G r hr y yr a P n v)
    (indexedArrow_id R σ G r hr y yr ri rc a P n)
    (fun u v ↦ indexedArrow_comp R σ G r hr y yr ri rc a P n u v)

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
