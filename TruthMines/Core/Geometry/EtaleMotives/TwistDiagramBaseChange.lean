/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.NormalizedTwistDiagram
public import TruthMines.Core.Geometry.EtaleMotives.TwistPostcomposition

/-! # Base-change morphisms of diagrams of homogeneous fractions

Given a square of graded-ring diagrams over scheme charts, the induced
twist maps form a genuine natural transformation after direct image. The
comparison uses the specified ring maps, not local isomorphism classes. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite HomogeneousIdeal
namespace TruthMines.Core.Geometry.EtaleMotives.ProjTwist
universe u
set_option maxHeartbeats 25000
variable {I J L : Type u} [Preorder I] [Preorder J] [Preorder L] {X Y : Scheme.{u}}
variable (R σ : I → Type u) [∀ i, CommRing (R i)] [∀ i, SetLike (σ i) (R i)]
  [∀ i, AddSubgroupClass (σ i) (R i)] (G : ∀ i, ℕ → σ i) [∀ i, GradedRing (G i)]
  (r : ∀ {i j}, i ≤ j → G j →+*ᵍ G i)
  (hr : ∀ {i j} (a : i ≤ j), irrelevant (G i) ≤ (irrelevant (G j)).map (r a))
  (y : ∀ i, Proj (G i) ⟶ Y)
  (yr : ∀ {i k} (a : i ≤ k), Proj.map (r a) (hr a) ≫ y k = y i)
  (ri : ∀ i, r (le_refl i) = GradedRingHom.id (G i))
  (rc : ∀ {i k l} (a : i ≤ k) (b : k ≤ l), r (a.trans b) = (r a).comp (r b))
variable (S τ : J → Type u) [∀ i, CommRing (S i)] [∀ i, SetLike (τ i) (S i)]
  [∀ i, AddSubgroupClass (τ i) (S i)] (H : ∀ i, ℕ → τ i) [∀ i, GradedRing (H i)]
  (s : ∀ {i j}, i ≤ j → H j →+*ᵍ H i)
  (hs : ∀ {i j} (a : i ≤ j), irrelevant (H i) ≤ (irrelevant (H j)).map (s a))
  (x : ∀ j, Proj (H j) ⟶ X)
  (xs : ∀ {i k} (a : i ≤ k), Proj.map (s a) (hs a) ≫ x k = x i)
  (si : ∀ i, s (le_refl i) = GradedRingHom.id (H i))
  (sc : ∀ {i k l} (a : i ≤ k) (b : k ≤ l), s (a.trans b) = (s a).comp (s b))
variable (a : L ⥤ I) (b : L ⥤ J) (f : X ⟶ Y)
  (m : ∀ l, G (a.obj l) →+*ᵍ H (b.obj l))
  (hm : ∀ l, irrelevant (H (b.obj l)) ≤ (irrelevant (G (a.obj l))).map (m l))
  (over : ∀ l, Proj.map (m l) (hm l) ≫ y (a.obj l) = x (b.obj l) ≫ f)
  (square : ∀ {k l} (u : k ⟶ l),
    (m k).comp (r (leOfHom (a.map u))) = (s (leOfHom (b.map u))).comp (m l))

/-- The elementary square on a refinement, without unfolding a sheaf
direct image or an entire indexing functor to elaborate it. -/
abbrev chartChangeSquare (n : ℕ) {l k : L} (u : k ⟶ l) :=
  entrySquare
    (𝒜 := G (a.obj l)) (ℬ := G (a.obj k)) (𝒞 := H (b.obj l)) (𝒟 := H (b.obj k))
    (r (leOfHom (a.map u))) (hr (leOfHom (a.map u))) (m k) (hm k) (m l) (hm l)
    (s (leOfHom (b.map u))) (hs (leOfHom (b.map u))) (square u) n
    (y (a.obj l)) (y (a.obj k)) (x (b.obj l)) (x (b.obj k)) f
    (yr (leOfHom (a.map u))) (over k) (over l) (xs (leOfHom (b.map u)))

/-- The comparison on a common refinement whose direct-image diagram
has been evaluated on its true chart coordinates. -/
def evaluatedChange (n : ℕ) : evaluatedDiagram R σ G r hr y yr ri rc a (𝟭 Y.Modules) n ⟶
    evaluatedDiagram S τ H s hs x xs si sc b (Scheme.Modules.pushforward f) n := by
  apply fromEntrySquares
    (fun l : Lᵒᵖ ↦ entryImage (y (a.obj l.unop)) (𝟭 Y.Modules) n)
    (fun l : Lᵒᵖ ↦ entryImage (x (b.obj l.unop)) (Scheme.Modules.pushforward f) n)
    (fun {l k} v ↦ entryArrow (r (leOfHom (a.map v.unop))) (hr (leOfHom (a.map v.unop)))
      (y (a.obj l.unop)) (y (a.obj k.unop)) (yr (leOfHom (a.map v.unop))) (𝟭 Y.Modules) n)
    (fun {l k} v ↦ entryArrow (s (leOfHom (b.map v.unop))) (hs (leOfHom (b.map v.unop)))
      (x (b.obj l.unop)) (x (b.obj k.unop)) (xs (leOfHom (b.map v.unop))) (Scheme.Modules.pushforward f) n)
    (fun l ↦ (((a.op ⋙ chartDiagram R σ G r hr y yr ri rc n) ⋙ 𝟭 Y.Modules).map_id l))
    (fun l ↦ (((b.op ⋙ chartDiagram S τ H s hs x xs si sc n) ⋙ Scheme.Modules.pushforward f).map_id l))
    (fun u v ↦ (((a.op ⋙ chartDiagram R σ G r hr y yr ri rc n) ⋙ 𝟭 Y.Modules).map_comp u v))
    (fun u v ↦ (((b.op ⋙ chartDiagram S τ H s hs x xs si sc n) ⋙ Scheme.Modules.pushforward f).map_comp u v))
    (fun l ↦ entryChange (m l.unop) (hm l.unop) (y (a.obj l.unop))
      (x (b.obj l.unop)) f (over l.unop) n)
  intro l k v
  have hh := chartChangeSquare R σ G r hr y yr S τ H s hs x xs a b f m hm over (fun v ↦ square v) n v.unop
  with_reducible exact hh

/-- The change of charts as a transformation to the usual direct-image diagram. -/
def diagramChange (n : ℕ) : a.op ⋙ chartDiagram R σ G r hr y yr ri rc n ⟶
    ((b.op ⋙ chartDiagram S τ H s hs x xs si sc n) ⋙ Scheme.Modules.pushforward f) :=
  (Functor.rightUnitor (a.op ⋙ chartDiagram R σ G r hr y yr ri rc n)).inv ≫ (evaluatedIso R σ G r hr y yr ri rc a (𝟭 Y.Modules) n).inv ≫
    evaluatedChange R σ G r hr y yr ri rc S τ H s hs x xs si sc a b f m hm over (fun v ↦ square v) n ≫ (evaluatedIso S τ H s hs x xs si sc b (Scheme.Modules.pushforward f) n).hom

theorem diagramChange_app (n : ℕ) (l : Lᵒᵖ) :
    (diagramChange R σ G r hr y yr ri rc S τ H s hs x xs si sc a b f m hm over (fun v ↦ square v) n).app l = entryChange (m l.unop) (hm l.unop) (y (a.obj l.unop)) (x (b.obj l.unop)) f (over l.unop) n := by
  simp only [diagramChange, NatTrans.comp_app, evaluatedIso_hom_app, evaluatedIso_inv_app, Functor.rightUnitor_inv_app, Category.id_comp, Category.comp_id]
  rfl

end TruthMines.Core.Geometry.EtaleMotives.ProjTwist
