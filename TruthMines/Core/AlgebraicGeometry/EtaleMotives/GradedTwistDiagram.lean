/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistDirectImage
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! # The direct-image diagram of projective twists

Functoriality of fractions turns a chart diagram of graded rings over a common
scheme into a contravariant diagram of the actual module sheaves. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite HomogeneousIdeal
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
universe u
variable {J : Type u} [Preorder J] {Y : Scheme.{u}}
  (R σ : J → Type u) [∀ i, CommRing (R i)] [∀ i, SetLike (σ i) (R i)]
  [∀ i, AddSubgroupClass (σ i) (R i)] (G : ∀ i, ℕ → σ i) [∀ i, GradedRing (G i)]
  (φ : ∀ {i j}, i ≤ j → G j →+*ᵍ G i)
  (hφ : ∀ {i j} (a : i ≤ j), irrelevant (G i) ≤ (irrelevant (G j)).map (φ a))
  (j : ∀ i, Proj (G i) ⟶ Y)
  (over : ∀ {i k} (a : i ≤ k), Proj.map (φ a) (hφ a) ≫ j k = j i)
  (idφ : ∀ i, φ (le_refl i) = GradedRingHom.id (G i))
  (compφ : ∀ {i k l} (a : i ≤ k) (b : k ≤ l), φ (a.trans b) = (φ a).comp (φ b))

/-- Discrete graded twists on all charts assemble via restriction of fractions. -/
def chartDiagram (n : ℕ) : Jᵒᵖ ⥤ Y.Modules where
  obj i := (Scheme.Modules.pushforward (j i.unop)).obj (moduleSheaf (G i.unop) n)
  map {i k} f := pushedMap (φ (leOfHom f.unop)) (hφ (leOfHom f.unop)) n (j i.unop) (j k.unop) (over (leOfHom f.unop))
  map_id i := pushedMap_id_of_eq n (φ (le_refl i.unop)) (hφ _) (idφ i.unop) (j i.unop) (over _)
  map_comp {i k l} f g :=
    let a : k.unop ≤ i.unop := leOfHom f.unop
    let b : l.unop ≤ k.unop := leOfHom g.unop
    pushedMap_comp_of_eq (φ a) (hφ a) n (φ b) (hφ b) (φ (b.trans a)) (hφ (b.trans a))
      (compφ b a) (j i.unop) (j k.unop) (j l.unop) (over a) (over b) (over (b.trans a))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
