/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenSectionAdjunction
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-! # Descent of identifications of actual line quotients

Unlike merely comparing two locally trivial line modules, the local
identifications here must preserve the very same quotient maps. Effective
epimorphic descent then forces a unique global identification.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent

private theorem quotient_relations {C : Type*} [Category* C]
    {I : Type*} {D : I → Type*} [∀ i, Category* (D i)] (F : ∀ i, C ⥤ D i)
    (hF : JointlyFaithful F) {W M N : C} (p : W ⟶ M) (q : W ⟶ N)
    (a : ∀ i, (F i).obj M ⟶ (F i).obj N) (h : ∀ i, (F i).map p ≫ a i = (F i).map q)
    {Z : C} (g k : Z ⟶ W) (e : g ≫ p = k ≫ p) : g ≫ q = k ≫ q := by
  apply hF.map_injective; intro i
  have ep := congrArg (fun t ↦ (F i).map t) e
  simp only [Functor.map_comp] at ep ⊢
  rw [← h i, ← Category.assoc, ep, Category.assoc]

theorem quotientIsoOfLocalComparison {C : Type*} [Category* C]
    {I : Type*} {D : I → Type*} [∀ i, Category* (D i)] (F : ∀ i, C ⥤ D i)
    (hF : JointlyFaithful F) {W M N : C} (p : W ⟶ M) (q : W ⟶ N) [EffectiveEpi p] [EffectiveEpi q]
    (a : ∀ i, (F i).obj M ≅ (F i).obj N) (h : ∀ i, (F i).map p ≫ (a i).hom = (F i).map q) :
    ∃ e : M ≅ N, p ≫ e.hom = q := by
  have h' (i : I) : (F i).map q ≫ (a i).inv = (F i).map p := by rw [← h i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let r := fun {Z : C} (g k : Z ⟶ W) ↦ quotient_relations F hF p q (fun i ↦ (a i).hom) h g k
  let t := fun {Z : C} (g k : Z ⟶ W) ↦ quotient_relations F hF q p (fun i ↦ (a i).inv) h' g k
  let f := EffectiveEpi.desc p q r
  let g := EffectiveEpi.desc q p t
  have hf : p ≫ f = q := EffectiveEpi.fac p q _
  have hg : q ≫ g = p := EffectiveEpi.fac q p _
  refine ⟨⟨f, g, (cancel_epi p).1 ?_, (cancel_epi q).1 ?_⟩, hf⟩
  · rw [← Category.assoc, hf, hg, Category.comp_id]
  · rw [← Category.assoc, hg, hf, Category.comp_id]

universe u
open TopologicalSpace

/-- Pullback to an actual open cover detects equality of module sheaf
morphisms. On subopens of a chart the adjunction unit is invertible. -/
theorem faithful_chart_pullbacks {X : Scheme.{u}} {I : Type u} {Z : I → Scheme.{u}}
    (j : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (j i)] (hc : ⨆ i, (j i).opensRange = ⊤) :
    JointlyFaithful (fun i ↦ Scheme.Modules.pullback (j i)) where
  map_injective {M N} {f g} h := by
    let J := Opens.grothendieckTopology X
    have hU : J.CoversTop (fun i ↦ (j i).opensRange) := by
      intro W x hx
      have hx' : x ∈ ⨆ i, (j i).opensRange := by rw [hc]; trivial
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx'
      exact ⟨W ⊓ (j i).opensRange,Opens.infLELeft _ _,⟨i,⟨Opens.infLERight _ _⟩⟩,hx,hi⟩
    have localEq (i : I) (V : X.Opens) (hV : V ≤ (j i).opensRange) : f.app V = g.app V := by
      let a := Scheme.Modules.pullbackPushforwardAdjunction (j i)
      have : IsIso ((a.unit.app N).app V) := isIso_pullbackUnit_app (j i) N V hV
      apply (cancel_mono ((a.unit.app N).app V)).1
      have hf : f.app V ≫ (a.unit.app N).app V = (a.unit.app M).app V ≫
          ((Scheme.Modules.pullback (j i)).map f).app ((j i) ⁻¹ᵁ V) :=
        congrArg (fun p ↦ Scheme.Modules.Hom.app p V) (a.unit.naturality f)
      have hg : g.app V ≫ (a.unit.app N).app V = (a.unit.app M).app V ≫
          ((Scheme.Modules.pullback (j i)).map g).app ((j i) ⁻¹ᵁ V) :=
        congrArg (fun p ↦ Scheme.Modules.Hom.app p V) (a.unit.naturality g)
      rw [hf,hg,show (Scheme.Modules.pullback (j i)).map f = (Scheme.Modules.pullback (j i)).map g from h i]
    apply Scheme.Modules.hom_ext
    intro W
    let T := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
    apply T.property.hom_ext (hU.cover W)
    rintro ⟨V, v, ⟨i,⟨k⟩⟩⟩
    exact ((f.mapPresheaf.naturality v.op).symm.trans
      (congrArg (fun z ↦ M.presheaf.map v.op ≫ z) (localEq i V k.le))).trans
        (g.mapPresheaf.naturality v.op)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
