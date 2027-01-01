/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Lattice

/-! # Recovering a chart of a sheaf limit on an intersection basis

If restriction to the intersection with a fixed chart changes none of the
components of a diagram, projection to this chart is an isomorphism. This is
the sectionwise gluing argument needed for the universal twisting sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
universe u v w
variable {J : Type u} [SemilatticeInf J] {C : Type v} [Category.{w} C] (F : Jᵒᵖ ⥤ C)
private abbrev res {a b : J} (h : a ≤ b) := F.map (homOfLE h).op

private theorem comp_res {a b c : J} (v : a ≤ b) (u : b ≤ c) :
    res F u ≫ res F v = res F (v.trans u) := (F.map_comp _ _).symm

variable (i : J) (h : ∀ j : J, IsIso (F.map (homOfLE (inf_le_right : i ⊓ j ≤ j)).op))

private def fromChart (j : J) : F.obj (op i) ⟶ F.obj (op j) := by
  have := h j
  exact res F (inf_le_left : i ⊓ j ≤ i) ≫ inv (res F (inf_le_right : i ⊓ j ≤ j))

private theorem component (j : J) :
    fromChart F i h j ≫ res F (inf_le_right : i ⊓ j ≤ j) = res F (inf_le_left : i ⊓ j ≤ i) := by
  have := h j
  simp [fromChart,Category.assoc]

private theorem fromChart_natural {a b : J} (v : a ≤ b) :
    fromChart F i h b ≫ res F v = fromChart F i h a := by
  have := h a
  apply (cancel_mono (res F (inf_le_right : i ⊓ a ≤ a))).mp
  rw [component,Category.assoc,comp_res]
  let q : i ⊓ a ≤ i ⊓ b := inf_le_inf_left i v
  calc
    _ = fromChart F i h b ≫ (res F (inf_le_right : i ⊓ b ≤ b) ≫ res F q) := by rw [comp_res]
    _ = _ := by rw [← Category.assoc,component,comp_res]

private theorem fromChart_self : fromChart F i h i = 𝟙 _ := by
  have := h i
  apply (cancel_mono (res F (inf_le_right : i ⊓ i ≤ i))).mp
  rw [component,Category.id_comp]

include h in
/-- Projection of any limiting cone to the fixed chart is an isomorphism. -/
theorem isIso_projection (c : Cone F) (hc : IsLimit c) : IsIso (c.π.app (op i)) := by
  let T : Cone F := {
    pt := F.obj (op i)
    π := { app := fun j ↦ fromChart F i h j.unop
           naturality := fun a b f ↦ by
             have e : (homOfLE (leOfHom f.unop)).op = f := Subsingleton.elim _ _
             simpa [res,e] using (fromChart_natural F i h (leOfHom f.unop)).symm } }
  refine ⟨⟨hc.lift T,?_,?_⟩⟩
  · apply hc.hom_ext
    intro j
    change (_ ≫ hc.lift T) ≫ c.π.app j = _
    rw [Category.assoc,hc.fac,Category.id_comp]
    let z := j.unop
    have := h z
    apply (cancel_mono (res F (inf_le_right : i ⊓ z ≤ z))).mp
    change (c.π.app (op i) ≫ fromChart F i h z) ≫ _ = _
    rw [Category.assoc,component,c.w,c.w]
  · rw [hc.fac]
    exact fromChart_self F i h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
