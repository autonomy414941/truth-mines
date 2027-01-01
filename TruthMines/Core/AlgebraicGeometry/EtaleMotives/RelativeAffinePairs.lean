/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.AffineScheme
/-! # Simultaneous affine charts over a specified basis
This basis remembers compatible target charts as well as the source,
including when intersection of two affines need not be affine. -/

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace.Opens
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeAffinePair
@[expose] public noncomputable section
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (basis : Set Y.affineOpens)
abbrev Pair := {p : X.affineOpens × basis // p.1.val ≤ f ⁻¹ᵁ p.2.val.val}

variable {f basis}
abbrev Pair.source (A : Pair f basis) := A.val.1
abbrev Pair.target (A : Pair f basis) := A.val.2

variable (f basis) (hB : IsBasis (Set.range fun T : basis ↦ T.val.val))

include hB in
theorem exists_pair (x : X) {V : X.Opens} {U : Y.Opens} (hx : x ∈ V) (hy : f x ∈ U) :
    ∃ A : Pair f basis, x ∈ A.source.val ∧ A.source.val ≤ V ∧ A.target.val.val ≤ U := by
  obtain ⟨_,⟨T,rfl⟩,ht,htU⟩ := isBasis_iff_nbhd.mp hB hy
  obtain ⟨W,hW,hw,hle⟩ := isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ V ⊓ f ⁻¹ᵁ T.val.val from ⟨hx,ht⟩)
  refine ⟨⟨(⟨W,hW⟩,T),hle.trans inf_le_right⟩,hw,hle.trans inf_le_left,htU⟩

abbrev pairCover : X.OpenCover where
  I₀ := Pair f basis
  X A := A.source.val
  f A := A.source.val.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_,inferInstance⟩
    obtain ⟨A,hx,_,_⟩ := exists_pair f basis hB x (mem_top x) (mem_top (f x))
    exact ⟨A,⟨⟨x,hx⟩,rfl⟩⟩

instance : Preorder (pairCover f basis hB).I₀ := inferInstanceAs (Preorder (Pair f basis))

set_option backward.isDefEq.respectTransparency false in
instance : (pairCover f basis hB).LocallyDirected where
  trans {A B} h := X.homOfLE (show A.source.val ≤ B.source.val from (leOfHom h).1)
  trans_id := by intro A; simp [pairCover]
  trans_comp := by intros; simp [pairCover]
  w := by intros; simp [pairCover]
  directed {A B} z := by
    let x := (pullback.fst (A.source.val.ι) (B.source.val.ι)) z
    let y := (pullback.snd (A.source.val.ι) (B.source.val.ι)) z
    have he : (x.val : X) = y.val := congrArg (fun m : _ ⟶ X ↦ m z)
      (pullback.condition (f := A.source.val.ι) (g := B.source.val.ι))
    have hx : x.val ∈ A.source.val ⊓ B.source.val := ⟨x.property,he ▸ y.property⟩
    have hy : f x.val ∈ A.target.val.val ⊓ B.target.val.val := ⟨A.property x.property,
      B.property (he ▸ y.property)⟩
    obtain ⟨C,hC,hV,hU⟩ := exists_pair f basis hB x.val hx hy
    have hA : C ≤ A := ⟨hV.trans inf_le_left,hU.trans inf_le_left⟩
    have hB : C ≤ B := ⟨hV.trans inf_le_right,hU.trans inf_le_right⟩
    refine ⟨C,homOfLE hA,homOfLE hB,⟨x.val,hC⟩,?_⟩
    apply (pullback.fst A.source.val.ι B.source.val.ι ≫ A.source.val.ι).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,pullback.lift_fst_assoc,Scheme.homOfLE_ι,Scheme.Hom.comp_apply]
    rfl
  property_trans := by intros; infer_instance

@[simp] theorem pairCover_trans {A B : Pair f basis} (h : A ≤ B) :
    Scheme.Cover.trans (pairCover f basis hB) (homOfLE h) = X.homOfLE (show A.source.val ≤ B.source.val from h.1) :=
  rfl

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeAffinePair
