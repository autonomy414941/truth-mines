/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSheafFrame
public import Mathlib.AlgebraicGeometry.Cover.Directed

/-! # A basis of affine opens subordinate to the frames of a vector bundle

One may restrict to any smaller affine, not just a principal open. No separation
or finiteness assumption on the base scheme is needed. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry TopologicalSpace.Opens
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ)

/-- Zariski local freeness of a specified finite rank, expressed by actual
isomorphisms with the rank-d free sheaf on the slice site. -/
def HasLocalFrames : Prop := ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ Nonempty (OpenVectorFrame E W d)

/-- All affine opens lying in a genuine frame domain. -/
abbrev FramedAffine := {U : X.affineOpens // ∃ W : X.Opens, U.val ≤ W ∧ Nonempty (OpenVectorFrame E W d)}

variable (he : HasLocalFrames E d)

include he in
theorem isBasis_framedAffines :
    IsBasis (Set.range fun U : FramedAffine E d ↦ U.val.val) := by
  apply isBasis_iff_nbhd.mpr
  intro O x hx
  obtain ⟨W,hw,e⟩ := he x
  obtain ⟨A,hA,ha,haW⟩ := isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ O ⊓ W from ⟨hx,hw⟩)
  exact ⟨A,⟨⟨⟨A,hA⟩,W,le_trans haW inf_le_right,e⟩,rfl⟩,ha,le_trans haW inf_le_left⟩

/-- This cover uses actual affine opens and their honest inclusions. -/
def frameCover : X.OpenCover where
  I₀ := FramedAffine E d
  X U := U.val.val
  f U := U.val.val.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_,inferInstance⟩
    obtain ⟨A,⟨U,rfl⟩,h,_⟩ := isBasis_iff_nbhd.mp (isBasis_framedAffines E d he) (mem_top x)
    exact ⟨U,⟨⟨x,h⟩,rfl⟩⟩

instance : Preorder (frameCover E d he).I₀ := inferInstanceAs (Preorder (FramedAffine E d))

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
instance : (frameCover E d he).LocallyDirected :=
  .ofIsBasisOpensRange (by intros; simp [frameCover]; rfl) <| by
    simpa [frameCover] using isBasis_framedAffines E d he

@[simp] theorem frameCover_trans {U V : FramedAffine E d} (h : U ≤ V) :
    Scheme.Cover.trans (frameCover E d he) (homOfLE h) = X.homOfLE (show U.val.val ≤ V.val.val from h) := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
