/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NativeVectorFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineBundleQuotientEpimorphism
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineQuotientProjectivization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTwistDiagram

/-! # Simultaneous affine frames for a morphism of vector bundles

A common affine is subordinate to a frame of each sheaf. Restrictions of
its quotient map agree even when the independently chosen frames do not. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (chartGraded chart_scalar chart_generator)
@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading (linearGraded linearGraded_generator linearGraded_scalar linearGraded_surjective)
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra TopologicalSpace.Opens
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
open Relative
universe u
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Index (E F : X.Modules) (e f : ℕ) :=
  {U : FramedAffine E e // ∃ W : X.Opens, U.val.val ≤ W ∧ Nonempty (OpenVectorFrame F W f)}
abbrev Index.src (A : Index E F e f) : FramedAffine F f := ⟨A.val.val,A.property⟩
abbrev Index.tgt (A : Index E F e f) : FramedAffine E e := A.val

variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f)
include he hf in
theorem index_basis : IsBasis (Set.range fun A : Index E F e f ↦ A.tgt.val.val) := by
  apply isBasis_iff_nbhd.mpr
  intro O x hx
  obtain ⟨W,hw,w⟩ := hf x
  obtain ⟨_,⟨U,rfl⟩,hU,hUW⟩ := isBasis_iff_nbhd.mp (isBasis_framedAffines E e he)
    (show x ∈ O ⊓ W from ⟨hx,hw⟩)
  exact ⟨U.val.val,⟨⟨U,W,hUW.trans inf_le_right,w⟩,rfl⟩,hU,hUW.trans inf_le_left⟩

def cover : X.OpenCover where
  I₀ := Index E F e f
  X A := A.tgt.val.val
  f A := A.tgt.val.val.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_,inferInstance⟩
    obtain ⟨_,⟨A,rfl⟩,h,_⟩ := isBasis_iff_nbhd.mp (index_basis he hf) (mem_top x)
    exact ⟨A,⟨⟨x,h⟩,rfl⟩⟩

instance : Preorder (cover he hf).I₀ := inferInstanceAs (Preorder (Index E F e f))
set_option backward.defeqAttrib.useBackward true in
instance : (cover he hf).LocallyDirected :=
  .ofIsBasisOpensRange (by intros; simp [cover]) <| by
    simpa [cover] using index_basis he hf

abbrev sections (q : E ⟶ F) (U : X.Opens) : Γ(E,U) →ₗ[Γ(X,U)] Γ(F,U) := (q.val.app (op U)).hom

include he hf in
theorem sections_surjective (q : E ⟶ F) [Epi q] (U : X.affineOpens) :
    Function.Surjective (sections q U.val) := by
  let _ := isLocallyFree_of_frames E e he
  let _ := isLocallyFree_of_frames F f hf
  exact surjective_on_affine_of_epi q U

def chart (q : E ⟶ F) [Epi q] (A : Index E F e f) :=
  affineQuotientMap (sections q A.tgt.val.val) (sections_surjective he hf q A.tgt.val)

instance (q : E ⟶ F) [Epi q] (A : Index E F e f) : IsClosedImmersion (chart he hf q A) :=
  inferInstanceAs (IsClosedImmersion (affineQuotientMap _ _))

theorem graded_naturality (q : E ⟶ F) {A B : Index E F e f} (h : A ≤ B) :
    (chartGraded F f (U := A.src) (V := B.src) h).comp (linearGraded (sections q B.tgt.val.val)) =
      (linearGraded (sections q A.tgt.val.val)).comp (chartGraded E e (U := A.tgt) (V := B.tgt) h) := by
  apply DFunLike.ext
  intro z
  change chartGraded F f (U := A.src) (V := B.src) h (linearGraded _ z) =
    linearGraded (sections q A.tgt.val.val) (chartGraded E e (U := A.tgt) (V := B.tgt) h z)
  induction z using SymmetricAlgebra.induction with
  | algebraMap a => rw [linearGraded_scalar,chart_scalar,chart_scalar,linearGraded_scalar]; rfl
  | ι v =>
    rw [linearGraded_generator,chart_generator,chart_generator,linearGraded_generator]
    exact congrArg (ι _ _) (PresheafOfModules.naturality_apply q.val
      (homOfLE (show A.tgt.val.val ≤ B.tgt.val.val from h)).op v).symm
  | mul _ _ a b => simp only [map_mul,a,b]
  | add _ _ a b => simp only [map_add,a,b]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
