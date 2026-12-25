/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.VectorBaseChangeCover
public import TruthMines.Core.Geometry.EtaleMotives.RelativeTwistingSheaf
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveTwistIsomorphism

/-! # Computing the true twist on a refinement adapted to base change

A simultaneous source/target affine frame cover is a refinement by opens,
but its index functor need not be initial. The comparison of limits is
instead proved on actual open covers by descent of module sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.ChangeBase
open Relative
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))]


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

instance : SemilatticeInf (Pair f E d) where
  toPartialOrder := inferInstance
  inf A B := ⟨(⟨A.source.val ⊓ B.source.val,A.source.property.inf B.source.property⟩,A.target ⊓ B.target),
    fun _ hx ↦ ⟨A.property hx.1,B.property hx.2⟩⟩
  inf_le_left _ _ := ⟨(inf_le_left : _ ⊓ _ ≤ (_ : X.Opens)),inf_le_left⟩
  inf_le_right _ _ := ⟨(inf_le_right : _ ⊓ _ ≤ (_ : X.Opens)),inf_le_right⟩
  le_inf A B C h₁ h₂ := ⟨le_inf (show A.source.val ≤ B.source.val from h₁.1)
    (show A.source.val ≤ C.source.val from h₂.1),le_inf (show A.target ≤ B.target from h₁.2)
    (show A.target ≤ C.target from h₂.2)⟩

def sourceIndex : Pair f E d ⥤ FramedAffine ((Scheme.Modules.pullback f).obj E) d where
  obj A := A.framed
  map u := homOfLE (leOfHom u).1

def targetIndex : Pair f E d ⥤ FramedAffine E d where
  obj A := A.target
  map u := homOfLE (leOfHom u).2

abbrev pairTwistDiagram (n : ℕ) := (sourceIndex f E d).op ⋙ twistDiagram ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n

omit [IsAffineHom (pullback.diagonal (terminal.from X))] [IsAffineHom (pullback.diagonal (terminal.from Y))] in
theorem pairSourceCover :
    ⨆ A : Pair f E d, (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed).opensRange = ⊤ := by
  apply top_unique
  intro x _
  let y := projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) x
  obtain ⟨A,hA,_,_⟩ := exists_pair f E d h y (Opens.mem_top y) (Opens.mem_top (f y))
  apply Opens.mem_iSup.mpr
  exact ⟨A,by rw [chartRange]; exact hA⟩

/-- The twist on the actual pulled sheaf may be computed from pairs of
compatible affines, not just from all affine frame opens of the source. -/
def toPairLimit (n : ℕ) :
    twist ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n ⟶ limit (pairTwistDiagram f E d h n) :=
  limit.pre (twistDiagram ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) (sourceIndex f E d).op

theorem pairProjection_isIsoOn (n : ℕ) (A : Pair f E d) (W : (projectivization ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)).Opens)
    (hw : W ≤ (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed).opensRange) :
    IsIso ((limit.π (pairTwistDiagram f E d h n) (op A)).app W) := by
  apply ChartDescent.isIso_limit_sections (pairTwistDiagram f E d h n) A W
  intro B
  exact chartRestriction_isIsoOn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n A.framed W hw B.framed

instance toPairLimit_isIso (n : ℕ) : IsIso (toPairLimit f E d h n) := by
  apply iso_on_module_cover (toPairLimit f E d h n) _ (pairSourceCover f E d h)
  intro A W hw
  have : IsIso ((limit.π (pairTwistDiagram f E d h n) (op A)).app W) :=
    pairProjection_isIsoOn f E d h n A W hw
  have : IsIso (((toPairLimit f E d h n).app W) ≫ (limit.π (pairTwistDiagram f E d h n) (op A)).app W) := by
    rw [← Scheme.Modules.Hom.comp_app]
    simpa only [toPairLimit,limit.pre_π,sourceIndex,twist,pairTwistDiagram,Functor.op_obj] using chartProjection_isIsoOn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n A.framed W hw
  let v := (toPairLimit f E d h n).app W
  let j := (limit.π (pairTwistDiagram f E d h n) (op A)).app W
  have : IsIso v := IsIso.of_isIso_comp_right v j
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.ChangeBase
