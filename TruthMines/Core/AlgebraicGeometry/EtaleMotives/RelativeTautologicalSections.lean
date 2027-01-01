/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTwistingSheaf
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveScalarFunctions
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BasisModuleHom

/-! # Actual degree-one sections on the projectivization of a locally free sheaf

On each affine frame domain the tautological map sends a vector to its
degree-one element in the symmetric algebra. This description is independent
of the coordinates and commutes with restriction to every smaller frame open. -/

open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule chartGraded chart_generator res)
@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry SymmetricAlgebra TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev vertical (U : FramedAffine E d) := projection E d he ⁻¹ᵁ U.val.val

def degreeOne (U : FramedAffine E d) (v : sectionModule E d U) :
    gradedPiece (sectionRing E d U) (sectionModule E d U) 1 :=
  ⟨ι (sectionRing E d U) (sectionModule E d U) v,by
    simpa only [gradedPiece,pow_one] using LinearMap.mem_range_self (ι (sectionRing E d U) (sectionModule E d U)) v⟩

abbrev component (U : FramedAffine E d) (W : (projectivization E d he).Opens) :=
  (limit.π (twistDiagram E d he 1) (op U)).app W

instance componentIsIso (U : FramedAffine E d) :
    IsIso (component E d he U (vertical E d he U)) :=
  chartProjection_isIsoOn E d he 1 U _ (chartRange E d he U).ge

/-- A degree-one vector as an actual section on any inverse image in its affine chart. -/
def rawSection (U : FramedAffine E d) (W : (projectivization E d he).Opens)
    (v : sectionModule E d U) : Γ((twistDiagram E d he 1).obj (op U),W) :=
  ProjTwist.polynomialSection (gradedPiece (sectionRing E d U) (sectionModule E d U)) 1
    (op ((chartIn E d he U) ⁻¹ᵁ W)) (degreeOne E d U v)

def rawAdd (U : FramedAffine E d) (W : (projectivization E d he).Opens) :
    sectionModule E d U ⟶ Γ((twistDiagram E d he 1).obj (op U),W) :=
  AddCommGrpCat.ofHom {
    toFun := rawSection E d he U W
    map_zero' := by
      apply Subtype.ext; funext x
      change algebraMap _ _ (ι _ _ 0) = 0; rw [map_zero,map_zero]
    map_add' := by
      intro v w; apply Subtype.ext; funext x
      let h := (algebraMap (SymmetricAlgebra (sectionRing E d U) (sectionModule E d U))
        (ProjTwist.fiber (gradedPiece (sectionRing E d U) (sectionModule E d U)) x.val)).toAddMonoidHom.comp
        (ι (sectionRing E d U) (sectionModule E d U)).toAddMonoidHom
      exact h.map_add v w }

/-- The affine component of the adjoint tautological map, calculated by the degree-one universal inclusion. -/
def basisComponent (U : FramedAffine E d) :
    sectionModule E d U ⟶ Γ(twist E d he 1,vertical E d he U) :=
  rawAdd E d he U (vertical E d he U) ≫ inv (component E d he U (vertical E d he U))

@[simp] theorem basisComponent_eval (U : FramedAffine E d) (v : sectionModule E d U) :
    component E d he U (vertical E d he U) (basisComponent E d he U v) =
      rawSection E d he U (vertical E d he U) v := by
  have h : basisComponent E d he U ≫ component E d he U (vertical E d he U) = rawAdd E d he U (vertical E d he U) := by simp [basisComponent]
  exact congrArg (fun f : sectionModule E d U ⟶ Γ((twistDiagram E d he 1).obj (op U),vertical E d he U) ↦ f v)
    h

theorem basisComponent_smul (U : FramedAffine E d) (r : sectionRing E d U)
    (v : sectionModule E d U) :
    basisComponent E d he U (r • v) = (projection E d he).app U.val.val r • basisComponent E d he U v := by
  let W := vertical E d he U
  have hh : chartIn E d he U ≫ projection E d he =
      affineProjection (R := sectionRing E d U) (M := sectionModule E d U) ≫ U.val.property.fromSpec := by
    exact (affineChart_isPullback E d he U).w.symm.trans (Category.assoc _ _ _)
  apply (ConcreteCategory.bijective_of_isIso (component E d he U W)).injective
  rw [basisComponent_eval]
  have hlin := Scheme.Modules.Hom.app_smul (limit.π (twistDiagram E d he 1) (op U))
    ((projection E d he).app U.val.val r) (basisComponent E d he U v)
  change _ = (component E d he U W) (_ • _)
  rw [hlin,basisComponent_eval]
  apply Subtype.ext; funext x
  change algebraMap _ _ (ι _ _ (r • v)) = ((((chartIn E d he U ≫ projection E d he).app U.val.val r).val x).val) *
    algebraMap _ _ (ι _ _ v)
  rw [map_smul,Algebra.smul_def,map_mul]
  exact congrArg (fun z : ProjTwist.fiber (gradedPiece (sectionRing E d U) (sectionModule E d U)) x.val ↦
    z * algebraMap _ _ (ι (sectionRing E d U) (sectionModule E d U) v))
    (chartProjection_value U.val (sectionModule E d U) _ hh r x.val x.prop).symm

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem rawSection_transition {U V : FramedAffine E d} (a : V ≤ U) (W : (projectivization E d he).Opens)
    (v : sectionModule E d U) :
    ((twistDiagram E d he 1).map (homOfLE a).op).app W (rawSection E d he U W v) =
      rawSection E d he V W (res E d a v) := by
  have hh := ProjTwist.pushedMap_polynomialSection (chartGraded E d a) (chartIrrelevant E d a) 1
    (chartIn E d he U) (chartIn E d he V) (chartOver E d he a) W (degreeOne E d U v)
  refine hh.trans ?_
  apply congrArg (ProjTwist.polynomialSection _ 1 _)
  exact Subtype.ext (chart_generator E d a v)

theorem basisComponent_restrict {U V : FramedAffine E d} (a : V ≤ U) (v : sectionModule E d U) :
    (twist E d he 1).presheaf.map ((Opens.map (projection E d he).base).map
      (homOfLE (show V.val.val ≤ U.val.val from a))).op (basisComponent E d he U v) =
      basisComponent E d he V (res E d a v) := by
  let W := vertical E d he U
  let T := vertical E d he V
  let i : T ⟶ W := (Opens.map (projection E d he).base).map (homOfLE (show V.val.val ≤ U.val.val from a))
  let D := twistDiagram E d he 1
  let q := D.map (homOfLE a).op
  let y := basisComponent E d he U v
  apply (ConcreteCategory.bijective_of_isIso (component E d he V T)).injective
  rw [basisComponent_eval]
  have hw := congrArg (fun f : limit D ⟶ D.obj (op V) ↦ f.app T ((twist E d he 1).presheaf.map i.op y))
    (limit.w D (homOfLE a).op).symm
  have hn := congrArg (fun f : Γ(twist E d he 1,W) ⟶ Γ(D.obj (op U),T) ↦ f y)
    ((limit.π D (op U)).mapPresheaf.naturality i.op)
  calc
    _ = q.app T (component E d he U T ((twist E d he 1).presheaf.map i.op y)) := hw
    _ = q.app T ((D.obj (op U)).presheaf.map i.op (component E d he U W y)) := congrArg (fun z ↦ q.app T z) hn
    _ = q.app T (rawSection E d he U T v) := by rw [show component E d he U W y = _ from basisComponent_eval E d he U v]; rfl
    _ = _ := rawSection_transition E d he a T v

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
