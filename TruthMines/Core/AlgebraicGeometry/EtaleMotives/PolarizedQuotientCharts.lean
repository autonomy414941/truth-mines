/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TautologicalQuotientDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectivizationBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChangeBase
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalEpimorphism

/-! # Polarized quotient charts over an arbitrary base change

The homogeneous maps, not independent choices of trivializations, give
the comparison at each affine chart. Its compatibility with the universal
epimorphism is the criterion used to descend to the whole scheme.
-/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
open Relative TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

omit [IsAffineHom (pullback.diagonal (terminal.from X))] [IsAffineHom (pullback.diagonal (terminal.from Y))] in
theorem pairSourceCover :
    ⨆ A : Pair f E d, (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed).opensRange = ⊤ := by
  apply top_unique
  intro x _
  let y := projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) x
  obtain ⟨A,hA,_,_⟩ := exists_pair f E d h y (Opens.mem_top y) (Opens.mem_top (f y))
  apply Opens.mem_iSup.mpr
  exact ⟨A,by rw [chartRange]; exact hA⟩

/-- The original quotient pulled back to the same source as the universal
quotient of the pulled vector sheaf. -/
def pulledQuotient :
    (Scheme.Modules.pullback (projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h))).obj
      ((Scheme.Modules.pullback f).obj E) ⟶ (Scheme.Modules.pullback (map f E d h)).obj (twist E d h 1) :=
  let π := projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)
  let ρ := projection E d h
  let γ := map f E d h
  let c := Scheme.Modules.pullbackComp π f ≪≫ Scheme.Modules.pullbackCongr (cartesian f E d h).w.symm ≪≫
    (Scheme.Modules.pullbackComp γ ρ).symm
  c.hom.app E ≫ (Scheme.Modules.pullback γ).map (tautologicalQuotient E d h)

instance epi_pulledQuotient : Epi (pulledQuotient f E d h) := by
  let := (Scheme.Modules.pullbackPushforwardAdjunction (map f E d h)).isLeftAdjoint
  dsimp only [pulledQuotient]
  infer_instance

/-- On each simultaneous pair, the comparison induced by the actual map on
homogeneous fractions, for every nonnegative twist. -/
def polarizationOnPair (n : ℕ) (A : Pair f E d) :
    (Scheme.Modules.pullback (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed)).obj
      ((Scheme.Modules.pullback (map f E d h)).obj (twist E d h n)) ≅
    (Scheme.Modules.pullback (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed)).obj
      (twist ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) := by
  let γ := map f E d h
  let j := chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed
  let i := chartIn E d h A.target
  let a := A.chartMap
  let c := Scheme.Modules.pullbackComp j γ ≪≫ Scheme.Modules.pullbackCongr (map_on_chart f E d h A) ≪≫
    (Scheme.Modules.pullbackComp a i).symm
  haveI : IsIso (ProjTwist.mapPullback A.graded A.irrelevant n) :=
    isIso_mapPullback_fromSymmetric (sectionRing E d A.target) (sectionModule E d A.target)
      A.graded A.irrelevant n
  exact c.app (twist E d h n) ≪≫ (Scheme.Modules.pullback a).mapIso (twistOnChart E d h n A.target) ≪≫
    asIso (ProjTwist.mapPullback A.graded A.irrelevant n) ≪≫
    (twistOnChart ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n A.framed).symm

omit [IsAffineHom (pullback.diagonal (terminal.from X))] [IsAffineHom (pullback.diagonal (terminal.from Y))] in
/-- On an arbitrary open in an affine pair the actual chart map carries the
homogeneous section of a vector to the section of the pulled vector. -/
theorem polarization_generator (A : Pair f E d)
    (U : (Proj (gradedPiece (sectionRing E d A.target) (sectionModule E d A.target))).Opens)
    (v : sectionModule E d A.target) :
    (ProjTwist.mapPullback A.graded A.irrelevant 1).app (A.chartMap ⁻¹ᵁ U)
      (pullModuleSection A.chartMap _ U
        (ProjTwist.polynomialSection _ 1 (op U) (degreeOne E d A.target v))) =
    ProjTwist.polynomialSection _ 1 (op (A.chartMap ⁻¹ᵁ U))
      (degreeOne ((Scheme.Modules.pullback f).obj E) d A.framed
        (pullSections f A.target.val.val A.source.val A.property v)) := by
  have he : A.graded.gradedAddHom 1 (degreeOne E d A.target v) =
      degreeOne ((Scheme.Modules.pullback f).obj E) d A.framed
        (pullSections f A.target.val.val A.source.val A.property v) :=
    Subtype.ext (A.graded_generator v)
  exact (ProjTwist.mapPullback_section A.graded A.irrelevant 1 U (degreeOne E d A.target v)).trans
    (congrArg (ProjTwist.polynomialSection _ 1 (op (A.chartMap ⁻¹ᵁ U))) he)

/-- Local identifications which preserve the true universal quotient
descend globally. No unmarked local isomorphism is used to infer this. -/
theorem existsTwistIsoOfQuotients
    (hh : ∀ A : Pair f E d,
      (Scheme.Modules.pullback (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed)).map (pulledQuotient f E d h) ≫
      (polarizationOnPair f E d h 1 A).hom =
      (Scheme.Modules.pullback (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed)).map
        (tautologicalQuotient ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h))) :
    ∃ e : (Scheme.Modules.pullback (map f E d h)).obj (twist E d h 1) ≅
      twist ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) 1,
      pulledQuotient f E d h ≫ e.hom = tautologicalQuotient ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) := by
  let j (A : Pair f E d) := chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed
  let := normalEpiOfEpi (pulledQuotient f E d h)
  let := normalEpiOfEpi (tautologicalQuotient ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h))
  exact ChartDescent.quotientIsoOfLocalComparison (fun A ↦ Scheme.Modules.pullback (j A))
    (ChartDescent.faithful_chart_pullbacks j (pairSourceCover f E d h))
    (pulledQuotient f E d h) (tautologicalQuotient ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h))
    (polarizationOnPair f E d h 1) hh

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
