/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionGrading
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveGradedQuotient

/-! # Projectivization of the polynomial completion of the normal cone

The exceptional projective normal cone of the time-zero centre is the
projective completion of the old cone. The source grading is defined
by the old positive grading and one new degree-one variable, not
transported from the conclusion. -/

@[expose] public noncomputable section
open Polynomial CategoryTheory _root_.AlgebraicGeometry
open scoped Polynomial DirectSum
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open NormalDeformation
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "P" => (normalRing I)[X]
local notation "Jt" => center I
/-- Explicit spelling used only where synthesis cannot infer the nested
quotient-ring source of a graded map. This exports no instance. -/
abbrev completionRing : CommRing P := @Polynomial.commRing (normalRing I) (Ideal.Quotient.commRing _)
attribute [local instance] completionRing

private def componentEquiv (n : ℕ) :
    completionComponent I n ≃+ normalHomogeneous Jt n where
  toFun z := ⟨conormalCompletionEquiv I z.val,(completionComponent_iff I n _).mp z.property⟩
  invFun z := ⟨(conormalCompletionEquiv I).symm z.val,(completionComponent_iff I n _).mpr
    (by simpa only [RingEquiv.apply_symm_apply] using z.property)⟩
  left_inv x := Subtype.ext ((conormalCompletionEquiv I).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((conormalCompletionEquiv I).apply_symm_apply x.val)
  map_add' x y := Subtype.ext ((conormalCompletionEquiv I).map_add x.val y.val)

theorem completion_internal : DirectSum.IsInternal (completionComponent I) := by
  classical
  let f := fun n ↦ (componentEquiv I n).toAddMonoidHom
  let d := DirectSum.map f
  have hd : Function.Bijective d :=
    ⟨(DirectSum.map_injective f).mpr (fun n ↦ (componentEquiv I n).injective),
      (DirectSum.map_surjective f).mpr (fun n ↦ (componentEquiv I n).surjective)⟩
  have hs : (conormalCompletionEquiv I).toAddMonoidHom.comp
      (DirectSum.coeAddMonoidHom (completionComponent I)) =
      (DirectSum.coeAddMonoidHom (normalHomogeneous Jt)).comp d := by
    apply DirectSum.addHom_ext
    intro n x
    simp only [AddMonoidHom.comp_apply,d,DirectSum.map_of,DirectSum.coeAddMonoidHom_of]
    rfl
  have sq (z) := DFunLike.congr_fun hs z
  constructor
  · intro x y h
    apply hd.1
    apply (normalPieces_internal Jt).1
    exact (sq x).symm.trans ((congrArg (conormalCompletionEquiv I) h).trans (sq y))
  · intro x
    obtain ⟨a,ha⟩ := (normalPieces_internal Jt).2 (conormalCompletionEquiv I x)
    obtain ⟨v,hv⟩ := hd.2 a
    refine ⟨v,(conormalCompletionEquiv I).injective ?_⟩
    exact (sq v).trans ((congrArg (DirectSum.coeAddMonoidHom (normalHomogeneous Jt)) hv).trans ha)

instance : SetLike.GradedMonoid (completionComponent I) where
  one_mem := by rw [completionComponent,pow_zero,Submodule.mem_one]; exact ⟨1,map_one _⟩
  mul_mem {m n x y} hx hy := by
    rw [completionComponent,pow_add]
    exact Submodule.mul_mem_mul hx hy

scoped instance completionGrading : GradedAlgebra (completionComponent I) :=
  (completion_internal I).gradedAlgebra

abbrev completedConeProj : Scheme.{u} := Proj (completionComponent I)

def completionToNormal : completionComponent I →+*ᵍ normalHomogeneous Jt where
  __ := (conormalCompletionEquiv I).toRingHom
  map_mem := by intro n x hx; exact (completionComponent_iff I n x).mp hx

def normalToCompletion : normalHomogeneous Jt →+*ᵍ completionComponent I where
  __ := (conormalCompletionEquiv I).symm.toRingHom
  map_mem := by
    intro n x hx
    apply (completionComponent_iff I n _).mpr
    change conormalCompletionEquiv I ((conormalCompletionEquiv I).symm x) ∈ _
    rwa [RingEquiv.apply_symm_apply]

private theorem normal_comp_completion :
    (normalToCompletion I).comp (completionToNormal I) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro z; exact (conormalCompletionEquiv I).symm_apply_apply z

private theorem completion_comp_normal :
    (completionToNormal I).comp (normalToCompletion I) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro z; exact (conormalCompletionEquiv I).apply_symm_apply z

/-- True scheme isomorphism, with the homogeneous pieces of the two
rings identified in every degree; no noetherian or regularity assumption. -/
def projectiveCompletionIso : projectivizedNormal Jt ≅ completedConeProj I where
  hom := Proj.map (completionToNormal I) (ProjectiveSpace.quotient_irrelevant _
    (conormalCompletionEquiv I).surjective)
  inv := Proj.map (normalToCompletion I) (ProjectiveSpace.quotient_irrelevant _
    (conormalCompletionEquiv I).symm.surjective)
  hom_inv_id := by simp only [← Proj.map_comp,completion_comp_normal,Proj.map_id]
  inv_hom_id := by simp only [← Proj.map_comp,normal_comp_completion,Proj.map_id]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
