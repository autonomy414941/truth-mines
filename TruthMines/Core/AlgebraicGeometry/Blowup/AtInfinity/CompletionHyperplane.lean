/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.ProjectiveCompletion
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionCoefficients

/-! # The hyperplane at infinity in the completed cone

Evaluation of the new degree-one coordinate at zero cuts out precisely
the original projectivized normal cone as a closed subscheme. -/

@[expose] public noncomputable section
open Polynomial CategoryTheory _root_.AlgebraicGeometry
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
attribute [local instance] completionRing
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open NormalDeformation
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "P" => (normalRing I)[X]

def cutTime : P →ₐ[R ⧸ I] normalRing I :=
  (Polynomial.aeval (R := normalRing I) (0 : normalRing I)).restrictScalars (R ⧸ I)

@[simp] theorem cutTime_C (v : normalRing I) : cutTime I (C v) = v := Polynomial.eval_C ..
@[simp] theorem cutTime_X : cutTime I X = 0 := Polynomial.eval_X ..

theorem cutTime_component (n : ℕ) :
    (completionComponent I n).map (cutTime I).toLinearMap = normalHomogeneous I n := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    have h := ((completionComponent_coeff_iff I n p).mp hp).1 0 (Nat.zero_le n)
    change p.eval 0 ∈ _
    simpa only [Nat.sub_zero,coeff_zero_eq_eval_zero] using h
  · intro v hv
    exact ⟨C v,C_mem_component I hv,cutTime_C I v⟩

def cutGraded : completionComponent I →+*ᵍ normalHomogeneous I where
  __ := (cutTime I).toRingHom
  map_mem := by
    intro n x hx
    rw [←cutTime_component]
    exact ⟨x,hx,rfl⟩

theorem cutGraded_surjective : Function.Surjective (cutGraded I) :=
  fun x ↦ ⟨C x,cutTime_C I x⟩

theorem cutGraded_kernel : RingHom.ker (cutGraded I).toRingHom = Ideal.span ({X} : Set P) := by
  change RingHom.ker (Polynomial.evalRingHom (0 : normalRing I)) = _
  simpa only [map_zero,sub_zero] using Polynomial.ker_evalRingHom (0 : normalRing I)

def hyperplaneInclusion : projectivizedNormal I ⟶ completedConeProj I :=
  Proj.map (cutGraded I) (ProjectiveSpace.quotient_irrelevant _ (cutGraded_surjective I))

instance : IsClosedImmersion (hyperplaneInclusion I) :=
  ProjectiveSpace.isClosedImmersion_projMap _ (cutGraded_surjective I)

/-- The affine-cone chart is precisely the open complement of the
original projectivized cone. The closed map above is scheme-theoretic. -/
theorem hyperplane_range_complement (x : completedConeProj I) :
    x ∈ Set.range (hyperplaneInclusion I) ↔ x ∉ Proj.basicOpen (completionComponent I) X := by
  rw [hyperplaneInclusion,ProjectiveSpace.mem_range_projMap,cutGraded_kernel,Ideal.span_le,
    Set.singleton_subset_iff,Proj.mem_basicOpen,not_not]
  · rfl
  · exact cutGraded_surjective I

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
