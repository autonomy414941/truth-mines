/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AffineConeInFamily
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneEquation
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalRegular

/-! # The scheme and regular section at infinity on a completed normal cone
No integrality of the cone is used: the polynomial coordinate is a genuine
nonzero divisor already on the possibly nonreduced total graded algebra. -/
@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Polynomial HomogeneousLocalization
open scoped Polynomial nonZeroDivisors
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
attribute [local instance] completionRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

def completedLinearForm (b : center I) : completionComponent I 1 :=
  ⟨normalToCompletion I (initialFormMap (center I) (parameter (center I) b)),
    (normalToCompletion I).map_mem ((initialFormMap (center I)).map_mem (parameter_mem _ _))⟩

theorem completedLinear_cover :
    ⨆ b : center I, Proj.basicOpen (completionComponent I) (completedLinearForm I b).val = ⊤ := by
  apply top_unique
  intro x _
  let g := (projectiveCompletionIso I).inv
  have h : g x ∈ ⨆ b : center I, Proj.basicOpen (normalHomogeneous (center I))
      (initialFormMap (center I) (parameter (center I) b)) := by
    rw [image_parameters_cover]; trivial
  obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨b,hb⟩

private theorem chartRatio_regular {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G] (a h : G 1)
    (hh : h.val ∈ nonZeroDivisors A) : ProjTwist.ratio a h ∈ nonZeroDivisors (Away G a.val) := by
  let B := Localization.Away a.val
  have hb : algebraMap A B h.val ∈ nonZeroDivisors B :=
    IsLocalization.nonZeroDivisors_le_comap (S := B) (Submonoid.powers a.val) hh
  let q := ProjTwist.ratio a h
  have hq : q.val * algebraMap A B (a.val^1) = algebraMap A B h.val := by
    change (Away.mk G a.prop 1 h.val _).val * _ = _
    rw [Away.val_mk,Localization.mk_eq_mk'_apply]
    exact IsLocalization.mk'_spec _ _ _
  have hp : q.val * algebraMap A B (a.val^1) ∈ nonZeroDivisors B := by rw [hq]; exact hb
  have ht : q.val ∈ nonZeroDivisors B := (mul_mem_nonZeroDivisors.mp hp).1
  apply mem_nonZeroDivisors_iff_left.mpr
  intro v e
  apply HomogeneousLocalization.val_injective
  have hv := congrArg HomogeneousLocalization.val e
  rw [HomogeneousLocalization.val_mul,HomogeneousLocalization.val_zero] at hv
  simpa only [HomogeneousLocalization.val_zero] using mem_nonZeroDivisors_iff_left.mp ht v.val hv

/-- The actual local equation of P(C)⊂P(C⊕O) is regular on every
degree-one projective chart, even over nonreduced rings. -/
theorem completedInfinityRatio_regular (a : completionComponent I 1) :
    ProjTwist.ratio a (⟨X,completionVariable_mem_one I⟩ : completionComponent I 1) ∈
      nonZeroDivisors (Away (completionComponent I) a.val) :=
  chartRatio_regular (completionComponent I) a _ (Polynomial.X_mem_nonZeroDivisors (R := normalRing I))

/-- Intrinsic positive twisting module on the completed affine-cone chart. -/
abbrev completedTwist : (completedConeProj I).Modules :=
  ProjTwist.moduleSheaf (completionComponent I) 1

theorem completedTwist_line : IsRankOneSchemeModule (completedTwist I) :=
  ProjTwist.isLine (completionComponent I) (completedLinearForm I) (completedLinear_cover I) 1

def completedTimeSection : Γ(completedTwist I,⊤) :=
  ProjTwist.polynomialSection (completionComponent I) 1 (op ⊤) ⟨X,completionVariable_mem_one I⟩

/-- The canonical hyperplane section cuts out the actual graded quotient
scheme, not just its topological support. -/
theorem completedInfinity_zeroScheme [AlgebraicGeometry.IsNoetherian (completedConeProj I)] :
    sectionZeroIdeal (X := completedConeProj I) (M := completedTwist I) (completedTwist_line I)
      (completedTimeSection I) = (hyperplaneInclusion I).ker := by
  let : AlgebraicGeometry.IsNoetherian (Proj (completionComponent I)) := inferInstanceAs
    (AlgebraicGeometry.IsNoetherian (completedConeProj I))
  have h0 := @ProjTwist.zeroIdeal_eq_projective_kernel ((normalRing I)[X]) (normalRing I)
    (Submodule (R ⧸ I) ((normalRing I)[X])) (Submodule (R ⧸ I) (normalRing I))
    (completionRing I) (Ideal.Quotient.commRing _) _ _ _ _ (completionComponent I)
    (normalHomogeneous I) _ _ (inferInstanceAs (AlgebraicGeometry.IsNoetherian (completedConeProj I)))
    (center I) (completedLinearForm I) (completedLinear_cover I) (cutGraded I)
    (cutGraded_surjective I) ⟨X,completionVariable_mem_one I⟩ (cutGraded_kernel I)
  unfold completedTimeSection hyperplaneInclusion
  exact h0
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
