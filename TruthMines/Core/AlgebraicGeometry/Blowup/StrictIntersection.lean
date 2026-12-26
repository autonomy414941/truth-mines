/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ClosedBaseComparison
public import TruthMines.Core.AlgebraicGeometry.Blowup.InfinityFamily

/-! # The exceptional divisor on the strict infinity section

In the whole projective blowup family at infinity, the intersection
of the strict section and the exceptional divisor is exactly the
exceptional divisor on the original blowup, with its actual scheme
structure (Stacks 42.53(3)). -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

theorem strictCenter_pullback :
    (I.map (infinitySection X)).comap (infinitySection X) = I := by
  let g := I.subschemeι
  let h := infinitySection X
  have S : IsPullback g (𝟙 _) h (g ≫ h) := IsPullback.of_vert_isIso_mono ⟨by simp⟩
  change (g ≫ h).ker.comap h = I
  rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←S.isoPullback_inv_fst,
    Scheme.Hom.ker_comp_of_isIso,I.ker_subschemeι]

/-- The closed transform of infinity is the blowup of the *original*
scheme in its original centre. -/
def strictInInfinity : scheme I ⟶ infinityBlowup I :=
  (eqToIso (congrArg scheme (strictCenter_pullback I).symm)).hom ≫
    baseChangeMap (I.map (infinitySection X)) (infinitySection X)

instance : IsClosedImmersion (strictInInfinity I) := by
  let : IsClosedImmersion (baseChangeMap (I.map (infinitySection X)) (infinitySection X)) :=
    closed_base_comparison _ _
  unfold strictInInfinity
  infer_instance

private theorem transport_over {A B : X.IdealSheafData} (eq : A = B) :
    (eqToIso (congrArg scheme eq)).hom ≫ projection B = projection A := by
  subst B
  simp

@[reassoc (attr := simp)]
theorem strictInInfinity_over :
    strictInInfinity I ≫ projection (I.map (infinitySection X)) =
      projection I ≫ infinitySection X := by
  rw [strictInInfinity,Category.assoc,baseChangeMap_projection,←Category.assoc,transport_over]
  all_goals exact (strictCenter_pullback I).symm

private theorem exceptional_on_strict :
    (divisorInBlowup (I.map (infinitySection X))).ker.comap (strictInInfinity I) =
      (divisorInBlowup I).ker := by
  simp only [divisorInBlowup,Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    Scheme.IdealSheafData.ker_subschemeι]
  rw [←Scheme.IdealSheafData.comap_comp,strictInInfinity_over,
    Scheme.IdealSheafData.comap_comp,strictCenter_pullback]

def strictExceptionalInclusion : exceptional I ⟶ exceptional (I.map (infinitySection X)) :=
  IsClosedImmersion.lift (divisorInBlowup (I.map (infinitySection X))) (divisorInBlowup I ≫ strictInInfinity I) (by
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le]
    exact (exceptional_on_strict I).le)

private theorem strictExceptionalInclusion_over :
    strictExceptionalInclusion I ≫ divisorInBlowup (I.map (infinitySection X)) =
      divisorInBlowup I ≫ strictInInfinity I := by
  unfold strictExceptionalInclusion
  apply IsClosedImmersion.lift_fac

/-- The scheme-theoretic intersection in the *global projective family*. -/
theorem strictExceptional_cartesian :
    IsPullback (divisorInBlowup I) (strictExceptionalInclusion I) (strictInInfinity I)
      (divisorInBlowup (I.map (infinitySection X))) :=
  isPullback_of_isClosedImmersion (divisorInBlowup I) (divisorInBlowup (I.map (infinitySection X)))
    (strictExceptionalInclusion I) (strictInInfinity I) (strictExceptionalInclusion_over I).symm
    (exceptional_on_strict I)

instance : IsClosedImmersion (strictExceptionalInclusion I) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (strictExceptional_cartesian I) inferInstance

end TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
end
