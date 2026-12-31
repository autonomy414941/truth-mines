/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.ConeComplementAtInfinity
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionAffineCone

/-! # The global exceptional divisor is covered by the projective completions

Over each affine ambient open with ideal I, the genuine exceptional scheme
in the global family is Proj((gr I)[S]), with the independently defined
total grading. Its charts into the exceptional divisor are Cartesian over
the displayed ambient blowup charts. This describes the relative
projective completion scheme-theoretically (Stacks 42.53(5)). -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
local notation "J" => I.map (infinitySection X)
local notation "K" => I.ideal U
local notation "L" => center (I.ideal U)

private theorem center_quotient_ker :
    (I.map (infinitySection X)).comap (infinityBaseChart U) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L))).ker := by
  apply affineIdeal_injective
  rw [ZeroSection.affineIdeal_specMap]
  change _ = RingHom.ker (Ideal.Quotient.mk L)
  rw [Ideal.mk_ker]
  exact (Ideal.comap_symm (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv).trans
    (infinityBaseChart_center I U)

private theorem exceptional_chart_ker :
    (divisorInBlowup J).ker.comap (infinityReesChart I U) = (exceptionalEmbedding L).ker := by
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have h := (exceptional_cartesian L).isoPullback_inv_fst
  rw [divisorInBlowup,Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    Scheme.IdealSheafData.ker_subschemeι,←Scheme.IdealSheafData.comap_comp,
    infinityReesChart_over,Scheme.IdealSheafData.comap_comp,center_quotient_ker,
    ←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←h,Scheme.Hom.ker_comp_of_isIso]

def exceptionalOnInfinityChart : projectivizedNormal L ⟶ exceptional J :=
  IsClosedImmersion.lift (divisorInBlowup J) (exceptionalEmbedding L ≫ infinityReesChart I U) (by
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le]
    exact (exceptional_chart_ker I U).le)

@[reassoc] theorem exceptionalOnInfinityChart_over :
    exceptionalOnInfinityChart I U ≫ divisorInBlowup J =
      exceptionalEmbedding L ≫ infinityReesChart I U := by
  unfold exceptionalOnInfinityChart
  apply IsClosedImmersion.lift_fac

theorem exceptionalOnInfinityChart_square :
    IsPullback (exceptionalEmbedding L) (exceptionalOnInfinityChart I U)
      (infinityReesChart I U) (divisorInBlowup J) :=
  isPullback_of_isClosedImmersion (exceptionalEmbedding L) (divisorInBlowup J)
    (exceptionalOnInfinityChart I U) (infinityReesChart I U)
    (exceptionalOnInfinityChart_over I U).symm (exceptional_chart_ker I U)

instance : IsOpenImmersion (exceptionalOnInfinityChart I U) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (exceptionalOnInfinityChart_square I U) inferInstance

/-- Each chart is the Proj of the polynomial completion of the original
conormal algebra, not an arbitrary isomorphic presentation of its grading. -/
def completedConeChart : completedConeProj K ⟶ exceptional J :=
  (projectiveCompletionIso K).inv ≫ exceptionalOnInfinityChart I U

instance : IsOpenImmersion (completedConeChart I U) := by unfold completedConeChart; infer_instance

theorem completedConeChart_square :
    IsPullback ((projectiveCompletionIso K).inv ≫ exceptionalEmbedding L) (completedConeChart I U)
      (infinityReesChart I U) (divisorInBlowup J) := by
  apply (exceptionalOnInfinityChart_square I U).of_iso (projectiveCompletionIso K)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) <;> simp [completedConeChart]

/-- The entire exceptional scheme, without restricting the ambient
scheme to a single affine open or omitting the normal-cone vertex. -/
def exceptionalCompletionCover : (exceptional J).OpenCover where
  I₀ := X.affineOpens
  X U := completedConeProj (I.ideal U)
  f U := completedConeChart I U
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y ↦ ?_,inferInstance⟩
    obtain ⟨U,b,hb⟩ := exceptional_covered I y
    exact ⟨U,(Set.ext_iff.mp (range_of_pullback_square (completedConeChart_square I U).flip) y).mpr ⟨b,hb⟩⟩

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
