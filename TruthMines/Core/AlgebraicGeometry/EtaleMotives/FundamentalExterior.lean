/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowExterior

/-! # Computations of the exterior product on fundamental classes
A product of the two entire integral schemes gives the fundamental cycle
of their full, possibly reducible or nonreduced product. The base field
acts as the exterior unit through the geometric projection isomorphism. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y S : Scheme.{u}}

private theorem extend_identity_fundamental (T : Scheme.{u}) [_root_.AlgebraicGeometry.IsNoetherian T] :
    cycleExtend (X := T) (Y := T) ⟨𝟙 T,(show T ⟶ T from 𝟙 T).isClosedEmbedding.injective⟩
      (fundamentalCycle T) = fundamentalCycle T := by
  ext t
  exact cycleExtend_apply_image (X := T) (Y := T) _ _ t

/-- The entire scheme fibre product, including its nilpotents and all its
components, is the product of the fundamental cycles of integral factors. -/
theorem exteriorCycle_fundamental_pair [IsIntegral X] [IsIntegral Y]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ S) (g : Y ⟶ S) [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] :
    exteriorCycle f g (fundamentalCycle X) (fundamentalCycle Y) = fundamentalCycle (pullback f g : Scheme.{u}) := by
  let A := IntegralSubscheme.whole X
  let B := IntegralSubscheme.whole Y
  let I := subschemeProductInclusion f g A B
  have : IsIso A.inclusion := inferInstanceAs (IsIso (𝟙 X))
  have : IsIso B.inclusion := inferInstanceAs (IsIso (𝟙 Y))
  have : IsIso I := by dsimp only [I,subschemeProductInclusion]; infer_instance
  rw [fundamentalCycle_eq_pointBasisOne X,fundamentalCycle_eq_pointBasisOne Y,
    exteriorCycle_point_pair,mul_one,one_smul]
  change integralExteriorCycle f g (pointClosure X (A.inclusion (genericPoint A.carrier)))
      (pointClosure Y (B.inclusion (genericPoint B.carrier))) = _
  rw [← integralExteriorCycle_eq_point_pair f g A B]
  exact (cycleExtend_fundamental_iso I (𝟙 _) (asIso I) (Category.comp_id _)).trans (extend_identity_fundamental _)

/-- Actual projection identifies product with the unit scheme with the
original cycle, for arbitrary integral coefficients, not just on its support. -/
theorem exteriorCycle_base_field_unit {K : Type u} [Field K] [_root_.AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Spec (.of K)) [_root_.AlgebraicGeometry.IsNoetherian (pullback f (𝟙 _))]
    (a : AlgebraicCycle X ℤ) :
    let π := pullback.fst f (𝟙 _)
    cycleExtend (X := pullback f (𝟙 _)) (Y := X) ⟨π,π.isClosedEmbedding.injective⟩
      (exteriorCycle f (𝟙 _) a (fundamentalCycle (Spec (.of K)))) = a := by
  let T := Spec (.of K)
  let B := IntegralSubscheme.whole T
  let π := pullback.fst f (𝟙 T)
  let pe : (pullback f (𝟙 T) : Scheme.{u}) ↪ X := ⟨π,π.isClosedEmbedding.injective⟩
  let b := fundamentalCycle T
  change cycleExtend pe (exteriorCycle f (𝟙 T) a b) = a
  induction a using cycle_induction_on with
  | z => simp
  | add a c ha hc => simp only [map_add,AddMonoidHom.add_apply,ha,hc]
  | sg x n =>
    let A := pointClosure X x
    let I := subschemeProductInclusion f (𝟙 T) A B
    let r := pullback.fst (A.inclusion ≫ f) (B.inclusion ≫ 𝟙 T)
    let := productSubschemeNoetherian f (𝟙 T) A B
    have : IsIso B.inclusion := inferInstanceAs (IsIso (𝟙 T))
    have : IsIso r := by dsimp only [r]; infer_instance
    have h : integralExteriorCycle f (𝟙 T) A (pointClosure T (genericPoint T)) = integralExteriorCycle f (𝟙 T) A B := by
      have ha : A.inclusion (genericPoint A.carrier) = x := pointClosure_generic x
      have hb : B.inclusion (genericPoint B.carrier) = genericPoint T := rfl
      simpa only [ha,hb] using (integralExteriorCycle_eq_point_pair f (𝟙 T) A B).symm
    have hs : cycleExtend pe (integralExteriorCycle f (𝟙 T) A B) = pointBasisOne X x := by
      refine (cycleExtend_comp (X := pullback (A.inclusion ≫ f) (B.inclusion ≫ 𝟙 T)) (Y := pullback f (𝟙 T)) (Z := X)
        ⟨I,I.isClosedEmbedding.injective⟩ pe (fundamentalCycle _)).trans ?_
      refine (cycleExtend_fundamental_iso (I ≫ π) A.inclusion (asIso r) (pullback.lift_fst ..).symm).trans ?_
      rw [fundamentalCycle_eq_pointBasisOne A.carrier]
      apply (cycleFiniteEquiv X).injective
      simp [pointBasisOne,cycleExtend,Finsupp.mapDomain_single,A,pointClosure_generic]
    rw [show b = pointBasisOne T (genericPoint T) from fundamentalCycle_eq_pointBasisOne T,
      exteriorCycle_point_pair,mul_one,map_zsmul,h,hs]
    apply (cycleFiniteEquiv X).injective
    simp [pointBasisOne,Finsupp.smul_single]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
