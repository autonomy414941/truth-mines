/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorClosedPush

/-! # Symmetry of exterior multiplication
Swapping the two scheme factors transports the entire cycle with its
integral multiplicities. This holds already over an arbitrary base. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] [_root_.AlgebraicGeometry.IsNoetherian (pullback g f)]

theorem integralExteriorCycle_swap (A : IntegralSubscheme X) (B : IntegralSubscheme Y) :
    let s := (pullbackSymmetry f g).hom
    cycleExtend (X := pullback f g) (Y := pullback g f) ⟨s,s.isClosedEmbedding.injective⟩
      (integralExteriorCycle f g A B) = integralExteriorCycle g f B A := by
  let a := A.inclusion ≫ f
  let b := B.inclusion ≫ g
  let I := subschemeProductInclusion f g A B
  let J := subschemeProductInclusion g f B A
  let s := (pullbackSymmetry f g).hom
  let := productSubschemeNoetherian f g A B
  let := productSubschemeNoetherian g f B A
  refine (cycleExtend_comp (X := pullback a b) (Y := pullback f g) (Z := pullback g f)
    ⟨I,I.isClosedEmbedding.injective⟩ ⟨s,s.isClosedEmbedding.injective⟩ (fundamentalCycle _)).trans ?_
  apply cycleExtend_fundamental_iso (I ≫ s) J (pullbackSymmetry a b)
  apply pullback.hom_ext
  · simp [I,J,s,a,b,subschemeProductInclusion,pullback.map]
  · simp [I,J,s,a,b,subschemeProductInclusion,pullback.map]

/-- The symmetry is the genuine geometric interchange isomorphism, not a
formal symmetry imposed on the target cycles. -/
theorem exteriorCycle_swap [CompactSpace X] [CompactSpace Y] (a : AlgebraicCycle X ℤ) (b : AlgebraicCycle Y ℤ) :
    let s := (pullbackSymmetry f g).hom
    cycleExtend (X := pullback f g) (Y := pullback g f) ⟨s,s.isClosedEmbedding.injective⟩
      (exteriorCycle f g a b) = exteriorCycle g f b a := by
  dsimp only
  induction a using cycle_induction_on with
  | z => simp
  | add a c ha hc => simp only [map_add,AddMonoidHom.add_apply,ha,hc]
  | sg x n =>
    induction b using cycle_induction_on with
    | z => simp
    | add b c hb hc => simp only [map_add,AddMonoidHom.add_apply,hb,hc]
    | sg y m =>
      rw [exteriorCycle_point_pair,exteriorCycle_point_pair,map_zsmul,integralExteriorCycle_swap,mul_comm]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
