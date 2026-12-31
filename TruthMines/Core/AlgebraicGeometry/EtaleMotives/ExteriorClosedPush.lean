/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorPresentation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedCycleMaps

/-! # Exterior cycles commute with the two closed inclusions
The proof works over an arbitrary common base. It accounts for the whole
scheme-theoretic product, not an identification just of its support.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
variable [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]
variable (A : IntegralSubscheme X) (B : IntegralSubscheme Y)

local instance innerNoeth :
    _root_.AlgebraicGeometry.IsNoetherian (pullback (A.inclusion ≫ f) (B.inclusion ≫ g)) :=
  productSubschemeNoetherian f g A B

/-- Extension of an integral exterior cycle along a product of closed
inclusions equals the exterior cycle of the composed presentations. -/
theorem integralExteriorCycle_closedPush (C : IntegralSubscheme A.carrier) (D : IntegralSubscheme B.carrier) :
    let I := subschemeProductInclusion f g A B
    cycleExtend (X := pullback (A.inclusion ≫ f) (B.inclusion ≫ g)) (Y := pullback f g)
      ⟨I,I.isClosedEmbedding.injective⟩ (integralExteriorCycle (A.inclusion ≫ f) (B.inclusion ≫ g) C D) =
      integralExteriorCycle f g (C.compClosed A.inclusion) (D.compClosed B.inclusion) := by
  let I := subschemeProductInclusion f g A B
  let J := subschemeProductInclusion (A.inclusion ≫ f) (B.inclusion ≫ g) C D
  let H := subschemeProductInclusion f g (C.compClosed A.inclusion) (D.compClosed B.inclusion)
  let e := pullback.congrHom (Category.assoc C.inclusion A.inclusion f).symm
    (Category.assoc D.inclusion B.inclusion g).symm
  let := productSubschemeNoetherian (A.inclusion ≫ f) (B.inclusion ≫ g) C D
  let := productSubschemeNoetherian f g (C.compClosed A.inclusion) (D.compClosed B.inclusion)
  dsimp only
  refine (cycleExtend_comp (X := pullback (C.inclusion ≫ A.inclusion ≫ f) (D.inclusion ≫ B.inclusion ≫ g))
    (Y := pullback (A.inclusion ≫ f) (B.inclusion ≫ g)) (Z := pullback f g)
    ⟨J,J.isClosedEmbedding.injective⟩ ⟨I,I.isClosedEmbedding.injective⟩ (fundamentalCycle _)).trans ?_
  apply cycleExtend_fundamental_iso (J ≫ I) H e
  apply pullback.hom_ext
  · simp [J,I,H,e,subschemeProductInclusion,pullback.map,IntegralSubscheme.compClosed]
  · simp [J,I,H,e,subschemeProductInclusion,pullback.map,IntegralSubscheme.compClosed]

private abbrev pointBasis (T : Scheme.{u}) [CompactSpace T] (t : T) (n : ℤ) : AlgebraicCycle T ℤ :=
  (cycleFiniteEquiv T).symm (Finsupp.single t n)

private theorem closedExtend_single {V T : Scheme.{u}} [CompactSpace V] [CompactSpace T]
    (e : V ↪ T) (v : V) (n : ℤ) : cycleExtend e (pointBasis V v n) = pointBasis T (e v) n := by
  apply (cycleFiniteEquiv T).injective
  simp [pointBasis,cycleExtend,Finsupp.mapDomain_single]

theorem cycle_induction_on {T : Scheme.{u}} [CompactSpace T] {P : AlgebraicCycle T ℤ → Prop}
    (a : AlgebraicCycle T ℤ) (z : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (sg : ∀ t n, P ((cycleFiniteEquiv T).symm (Finsupp.single t n))) : P a := by
  obtain ⟨w,rfl⟩ := (cycleFiniteEquiv T).symm.surjective a
  induction w using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using z
  | add a b ha hb => simpa only [map_add] using add _ _ ha hb
  | single s n => exact sg s n

/-- Bilinear exterior multiplication is natural for two closed integral
presentations. Input cycles on the closed factors can have any degree. -/
theorem exteriorCycle_closedPush [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (a : AlgebraicCycle A.carrier ℤ) (b : AlgebraicCycle B.carrier ℤ) :
    let I := subschemeProductInclusion f g A B
    cycleExtend (X := pullback (A.inclusion ≫ f) (B.inclusion ≫ g)) (Y := pullback f g)
      ⟨I,I.isClosedEmbedding.injective⟩ (exteriorCycle (A.inclusion ≫ f) (B.inclusion ≫ g) a b) =
    exteriorCycle f g (cycleExtend ⟨A.inclusion,A.inclusion.isClosedEmbedding.injective⟩ a)
      (cycleExtend ⟨B.inclusion,B.inclusion.isClosedEmbedding.injective⟩ b) := by
  let I := subschemeProductInclusion f g A B
  let ie : (pullback (A.inclusion ≫ f) (B.inclusion ≫ g) : Scheme.{u}) ↪ (pullback f g : Scheme.{u}) :=
    ⟨I,I.isClosedEmbedding.injective⟩
  let ae : A.carrier ↪ X := ⟨A.inclusion,A.inclusion.isClosedEmbedding.injective⟩
  let be : B.carrier ↪ Y := ⟨B.inclusion,B.inclusion.isClosedEmbedding.injective⟩
  change cycleExtend ie (exteriorCycle _ _ a b) = exteriorCycle f g (cycleExtend ae a) (cycleExtend be b)
  induction a using cycle_induction_on with
  | z => simp
  | add a c ha hc => simp only [map_add,AddMonoidHom.add_apply,ha,hc]
  | sg x n =>
    induction b using cycle_induction_on with
    | z => simp
    | add b c hb hc => simp only [map_add,hb,hc]
    | sg y m =>
      rw [exteriorCycle_point_pair,closedExtend_single,closedExtend_single,exteriorCycle_point_pair,map_zsmul]
      congr 1
      rw [integralExteriorCycle_closedPush]
      let C := (pointClosure A.carrier x).compClosed A.inclusion
      let D := (pointClosure B.carrier y).compClosed B.inclusion
      have hC : C.inclusion (genericPoint C.carrier) = ae x :=
        congrArg A.inclusion (pointClosure_generic x)
      have hD : D.inclusion (genericPoint D.carrier) = be y :=
        congrArg B.inclusion (pointClosure_generic y)
      simpa only [hC,hD] using integralExteriorCycle_eq_point_pair f g C D

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
