/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ExteriorPrincipal
public import TruthMines.Core.Geometry.EtaleMotives.ExteriorClosedPush
public import TruthMines.Core.Geometry.EtaleMotives.ChowRestriction

/-! # Exterior multiplication preserves rational equivalence
The product is taken in the actual ambient fibre product. No closed
presentation of a component is fixed in advance.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- The subgroup of underlying cycles represented by rational equivalences
in degree `k`. This changes no relation, only forgets the degree witness. -/
def relationCycles {T : Scheme.{u}} [AlgebraicGeometry.IsNoetherian T] (δ : CycleDimensionFunction T)
    (k : ℤ) : AddSubgroup (AlgebraicCycle T ℤ) := (rationalEquivalences δ k).map (degreeCycles δ k).subtype

theorem mem_relationCycles_iff {T : Scheme.{u}} [AlgebraicGeometry.IsNoetherian T] (δ : CycleDimensionFunction T)
    (k : ℤ) (c : degreeCycles δ k) : c.val ∈ relationCycles δ k ↔ c ∈ rationalEquivalences δ k := by
  constructor
  · rintro ⟨d,hd,he⟩
    exact (Subtype.ext he : d = c) ▸ hd
  · exact fun h ↦ ⟨c,h,rfl⟩

/-- Closed pushforward carries the underlying genuine relations, whenever
the two supplied dimension functions agree along the immersion. -/
theorem relationCycles_closed {U T : Scheme.{u}} [AlgebraicGeometry.IsNoetherian U] [AlgebraicGeometry.IsNoetherian T]
    (i : U ⟶ T) [IsClosedImmersion i] (δU : CycleDimensionFunction U) (δT : CycleDimensionFunction T)
    (k : ℤ) (hi : δT.onClosed i = δU) (a : AlgebraicCycle U ℤ) (ha : a ∈ relationCycles δU k) :
    cycleExtend (X := U) (Y := T) ⟨i,i.isClosedEmbedding.injective⟩ a ∈ relationCycles δT k := by
  subst δU
  obtain ⟨d,hd,rfl⟩ := ha
  exact ⟨closedGradedPush i δT k d,closedGradedPush_preserves i δT k hd,rfl⟩

theorem ofField_congr {T : Scheme.{u}} {a b : T ⟶ Spec (.of K)} [LocallyOfFiniteType a]
    [LocallyOfFiniteType b] (e : a = b) : CycleDimensionFunction.ofField a = CycleDimensionFunction.ofField b := by
  subst b
  rfl

variable (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian (pullback f g)]

/-- The native integral cycle of one point, with coefficient one. -/
abbrev pointBasisOne (T : Scheme.{u}) [CompactSpace T] (x : T) : AlgebraicCycle T ℤ :=
  (cycleFiniteEquiv T).symm (Finsupp.single x 1)

/-- The integral fundamental cycle is precisely the point cycle of the generic point. -/
theorem fundamentalCycle_eq_pointBasisOne (T : Scheme.{u}) [IsIntegral T] [AlgebraicGeometry.IsNoetherian T] :
    fundamentalCycle T = pointBasisOne T (genericPoint T) := by
  ext t
  change fundamentalCycle T t = Finsupp.single (genericPoint T) (1:ℤ) t
  rw [fundamentalCycle_of_integral,Finsupp.single_apply]
  split_ifs <;> simp_all

private theorem extend_fundamental (B : IntegralSubscheme Y) :
    cycleExtend (X := B.carrier) (Y := Y) ⟨B.inclusion,B.inclusion.isClosedEmbedding.injective⟩
      (fundamentalCycle B.carrier) = pointBasisOne Y (B.inclusion (genericPoint B.carrier)) := by
  rw [fundamentalCycle_eq_pointBasisOne B.carrier]
  apply (cycleFiniteEquiv Y).injective
  simp [pointBasisOne,cycleExtend,Finsupp.mapDomain_single]

/-- A full principal divisor on an arbitrary integral closed subscheme
times any point's cycle is rationally equivalent to zero, in the correct
degree and on the native product scheme. -/
theorem exterior_divisor_point_relation (i j : ℤ) (W : IntegralSubscheme X)
    (hw : (CycleDimensionFunction.ofField f).dim (W.inclusion (genericPoint W.carrier)) = i+1)
    (q : W.carrier.functionField) (hq : q ≠ 0) (y : Y) (hy : (CycleDimensionFunction.ofField g).dim y = j) :
    exteriorCycle f g (W.divisor q) (pointBasisOne Y y) ∈ relationCycles (.ofField (pullback.fst f g ≫ f)) (i+j) := by
  let Z := pointClosure Y y
  let a := W.inclusion ≫ f
  let b := Z.inclusion ≫ g
  let I := subschemeProductInclusion f g W Z
  let h := pullback.fst f g ≫ f
  let p := pullback.fst a b
  let r := p ≫ a
  let := productSubschemeNoetherian f g W Z
  have he : I ≫ h = r := by
    change I ≫ pullback.fst f g ≫ f = _
    rw [← Category.assoc, show I ≫ pullback.fst f g = p ≫ W.inclusion from pullback.lift_fst ..,Category.assoc]
  have eδ : (CycleDimensionFunction.ofField h).onClosed I = .ofField r := (ofField_onClosed I h).trans (ofField_congr he)
  have hW : (CycleDimensionFunction.ofField a).dim (genericPoint W.carrier) = i+1 :=
    (congrArg (fun δ : CycleDimensionFunction W.carrier ↦ δ.dim (genericPoint W.carrier)) (ofField_onClosed W.inclusion f)).symm.trans hw
  have hZ : (CycleDimensionFunction.ofField b).dim (genericPoint Z.carrier) = j :=
    (congrArg (fun δ : CycleDimensionFunction Z.carrier ↦ δ.dim (genericPoint Z.carrier)) (ofField_onClosed Z.inclusion g)).symm.trans
      ((congrArg (CycleDimensionFunction.ofField g).dim (pointClosure_generic y)).trans hy)
  have hd (η : genericPoints (pullback a b : Scheme.{u})) :
      (CycleDimensionFunction.ofField r).dim η.val = i+j+1 := by
    have hh := pureFieldDimension_product_integral a b η
    change _ = (((pointTranscendenceDegree a (genericPoint W.carrier)).toNat + (pointTranscendenceDegree b (genericPoint Z.carrier)).toNat : ℕ):ℤ) at hh
    rw [Nat.cast_add] at hh
    change ((pointTranscendenceDegree a _).toNat : ℤ) = _ at hW
    change ((pointTranscendenceDegree b _).toNat : ℤ) = _ at hZ
    exact hh.trans (by rw [hW,hZ]; omega)
  obtain ⟨c,hc,hr⟩ := flatComponentDivisor_is_relation p (.ofField r) (i+j) hd q hq
  have hi : exteriorCycle a b (principalCycle q) (fundamentalCycle Z.carrier) ∈ relationCycles (.ofField r) (i+j) :=
    ⟨c,hr,hc.trans (exterior_principal_fundamental_eq a b q hq).symm⟩
  have hpush := relationCycles_closed I (.ofField r) (.ofField h) (i+j) eδ _ hi
  rw [exteriorCycle_closedPush f g W Z,extend_fundamental Z,show Z.inclusion (genericPoint Z.carrier) = y from pointClosure_generic y] at hpush
  exact hpush

/-- Every graded cycle may occur in the second argument; it need not be
integral, effective, or equidimensional as an ambient scheme. -/
theorem exterior_divisor_preserves_left (i j : ℤ) (W : IntegralSubscheme X)
    (hw : (CycleDimensionFunction.ofField f).dim (W.inclusion (genericPoint W.carrier)) = i+1)
    (q : W.carrier.functionField) (hq : q ≠ 0) (b : degreeCycles (.ofField g) j) :
    exteriorCycle f g (W.divisor q) b.val ∈ relationCycles (.ofField (pullback.fst f g ≫ f)) (i+j) := by
  let H := relationCycles (.ofField (pullback.fst f g ≫ f)) (i+j)
  let v := (cycleFiniteEquiv Y) b.val
  let E := (exteriorCycle f g (W.divisor q)).comp (cycleFiniteEquiv Y).symm.toAddMonoidHom
  change E v ∈ H
  have hs : E (∑ y ∈ v.support, Finsupp.single y (v y)) = E v := congrArg E v.sum_single
  rw [← hs,map_sum]
  apply H.sum_mem
  intro y hy
  have hdim : (CycleDimensionFunction.ofField g).dim y = j :=
    (mem_degreeCycles _ _ _).mp b.property y (Finsupp.mem_support_iff.mp hy)
  have hsg : Finsupp.single y (v y) = v y • Finsupp.single y (1:ℤ) := by
    rw [Finsupp.smul_single]
    simp
  rw [hsg,map_zsmul]
  exact H.zsmul_mem (exterior_divisor_point_relation f g i j W hw q hq y hdim) _

end TruthMines.Core.Geometry.EtaleMotives
