/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComponentFunctionOrder

/-! # Flat pullback of a rational divisor on all possibly nonreduced components

At a vertical divisor, pullback by the scheme-theoretic fibre length agrees
with the sum of the genuine principal divisors on every ambient component.
All coefficients are signed integers and generic component lengths are
retained. The rational function and pullback are the true function-field maps.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {T X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian T]
    (j : T ⟶ X) [_root_.AlgebraicGeometry.Flat j]

local instance : Fintype (genericPoints T) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
local instance (z : T) : Fintype (minimalPrimes (T.presheaf.stalk z)) :=
  (minimalPrimes.finite_of_isNoetherianRing (T.presheaf.stalk z)).fintype

/-- The intrinsic principal-divisor summand belonging to one component. -/
def componentPrincipalCycle (η : genericPoints T) (q : X.functionField) : AlgebraicCycle T ℤ :=
  let W := pointClosure T η.val
  W.divisor (functionFieldMapOfGeneric (W.inclusion ≫ j) (flat_component_generic j η) q)

/-- The actual cycle whose principal divisors on the components carry their
scheme-theoretic generic multiplicities. -/
def flatComponentDivisor (q : X.functionField) : AlgebraicCycle T ℤ :=
  ∑ η : genericPoints T, (genericMultiplicity T η.val : ℤ) • componentPrincipalCycle j η q

private theorem term_outside (η : genericPoints T) (q : X.functionField) (z : T) (h : ¬η.val ⤳ z) :
    componentPrincipalCycle j η q z = 0 := by
  apply cycleExtend_apply_outside (X := (pointClosure T η).carrier) (Y := T)
  change z ∉ Set.range (pointClosure T η.val).inclusion
  rw [pointClosure_range]
  exact fun hs ↦ h (specializes_iff_mem_closure.mpr hs)

/-- Restrict a weighted sum of component-supported cycles to the components
actually passing through the evaluation point. -/
theorem componentCycleSum_apply (c : genericPoints T → AlgebraicCycle T ℤ)
    (h : ∀ η z, ¬η.val ⤳ z → c η z = 0) (z : T) :
    (∑ η : genericPoints T, (genericMultiplicity T η.val : ℤ) • c η) z =
      ∑ η : {η : genericPoints T // η.val ⤳ z},
        (genericMultiplicity T η.1.val : ℤ) * c η.1 z := by
  classical
  let v : genericPoints T → ℤ := fun η ↦ (genericMultiplicity T η.val : ℤ) * c η z
  have hzero : ∑ η : {η : genericPoints T // ¬η.val ⤳ z}, v η.1 = 0 := by
    apply Finset.sum_eq_zero
    intro η _
    simp [v,h η.val z η.prop]
  have ht := Fintype.sum_subtype_add_sum_subtype (fun η : genericPoints T ↦ η.val ⤳ z) v
  rw [hzero,add_zero] at ht
  refine Eq.trans ?_ ht.symm
  simp [v,Function.locallyFinsuppWithin.coe_sum,Finset.sum_apply]

private theorem principalSum_apply (q : X.functionField) (z : T) :
    flatComponentDivisor j q z =
      ∑ η : {η : genericPoints T // η.val ⤳ z}, (genericMultiplicity T η.1.val : ℤ) *
        componentPrincipalCycle j η.1 q z :=
  componentCycleSum_apply (fun η ↦ componentPrincipalCycle j η q) (fun η w ↦ term_outside j η q w) z

private theorem geometric_summand (z : T) (hz : coheight z = 1)
    (a b : X.presheaf.stalk (j z)) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : minimalPrimes (T.presheaf.stalk z)) (η : genericPoints T)
    (hη : T.fromSpecStalk z (componentPrime p) = η.val) (hηz : η.val ⤳ z) :
    ((localRingMultiplicity (componentPrime p)).toNat : ℤ) *
      (((Ring.ord (_ ⧸ p.val) (Ideal.Quotient.mk _ (j.stalkMap z a))).toNat : ℤ) -
       ((Ring.ord (_ ⧸ p.val) (Ideal.Quotient.mk _ (j.stalkMap z b))).toNat : ℤ)) =
    (genericMultiplicity T η.val : ℤ) * componentPrincipalCycle j η
      (algebraMap _ X.functionField a / algebraMap _ X.functionField b) z := by
  have hℓ := localRingMultiplicity_eq_length_stalk z (componentPrime p)
  rw [hη] at hℓ
  have he : (localRingMultiplicity (componentPrime p)).toNat = genericMultiplicity T η.val :=
    congrArg ENat.toNat hℓ
  rw [he]
  congr 1
  let W := pointClosure T η.val
  obtain ⟨w,rfl⟩ : z ∈ Set.range W.inclusion := by rw [pointClosure_range]; exact hηz.mem_closure
  have hterm := component_order_of_flat_fraction j η w hz (componentPrime p) hη ha hb
  exact hterm.symm.trans
    (cycleExtend_apply_image (X := W.carrier) (Y := T)
      ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩ (principalCycle _) w).symm

/-- Coefficient at a vertical prime divisor in the pullback from an integral
base. The target may be reducible or nonreduced, and neither scheme has to
be normal or regular. -/
theorem flatComponentDivisor_at_vertical [IsLocallyNoetherian X] (q : X.functionField) (hq : q ≠ 0)
    (z : T) (hz : coheight z = 1) (hx : coheight (j z) = 1) :
    flatComponentDivisor j q z =
      X.ord q (j z) * ((length (T.presheaf.stalk z) (T.presheaf.stalk z ⧸
        (maximalIdeal (X.presheaf.stalk (j z))).map (j.stalkMap z).hom)).toNat : ℤ) := by
  classical
  let A := X.presheaf.stalk (j z)
  let B := T.presheaf.stalk z
  let φ := (j.stalkMap z).hom
  let := φ.toAlgebra
  let : IsLocalHom (algebraMap A B) := j.toLRSHom.prop z
  let : Module.Flat A B := _root_.AlgebraicGeometry.Flat.stalkMap j z
  let : Ring.KrullDimLE 1 B := krullDimLE_of_coheight_le hz.le
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := A) q
  have ha : a ≠ 0 := fun h ↦ hq (by simp [h])
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  let q := algebraMap A X.functionField a / algebraMap A X.functionField b
  let v := fun (η : {η : genericPoints T // η.val ⤳ z}) ↦
    (genericMultiplicity T η.1.val : ℤ) * componentPrincipalCycle j η.1 q z
  rw [principalSum_apply,ord_of_local_fraction hx ha hb']
  refine Eq.trans ((stalkMinimalComponents z).sum_comp v).symm ?_
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) (flat_fraction_component_formula
    (A := A) (B := B) a b (mem_nonZeroDivisors_iff_ne_zero.mpr ha) hb).symm
  let η := stalkMinimalComponents z p
  exact (geometric_summand j z hz a b ha hb' p η.1 rfl η.2).symm

/-- Every horizontal coefficient vanishes, including on singular intersections
of distinct components of the flat source. -/
theorem flatComponentDivisor_at_horizontal (q : X.functionField) (hq : q ≠ 0)
    (z : T) (hz : j z = genericPoint X) : flatComponentDivisor j q z = 0 := by
  rw [principalSum_apply]
  apply Finset.sum_eq_zero
  intro η _
  apply mul_eq_zero_of_right
  let W := pointClosure T η.1.val
  obtain ⟨w,hw⟩ : z ∈ Set.range W.inclusion := by
    rw [pointClosure_range]
    exact η.2.mem_closure
  refine (congrArg (fun x ↦ componentPrincipalCycle j η.1 q x) hw.symm).trans ?_
  exact (cycleExtend_apply_image (X := W.carrier) (Y := T)
    ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩ (principalCycle _) w).trans
    (ord_pullback_horizontal (W.inclusion ≫ j) (flat_component_generic j η.1) w ((congrArg j hw).trans hz) q hq)

/-- The weighted full component divisor is already a rational equivalence
in its true degree whenever the flat source is pure in that degree plus one. -/
theorem flatComponentDivisor_is_relation (δ : CycleDimensionFunction T) (k : ℤ)
    (hd : ∀ η : genericPoints T, δ.dim η.val = k+1) (q : X.functionField) (hq : q ≠ 0) :
    ∃ c : degreeCycles δ k, c.val = flatComponentDivisor j q ∧ c ∈ rationalEquivalences δ k := by
  let W (η : genericPoints T) := pointClosure T η.val
  have h (η : genericPoints T) : δ.dim ((W η).inclusion (genericPoint (W η).carrier)) = k+1 :=
    (congrArg δ.dim (pointClosure_generic η.val)).trans (hd η)
  let p (η : genericPoints T) := functionFieldMapOfGeneric ((W η).inclusion ≫ j) (flat_component_generic j η)
  let c (η : genericPoints T) := (W η).divisorInDegree δ k (h η) (p η q)
  refine ⟨∑ η : genericPoints T, (genericMultiplicity T η.val : ℤ) • c η, ?_, ?_⟩
  · exact map_sum (degreeCycles δ k).subtype _ _ |>.trans (by simp [c,flatComponentDivisor,componentPrincipalCycle,W,p,IntegralSubscheme.divisorInDegree])
  · apply (rationalEquivalences δ k).sum_mem
    intro η _
    apply (rationalEquivalences δ k).zsmul_mem
    exact AddSubgroup.subset_closure ⟨W η,h η,p η q,(map_ne_zero (p η).hom).mpr hq,rfl⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
