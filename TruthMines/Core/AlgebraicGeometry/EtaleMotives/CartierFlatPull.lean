/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierAssociatedCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CompatibleFlatChowPull
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPrincipalDivisor

/-! # Flat pullback of the associated Weil cycle of a Cartier divisor

Dominant morphisms pull back the local rational equations and their local units.
For flat finite-type morphisms of pure relative dimension this agrees with flat
pullback of the full associated Weil cycles, including multiplicities at
singular local rings. No normality or smoothness assumption is used.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {T X : Scheme.{u}} [IsIntegral T] [IsIntegral X]
variable (j : T ⟶ X) (hj : j (genericPoint T) = genericPoint X)

/-- Rational pullback on nonzero rational functions. -/
def rationalUnitPull : X.functionFieldˣ →* T.functionFieldˣ :=
  Units.map (functionFieldMapOfGeneric j hj).hom.toMonoidHom

theorem rationalUnitPull_stalk (t : T) :
    stalkRationalUnits X (j t) ≤ (stalkRationalUnits T t).comap (rationalUnitPull j hj) := by
  rintro a ⟨b,rfl⟩
  refine ⟨Units.map (j.stalkMap t).hom.toMonoidHom b, ?_⟩
  apply Units.ext
  exact (functionFieldMapOfGeneric_algebraMap j hj t b.val).symm

def cartierGermPull (t : T) : CartierGerm X (j t) →* CartierGerm T t :=
  QuotientGroup.map _ _ (rationalUnitPull j hj) (rationalUnitPull_stalk j hj t)

@[simp] theorem cartierGermPull_principal (t : T) (q : X.functionFieldˣ) :
    cartierGermPull j hj t (principalCartierGerm X (j t) q) =
        principalCartierGerm T t (rationalUnitPull j hj q) := rfl

/-- Pullback of Cartier divisors between integral schemes whenever the generic
point maps to the generic point. -/
def pullCartierDivisor (j : T ⟶ X) (hj : j (genericPoint T) = genericPoint X) : cartierDivisors X →* cartierDivisors T where
  toFun D := by
    refine ⟨fun t ↦ cartierGermPull j hj t (D.val (j t)), ?_⟩
    intro t
    obtain ⟨U,ht,q,h⟩ := D.property (j t)
    exact ⟨j ⁻¹ᵁ U,ht,rationalUnitPull j hj q,fun v hv ↦ by
      change cartierGermPull j hj v (D.val (j v)) = _
      rw [h (j v) hv,cartierGermPull_principal]⟩
  map_one' := Subtype.ext (funext fun t ↦ map_one (cartierGermPull j hj t))
  map_mul' D E := Subtype.ext (funext fun t ↦ map_mul (cartierGermPull j hj t) (D.val (j t)) (E.val (j t)))

@[simp] theorem pullCartierDivisor_principal (q : X.functionFieldˣ) :
    pullCartierDivisor j hj (principalCartier X q) = principalCartier T (rationalUnitPull j hj q) := by
  apply Subtype.ext
  funext t
  rfl

section Flat
variable {k : Type u} [Field k] [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
variable (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [_root_.AlgebraicGeometry.IsNoetherian X]
  [_root_.AlgebraicGeometry.IsNoetherian T] {r : ℕ} (hr : FibersOfPureDimension j r)

include hr in
omit [IsIntegral T] [_root_.AlgebraicGeometry.Flat j] in
theorem fieldFlatWeilPull_homogeneous (D : cartierDivisors X) :
    fiberPullCycle j (cartierWeilCycle X D) ∈ degreeCycles (.ofField (j ≫ f))
      (((genericFieldDimension f + r : ℕ) : ℤ) - 1) := by
  have h := fiberPullCycle_mem_degree j f hr _ ⟨_,cartierWeilCycle_mem X (.ofField f) D⟩
  convert h using 2
  change _ = ((genericFieldDimension f : ℤ) - 1) + r
  omega

include f hr in
/-- Flat pullback on the actual ungraded Weil cycles, not just equality of
classes modulo rational equivalence. -/
theorem cartierWeilCycle_flat (D : cartierDivisors X) :
    fiberPullCycle j (cartierWeilCycle X D) =
      cartierWeilCycle T (pullCartierDivisor j (generic_image_flat j) D) := by
  let hp := pureFieldDimension_flat_integral j f hr
  have hc := (mem_degreeCycles_iff_codimension (j ≫ f) hp 1 _).mp
    (fieldFlatWeilPull_homogeneous j f hr D)
  ext v
  obtain ⟨U,hv,q,hq⟩ := D.property (j v)
  have hb : cartierWeilCycle X D (j v) = X.ord q.val (j v) := by
    change (cartierGermOrder X (j v) (D.val (j v))).toAdd = _
    rw [hq (j v) hv,cartierGermOrder_principal]
  have ht : cartierWeilCycle T (pullCartierDivisor j (generic_image_flat j) D) v =
        T.ord (functionFieldMapOfGeneric j (generic_image_flat j) q.val) v := by
    change (cartierGermOrder T v (cartierGermPull j _ v (D.val (j v)))).toAdd = _
    rw [hq (j v) hv, cartierGermPull_principal,cartierGermOrder_principal]
    rfl
  rw [ht]
  by_cases hv1 : coheight v = 1
  · rw [fiberPullCycle_stalk,hb]
    have h := principalCycle_flat_pullback j q.val q.ne_zero v
    rw [ite_eq_left hv1] at h
    exact (mul_comm _ _).trans h.symm
  · have hz : fiberPullCycle j (cartierWeilCycle X D) v = 0 :=
      Classical.byContradiction fun h ↦ hv1 (hc v h)
    rw [hz,T.ord_eq_zero_of_coheight_neq_one hv1]
include hr in
omit [QuasiCompact j] [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T] in
/-- Absolute dimension shift at the generic points of the two integral schemes. -/
theorem flatCartier_degree_shift :
    (CycleDimensionFunction.ofField (j ≫ f)).dim (genericPoint T) - 1 =
      ((CycleDimensionFunction.ofField f).dim (genericPoint X) - 1) + r := by
  have hη : genericPoint T ∈ genericPoints T := by rw [genericPoints_eq_singleton]; rfl
  have hd := pureFieldDimension_flat_integral j f hr ⟨genericPoint T,hη⟩
  rw [Nat.cast_add] at hd
  change (CycleDimensionFunction.ofField (j ≫ f)).dim (genericPoint T) =
    (CycleDimensionFunction.ofField f).dim (genericPoint X) + r at hd
  omega

/-- The same compatibility on the genuine integral Chow class of a Cartier
divisor, in the intrinsic codimension-one grading on each scheme. -/
theorem cartierChow_flat (D : cartierDivisors X) :
    fieldFlatChowPull j f (j ≫ f) rfl hr _ _ (flatCartier_degree_shift j f hr)
        (cartierChow X (.ofField f) (.ofMul D)) =
      cartierChow T (.ofField (j ≫ f)) (.ofMul (pullCartierDivisor j (generic_image_flat j) D)) := by
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact cartierWeilCycle_flat j f hr D

end Flat
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
