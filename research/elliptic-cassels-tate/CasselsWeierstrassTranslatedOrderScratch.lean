import CasselsNormalizedAdicValuationScratch
import CasselsWeierstrassClosedPointEquivScratch
import CasselsWeierstrassResidueOnRingScratch
import CasselsWeierstrassTranslationPointResidueScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassTranslatedOrderScratch

open WeierstrassCurve Affine Polynomial IsDedekindDomain
open CasselsNormalizedAdicValuationScratch CasselsWeierstrassClosedPointEquivScratch
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassInfinityValuationScratch
open CasselsWeierstrassTranslationScratch CasselsWeierstrassTranslationPointResidueScratch
open CasselsWeierstrassResidueOnRingScratch CasselsWeierstrassAffineDedekindScratch
open scoped Classical WithZero Polynomial.Bivariate

variable {F : Type} [Field F] [IsAlgClosed F]
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "Crd" => W.CoordinateRing
local notation "L" => W.FunctionField
local instance : IsDedekindDomain Crd := coordinateRing_isDedekindDomain W

/-- Order at a geometric point, pulled back from the origin using the
actual Weierstrass translation automorphism. -/
def valuationAtPoint (P : W.Point) : Valuation L ℤᵐ⁰ :=
  (infinityValuation W).comap (translation W P).toRingHom

private theorem eval_coordinate_XY {a b : F} (h : W.Nonsingular a b) :
    let e := coordinateEvaluation W a b (show (W.baseChange F).Equation a b from h.1)
    e (algebraMap F[X] Crd X) = a ∧ e (AdjoinRoot.root W.polynomial) = b := by
  let he : (W.baseChange F).Equation a b := h.1
  exact ⟨(AdjoinRoot.liftAlgHom_of W.polynomial (aeval a) b
    ((equation_iff_eval₂ W a b).1 he) X).trans (aeval_X a),
    AdjoinRoot.liftAlgHom_root W.polynomial (aeval a) b ((equation_iff_eval₂ W a b).1 he)⟩

/-- The translated origin valuation at every genuine affine point is
exactly Mathlib's native normalized adic valuation at its maximal
ideal. Thus translation acts on actual local orders as it should. -/
theorem valuationAtPoint_some_eq_adic {a b : F} (h : W.Nonsingular a b) :
    valuationAtPoint W (Point.some a b h) =
      (affinePointPrime W ⟨Point.some a b h,Point.some_ne_zero h⟩).valuation L := by
  let t := translation W (Point.some a b h)
  let v := infinityValuation W
  let e := coordinateEvaluation W a b (show (W.baseChange F).Equation a b from h.1)
  let f : Crd →+* L := t.toRingHom.comp (algebraMap Crd L)
  let g : Crd →+* L := (algebraMap F L).comp e.toRingHom
  have hg (z : Crd) : v (g z) ≤ 1 := infinity_constant_le_one W (e z)
  have hc (c : F) : v (f (algebraMap F Crd c)-g (algebraMap F Crd c)) < 1 := by
    change v (t (algebraMap Crd L (algebraMap F Crd c)) -
      algebraMap F L (e (algebraMap F Crd c))) < 1
    rw [← IsScalarTower.algebraMap_apply F Crd L,t.commutes,e.commutes]
    change v (algebraMap F L c - algebraMap F L c) < 1
    rw [sub_self,map_zero]
    exact zero_lt_one
  obtain ⟨hx,hy⟩ := eval_coordinate_XY W h
  have hX : v (f (algebraMap F[X] Crd X)-g (algebraMap F[X] Crd X)) < 1 := by
    change v (t (genericX W)-algebraMap F L (e (algebraMap F[X] Crd X))) < 1
    rw [hx]
    exact (infinity_residue_of_translation_coordinates W h).1
  have hY : v (f (AdjoinRoot.root W.polynomial)-g (AdjoinRoot.root W.polynomial)) < 1 := by
    change v (t (genericY W)-algebraMap F L (e (AdjoinRoot.root W.polynomial))) < 1
    rw [hy]
    exact (infinity_residue_of_translation_coordinates W h).2
  have hclose := close_if_coordinate_residues_match W v f g hg hc hX hY
  have hb (z : Crd) : v (f z) ≤ 1 := by
    have hh := (v.map_add (f z-g z) (g z)).trans (max_le (hclose z).le (hg z))
    rwa [sub_add_cancel] at hh
  have hcenter (z : Crd) : v (f z) < 1 ↔ e z = 0 := by
    constructor
    · intro hv
      by_contra hn
      have hv' : v (g z) = 1 := infinity_constant W hn
      have hsum : v (f z-g z+g z) = v (g z) :=
        v.map_add_eq_of_lt_right (by rw [hv']; exact hclose z)
      rw [sub_add_cancel,hv'] at hsum
      rw [hsum] at hv
      exact (lt_irrefl _ hv)
    · intro hz
      have hzero : g z = 0 := by change algebraMap F L (e z) = _; rw [hz,map_zero]
      simpa only [hzero,sub_zero] using hclose z
  let P : W.Point := Point.some a b h
  let p := affinePointPrime W ⟨P,Point.some_ne_zero h⟩
  change valuationAtPoint W P = p.valuation L
  apply eq_adic_of_normalized_and_center
  · exact hb
  · intro z
    change v (f z) < 1 ↔ z ∈ CoordinateRing.XYIdeal W a (C b)
    rw [hcenter,← affineEvaluation_ker W h]
    rfl
  · refine ⟨t.symm (genericX W/genericY W),?_⟩
    change v (t (t.symm (genericX W/genericY W))) = _
    rw [t.apply_symm_apply]
    exact infinity_parameter W

#print axioms valuationAtPoint_some_eq_adic

end CasselsWeierstrassTranslatedOrderScratch
