import CasselsWeierstrassTranslatedOrderScratch
import CasselsWeierstrassResidueAvoidanceScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassPointResidueScratch

open WeierstrassCurve Affine IsDedekindDomain Polynomial
open CasselsWeierstrassAffineDedekindScratch CasselsWeierstrassClosedPointEquivScratch
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassTranslationScratch
open CasselsWeierstrassInfinityValuationScratch CasselsWeierstrassTranslatedOrderScratch
open CasselsWeierstrassResidueAvoidanceScratch
open scoped Classical WithZero

variable {F : Type} [Field F] [IsAlgClosed F]
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "Crd" => W.CoordinateRing
local notation "L" => W.FunctionField
local instance : IsDedekindDomain Crd := coordinateRing_isDedekindDomain W

@[simp]
theorem pointValuation_constant_le_one (P : W.Point) (a : F) :
    valuationAtPoint W P (algebraMap F L a) ≤ 1 := by
  change infinityValuation W (translationHom W P (algebraMap F L a)) ≤ 1
  rw [AlgHom.commutes]
  exact infinity_constant_le_one W a

@[simp]
theorem pointValuation_constant (P : W.Point) {a : F} (ha : a ≠ 0) :
    valuationAtPoint W P (algebraMap F L a) = 1 := by
  change infinityValuation W (translationHom W P (algebraMap F L a)) = 1
  rw [AlgHom.commutes]
  exact infinity_constant W ha

private theorem exists_residue_affine {x y : F} (h : W.Nonsingular x y) (f : L)
    (hf : valuationAtPoint W (Point.some x y h) f ≤ 1) :
    ∃ a : F, valuationAtPoint W (Point.some x y h) (f - algebraMap F L a) < 1 := by
  let P : {P : W.Point // P ≠ 0} := ⟨Point.some x y h,Point.some_ne_zero h⟩
  let p := affinePointPrime W P
  have hV : valuationAtPoint W (Point.some x y h) = p.valuation L :=
    valuationAtPoint_some_eq_adic W h
  rw [hV] at hf ⊢
  let A := p.valuationSubringAtPrime L
  let z : A := ⟨f,by
    change f ∈ p.valuationSubringAtPrime L
    rw [p.valuationSubringAtPrime_eq_valuationSubring]
    exact hf⟩
  obtain ⟨⟨n,d⟩, hnd⟩ := IsLocalization.surj p.asIdeal.primeCompl z
  have hnd' : f * algebraMap Crd L (d : Crd) = algebraMap Crd L n := by
    exact congrArg (fun z : A => (z : L)) hnd
  let e := coordinateEvaluation W x y (show (W.baseChange F).Equation x y from h.1)
  have hk : RingHom.ker e.toRingHom = p.asIdeal := affineEvaluation_ker W h
  have hmem (z : Crd) : z ∈ p.asIdeal ↔ e z = 0 := by
    rw [← hk]
    rfl
  have hd : e (d : Crd) ≠ 0 := fun hz => d.prop ((hmem _).2 hz)
  let c := e n/e (d : Crd)
  refine ⟨c,?_⟩
  have hc : n - algebraMap F Crd c * (d : Crd) ∈ p.asIdeal := by
    apply (hmem _).2
    rw [map_sub,map_mul,e.commutes]
    change e n - (e n/e (d : Crd))*e (d : Crd) = 0
    rw [div_mul_cancel₀ _ hd,sub_self]
  have hdv : p.valuation L (algebraMap Crd L (d : Crd)) = 1 :=
    (p.valuation_eq_one_iff_notMem (K := L)).2 d.prop
  have hv := (p.valuation_lt_one_iff_mem (K := L) _).2 hc
  change p.valuation L (algebraMap Crd L (n - algebraMap F Crd c * (d : Crd))) < 1 at hv
  rw [map_sub,map_mul,← IsScalarTower.algebraMap_apply F Crd L,← hnd',← sub_mul,
    map_mul,hdv,mul_one] at hv
  exact hv

theorem pointValuation_translation (P Q : W.Point) (f : L) :
    valuationAtPoint W P (translationHom W Q f) = valuationAtPoint W (P+Q) f := by
  change infinityValuation W (translationHom W P (translationHom W Q f)) =
    infinityValuation W (translationHom W (P+Q) f)
  rw [translationHom_add]
  rfl

private theorem exists_affine_point : ∃ x y : F, W.Nonsingular x y := by
  let p := verticalFiber W 0
  have hDeg : p.degree = 2 :=
    (Polynomial.degree_eq_iff_natDegree_eq_of_pos (by decide : (0 : ℕ) < 2)).2
      (verticalFiber_natDegree W 0)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (by rw [hDeg]; decide)
  have he : W.Equation 0 y := (verticalFiber_equation W 0 y).1 hy
  exact ⟨0,y,equation_iff_nonsingular.mp he⟩

/-- Every residue class in the actual local valuation ring is uniquely
represented by a scalar of the algebraically closed ground field.
The affine argument is via the genuine localization at the smooth
point; infinity is transported by genuine translation. -/
theorem existsUnique_residue (P : W.Point) (f : L) (hf : valuationAtPoint W P f ≤ 1) :
    ∃! a : F, valuationAtPoint W P (f - algebraMap F L a) < 1 := by
  have hE : ∃ a : F, valuationAtPoint W P (f - algebraMap F L a) < 1 := by
    cases P with
    | some x y h => exact exists_residue_affine W h f hf
    | zero =>
      obtain ⟨x,y,h⟩ := exists_affine_point W
      let Q := Point.some x y h
      have hf' : valuationAtPoint W Q (translationHom W (-Q) f) ≤ 1 := by
        rwa [pointValuation_translation,add_neg_cancel]
      obtain ⟨c,hc⟩ := exists_residue_affine W h _ hf'
      refine ⟨c,?_⟩
      have he : translationHom W (-Q) (f-algebraMap F L c) =
          translationHom W (-Q) f - algebraMap F L c := by rw [map_sub,AlgHom.commutes]
      rwa [← he, pointValuation_translation,add_neg_cancel] at hc
  obtain ⟨a,ha⟩ := hE
  refine ⟨a,ha,?_⟩
  intro b hb
  by_contra h
  have hne : a-b ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  let v := valuationAtPoint W P
  have h₁ : v (algebraMap F L (a-b)) = 1 := pointValuation_constant W P hne
  have h₂ : v (algebraMap F L (a-b)) < 1 := by
    rw [map_sub,show algebraMap F L a - algebraMap F L b =
      (f-algebraMap F L b)-(f-algebraMap F L a) by abel]
    have hh := v.map_sub (f-algebraMap F L b) (f-algebraMap F L a)
    exact hh.trans_lt (max_lt_iff.mpr ⟨hb,ha⟩)
  exact (lt_irrefl (1 : ℤᵐ⁰)) (h₁ ▸ h₂)

#print axioms existsUnique_residue
#print axioms pointValuation_translation

end CasselsWeierstrassPointResidueScratch
