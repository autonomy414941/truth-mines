import CasselsAbsoluteFiniteInflationKernelScratch
import CasselsNativeTwoClassAddScratch
import Mathlib.LinearAlgebra.Isomorphisms

open CategoryTheory TopRep Rep groupCohomology Filter
open CasselsFiniteNativeGlueScratch CasselsNativeResidualScratch CasselsNativeCoboundaryScratch
open CasselsAbsoluteFiniteTwoCocyclesScratch CasselsAbsoluteFiniteH2RepresentationScratch
open CasselsAbsoluteFiniteInflationKernelScratch CasselsNativeTwoClassAddScratch

set_option autoImplicit false
noncomputable section

namespace CasselsAbsoluteFiniteH2InflationScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

variable {B : Type} [Field B] [CharZero B]

theorem finiteStageH2Class_add (E : Stage B) (x y : cocycles₂ (finiteStageUnitRep E)) :
    finiteStageH2Class E (x+y) = finiteStageH2Class E x + finiteStageH2Class E y := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  have hTop : IsTopologicalGroup (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (IsTopologicalGroup (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  have hLocal : LocallyCompactSpace (Field.absoluteGaloisGroup B) := inferInstance
  exact @nativeTwoClass_of_add
    (Field.absoluteGaloisGroup B) inferInstance inferInstance hTop
    (AbsoluteUnitTop B) hLocal inferInstance
    (inflateStageTwo E x) (inflateStageTwo E y) (inflateStageTwo E (x+y))
    (inflateStageTwo_locallyConstant E x) (inflateStageTwo_locallyConstant E y)
    (inflateStageTwo_locallyConstant E (x+y)) (absoluteUnitOrbit B)
    (inflateStageTwo_cocycle E x) (inflateStageTwo_cocycle E y) (inflateStageTwo_cocycle E (x+y))
    (fun s t => (finiteStageUnitIncl E).map_add
      (x (stageRestriction E s, stageRestriction E t))
      (y (stageRestriction E s, stageRestriction E t)))

/-- Finite-stage cocycles map additively to the actual continuous
cohomology group of the absolute Galois group. -/
def finiteStageClassLinear (E : Stage B) :
    cocycles₂ (finiteStageUnitRep E) →ₗ[ℤ] continuousCohomology 2 (AbsoluteUnitTop B) := by
  let f : cocycles₂ (finiteStageUnitRep E) →+ continuousCohomology 2 (AbsoluteUnitTop B) :=
    { toFun := finiteStageH2Class E
      map_zero' := by
        have h := finiteStageH2Class_add E 0 0
        rw [zero_add] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      map_add' := finiteStageH2Class_add E }
  exact { __ := f, map_smul' := fun n z => map_intCast_smul f ℤ ℤ n z }

theorem finiteStageH2Class_zero_of_finite_zero (E : Stage B)
    (z : cocycles₂ (finiteStageUnitRep E)) (hz : H2π (finiteStageUnitRep E) z = 0) :
    finiteStageH2Class E z = 0 := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  have hTop : IsTopologicalGroup (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (IsTopologicalGroup (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  have hLocal : LocallyCompactSpace (Field.absoluteGaloisGroup B) := inferInstance
  obtain ⟨a,ha⟩ := isCoboundary₂_of_mem_coboundaries₂ (k := ℤ)
    (G := Gal(E/B)) (A := Additive Eˣ) _ ((H2π_eq_zero_iff z).1 hz)
  let q := stageRestriction E
  let φ := finiteStageUnitIncl E
  let u (s : Field.absoluteGaloisGroup B) : AbsoluteUnitTop B := φ (a (q s))
  have hu : IsLocallyConstant u := by
    have hq := stageRestriction_locallyConstant E
    rw [IsLocallyConstant.iff_eventually_eq] at hq ⊢
    intro s
    filter_upwards [hq s] with t ht
    exact congrArg (fun v => φ (a v)) ht
  have hdu (s t : Field.absoluteGaloisGroup B) :
      (AbsoluteUnitTop B).ρ s (u t) - u (s*t) + u s = inflateStageTwo E z s t := by
    let aa : Additive Eˣ := q s • a (q t)
    let ab : Additive Eˣ := a (q (s*t))
    let ac : Additive Eˣ := a (q s)
    let Z : Additive Eˣ := z (q s,q t)
    have h0 : aa - ab + ac = Z := by
      have hm (s t : GA B) := q.map_mul s t
      exact (congrArg (fun w : Gal(E/B) => aa - a w + ac) (hm s t)).trans (ha (q s) (q t))
    have h1 : φ aa - φ ab + φ ac = φ Z := by
      simpa only [map_sub,map_add] using congrArg φ h0
    let uu : Additive (AlgebraicClosure B)ˣ := (AbsoluteUnitTop B).ρ s (u t)
    have h2 : φ aa = uu := inclUnit_restrict_equivariant E s (a (q t))
    have h3 : uu - φ ab + φ ac = φ Z :=
      (congrArg (fun v => v - φ ab + φ ac) h2).symm.trans h1
    exact h3
  exact @nativeTwoClass_eq_zero_of_primitive
    (Field.absoluteGaloisGroup B) inferInstance inferInstance hTop hLocal
    (AbsoluteUnitTop B) inferInstance
    (inflateStageTwo E z) (inflateStageTwo_locallyConstant E z) (absoluteUnitOrbit B)
    (inflateStageTwo_cocycle E z) u hu hdu

private abbrev finiteClassQuotient (E : Stage B) :
    cocycles₂ (finiteStageUnitRep E) →ₗ[ℤ] H2 (finiteStageUnitRep E) :=
  (H2π (finiteStageUnitRep E)).hom

omit [CharZero B] in
private theorem finiteClassQuotient_surj (E : Stage B) :
    Function.Surjective (finiteClassQuotient E) :=
  (ModuleCat.epi_iff_surjective (H2π (finiteStageUnitRep E))).1 inferInstance

private theorem finiteClassKernel_le (E : Stage B) :
    (finiteClassQuotient E).ker ≤ (finiteStageClassLinear E).ker := by
  intro z hz
  have hZ : H2π (finiteStageUnitRep E) z = 0 := LinearMap.mem_ker.1 hz
  exact LinearMap.mem_ker.2 (finiteStageH2Class_zero_of_finite_zero E z hZ)

/-- Inflation from the relative H² of an actual finite Galois intermediate
field into native continuous absolute H², induced by the actual cochain map. -/
def stageH2Inflation (E : Stage B) :
    H2 (finiteStageUnitRep E) →ₗ[ℤ] continuousCohomology 2 (AbsoluteUnitTop B) :=
  ((finiteClassQuotient E).liftOfSurjective (finiteClassQuotient_surj E))
    ⟨finiteStageClassLinear E,finiteClassKernel_le E⟩

theorem stageH2Inflation_apply (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E)) :
    stageH2Inflation E (H2π (finiteStageUnitRep E) z) = finiteStageH2Class E z := by
  exact (finiteClassQuotient E).equivOfSurjective_apply (finiteClassQuotient_surj E)
    (finiteClassKernel_le E) (m := z)

theorem stageH2Inflation_injective (E : Stage B) : Function.Injective (stageH2Inflation E) := by
  intro x y h
  apply sub_eq_zero.mp
  obtain ⟨z,hz⟩ := finiteClassQuotient_surj E (x-y)
  have hz0 : finiteStageH2Class E z = 0 := by
    rw [← stageH2Inflation_apply]
    change stageH2Inflation E (finiteClassQuotient E z) = 0
    rw [hz,map_sub,h,sub_self]
  exact hz.symm.trans (finiteStageH2Class_zero_implies_finite_zero E z hz0)

/-- The native absolute continuous H² is exhausted by these injective
relative inflation maps, with actual finite Galois stages and their units. -/
theorem absoluteH2_exists_relative (x : continuousCohomology 2 (AbsoluteUnitTop B)) :
    ∃ (E : Stage B) (y : H2 (finiteStageUnitRep E)), stageH2Inflation E y = x := by
  obtain ⟨E,z,hz⟩ := absoluteH2_has_finite_stage x
  exact ⟨E,H2π (finiteStageUnitRep E) z,(stageH2Inflation_apply E z).trans hz⟩

#print axioms stageH2Inflation_injective
#print axioms absoluteH2_exists_relative

end CasselsAbsoluteFiniteH2InflationScratch
