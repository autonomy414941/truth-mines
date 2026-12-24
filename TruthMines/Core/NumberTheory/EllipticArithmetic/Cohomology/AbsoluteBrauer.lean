/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteStageCochains

/-!
# Native cohomological Brauer inflation

For a characteristic-zero field, every continuous absolute degree-two
class with algebraic-closure units has a finite Galois stage. The
finite-stage inflation maps are injective and compatible in towers.
This is the cohomological part of the Brauer-group construction, not
an identification with central simple algebras or local duality.

See Milne, *Class Field Theory*, II, Propositions 1.34 and 4.2.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

section

open CategoryTheory TopRep Rep groupCohomology AlgEquiv
open AbsoluteUnits ContinuousCocycles
open FiniteTwoCocycles FiniteRepresentation
open FiniteOneCochains ContinuousCoboundaryConverse
open UnitInflation


namespace AbsoluteInflationKernel

attribute [local instance] FieldTowers.finiteUnitAction

variable {B : Type} [Field B] [CharZero B]

/-- No new coboundary appears on passing from a finite Galois stage to
the actual absolute continuous H² of algebraic-closure units. -/
theorem finiteStageH2Class_zero_implies_finite_zero (E : Stage B)
    (z : cocycles₂ (finiteStageUnitRep E)) (hz : finiteStageH2Class E z = 0) :
    H2π (finiteStageUnitRep E) z = 0 := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  have hTop : IsTopologicalGroup (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (IsTopologicalGroup (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  let X := AbsoluteUnitTop B
  have hLocal : LocallyCompactSpace (Field.absoluteGaloisGroup B) := inferInstance
  obtain ⟨u,hu,hdu⟩ := @exists_primitive_of_nativeTwoClass_eq_zero
    (Field.absoluteGaloisGroup B) inferInstance inferInstance hTop hLocal
    (AbsoluteUnitTop B) inferInstance
    (inflateStageTwo E z) (inflateStageTwo_locallyConstant E z) (absoluteUnitOrbit B)
    (inflateStageTwo_cocycle E z) hz
  obtain ⟨F,hEF,a,ha⟩ := absolute_one_cochain_finite_stage_containing E u hu
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower E F (AlgebraicClosure B) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let q : Gal(F/B) →* Gal(E/B) := restrictStage
  let qF := stageRestriction F
  let qE := stageRestriction E
  let φ := finiteStageUnitIncl F
  let ψ := finiteStageUnitIncl E
  let i : Additive Eˣ →ₗ[ℤ] Additive Fˣ := unitMap
  have hι (x : Additive Eˣ) : φ (i x) = ψ x := by
    apply congrArg Additive.ofMul
    apply Units.ext
    rfl
  have hq (s : GA B) : q (qF s) = qE s :=
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E F s).symm
  have hφ (s : GA B) (b : Additive Fˣ) :
      φ (qF s • b) = X.ρ s (φ b) := inclUnit_restrict_equivariant F s b
  have hqF : Function.Surjective qF :=
    AlgEquiv.restrictNormalHom_surjective (F := B) (K₁ := F) (E := AlgebraicClosure B)
  apply finite_unit_cocycle_zero_of_upstairs_primitive (K := B) z a
  intro g h
  obtain ⟨s,rfl⟩ := hqF g
  obtain ⟨t,rfl⟩ := hqF h
  apply finiteStageUnitIncl_injective F
  let V : Additive Fˣ := qF s • a (qF t)
  let W : Additive Fˣ := a (qF s * qF t)
  let A : Additive Fˣ := a (qF s)
  let Z : Additive Eˣ := z (qE s,qE t)
  have hv : φ V = X.ρ s (u t) := (hφ s (a (qF t))).trans (congrArg (X.ρ s) (ha t))
  have hw : φ W = u (s*t) := by
    change φ (a (qF s * qF t)) = u (s*t)
    rw [← qF.map_mul]
    exact ha (s*t)
  have hat : φ A = u s := ha s
  have hZ : (inflateStageTwo E z s t : Additive (AlgebraicClosure B)ˣ) = ψ Z := rfl
  have hL : φ V - φ W + φ A = ψ Z := by
    let vu : Additive (AlgebraicClosure B)ˣ := X.ρ s (u t)
    let wu : Additive (AlgebraicClosure B)ˣ := u (s*t)
    let au : Additive (AlgebraicClosure B)ˣ := u s
    have hδ : vu - wu + au = ψ Z := (hdu s t).trans hZ
    change φ V - φ W + φ A = ψ Z
    exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) hv hw) hat).trans hδ
  have hI : φ (V-W+A) = φ (i Z) := by
    rw [hι,map_add,map_sub]
    exact hL
  change φ (V-W+A) = φ (i (z (q (qF s),q (qF t))))
  rw [hq,hq]
  exact hI


end AbsoluteInflationKernel

end

section

open CategoryTheory TopRep Rep groupCohomology Filter
open AbsoluteUnits ContinuousCocycles ContinuousBoundaries
open FiniteTwoCocycles FiniteRepresentation
open AbsoluteInflationKernel ContinuousClassAdd


namespace AbsoluteInflation

attribute [local instance] FieldTowers.finiteUnitAction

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

abbrev finiteClassQuotient (E : Stage B) :
    cocycles₂ (finiteStageUnitRep E) →ₗ[ℤ] H2 (finiteStageUnitRep E) :=
  (H2π (finiteStageUnitRep E)).hom

omit [CharZero B] in
theorem finiteClassQuotient_surj (E : Stage B) :
    Function.Surjective (finiteClassQuotient E) :=
  (ModuleCat.epi_iff_surjective (H2π (finiteStageUnitRep E))).1 inferInstance

theorem finiteClassKernel_le (E : Stage B) :
    (finiteClassQuotient E).ker ≤ (finiteStageClassLinear E).ker := by
  intro z hz
  have hZ : H2π (finiteStageUnitRep E) z = 0 := LinearMap.mem_ker.1 hz
  exact LinearMap.mem_ker.2 (finiteStageH2Class_zero_of_finite_zero E z hZ)

/-- Inflation from the relative H² of an actual finite Galois intermediate
field into native continuous absolute H², induced by the actual cochain map. -/
def stageH2Inflation (E : Stage B) :
    H2 (finiteStageUnitRep E) →ₗ[ℤ] continuousCohomology 2 (AbsoluteUnitTop B) :=
  (((H2π (finiteStageUnitRep E)).hom).liftOfSurjective (finiteClassQuotient_surj E))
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


end AbsoluteInflation

end

section

open CategoryTheory Rep groupCohomology
open AbsoluteUnits FiniteTwoCocycles
open FiniteRepresentation AbsoluteInflation


namespace StageInflationNaturality

variable {B : Type} [Field B] [CharZero B]

abbrev stageInclusion {E F : Stage B} (h : E.toIntermediateField ≤ F.toIntermediateField) :
    E →ₐ[B] F :=
  IntermediateField.inclusion h

def relativeStageRestriction {E F : Stage B} (h : E.toIntermediateField ≤ F.toIntermediateField) :
    Gal(F/B) →* Gal(E/B) :=
  letI : Algebra E F := (stageInclusion h).toAlgebra
  letI : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  AlgEquiv.restrictNormalHom E

def relativeStageCoefficient {E F : Stage B} (h : E.toIntermediateField ≤ F.toIntermediateField) :
    res (relativeStageRestriction h) (finiteStageUnitRep E) ⟶ finiteStageUnitRep F := by
  let : Algebra E F := (stageInclusion h).toAlgebra
  let : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine Rep.ofHom ⟨(Units.map (stageInclusion h).toRingHom.toMonoidHom).toAdditive.toIntLinearMap,?_⟩
  intro s
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  exact s.restrictNormal_commutes E a.toMul.val

/-- Actual inflation between finite Galois stages of the fixed closure. -/
abbrev relativeStageH2Inflation {E F : Stage B}
    (h : E.toIntermediateField ≤ F.toIntermediateField) :
    H2 (finiteStageUnitRep E) ⟶ H2 (finiteStageUnitRep F) :=
  groupCohomology.map (relativeStageRestriction h) (relativeStageCoefficient h) 2

omit [CharZero B] in
theorem restrictStage_comp_actual {E F : Stage B} (h : E.toIntermediateField ≤ F.toIntermediateField)
    (s : GA B) : relativeStageRestriction h (stageRestriction F s) = stageRestriction E s := by
  let : Algebra E F := (stageInclusion h).toAlgebra
  let : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower E F (AlgebraicClosure B) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E F s).symm

omit [CharZero B] in
theorem inflateStageTwo_naturality {E F : Stage B}
    (h : E.toIntermediateField ≤ F.toIntermediateField) (z : cocycles₂ (finiteStageUnitRep E))
    (s t : GA B) :
    inflateStageTwo F (mapCocycles₂ (relativeStageRestriction h) (relativeStageCoefficient h) z) s t =
      inflateStageTwo E z s t := by
  let f := relativeStageRestriction h
  let c := relativeStageCoefficient h
  let a : Additive Eˣ := z (f (stageRestriction F s), f (stageRestriction F t))
  let b : Additive Eˣ := z (stageRestriction E s, stageRestriction E t)
  have hab : a = b := congrArg (fun w : Gal(E/B) × Gal(E/B) => z w)
    (Prod.ext (restrictStage_comp_actual h s) (restrictStage_comp_actual h t))
  have hc : finiteStageUnitIncl F (c.hom a) = finiteStageUnitIncl E a := by
    apply congrArg Additive.ofMul
    apply Units.ext
    rfl
  exact hc.trans (congrArg (finiteStageUnitIncl E) hab)

private theorem finiteStageH2Class_naturality {E F : Stage B}
    (h : E.toIntermediateField ≤ F.toIntermediateField) (z : cocycles₂ (finiteStageUnitRep E)) :
    finiteStageH2Class F (mapCocycles₂ (relativeStageRestriction h) (relativeStageCoefficient h) z) =
      finiteStageH2Class E z := by
  let r := inflateStageTwo F (mapCocycles₂ (relativeStageRestriction h) (relativeStageCoefficient h) z)
  let s := inflateStageTwo E z
  have he : r = s := funext fun a => funext fun b => inflateStageTwo_naturality h z a b
  have hCongr (a b : GA B → GA B → AbsoluteUnitTop B)
      (ha : IsLocallyConstant (fun p : GA B × GA B => a p.1 p.2))
      (hb : IsLocallyConstant (fun p : GA B × GA B => b p.1 p.2))
      (hA : ∀ g h k : GA B, (AbsoluteUnitTop B).ρ g (a h k) - a (g*h) k +
        a g (h*k) - a g h = 0)
      (hB : ∀ g h k : GA B, (AbsoluteUnitTop B).ρ g (b h k) - b (g*h) k +
        b g (h*k) - b g h = 0)
      (hab : a = b) : nativeAbsoluteUnitClass a ha hA = nativeAbsoluteUnitClass b hb hB := by
    cases hab
    rfl
  exact hCongr r s _ _ _ _ he

/-- The injective native inflation into absolute H² factors through the
actual inflation to every larger finite Galois intermediate field. -/
theorem stageH2Inflation_naturality {E F : Stage B}
    (h : E.toIntermediateField ≤ F.toIntermediateField) (x : H2 (finiteStageUnitRep E)) :
    stageH2Inflation F (relativeStageH2Inflation h x) = stageH2Inflation E x := by
  induction x using H2_induction_on with
  | _ z =>
    change stageH2Inflation F ((groupCohomology.map (relativeStageRestriction h)
      (relativeStageCoefficient h) 2) (H2π (finiteStageUnitRep E) z)) =
      stageH2Inflation E (H2π (finiteStageUnitRep E) z)
    rw [H2π_comp_map_apply,stageH2Inflation_apply,stageH2Inflation_apply]
    exact finiteStageH2Class_naturality h z


end StageInflationNaturality

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
