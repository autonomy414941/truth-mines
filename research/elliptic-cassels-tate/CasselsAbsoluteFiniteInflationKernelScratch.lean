import CasselsAbsoluteFiniteOneCochainsScratch
import CasselsNativeTwoCoboundaryConverseScratch
import CasselsNaturalFiniteUnitInflationScratch

open CategoryTheory TopRep Rep groupCohomology AlgEquiv
open CasselsFiniteNativeGlueScratch CasselsNativeResidualScratch
open CasselsAbsoluteFiniteTwoCocyclesScratch CasselsAbsoluteFiniteH2RepresentationScratch
open CasselsAbsoluteFiniteOneCochainsScratch CasselsNativeTwoCoboundaryConverseScratch
open CasselsNaturalFiniteUnitInflationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsAbsoluteFiniteInflationKernelScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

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

#print axioms finiteStageH2Class_zero_implies_finite_zero

end CasselsAbsoluteFiniteInflationKernelScratch
