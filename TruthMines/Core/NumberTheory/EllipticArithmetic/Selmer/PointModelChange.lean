module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Control
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointModelTransport

/-! # Transport of all-place Selmer cohomology and Sha under a Weierstrass coordinate change -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open CategoryTheory groupCohomology WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open scoped Classical WeierstrassCurve.Affine

section ShaInvariance

attribute [local instance] qbAlg

/-- Helper transporting vanishing under `placePointH1Map` along an equivariant coordinate change. -/
theorem placePointH1Map_nativeCoeffMap_eq_zero
    (F : IntermediateField ℚ ℂ) [NumberField F] (v : Place F)
    {W₁ W₂ : WeierstrassCurve F}
    (f : pointRep W₁ ⟶ pointRep W₂)
    (fv : absPointRep F v.Completion W₁ ⟶ absPointRep F v.Completion W₂)
    (hinter : ∀ P : GeometricPoints W₁,
      (placePointCoeff F v W₂).hom (f.hom P) = fv.hom ((placePointCoeff F v W₁).hom P))
    (x : nativeH1 (pointRep W₁))
    (hx : placePointH1Map F v W₁ x = 0) :
    placePointH1Map F v W₂ (nativeCoeffMap f x) = 0 := by
  have hLC₁ := locallyConstant_pointOrbit W₁
  have hLC₂ := locallyConstant_pointOrbit W₂
  have hLCv₁ := absPointRep_locallyConstant F v.Completion W₁
  have hLCv₂ := absPointRep_locallyConstant F v.Completion W₂
  obtain ⟨z, _, hz⟩ :=
    (mem_continuousClasses_iff (pointRep W₁) (discreteH1Comparison (pointRep W₁) hLC₁ x).val).1
      (discreteH1Comparison (pointRep W₁) hLC₁ x).prop
  obtain ⟨b₁, hb₁⟩ :=
    (nativeH1_map_eq_zero_iff (gkPlaceRestriction F v) (placePointCoeff F v W₁)
      hLC₁ hLCv₁ x z hz).mp hx
  let z₂ := groupCohomology.mapCocycles₁ (MonoidHom.id (GK F)) f z
  have hz₂ : groupCohomology.H1π (pointRep W₂) z₂ =
      (discreteH1Comparison (pointRep W₂) hLC₂ (nativeCoeffMap f x)).val := by
    rw [discreteH1Comparison_natural f hLC₁ hLC₂ x]
    change groupCohomology.H1π (pointRep W₂) z₂ =
      groupCohomology.map (MonoidHom.id (GK F)) f 1 (discreteH1Comparison (pointRep W₁) hLC₁ x).val
    rw [← hz, groupCohomology.H1π_comp_map_apply]
  refine (nativeH1_map_eq_zero_iff (gkPlaceRestriction F v) (placePointCoeff F v W₂)
    hLC₂ hLCv₂ (nativeCoeffMap f x) z₂ hz₂).mpr ⟨fv.hom b₁, fun σ ↦ ?_⟩
  have hcoc : z₂ (gkPlaceRestriction F v σ) = f.hom (z (gkPlaceRestriction F v σ)) := rfl
  rw [hcoc, hinter (z (gkPlaceRestriction F v σ)), hb₁ σ, map_sub]
  have hρ := LinearMap.congr_fun (fv.hom.isIntertwining' σ) b₁
  dsimp at hρ ⊢
  rw [hρ]

def eqVariableChangePointEquiv {F Ω : Type*} [Field F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    (W₁.toAffine ⁄ Ω).Point ≃+ (W₂.toAffine ⁄ Ω).Point :=
  (affineCurveEqPointEquiv (F := Ω) (by rw [← hCW])).trans
    (baseChangedVariableChangePointEquiv C W₂)

theorem eqVariableChangePointEquiv_comm_map
    {F Ω₁ Ω₂ : Type*} [Field F] [Field Ω₁] [Field Ω₂] [DecidableEq Ω₁] [DecidableEq Ω₂]
    [Algebra F Ω₁] [Algebra F Ω₂]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁)
    (σ : Ω₁ →ₐ[F] Ω₂) (P : (W₁.toAffine ⁄ Ω₁).Point) :
    eqVariableChangePointEquiv C hCW (Point.map (W' := W₁.toAffine) σ P) =
      Point.map (W' := W₂.toAffine) σ (eqVariableChangePointEquiv C hCW P) := by
  have h1 : affineCurveEqPointEquiv (F := Ω₂) (by rw [← hCW])
        (Point.map (W' := W₁.toAffine) σ P) =
      Point.map (W' := (C • W₂).toAffine) σ
        (affineCurveEqPointEquiv (F := Ω₁) (by rw [← hCW]) P) := by
    cases P with
    | zero => rfl
    | some x y h =>
      rw [Point.map_some]
      change Point.some (σ x) (σ y) _ = Point.map σ (Point.some x y _)
      rw [Point.map_some]
  dsimp only [eqVariableChangePointEquiv, AddEquiv.trans_apply]
  rw [h1, baseChangedVariableChangePointEquiv_comm_map]

theorem eqVariableChangePointEquiv_symm_comm_map
    {F Ω₁ Ω₂ : Type*} [Field F] [Field Ω₁] [Field Ω₂] [DecidableEq Ω₁] [DecidableEq Ω₂]
    [Algebra F Ω₁] [Algebra F Ω₂]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁)
    (σ : Ω₁ →ₐ[F] Ω₂) (P : (W₂.toAffine ⁄ Ω₁).Point) :
    (eqVariableChangePointEquiv C hCW).symm (Point.map (W' := W₂.toAffine) σ P) =
      Point.map (W' := W₁.toAffine) σ ((eqVariableChangePointEquiv C hCW).symm P) := by
  apply (eqVariableChangePointEquiv C hCW).injective
  rw [AddEquiv.apply_symm_apply, eqVariableChangePointEquiv_comm_map,
    AddEquiv.apply_symm_apply]

def pointRepHom_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    pointRep W₁ ⟶ pointRep W₂ :=
  Rep.ofHom ⟨(eqVariableChangePointEquiv (Ω := qbar) C hCW).toIntLinearEquiv.toLinearMap,
    fun g ↦ LinearMap.ext fun P ↦
      eqVariableChangePointEquiv_comm_map C hCW (GKEquiv F g).toAlgHom P⟩

def pointRepInv_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    pointRep W₂ ⟶ pointRep W₁ :=
  Rep.ofHom ⟨(eqVariableChangePointEquiv (Ω := qbar) C hCW).symm.toIntLinearEquiv.toLinearMap,
    fun g ↦ LinearMap.ext fun P ↦
      eqVariableChangePointEquiv_symm_comm_map C hCW (GKEquiv F g).toAlgHom P⟩

def absPointRepHom_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    absPointRep F v.Completion W₁ ⟶ absPointRep F v.Completion W₂ :=
  Rep.ofHom
    ⟨(eqVariableChangePointEquiv (Ω := AlgebraicClosure v.Completion) C
        hCW).toIntLinearEquiv.toLinearMap,
      fun σ ↦ LinearMap.ext fun P ↦
        eqVariableChangePointEquiv_comm_map C hCW (absAutOver F v.Completion σ).toAlgHom P⟩

def absPointRepInv_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    absPointRep F v.Completion W₂ ⟶ absPointRep F v.Completion W₁ :=
  Rep.ofHom
    ⟨(eqVariableChangePointEquiv (Ω := AlgebraicClosure v.Completion) C
        hCW).symm.toIntLinearEquiv.toLinearMap,
      fun σ ↦ LinearMap.ext fun P ↦
        eqVariableChangePointEquiv_symm_comm_map C hCW (absAutOver F v.Completion σ).toAlgHom P⟩

def pointH1Equiv_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    nativeH1 (pointRep W₁) ≃+ nativeH1 (pointRep W₂) where
  toFun := ConcreteCategory.hom (nativeCoeffMap (pointRepHom_eqVariableChange F C hCW))
  invFun := ConcreteCategory.hom (nativeCoeffMap (pointRepInv_eqVariableChange F C hCW))
  left_inv x := by
    let fHom := pointRepHom_eqVariableChange F C hCW
    let fInv := pointRepInv_eqVariableChange F C hCW
    have hLC₁ := locallyConstant_pointOrbit W₁
    have hLC₂ := locallyConstant_pointOrbit W₂
    apply (discreteH1Comparison (pointRep W₁) hLC₁).injective
    apply Subtype.ext
    obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
      (discreteH1Comparison (pointRep W₁) hLC₁ x).prop
    rw [discreteH1Comparison_natural fInv hLC₂ hLC₁,
      discreteH1Comparison_natural fHom hLC₁ hLC₂]
    change groupCohomology.map (MonoidHom.id (GK F)) fInv 1
      (groupCohomology.map (MonoidHom.id (GK F)) fHom 1
        (discreteH1Comparison _ hLC₁ x).val) = (discreteH1Comparison _ hLC₁ x).val
    rw [← hz, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply]
    congr 1
    apply Subtype.ext
    funext g
    exact (eqVariableChangePointEquiv (Ω := qbar) C hCW).symm_apply_apply (z g)
  right_inv y := by
    let fHom := pointRepHom_eqVariableChange F C hCW
    let fInv := pointRepInv_eqVariableChange F C hCW
    have hLC₁ := locallyConstant_pointOrbit W₁
    have hLC₂ := locallyConstant_pointOrbit W₂
    apply (discreteH1Comparison (pointRep W₂) hLC₂).injective
    apply Subtype.ext
    obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
      (discreteH1Comparison (pointRep W₂) hLC₂ y).prop
    rw [discreteH1Comparison_natural fHom hLC₁ hLC₂,
      discreteH1Comparison_natural fInv hLC₂ hLC₁]
    change groupCohomology.map (MonoidHom.id (GK F)) fHom 1
      (groupCohomology.map (MonoidHom.id (GK F)) fInv 1
        (discreteH1Comparison _ hLC₂ y).val) = (discreteH1Comparison _ hLC₂ y).val
    rw [← hz, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply]
    congr 1
    apply Subtype.ext
    funext g
    exact (eqVariableChangePointEquiv (Ω := qbar) C hCW).apply_symm_apply (z g)
  map_add' x y :=
    map_add (ConcreteCategory.hom (nativeCoeffMap (pointRepHom_eqVariableChange F C hCW))) x y

def pointShaEquiv_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    pointSha F W₁ ≃+ pointSha F W₂ := by
  let fHom := pointRepHom_eqVariableChange F C hCW
  let fInv := pointRepInv_eqVariableChange F C hCW
  let fvHom := fun v : Place F ↦ absPointRepHom_eqVariableChange F v C hCW
  let fvInv := fun v : Place F ↦ absPointRepInv_eqVariableChange F v C hCW
  let eH1 := pointH1Equiv_eqVariableChange F C hCW
  exact
    { toFun := fun x ↦ ⟨eH1 x.1, fun v ↦
        placePointH1Map_nativeCoeffMap_eq_zero F v fHom (fvHom v)
          (fun P ↦ (eqVariableChangePointEquiv_comm_map C hCW (placeQbarMap F v) P).symm)
          x.1 (x.2 v)⟩
      invFun := fun y ↦ ⟨eH1.symm y.1, fun v ↦
        placePointH1Map_nativeCoeffMap_eq_zero F v fInv (fvInv v)
          (fun P ↦ (eqVariableChangePointEquiv_symm_comm_map C hCW (placeQbarMap F v) P).symm)
          y.1 (y.2 v)⟩
      left_inv := fun x ↦ Subtype.ext (eH1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eH1.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eH1 x.1 y.1) }

/-- Any rational coordinate change induces an additive equivalence on the full Sha kernel. -/
def pointShaEquiv_variableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) (C : VariableChange F) :
    pointSha F (C • W) ≃+ pointSha F W :=
  pointShaEquiv_eqVariableChange F C rfl

end ShaInvariance

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
