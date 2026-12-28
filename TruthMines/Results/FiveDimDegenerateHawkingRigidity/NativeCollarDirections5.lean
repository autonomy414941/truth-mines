/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonPrincipalMatrix5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingIntrinsicHessian5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma collingFactor4_retract5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {X : Vec4} (hX : X∈S.U_shell) :
    collingFactor4 S g (retractSection S X)=collingFactor4 S g X := by
  unfold collingFactor4
  have hq:=retractSection_mem S hX
  have hY := S.ray_y_fn (retractSection S X) hq.1 hq.2 (S.r_fn X) (abs_lt.mp (S.r_bounds X hX))
  change S.y_fn (radialRay S (S.r_fn X) (retractSection S X))=S.y_fn (retractSection S X) at hY
  rw [show radialRay S (S.r_fn X) (retractSection S X)=X from S.retract_ray_eq X hX] at hY
  rw [hY]

lemma collingFactor4_normal_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hX : X∈S.U_shell) :
    fderiv ℝ (collingFactor4 S g) X (S.gradR4 X)=0 :=
  radialConstant_normal_deriv S (contDiffOn_collingFactor4 D) (fun _ hx=>collingFactor4_retract5 S g hx) hX

lemma retractSection_normal_deriv5 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    fderiv ℝ (retractSection S) X (S.gradR4 X)=0 := by
  rw [←nativeDilation4_zero_eq5]
  exact nativeDilation4_zero_normal5 S hX

/-- In the calibrated boost, the radial coordinate derivative is
exactly logarithmic and no derivative of the radial calibration
leaks into the angular directions. -/
lemma calR4_boost_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hX : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ (calR4 S g) X (calibratedBoostSpatial4 S X (collingFactor4 S g X) (calR4 S g X)
      (fderiv ℝ (collingFactor4 S g) X) w)=calR4 S g X*⟪S.gradR4 X,w⟫_ℝ := by
  let Γ:=collingFactor4 S g X
  let ρ:=calR4 S g X
  let dΓ:=fderiv ℝ (collingFactor4 S g) X
  let V:=S.tangentProj4 X w
  let B:=calibratedBoostSpatial4 S X Γ ρ dΓ w
  have hΓ : Γ≠0 := (collingFactor4_pos S g X).ne'
  have hR := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have hG := (((contDiffOn_collingFactor4 D).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun z=> (collingFactor4 S g z)⁻¹)
      ((-((collingFactor4 S g X)^2)⁻¹) • dΓ) X :=
    (hasDerivAt_inv hΓ).comp_hasFDerivAt X hG
  have hr := (hR.fun_mul hi).fderiv
  rw [show calR4 S g=(fun z=>S.r_fn z*(collingFactor4 S g z)⁻¹) from funext fun _=>div_eq_mul_inv _ _,hr]
  simp only [_root_.smul_apply,_root_.add_apply,smul_eq_mul]
  have hdB : dΓ B=dΓ V := by
    unfold B calibratedBoostSpatial4 V
    rw [map_add,map_smul,collingFactor4_normal_deriv5 D hX,smul_zero,add_zero]
  have hnB : ⟪S.gradR4 X,B⟫_ℝ=Γ*ρ*⟪S.gradR4 X,w⟫_ℝ+ρ*dΓ V :=
    inner_gradR4_add_normal S hX w _
  simp only [←div_eq_mul_inv]
  change S.r_fn X*(-(Γ^2)⁻¹*dΓ B)+Γ⁻¹*(fderiv ℝ S.r_fn X B)=ρ*⟪S.gradR4 X,w⟫_ℝ
  rw [radialGradient_dot,hdB,hnB]
  have hρ : S.r_fn X=Γ*ρ := by
    unfold ρ calR4 Γ
    field_simp [(collingFactor4_pos S g X).ne']
  rw [hρ]
  field_simp
  ring

lemma retractSection_boost_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {X : Vec4} (hX : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ (retractSection S) X (calibratedBoostSpatial4 S X (collingFactor4 S g X) (calR4 S g X)
      (fderiv ℝ (collingFactor4 S g) X) w)=fderiv ℝ (retractSection S) X w := by
  unfold calibratedBoostSpatial4
  rw [map_add,map_smul,retractSection_normal_deriv5 S hX,smul_zero,add_zero]
  unfold CompactT2HorizonShell3.tangentProj4
  rw [map_sub,map_smul,retractSection_normal_deriv5 S hX,smul_zero,sub_zero]

def nativeCollarCoordinates4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) : ℝ×Vec4 :=
  (calR4 S g X,retractSection S X)

lemma nativeCollarCoordinates_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ ∞ (nativeCollarCoordinates4 S g) S.U_shell :=
  (contDiffOn_calR4 D).prodMk (retractSection_smooth S)

lemma nativeCollarCoordinates_boost_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hX : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ (nativeCollarCoordinates4 S g) X
      (calibratedBoostSpatial4 S X (collingFactor4 S g X) (calR4 S g X)
        (fderiv ℝ (collingFactor4 S g) X) w)=
      (calR4 S g X*⟪S.gradR4 X,w⟫_ℝ,fderiv ℝ (retractSection S) X w) := by
  have hρ := (((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have hR := (((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have h := (hρ.prodMk hR).fderiv
  change fderiv ℝ (nativeCollarCoordinates4 S g) X = _ at h
  rw [h,ContinuousLinearMap.prod_apply,calR4_boost_deriv5 D hX,retractSection_boost_deriv5 hX]

/-- The singular temporal component and the smooth angular component
of a stationary scalar's differential are the actual calibrated
coordinate derivatives. The only angular coordinate change is the
smooth differential of the global section retraction. -/
lemma nativeCollarScalar_boost_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hX : X∈S.U_shell)
    {F : ℝ×Vec4→ℝ} (hF : DifferentiableAt ℝ F (nativeCollarCoordinates4 S g X)) (w : Vec4) :
    fderiv ℝ (F ∘ nativeCollarCoordinates4 S g) X
      (calibratedBoostSpatial4 S X (collingFactor4 S g X) (calR4 S g X)
        (fderiv ℝ (collingFactor4 S g) X) w)=
      fderiv ℝ F (nativeCollarCoordinates4 S g X)
        (calR4 S g X*⟪S.gradR4 X,w⟫_ℝ,fderiv ℝ (retractSection S) X w) := by
  rw [fderiv_comp X hF (((nativeCollarCoordinates_smooth5 D).contDiffAt
    (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    nativeCollarCoordinates_boost_deriv5 D hX]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
