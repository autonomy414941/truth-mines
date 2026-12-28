/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinWeightedComparison
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! The comparison current extends through the genuine rods. Its
axis integral vanishes by the conical openings, while its two
horizon values are precisely the actual normal mass-density offsets. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison.Hyperbolic
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

variable (S:Space) (K Z B:OrbitPlane→ℝ)

theorem comparison_axis_flux (x y:ℝ)(hy:y=0∨y=π)(hz:0<Z (x,y))
    (hK:K (x,y)=log (Z (x,y)))(hB:B (x,y)=0):
    flux S K Z B 1 (x,y)=0:=by
  let p:OrbitPlane:=(x,y)
  have sy:sin y=0:=by rcases hy with h|h <;> simp [h]
  have V:S.V p=0:=by simp [p,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,sy]
  have r:rho S p=0:=by simp [rho,V]
  have dx:orbD 1 (rho S) p=S.U p*orbD 1 S.V p:=by
    unfold rho
    rw [orbD_mul (U_smooth S) (V_smooth S),V,mul_zero,zero_add]
  have wj:weightedJ S 1 p=0:=by rw [weightedJ_one];simp [V]
  have D:displacementU Z B p=K p:=by
    unfold displacementU p
    rw [hB,ξa_vertical hz,hK]
  unfold flux weightedU
  rw [r,dx,wj,D]
  ring

theorem comparison_horizon_flux (x y:ℝ)(hx:x=0∨x=π)(hy:y∈Icc 0 π):
    flux S K Z B 0 (x,y)= -S.μ * cos x * horizonFlux S x y * K (x,y):=by
  let p:OrbitPlane:=(x,y)
  have H:=horizon_normal_flux S x y hx hy
  have sx:sin x=0:=by rcases hx with h|h <;> simp [h]
  have U:S.U p=0:=by simp [p,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,sx]
  have wU:weightedU S 0 p=0:=by simp [weightedU,U]
  have wJ:weightedJ S 0 p=0:=by
    rw [weightedJ_zero]
    change S.μ*(S.V p)^2*orbD 1 S.drag p=0
    rw [dragY_factor]
    simp [p,sx]
  have dr:orbD 0 (rho S) p=S.μ*cos x*horizonFlux S x y:=by
    have h:=H.2
    change S.μ⁻¹*orbD 0 (rho S) p=cos x*horizonFlux S x y at h
    field_simp [S.μ_pos.ne'] at h
    linear_combination h
  unfold flux
  rw [H.1,wU,wJ,dr]
  ring

private theorem smoothDAt {F:OrbitPlane→ℝ}{p:OrbitPlane}
    (h:ContDiffAt ℝ ∞ F p)(i:OrbitSlot):ContDiffAt ℝ ∞ (orbD i F) p:=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

private theorem sliceX_dAt {F:OrbitPlane→ℝ}{x y:ℝ}(h:ContDiffAt ℝ ∞ F (x,y)):
    HasDerivAt (fun t=>F (t,y)) (orbD 0 F (x,y)) x:=by
  have c:HasDerivAt (fun t:ℝ=>(t,y)) ((1,0):OrbitPlane) x:=
    HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y)
  have hD:=((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x c)
  exact hD
private theorem sliceY_dAt {F:OrbitPlane→ℝ}{x y:ℝ}(h:ContDiffAt ℝ ∞ F (x,y)):
    HasDerivAt (fun t=>F (x,t)) (orbD 1 F (x,y)) y:=by
  have c:HasDerivAt (fun t:ℝ=>(x,t)) ((0,1):OrbitPlane) y:=
    HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y)
  have hD:=((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y c)
  exact hD

/-- Rectangular divergence theorem with actual smooth germs also on
the corners. The functions need not be regular away from the closed rectangle. -/
theorem closed_rectangle_flux_nonpositive {μ:ℝ}(hμ:0<μ)
    {F G:OrbitPlane→ℝ}
    (hF:∀ p∈closedOrbitRect2,ContDiffAt ℝ ∞ F p)
    (hG:∀ p∈closedOrbitRect2,ContDiffAt ℝ ∞ G p)
    (hdiv:∀ p∈Exterior, μ⁻¹^2*orbD 0 F p+orbD 1 G p≤0)
    (haxis:∀ x∈Icc 0 π,G (x,0)=0∧G (x,π)=0):
    (∫ y in (0:ℝ)..π,F (π,y)-F (0,y))≤0:=by
  let D:OrbitPlane→ℝ:=fun p=>μ⁻¹^2*orbD 0 F p+orbD 1 G p
  have dF:ContinuousOn (orbD 0 F) closedOrbitRect2:=fun p hp=>
    (smoothDAt (hF p hp) 0).continuousAt.continuousWithinAt
  have dG:ContinuousOn (orbD 1 G) closedOrbitRect2:=fun p hp=>
    (smoothDAt (hG p hp) 1).continuousAt.continuousWithinAt
  have dFc:ContinuousOn (fun p=>μ⁻¹^2*orbD 0 F p) closedOrbitRect2:=continuousOn_const.mul dF
  have dC:ContinuousOn D closedOrbitRect2:=dFc.add dG
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    simp [closure_prod_eq,closure_Ioo pi_pos.ne]
  have H:∀p∈closedOrbitRect2,D p≤0:=by
    intro p hp
    have dC':ContinuousOn (fun x=>μ⁻¹^2*orbD 0 F x+orbD 1 G x) (closure Exterior):=by rw [cl];exact dC
    apply le_on_closure hdiv dC' continuousOn_const
    rwa [cl]
  have FI : IntegrableOn (fun p=>μ⁻¹^2*orbD 0 F p) (Icc 0 π ×ˢ Icc 0 π):=
    dFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have fInt(y:ℝ)(hy:y∈Icc 0 π):IntervalIntegrable (fun x=>μ⁻¹^2*orbD 0 F (x,y)) volume 0 π:=
    (dFc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx=>⟨hx,hy⟩)).intervalIntegrable_of_Icc pi_pos.le
  have gInt(x:ℝ)(hx:x∈Icc 0 π):IntervalIntegrable (fun y=>orbD 1 G (x,y)) volume 0 π:=
    (dG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy=>⟨hx,hy⟩)).intervalIntegrable_of_Icc pi_pos.le
  have fIntY(x:ℝ)(hx:x∈Icc 0 π):IntervalIntegrable (fun y=>μ⁻¹^2*orbD 0 F (x,y)) volume 0 π:=
    (dFc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy=>⟨hx,hy⟩)).intervalIntegrable_of_Icc pi_pos.le
  have gx(x:ℝ)(hx:x∈Icc 0 π):(∫ y in (0:ℝ)..π,orbD 1 G (x,y))=0:=by
    have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le
      (fun y hy=>(sliceY_dAt (hG (x,y) ⟨hx,hy⟩)).continuousAt.continuousWithinAt)
      (fun y hy=>sliceY_dAt (hG (x,y) ⟨hx,Ioo_subset_Icc_self hy⟩)) (gInt x hx)
    rwa [(haxis x hx).1,(haxis x hx).2,sub_self] at E
  have fx(y:ℝ)(hy:y∈Icc 0 π):(∫ x in (0:ℝ)..π,μ⁻¹^2*orbD 0 F (x,y))=
      μ⁻¹^2*(F (π,y)-F (0,y)):=by
    have dInt:IntervalIntegrable (fun x=>orbD 0 F (x,y)) volume 0 π:=
      (dF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx=>⟨hx,hy⟩)).intervalIntegrable_of_Icc pi_pos.le
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le
      (fun x hx=>(sliceX_dAt (hF (x,y) ⟨hx,hy⟩)).continuousAt.continuousWithinAt)
      (fun x hx=>sliceX_dAt (hF (x,y) ⟨Ioo_subset_Icc_self hx,hy⟩)) dInt]
  have Y:(∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,μ⁻¹^2*orbD 0 F (x,y))≤0:=by
    have K:0≤∫ x in (0:ℝ)..π,-(∫ y in (0:ℝ)..π,μ⁻¹^2*orbD 0 F (x,y)):=by
      apply intervalIntegral.integral_nonneg pi_pos.le
      intro x hx
      have I:0≤∫ y in (0:ℝ)..π,-D (x,y):=intervalIntegral.integral_nonneg pi_pos.le
        (fun y hy=>neg_nonneg.mpr (H (x,y) ⟨hx,hy⟩))
      rw [intervalIntegral.integral_neg] at I
      change 0≤ -(∫ y in (0:ℝ)..π,μ⁻¹^2*orbD 0 F (x,y)+orbD 1 G (x,y)) at I
      rwa [intervalIntegral.integral_add (fIntY x hx) (gInt x hx),gx x hx,add_zero] at I
    rw [intervalIntegral.integral_neg] at K
    linarith
  have swap:(∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,μ⁻¹^2*orbD 0 F (x,y))=
      ∫ y in (0:ℝ)..π,∫ x in (0:ℝ)..π,μ⁻¹^2*orbD 0 F (x,y):=by
    apply intervalIntegral_intervalIntegral_swap
    rw [uIoc_of_le pi_pos.le]
    exact FI.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [swap] at Y
  have ff:(∫ y in (0:ℝ)..π,∫ x in (0:ℝ)..π,μ⁻¹^2*orbD 0 F (x,y))=
      ∫ y in (0:ℝ)..π,μ⁻¹^2*(F (π,y)-F (0,y)):=by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pi_pos.le]
    exact fx
  rw [ff,intervalIntegral.integral_const_mul] at Y
  exact nonpos_of_mul_nonpos_right Y (by positivity)

theorem integrated_horizon_comparison
    (hK:∀ p∈closedOrbitRect2,ContDiffAt ℝ ∞ K p)
    (hZ:∀ p∈closedOrbitRect2,ContDiffAt ℝ ∞ Z p)
    (hB:∀ p∈closedOrbitRect2,ContDiffAt ℝ ∞ B p)
    (hz:∀ p∈closedOrbitRect2,0<Z p)
    (hAxis:∀ x∈Icc 0 π,∀ y:ℝ,y=0∨y=π→K (x,y)=log (Z (x,y))∧B (x,y)=0)
    (hdiv:∀ p∈Exterior,S.μ⁻¹^2*orbD 0 (flux S K Z B 0) p+orbD 1 (flux S K Z B 1) p≤0):
    (∫ y in (0:ℝ)..π,horizonFlux S π y*K (π,y)+horizonFlux S 0 y*K (0,y))≤0:=by
  have hF(i:OrbitSlot)(p:OrbitPlane)(hp:p∈closedOrbitRect2):ContDiffAt ℝ ∞ (flux S K Z B i) p:=
    flux_smoothAt S K Z B (hK p hp) (hZ p hp) (hB p hp) (hz p hp) i
  have h:=closed_rectangle_flux_nonpositive S.μ_pos (hF 0) (hF 1) hdiv (by
    intro x hx
    exact ⟨comparison_axis_flux S K Z B x 0 (Or.inl rfl)
      (hz _ ⟨hx,⟨le_rfl,pi_pos.le⟩⟩) (hAxis x hx 0 (Or.inl rfl)).1 (hAxis x hx 0 (Or.inl rfl)).2,
      comparison_axis_flux S K Z B x π (Or.inr rfl)
        (hz _ ⟨hx,⟨pi_pos.le,le_rfl⟩⟩) (hAxis x hx π (Or.inr rfl)).1 (hAxis x hx π (Or.inr rfl)).2⟩)
  have e:(∫ y in (0:ℝ)..π,flux S K Z B 0 (π,y)-flux S K Z B 0 (0,y))=
      ∫ y in (0:ℝ)..π,S.μ*(horizonFlux S π y*K (π,y)+horizonFlux S 0 y*K (0,y)):=by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pi_pos.le]
    intro y hy
    change flux S K Z B 0 (π,y)-flux S K Z B 0 (0,y)=S.μ*(horizonFlux S π y*K (π,y)+horizonFlux S 0 y*K (0,y))
    rw [comparison_horizon_flux S K Z B π y (Or.inr rfl) hy,comparison_horizon_flux S K Z B 0 y (Or.inl rfl) hy,
      cos_pi,cos_zero]
    ring
  rw [e,intervalIntegral.integral_const_mul] at h
  exact nonpos_of_mul_nonpos_right h S.μ_pos

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
