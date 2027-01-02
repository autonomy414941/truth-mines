/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralIdentity

/-! # Native axis and horizon currents

The logarithm in the axis current is log U (regular at its open axis),
not the regularized axial logarithm. The horizon current uses log V
(regular at its open horizon). The twist component uses the verified
smooth representative of the true physical target gradient.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCurrentDensity (S:Space)(z:OrbitPlane):ℝ := S.U z*S.V z

def nativeCurrentTwist (S:Space)(T:GlobalTwist S)(i:Fin 2)(z:OrbitPlane):ℝ :=
  if i=0 then compactnessTwistX S T z else compactnessTwistY S T z

def nativeAxisCurrent (S:Space)(T:GlobalTwist S)(north:Bool)(i:Fin 2)(z:OrbitPlane):ℝ :=
  -2*(nativeCurrentDensity S z*d S.μ i (fun w=>Real.log (S.U w)) z)+
    2*(nativeCurrentDensity S z*nativeAxisNormalizedTwist S T north z*nativeCurrentTwist S T i z)

def nativeHorizonCurrent (S:Space)(i:Fin 2)(z:OrbitPlane):ℝ :=
  -2*(nativeCurrentDensity S z*d S.μ i (fun w=>Real.log (S.V w)) z)

def nativeAxisConserved (S:Space)(T:GlobalTwist S)(north:Bool)(i:Fin 2)(z:OrbitPlane):ℝ :=
  d S.μ i (nativeCurrentDensity S) z+nativeAxisCurrent S T north i z

def nativeHorizonConserved (S:Space)(T:GlobalTwist S)(north:Bool)(i:Fin 2)(z:OrbitPlane):ℝ :=
  d S.μ i (nativeCurrentDensity S) z+nativeHorizonCurrent S i z-
    2*(nativeCurrentDensity S z*nativeAxisNormalizedTwist S T north z*nativeCurrentTwist S T i z)

theorem nativeCurrentDensity_eq (S:Space)(T:GlobalTwist S):
    nativeCurrentDensity S=(actualTargetBackground S T).ρ:=
  (nativeRegularFields_rho S T).symm

theorem nativeCurrentDensity_smooth (S:Space):ContDiff ℝ ∞ (nativeCurrentDensity S):=
  (U_smooth S).mul (V_smooth S)

theorem nativeCurrentTwist_smooth (S:Space)(T:GlobalTwist S)(i:Fin 2):
    ContDiff ℝ ∞ (nativeCurrentTwist S T i):=by
  by_cases hi:i=0
  · rw [show nativeCurrentTwist S T i=compactnessTwistX S T by funext z; simp [nativeCurrentTwist,hi]]
    exact compactnessTwistX_smooth S T
  · rw [show nativeCurrentTwist S T i=compactnessTwistY S T by funext z; simp [nativeCurrentTwist,hi]]
    exact compactnessTwistY_smooth S T

private theorem actual_p_eq (S:Space)(T:GlobalTwist S):
    (actualTargetBackground S T).p=fun z=>Real.log (S.V z):=by
  change (nativeRegularFields S T).logAxial=_
  unfold RegularTrialFields.logAxial
  rw [nativeRegularFields_axial]

theorem nativeCurrentTwist_eq_target (S:Space)(T:GlobalTwist S)(i:Fin 2)
    {z:OrbitPlane}(hz:0<S.V z):
    nativeCurrentTwist S T i z=targetB S.μ (actualTargetBackground S T) i z:=by
  have h:=compactness_twist_rates S T z
  have ex : Real.exp (2*Real.log (S.V z))=(S.V z)^2:=by
    rw [show 2*Real.log (S.V z)=Real.log (S.V z)+Real.log (S.V z) by ring,
      Real.exp_add,Real.exp_log hz,pow_two]
  unfold targetB
  rw [actual_p_eq,ex]
  change nativeCurrentTwist S T i z=d S.μ i T.Y z/(2*S.V z^2)
  fin_cases i
  · change nativeCurrentTwist S T 0 z=d S.μ 0 T.Y z/(2*S.V z^2)
    rw [d0]
    change compactnessTwistX S T z=S.μ⁻¹*orbD 0 T.Y z/(2*S.V z^2)
    rw [h.1]
    field_simp [hz.ne',S.μ_pos.ne']
  · change nativeCurrentTwist S T 1 z=d S.μ 1 T.Y z/(2*S.V z^2)
    rw [d1]
    change compactnessTwistY S T z=orbD 1 T.Y z/(2*S.V z^2)
    rw [h.2]
    field_simp [hz.ne']

private theorem d_log_rate (μ:ℝ)(i:Fin 2){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z)(hn:f z≠0):
    d μ i (fun w=>Real.log (f w)) z=d μ i f z/f z:=by
  have H:=hf.hasFDerivAt.log hn
  unfold d directional
  rw [H.fderiv]
  simp [div_eq_mul_inv,mul_comm]

/-- The literal density derivative splits into the two physical log
derivatives on the open orbit rectangle. -/
theorem nativeCurrentDensity_gradient (S:Space)(i:Fin 2){z:OrbitPlane}(hz:z∈Exterior):
    d S.μ i (nativeCurrentDensity S) z=
      nativeCurrentDensity S z*(d S.μ i (fun w=>Real.log (S.U w)) z+
        d S.μ i (fun w=>Real.log (S.V w)) z):=by
  have hU:DifferentiableAt ℝ S.U z:=(U_smooth S).differentiable (by simp) z
  have hV:DifferentiableAt ℝ S.V z:=(V_smooth S).differentiable (by simp) z
  rw [show nativeCurrentDensity S=(fun w=>S.U w*S.V w) from rfl,d_product S.μ i hU hV,
    d_log_rate S.μ i hU (U_pos S hz).ne',d_log_rate S.μ i hV (V_pos S hz).ne']
  field_simp [(U_pos S hz).ne',(V_pos S hz).ne']

theorem nativeHorizonCurrent_eq_target (S:Space)(T:GlobalTwist S)(i:Fin 2):
    nativeHorizonCurrent S i=targetHorizonCurrent S.μ (actualTargetBackground S T) i:=by
  unfold nativeHorizonCurrent targetHorizonCurrent
  rw [nativeCurrentDensity_eq S T,actual_p_eq]

theorem nativeHorizonConserved_eq_target (S:Space)(T:GlobalTwist S)(north:Bool)
    (i:Fin 2){z:OrbitPlane}(hz:z∈Exterior):
    nativeHorizonConserved S T north i z=
      targetHorizonConserved S.μ (actualTargetBackground S T) (relativeAxisTwistValue T north) i z:=by
  unfold nativeHorizonConserved targetHorizonConserved targetRelativeTwistFlux
  rw [nativeCurrentDensity_eq S T,nativeHorizonCurrent_eq_target S T,
    nativeAxisNormalizedTwist_eq_target S T north hz,nativeCurrentTwist_eq_target S T i (V_pos S hz)]

/-- The opposite currents agree up to sign in the interior, though each
has its own regular edge representation. -/
theorem nativeAxisConserved_eq_neg_horizon (S:Space)(T:GlobalTwist S)(north:Bool)
    (i:Fin 2){z:OrbitPlane}(hz:z∈Exterior):
    nativeAxisConserved S T north i z= -nativeHorizonConserved S T north i z:=by
  unfold nativeAxisConserved nativeAxisCurrent nativeHorizonConserved nativeHorizonCurrent
  rw [nativeCurrentDensity_gradient S i hz]
  ring

private theorem actual_current_data (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    ContDiffAt ℝ ∞ A.ρ z∧ContDiffAt ℝ ∞ A.p z∧ContDiffAt ℝ ∞ A.Y z:=by
  dsimp only
  rw [←nativeCurrentDensity_eq S T,actual_p_eq]
  exact ⟨(nativeCurrentDensity_smooth S).contDiffAt,
    (V_smooth S).contDiffAt.log (V_pos S hz).ne',T.smooth.contDiffAt⟩

/-- Actual P divergence, with the frozen physical coefficients. -/
theorem nativeHorizonCurrent_divergence (S:Space)(T:GlobalTwist S)
    {z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    divergence S.μ (nativeHorizonCurrent S) z=
      A.ρ z*(2*targetPotential A z+4*targetTwistEnergy S.μ A z):=by
  obtain ⟨ρs,ps,_⟩:=actual_current_data S T hz
  dsimp only
  rw [show nativeHorizonCurrent S=targetHorizonCurrent S.μ (actualTargetBackground S T) from
    funext (nativeHorizonCurrent_eq_target S T)]
  exact targetHorizonCurrent_divergence S.μ _ ρs ps (actualTargetBackground_equations S T hz)

/-- Actual corrected K_p is conserved. -/
theorem nativeHorizonConserved_divergence (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    divergence S.μ (nativeHorizonConserved S T north) z=0:=by
  obtain ⟨ρs,ps,Ys⟩:=actual_current_data S T hz
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have h (i:Fin 2) :
      d S.μ i (nativeHorizonConserved S T north i) z=
        d S.μ i (targetHorizonConserved S.μ (actualTargetBackground S T) (relativeAxisTwistValue T north) i) z:=by
    apply d_local_eq
    filter_upwards [hO.mem_nhds hz] with w hw
    exact nativeHorizonConserved_eq_target S T north i hw
  unfold divergence
  simp_rw [h]
  exact targetHorizonConserved_divergence S.μ _ _ ρs ps Ys (actualTargetBackground_equations S T hz)

private theorem nativeHorizonConserved_smooth_interior (S:Space)(T:GlobalTwist S)(north:Bool)
    (i:Fin 2){z:OrbitPlane}(hz:z∈Exterior):
    ContDiffAt ℝ ∞ (nativeHorizonConserved S T north i) z:=by
  obtain ⟨ρs,ps,Ys⟩:=actual_current_data S T hz
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  apply (targetHorizonConserved_smoothAt S.μ _ (relativeAxisTwistValue T north) i ρs ps Ys).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hz] with w hw
  exact nativeHorizonConserved_eq_target S T north i hw

/-- Actual corrected K_a is conserved, by its exact interior relation
to K_p. -/
theorem nativeAxisConserved_divergence (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    divergence S.μ (nativeAxisConserved S T north) z=0:=by
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have h (i:Fin 2) : d S.μ i (nativeAxisConserved S T north i) z=
      -d S.μ i (nativeHorizonConserved S T north i) z:=by
    rw [d_local_eq S.μ i (g:=fun w=>-1*nativeHorizonConserved S T north i w)
      (by
        filter_upwards [hO.mem_nhds hz] with w hw
        simpa using nativeAxisConserved_eq_neg_horizon S T north i hw),
      d_scale S.μ i (-1) ((nativeHorizonConserved_smooth_interior S T north i hz).differentiableAt (by simp))]
    ring
  have hp:=nativeHorizonConserved_divergence S T north hz
  unfold divergence at hp ⊢
  simp_rw [h]
  simp only [Fin.sum_univ_two] at hp ⊢
  linarith

/-- The actual axis current J_a has divergence q_phys*ρ. -/
theorem nativeAxisCurrent_divergence (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    divergence S.μ (nativeAxisCurrent S T north) z=2*targetPotential A z*A.ρ z:=by
  let A:=actualTargetBackground S T
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have h (i:Fin 2) : d S.μ i (nativeAxisCurrent S T north i) z=
      -d S.μ i (nativeHorizonConserved S T north i) z-
        d S.μ i (d S.μ i A.ρ) z:=by
    have hs:=nativeHorizonConserved_smooth_interior S T north i hz
    obtain ⟨ρs,_,_⟩:=actual_current_data S T hz
    rw [d_local_eq S.μ i (g:=fun w=>-1*nativeHorizonConserved S T north i w-d S.μ i A.ρ w)
      (by
        filter_upwards [hO.mem_nhds hz] with w hw
        have h:=nativeAxisConserved_eq_neg_horizon S T north i hw
        unfold nativeAxisConserved at h
        rw [nativeCurrentDensity_eq S T] at h
        linarith),
      d_difference S.μ i ((contDiffAt_const.mul hs).differentiableAt (by simp))
        ((d_smoothAt S.μ i ρs).differentiableAt (by simp)),
      d_scale S.μ i (-1) (hs.differentiableAt (by simp))]
    ring
  have hp:=nativeHorizonConserved_divergence S T north hz
  have hr:=(actualTargetBackground_equations S T hz).1
  unfold laplacian divergence at hr
  unfold divergence at hp ⊢
  simp_rw [h]
  simp only [Fin.sum_univ_two] at hp hr ⊢
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
