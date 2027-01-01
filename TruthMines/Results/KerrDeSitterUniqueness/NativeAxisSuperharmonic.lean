/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSquareAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.FlatBochner
import Mathlib.Tactic

/-! # Native superharmonic square completion

The axis-regular b is the true relative twist from the normalized
twist equation. The two potentials W and w below are literal fields
of the frozen solution; the lower bound does not assume small twist.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeAxisLogLapse (S:Space)(z:OrbitPlane):ℝ:=Real.log (S.U z)
def nativeAxisBasePotential (S:Space)(z:OrbitPlane):ℝ:=S.a z+nativeAxisLogLapse S z
def nativeAxisSquarePotential (S:Space)(T:GlobalTwist S)(north:Bool)(η:ℝ)(z:OrbitPlane):ℝ:=
  nativeAxisBasePotential S z-Real.log (1+(nativeAxisNormalizedTwist S T north z)^2)-
    η*(nativeAxisNormalizedTwist S T north z)^2

private theorem flat_lap_eq (μ:ℝ){f:OrbitPlane→ℝ}{z:OrbitPlane}(hf:ContDiffAt ℝ ∞ f z):
    conformalLaplacian μ f z=laplacian μ f z:=laplacian_eq_dsum μ hf

private theorem flat_lap_germ (μ:ℝ){f g:OrbitPlane→ℝ}{z:OrbitPlane}(H:f=ᶠ[𝓝 z]g):
    conformalLaplacian μ f z=conformalLaplacian μ g z:=by
  have dd(v:OrbitPlane):directional v (directional v f) z=directional v (directional v g) z:=
    directional_congr _ (H.eventuallyEq_nhds.mono fun _ h=>directional_congr _ h)
  unfold conformalLaplacian dxConformal dyConformal
  rw [dd,dd]

private theorem flat_lap_sub (μ:ℝ){f g:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f z)(hg:ContDiffAt ℝ ∞ g z):
    conformalLaplacian μ (fun w=>f w-g w) z=conformalLaplacian μ f z-conformalLaplacian μ g z:=by
  have H:=conformalLap_linear μ (-1) (hg.of_le (by simp: (2:ℕ∞ω)≤∞)) (hf.of_le (by simp: (2:ℕ∞ω)≤∞))
  rw [show (fun w=>(-1:ℝ)*g w+f w)=(fun w=>f w-g w) by funext w;ring] at H
  linarith only [H]

private theorem scalar_log_d (μ:ℝ)(i:Fin 2){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z)(hn:f z≠0):
    d μ i (fun w=>Real.log (f w)) z=d μ i f z/f z:=by
  unfold d directional
  rw [(hf.hasFDerivAt.log hn).fderiv]
  simp [div_eq_mul_inv,mul_comm]

private theorem scalar_log_lap (μ:ℝ){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f z)(hn:f z≠0):
    conformalLaplacian μ (fun w=>Real.log (f w)) z=
      -(f z)⁻¹^2*conformalDot μ f f z+(f z)⁻¹*conformalLaplacian μ f z:=by
  have law:∀ᶠ t in 𝓝 (f z),HasDerivAt Real.log t⁻¹ t:=by
    filter_upwards [eventually_ne_nhds hn] with t ht
    exact Real.hasDerivAt_log ht
  have H:HasDerivAt (fun t:ℝ=>t⁻¹) (-(f z)⁻¹^2) (f z):=by
    simpa only [inv_pow] using hasDerivAt_inv hn
  exact lap_chain μ (hf.of_le (by simp)) law H

private theorem native_p_logV (S:Space)(T:GlobalTwist S):
    (actualTargetBackground S T).p=fun z=>Real.log (S.V z):=by
  change (nativeRegularFields S T).logAxial=_
  unfold RegularTrialFields.logAxial
  rw [nativeRegularFields_axial]

private theorem native_b_data (S:Space)(T:GlobalTwist S)(north:Bool){z:OrbitPlane}(hz:z∈Exterior):
    ContDiffAt ℝ ∞ (nativeAxisNormalizedTwist S T north) z:=by
  have hs:Real.sin z.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne'
  have h:Real.sin z.2^2=(1-relativeAxisSign north*Real.cos z.2)*(1+relativeAxisSign north*Real.cos z.2):=by
    cases north <;> simp [relativeAxisSign] <;> nlinarith [Real.sin_sq_add_cos_sq z.2]
  apply nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S z).ne'
  intro H
  exact (pow_ne_zero 2 hs) (by rw [h,H,mul_zero])

private theorem native_axis_rho_pos (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    0<(actualTargetBackground S T).ρ z:=by
  change 0<(nativeRegularFields S T).rho z
  rw [nativeRegularFields_rho]
  exact mul_pos (U_pos S hz) (V_pos S hz)

private theorem native_axis_f_germ (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    (fun w=>Real.log ((actualTargetBackground S T).ρ w))=ᶠ[𝓝 z]
      fun w=>nativeAxisLogLapse S w+(actualTargetBackground S T).p w:=by
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz] with w hw
  change Real.log ((nativeRegularFields S T).rho w)=_
  rw [nativeRegularFields_rho,native_p_logV,nativeAxisLogLapse,
    Real.log_mul (U_pos S hw).ne' (V_pos S hw).ne']

theorem nativeAxisNormalizedTwist_gradient (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior)(i:Fin 2):
    let A:=actualTargetBackground S T
    let b:=nativeAxisNormalizedTwist S T north
    d S.μ i b z=2*targetB S.μ A i z-2*b z*d S.μ i A.p z:=by
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  have H:b=ᶠ[𝓝 z]targetRelativeTwist A (relativeAxisTwistValue T north):=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz] with w hw
    exact nativeAxisNormalizedTwist_eq_target S T north hw
  have ps:ContDiffAt ℝ ∞ A.p z:=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz)
  change d S.μ i b z=_
  rw [d_local_eq S.μ i H,targetRelativeTwist_gradient S.μ A _ ps T.smooth.contDiffAt i,
    ←H.self_of_nhds,targetB_eq]
  ring

/-- The unweighted base equations (1.1) and (1.5), together with the
unweighted b equation used in the square computation. -/
theorem nativeAxisBase_equations (S:Space)(T:GlobalTwist S)(north:Bool){z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    let a:=nativeAxisLogLapse S
    let b:=nativeAxisNormalizedTwist S T north
    let P:=∑i:Fin 2,(d S.μ i A.p z)^2
    let E:=∑i:Fin 2,(targetB S.μ A i z)^2
    let q:=2*targetPotential A z
    conformalLaplacian S.μ (nativeAxisBasePotential S) z= -(∑i:Fin 2,(d S.μ i a z)^2)+3*E-q/2 ∧
    conformalLaplacian S.μ b z=b z*(q+4*P+4*E)-
      ∑i:Fin 2,(d S.μ i a z+d S.μ i A.p z)*d S.μ i b z ∧
    -conformalLaplacian S.μ A.q z=q/2+P+E:=by
  let μ:=S.μ
  let A:=actualTargetBackground S T
  let a:=nativeAxisLogLapse S
  let b:=nativeAxisNormalizedTwist S T north
  let f:=fun w=>Real.log (A.ρ w)
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have ρs:ContDiffAt ℝ ∞ A.ρ z:=(nativeRegularFields S T).rho_smooth.contDiffAt
  have ps:ContDiffAt ℝ ∞ A.p z:=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt (O.mem_nhds hz)
  have qs:ContDiffAt ℝ ∞ A.q z:=(nativeRegularFields S T).conformalLogField_smoothOn.contDiffAt (O.mem_nhds hz)
  have Ys:ContDiffAt ℝ ∞ A.Y z:=T.smooth.contDiffAt
  have as:ContDiffAt ℝ ∞ a z:=(U_smooth S).contDiffAt.log (U_pos S hz).ne'
  have bs:=native_b_data S T north hz
  have hρ:0<A.ρ z:=native_axis_rho_pos S T hz
  have fs:ContDiffAt ℝ ∞ f z:=ρs.log hρ.ne'
  have H:=native_axis_f_germ S T hz
  have D(i:Fin 2):d μ i f z=d μ i a z+d μ i A.p z:=by
    rw [d_local_eq μ i H,d_sumTwo μ i (as.differentiableAt (by simp)) (ps.differentiableAt (by simp))]
  have R(i:Fin 2):d μ i A.ρ z=A.ρ z*d μ i f z:=by
    rw [show d μ i f z=d μ i A.ρ z/A.ρ z from scalar_log_d μ i (ρs.differentiableAt (by simp)) hρ.ne']
    field_simp [hρ.ne']
  obtain ⟨hR,hP,hQ,_⟩:=targetEquations_semilinear μ A ρs ps Ys hρ (actualTargetBackground_equations S T hz)
  rw [←flat_lap_eq μ ρs] at hR
  rw [←flat_lap_eq μ ps,targetTwistEnergy_eq_sum_B] at hP
  rw [←flat_lap_eq μ qs,targetTwistEnergy_eq_sum_B] at hQ
  have Lf:conformalLaplacian μ f z= -2*targetPotential A z-∑i:Fin 2,(d μ i f z)^2:=by
    rw [show conformalLaplacian μ f z= -(A.ρ z)⁻¹^2*conformalDot μ A.ρ A.ρ z+
      (A.ρ z)⁻¹*conformalLaplacian μ A.ρ z from scalar_log_lap μ ρs hρ.ne',
      dot_eq_dsum μ,hR]
    simp only [Fin.sum_univ_two,R]
    field_simp [hρ.ne']
    ring
  have Pdot:targetGradientDot μ A.ρ A.p z/A.ρ z=
      ∑i:Fin 2,(d μ i a z+d μ i A.p z)*d μ i A.p z:=by
    unfold targetGradientDot
    simp only [Fin.sum_univ_two,R,D]
    field_simp [hρ.ne']
  have bdot:conformalDot μ A.ρ b z/A.ρ z=
      ∑i:Fin 2,(d μ i a z+d μ i A.p z)*d μ i b z:=by
    rw [dot_eq_dsum μ]
    simp only [Fin.sum_univ_two,R,D]
    field_simp [hρ.ne']
  rw [neg_div,Pdot] at hP
  have bL:=nativeAxisNormalizedTwist_weighted_equation S T north hz
  change drift μ A.ρ b z=targetRelativeTwistCoefficient μ A z*b z at bL
  unfold drift targetRelativeTwistCoefficient at bL
  rw [bdot,targetTwistEnergy_eq_sum_B] at bL
  have Bpot:nativeAxisBasePotential S=ᶠ[𝓝 z]fun w=>(-2:ℝ)*A.p w+(A.q w+f w):=by
    filter_upwards [H] with w hw
    change f w=a w+A.p w at hw
    have qeq:A.q w=S.a w+A.p w:=by
      change (nativeRegularFields S T).conformalLogField w=_
      rw [nativeRegularFields_conformalLogField,native_p_logV]
    unfold nativeAxisBasePotential
    change S.a w+a w=_
    rw [qeq,hw]
    ring
  have LP:conformalLaplacian μ (nativeAxisBasePotential S) z=
      -2*conformalLaplacian μ A.p z+conformalLaplacian μ A.q z+conformalLaplacian μ f z:=by
    rw [flat_lap_germ μ Bpot,conformalLap_linear μ (-2) (ps.of_le (by simp))
      ((qs.add fs).of_le (by simp))]
    have I:=conformalLap_linear μ 1 (qs.of_le (by simp:(2:ℕ∞ω)≤∞)) (fs.of_le (by simp:(2:ℕ∞ω)≤∞))
    simp only [one_mul] at I
    rw [I]
    ring
  change conformalLaplacian μ (nativeAxisBasePotential S) z= _ ∧ conformalLaplacian μ b z=_ ∧
    -conformalLaplacian μ A.q z=_
  refine ⟨?_,?_,?_⟩
  · rw [LP,hP,hQ,Lf]
    unfold targetGradientDot
    simp only [Fin.sum_univ_two,D]
    ring
  · unfold targetGradientDot at bL
    simp only [Fin.sum_univ_two] at bL ⊢
    linarith only [bL]
  · unfold targetGradientDot at hQ
    simp only [Fin.sum_univ_two] at hQ ⊢
    linarith only [hQ]

private theorem square_log_deriv (t:ℝ):
    HasDerivAt (fun x:ℝ=>Real.log (1+x^2)) (2*t/(1+t^2)) t:=by
  have H:HasDerivAt (fun x:ℝ=>1+x^2) (2*t) t:=by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  convert H.log (by positivity : 1+t^2≠0) using 1

private theorem square_log_deriv₂ (t:ℝ):
    HasDerivAt (fun x:ℝ=>2*x/(1+x^2)) (2*(1-t^2)/(1+t^2)^2) t:=by
  have H:HasDerivAt (fun x:ℝ=>1+x^2) (2*t) t:=by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have D:=((hasDerivAt_id t).const_mul 2).div H (by positivity:1+t^2≠0)
  have E:(fun y:ℝ=>2*id y)/(fun x=>1+x^2)=fun x=>2*x/(1+x^2):=rfl
  rw [E] at D
  convert D using 1
  simp only [id_eq]
  ring

theorem nativeAxisSquare_identities (S:Space)(T:GlobalTwist S)(north:Bool){z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    let a:=fun i:Fin 2=>d S.μ i (nativeAxisLogLapse S) z
    let p:=fun i:Fin 2=>d S.μ i A.p z
    let b:=nativeAxisNormalizedTwist S T north
    let D:=fun i:Fin 2=>d S.μ i b z
    let Z:=fun i:Fin 2=>targetB S.μ A i z
    let q:=2*targetPotential A z;
    -conformalLaplacian S.μ (nativeAxisSquarePotential S T north 0) z=
      (∑i,(axisSquareA (b z) (a i) (D i))^2)+5*(∑i,(axisSquareC (b z) (Z i) (D i))^2)+
        (1/2+2*(b z)^2/(1+(b z)^2))*q ∧
    conformalLaplacian S.μ (fun w=>(b w)^2) z=
      (∑i,(D i)^2)+8*(b z)^2*((∑i,(p i)^2)+(∑i,(Z i)^2))+2*(b z)^2*q-
        2 * (Finset.univ.sum (fun i : Fin 2 => (axisSquareC (b z) (Z i) (D i) + b z * axisSquareA (b z) (a i) (D i)) * D i)) := by
  let μ:=S.μ
  let b:=nativeAxisNormalizedTwist S T north
  let A:=actualTargetBackground S T
  let a:=fun i:Fin 2=>d μ i (nativeAxisLogLapse S) z
  let p:=fun i:Fin 2=>d μ i A.p z
  let D:=fun i:Fin 2=>d μ i b z
  let Z:=fun i:Fin 2=>targetB μ A i z
  let q:=2*targetPotential A z
  have bs:=native_b_data S T north hz
  have as:ContDiffAt ℝ ∞ (nativeAxisBasePotential S) z:=
    S.a_smooth.contDiffAt.add ((U_smooth S).contDiffAt.log (U_pos S hz).ne')
  have ls:ContDiffAt ℝ ∞ (fun w=>Real.log (1+(b w)^2)) z:=
    (contDiffAt_const.add (bs.pow 2)).log (by positivity)
  have hD(i:Fin 2):D i=2*Z i-2*b z*p i:=nativeAxisNormalizedTwist_gradient S T north hz i
  obtain ⟨h0,h1,_⟩:=nativeAxisBase_equations S T north hz
  change conformalLaplacian μ (nativeAxisBasePotential S) z= -(∑i,(a i)^2)+3*(∑i,(Z i)^2)-q/2 at h0
  change conformalLaplacian μ b z=b z*(q+4*(∑i,(p i)^2)+4*(∑i,(Z i)^2))-
    (∑i,(a i+p i)*D i) at h1
  have L:=lap_chain μ (bs.of_le (by simp)) (Eventually.of_forall square_log_deriv) (square_log_deriv₂ (b z))
  change conformalLaplacian μ (fun w=>Real.log (1+(b w)^2)) z=
    (2*(1-(b z)^2)/(1+(b z)^2)^2)*conformalDot μ b b z+
      (2*b z/(1+(b z)^2))*conformalLaplacian μ b z at L
  rw [dot_eq_dsum μ] at L
  have L2:=lap_mul μ (f:=b) (g:=b) (bs.of_le (by simp:(2:ℕ∞ω)≤∞)) (bs.of_le (by simp:(2:ℕ∞ω)≤∞))
  have L2':conformalLaplacian μ (fun w=>(b w)^2) z=
    2*b z*conformalLaplacian μ b z+2*∑i,(D i)^2:=by
    simp only [pow_two]
    rw [L2,dot_eq_dsum μ]
    ring
  have W0:nativeAxisSquarePotential S T north 0=fun w=>nativeAxisBasePotential S w-Real.log (1+(b w)^2):=by
    funext w
    unfold nativeAxisSquarePotential b
    ring
  constructor
  · rw [W0,flat_lap_sub μ as ls,h0,L,h1]
    have H:=axisSquare_completion (b z) q a p Z D hD
    dsimp only at H
    convert H using 1
    simp only [Fin.sum_univ_two,pow_two]
    ring
  · rw [L2',h1]
    exact axisSquare_relative_sq (b z) q a p Z D hD

/-- (1.4) with actual fields and a fixed explicit eta.
The only bound premise is the given normalized relative twist bound
at the point; there is no claimed uniform window or expansion bound. -/
theorem nativeAxisSquare_coercive (S:Space)(T:GlobalTwist S)(north:Bool){B:ℝ}
    (hB:0≤B){z:OrbitPlane}(hz:z∈Exterior)(hb:|nativeAxisNormalizedTwist S T north z|≤B):
    let A:=actualTargetBackground S T
    let b:=nativeAxisNormalizedTwist S T north
    let E:=2*targetPotential A z+(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) z)^2)+
      (∑i:Fin 2,(targetB S.μ A i z)^2)+(∑i:Fin 2,(d S.μ i b z)^2)
    axisSquareEta B/10*E≤ -conformalLaplacian S.μ (nativeAxisSquarePotential S T north (axisSquareEta B)) z ∧
      -conformalLaplacian S.μ (nativeAxisSquarePotential S T north (axisSquareEta B)) z≤40*E:=by
  let μ:=S.μ
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  let a:=fun i:Fin 2=>d μ i (nativeAxisLogLapse S) z
  let p:=fun i:Fin 2=>d μ i A.p z
  let D:=fun i:Fin 2=>d μ i b z
  let Z:=fun i:Fin 2=>targetB μ A i z
  let q:=2*targetPotential A z
  let η:=axisSquareEta B
  have bs:=native_b_data S T north hz
  have as:ContDiffAt ℝ ∞ (nativeAxisBasePotential S) z:=
    S.a_smooth.contDiffAt.add ((U_smooth S).contDiffAt.log (U_pos S hz).ne')
  have ls:ContDiffAt ℝ ∞ (fun w=>Real.log (1+(b w)^2)) z:=
    (contDiffAt_const.add (bs.pow 2)).log (by positivity)
  have W0:nativeAxisSquarePotential S T north 0=fun w=>nativeAxisBasePotential S w-Real.log (1+(b w)^2):=by
    funext w
    unfold nativeAxisSquarePotential b
    ring
  have W:nativeAxisSquarePotential S T north η=
      fun w=> (-η)*(b w)^2+nativeAxisSquarePotential S T north 0 w:=by
    funext w
    unfold nativeAxisSquarePotential b
    ring
  have W0s:ContDiffAt ℝ ∞ (nativeAxisSquarePotential S T north 0) z:=by rw [W0];exact as.sub ls
  have L:=conformalLap_linear μ (-η) ((bs.pow 2).of_le (by simp:(2:ℕ∞ω)≤∞)) (W0s.of_le (by simp:(2:ℕ∞ω)≤∞))
  rw [←W] at L
  obtain ⟨H0,H1⟩:=nativeAxisSquare_identities S T north hz
  have E:-conformalLaplacian μ (nativeAxisSquarePotential S T north η) z=
      (∑i,axisSquareEnergy η (b z) (a i) (p i) (Z i) (D i))+
        (1/2+2*(b z)^2/(1+(b z)^2)+2*η*(b z)^2)*q:=by
    have X:-conformalLaplacian μ (nativeAxisSquarePotential S T north η) z=
        -conformalLaplacian μ (nativeAxisSquarePotential S T north 0) z+
          η*conformalLaplacian μ (fun w=>(b w)^2) z:=by linarith only [L]
    rw [X,H0,H1]
    unfold axisSquareEnergy
    simp only [Fin.sum_univ_two]
    ring
  have hq:0≤q:=by unfold q targetPotential;exact mul_nonneg (by norm_num) (mul_nonneg S.Λ_pos.le (Real.exp_pos _).le)
  have hD(i:Fin 2):D i=2*Z i-2*b z*p i:=nativeAxisNormalizedTwist_gradient S T north hz i
  rw [E]
  exact axisSquare_coercive hB hb hq a p Z D hD

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
