module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SpinBochner
import Mathlib.Tactic

/-! # Hyperbolic target energy and its two completed covariant Hessian squares -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

/-- The squared norm of Hess w + (j⊗j)/2 in the three-dimensional area metric.
The angular component receives no twist correction. -/
def firstTargetSq (μ : ℝ) (F : Fields) (p : OrbitPlane) :=
  (scale F.k p)^2*(sqnorm μ (fun a b=>orbitHess (conformalBase μ F.k) (logRadius F) a b p+
    (rotationComponent F p a)*(rotationComponent F p b)/2)+(conformalDot μ (logDensity F) (logRadius F) p)^2)

/-- The squared norm of ∇j − 2dw⊗j for the real normalized twist covector. -/
def secondTargetSq (μ : ℝ) (F : Fields) (p : OrbitPlane) :=
  (scale F.k p / (F.axial p)^2)^2*(sqnorm μ (fun a b=>spinHess μ F p a b-
    2*d (logRadius F) p a*d F.twist p b)+(conformalDot μ (logDensity F) F.twist p)^2)

theorem firstTarget_expand (μ : ℝ) (F : Fields) (p : OrbitPlane) :
    firstTargetSq μ F p = hessNorm μ F.k (logDensity F) (logRadius F) p+
      hessPair μ F.k (logRadius F) F.twist F.twist p/(F.axial p)^4+(spinSq μ F p)^2/4 := by
  unfold firstTargetSq hessNorm hessPair rotationComponent spinSq rotationSq sqnorm contract dot
  simp only [dot_forms,dot,d,div_eq_mul_inv]
  ring

theorem secondTarget_expand (μ : ℝ) (F : Fields) (p : OrbitPlane) :
    secondTargetSq μ F p =
      (hessNorm μ F.k (logDensity F) F.twist p-8*hessPair μ F.k F.twist (logRadius F) F.twist p+
        16*gradSq μ F.k (logRadius F) p*gradSq μ F.k F.twist p)/(F.axial p)^4 := by
  unfold secondTargetSq spinHess hessNorm hessPair gradSq sqnorm contract dot
  simp only [dot_forms,dot,d,div_eq_mul_inv]
  ring

private theorem sqnorm_nonneg (μ : ℝ) (H : Mat) : 0≤sqnorm μ H := by
  unfold sqnorm dot
  simp only [←sq]
  positivity

theorem firstTarget_nonneg (μ : ℝ) (F : Fields) (p : OrbitPlane) : 0≤firstTargetSq μ F p :=
  mul_nonneg (sq_nonneg _) (add_nonneg (sqnorm_nonneg _ _) (sq_nonneg _))

theorem secondTarget_nonneg (μ : ℝ) (F : Fields) (p : OrbitPlane) : 0≤secondTargetSq μ F p :=
  mul_nonneg (sq_nonneg _) (add_nonneg (sqnorm_nonneg _ _) (sq_nonneg _))

theorem energy_eq_components (μ : ℝ) (F : Fields) {p : OrbitPlane}
    (dV : DifferentiableAt ℝ F.axial p) (v : 0<F.axial p) :
    energy μ F p=2*gradSq μ F.k (logRadius F) p+spinSq μ F p/2 := by
  have dw : DifferentiableAt ℝ (logRadius F) p:=dV.log v.ne'
  have der : HasDerivAt (fun z:ℝ=>2*z) 2 (logRadius F p) := by simpa using (hasDerivAt_id (logRadius F p)).const_mul (2:ℝ)
  have dA (i : OrbitSlot) : orbitD i (Routhian.logAxial F.axial) p=2*orbitD i (logRadius F) p :=
    dir_chain (v:=planarBasis i) dw der
  have dt : conformalDot μ (Routhian.logAxial F.axial) (Routhian.logAxial F.axial) p =
      4*conformalDot μ (logRadius F) (logRadius F) p := by
    simp only [dot_forms,dot,d,dA]; ring
  have eg : Real.exp (-(2*Routhian.logAxial F.axial p))=expWeight (-4) (logRadius F) p := by
    unfold expWeight Routhian.logAxial logRadius
    congr 1; ring
  unfold energy gradSq spinSq rotationSq
  rw [dt,eg,square_weight F v]
  unfold areaScale scale
  rw [show (-2:ℝ)*F.k p=-(2*F.k p) by ring,Real.exp_neg]
  ring

theorem pairing_spinSq {μ : ℝ} (hm : μ≠0) {F : Fields} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ F.k p) (V : ContDiffAt ℝ 2 F.axial p)
    (Y : ContDiffAt ℝ 2 F.twist p) (v : 0<F.axial p) :
    pairing μ F (logRadius F) (spinSq μ F) p =
      (2*hessPair μ F.k F.twist (logRadius F) F.twist p -
        4*gradSq μ F.k (logRadius F) p * gradSq μ F.k F.twist p)/(F.axial p)^4 := by
  let w:=logRadius F; let m:=expWeight (-4) w; let z:=gradSq μ F.k F.twist
  have dv:=V.differentiableAt (by norm_num)
  have dw : DifferentiableAt ℝ w p:=dv.log v.ne'
  have der : HasDerivAt (fun t:ℝ=>Real.exp (-4*t)) ((-4)*m p) (w p) := by
    convert (((hasDerivAt_id (w p)).const_mul (-4:ℝ)).exp) using 1 <;> simp [m,expWeight,mul_comm]
  have dm : DifferentiableAt ℝ m p:=der.differentiableAt.comp p dw
  have dz : DifferentiableAt ℝ z p:=((hasDerivAt_scaleScalar _).differentiableAt.comp p hk).mul
    ((cd_dot μ (n:=1) Y Y).differentiableAt (by norm_num))
  have E : spinSq μ F =ᶠ[𝓝 p] fun x=>m x*z x := by
    filter_upwards [V.continuousAt.tendsto.eventually (lt_mem_nhds v)] with x hx
    exact spinSq_factor hx
  have rate : pairing μ F w z p=2*hessPair μ F.k F.twist w F.twist p := by
    change pairing μ F w (pairing μ F F.twist F.twist) p=_
    rw [pairing_d_pairing hm hk Y Y]; ring
  have Z : conformalDot μ z w p=conformalDot μ w z p:=dot_comm μ z w p
  have ex : conformalDot μ m w p= (-4*m p)*conformalDot μ w w p := by rw [dot_comm μ m w,dot_chain_right μ w dw der]
  change scale F.k p*conformalDot μ w (spinSq μ F) p=_
  rw [show conformalDot μ w (spinSq μ F) p=conformalDot μ w (fun x=>m x*z x) p by
    unfold conformalDot dxConformal dyConformal; rw [directional_congr (Prolate.directions 0) E,directional_congr (Prolate.directions 1) E],
    dot_comm μ w _,dot_mul_left μ dm dz, Z,ex]
  change _=(2*hessPair μ F.k F.twist w F.twist p-4*gradSq μ F.k w p*z p)/(F.axial p)^4
  rw [←rate]
  unfold pairing gradSq
  change _=(scale F.k p*conformalDot μ w z p - 4*(scale F.k p*conformalDot μ w w p)*z p)/(F.axial p)^4
  dsimp only [m]
  rw [square_weight F v]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
