/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripRescaling
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralInterior
import Mathlib.Tactic

/-! # The reflected microscopic target equation

The regular scalar area residual extends across every reflected
horizon. On the open polar band, this gives the actual q-equation
for arbitrary longitudinal coordinate; affine scaling gives the
nonnegative source identity (6.13) in true Euclidean coordinates. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem exp_even_signed {f : OrbitPlane→ℝ} (h : SignedPeriodic f 1 1) :
    SignedPeriodic (fun z=>Real.exp (f z)) 1 1 where
  smooth:=Real.contDiff_exp.comp h.smooth
  px:=fun z=>by dsimp;rw [h.px z]
  py:=fun z=>by dsimp;rw [h.py z]
  signX:=fun x y=>by rw [h.signX];simp
  signY:=fun x y=>by rw [h.signY];simp

private theorem polar_signed (S : Space) (T : GlobalTwist S) :
    SignedPeriodic (twistRegularPolar T.J (nativeRegularFields S T).W) 1 1 := by
  let F := nativeRegularFields S T
  have hw := SignedPeriodic.of_reflected F.W_smooth F.W_reflected
  have a := ((SignedPeriodic.const 4).mul cosY_signed).mul hw
  have b := sinY_signed.mul hw.derivY
  change SignedPeriodic (fun p=>6*T.J+4*Real.cos p.2*F.W p+Real.sin p.2*orbD 1 F.W p) 1 1
  exact (((SignedPeriodic.const (6*T.J)).add (by simpa only [one_mul] using a)).add
    (by simpa only [one_mul,neg_mul,one_mul,neg_neg] using b))

private theorem twistX_signed (S : Space) (T : GlobalTwist S) :
    SignedPeriodic (compactnessTwistX S T) (-1) 1 := by
  let F := nativeRegularFields S T
  have v := SignedPeriodic.of_reflected F.a_smooth F.a_reflected
  have w := SignedPeriodic.of_reflected F.W_smooth F.W_reflected
  have e : SignedPeriodic (fun p=>Real.exp (-2*F.a p)) 1 1 :=
    exp_even_signed (by simpa only [one_mul] using (SignedPeriodic.const (-2)).mul v)
  have H := (SignedPeriodic.const S.μ⁻¹).mul ((((SignedPeriodic.const (1/2:ℝ)).mul e).mul
    (sinY_signed.pow 2)).mul w.derivX)
  change SignedPeriodic (fun p=>S.μ⁻¹*((1/2:ℝ)*Real.exp (-2*F.a p)*Real.sin p.2^2*orbD 0 F.W p)) (-1) 1
  simpa only [one_mul,mul_one,neg_one_sq,one_pow] using H

private theorem twistY_signed (S : Space) (T : GlobalTwist S) :
    SignedPeriodic (compactnessTwistY S T) 1 (-1) := by
  let F := nativeRegularFields S T
  have v := SignedPeriodic.of_reflected F.a_smooth F.a_reflected
  have e : SignedPeriodic (fun p=>Real.exp (-2*F.a p)) 1 1 :=
    exp_even_signed (by simpa only [one_mul] using (SignedPeriodic.const (-2)).mul v)
  have H := (((SignedPeriodic.const (1/2:ℝ)).mul e).mul sinY_signed).mul (polar_signed S T)
  change SignedPeriodic (fun p=>(1/2:ℝ)*Real.exp (-2*F.a p)*Real.sin p.2*twistRegularPolar T.J F.W p) 1 (-1)
  simpa only [one_mul,mul_one] using H

private theorem energy_signed (S : Space) (T : GlobalTwist S) :
    SignedPeriodic (compactnessEnergy S T) 1 1 := by
  have v := SignedPeriodic.of_reflected (regularLogV_smooth S) (regularLogV_reflected S)
  have w := SignedPeriodic.of_reflected S.a_smooth S.a_reflected
  have x : SignedPeriodic (fun p=>S.μ⁻¹^2*(orbD 0 (regularLogV S) p)^2) 1 1 := by
    simpa only [one_mul,mul_one,neg_one_sq,one_pow] using
      (SignedPeriodic.const (S.μ⁻¹^2)).mul (v.derivX.pow 2)
  have y : SignedPeriodic (fun p=>(orbD 1 (regularLogV S) p)^2) 1 1 := by
    simpa only [one_pow,neg_one_sq,mul_one] using v.derivY.pow 2
  have Bx : SignedPeriodic (fun p=>(compactnessTwistX S T p)^2) 1 1 := by
    simpa only [one_pow,neg_one_sq] using (twistX_signed S T).pow 2
  have By : SignedPeriodic (fun p=>(compactnessTwistY S T p)^2) 1 1 := by
    simpa only [one_pow,neg_one_sq] using (twistY_signed S T).pow 2
  have e : SignedPeriodic (fun p=>Real.exp (2*S.a p)) 1 1 :=
    exp_even_signed (by simpa only [one_mul] using (SignedPeriodic.const 2).mul w)
  have lam : SignedPeriodic (fun p=>S.Λ*Real.exp (2*S.a p)) 1 1 := by
    simpa only [one_mul] using (SignedPeriodic.const S.Λ).mul e
  rw [funext (compactnessEnergy_eq S T)]
  exact ((((x.add y).add Bx).add By).add lam)

private theorem lap_signed (S : Space) {f : OrbitPlane→ℝ} (h : SignedPeriodic f 1 1) :
    SignedPeriodic (fun p=>lap S.μ f p) 1 1 := by
  have a : SignedPeriodic (orbD 0 (orbD 0 f)) 1 1 := by simpa only [neg_neg] using h.derivX.derivX
  have b : SignedPeriodic (orbD 1 (orbD 1 f)) 1 1 := by simpa only [neg_neg] using h.derivY.derivY
  change SignedPeriodic (fun p=>S.μ⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p) 1 1
  exact (by simpa only [one_mul] using (SignedPeriodic.const (S.μ⁻¹^2)).mul a :
    SignedPeriodic (fun p=>S.μ⁻¹^2*orbD 0 (orbD 0 f) p) 1 1).add b

theorem microscopic_area_residual_all (S : Space) (T : GlobalTwist S)
    {p : OrbitPlane} (hp : p.2∈Ioo (0:ℝ) Real.pi) :
    lap S.μ (regularLogV S) p+lap S.μ S.a p-1+
      2*(Real.cos p.2/Real.sin p.2)*orbD 1 (regularLogV S) p+compactnessEnergy S T p=0 := by
  let v := regularLogV S
  let F := fun z:OrbitPlane=>Real.sin z.2*(lap S.μ v z+lap S.μ S.a z-1+compactnessEnergy S T z)+
    2*Real.cos z.2*orbD 1 v z
  have vs := SignedPeriodic.of_reflected (regularLogV_smooth S) (regularLogV_reflected S)
  have ws := SignedPeriodic.of_reflected S.a_smooth S.a_reflected
  have A := ((lap_signed S vs).add (lap_signed S ws)).sub (SignedPeriodic.const 1)
  have B := sinY_signed.mul (A.add (energy_signed S T))
  have C := ((SignedPeriodic.const 2).mul cosY_signed).mul vs.derivY
  have fs : SignedPeriodic F 1 (-1) := by
    exact (by simpa only [one_mul,mul_one] using B :
      SignedPeriodic (fun z=>Real.sin z.2*(lap S.μ v z+lap S.μ S.a z-1+compactnessEnergy S T z)) 1 (-1)).add
      (by simpa only [one_mul,mul_one] using C)
  have E : EqOn F (fun _=>0) Exterior := by
    intro z hz
    have sy := (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne'
    have h := (regular_lapse_equations S T hz).2.2
    unfold regularAreaResidual at h
    change lap S.μ v z+lap S.μ S.a z-1+2*(Real.cos z.2/Real.sin z.2)*orbD 1 v z+
      conformalDot S.μ v v z+twistEnergy S T z+S.Λ*Real.exp (2*S.a z)=0 at h
    unfold F
    change Real.sin z.2*(lap S.μ v z+lap S.μ S.a z-1+
      (conformalDot S.μ v v z+twistEnergy S T z+S.Λ*Real.exp (2*S.a z)))+
      2*Real.cos z.2*orbD 1 v z=0
    linear_combination (norm:=(field_simp [sy];ring)) Real.sin z.2*h
  have cl : closure Exterior=closedOrbitRect2 := by
    unfold Exterior closedOrbitRect2
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have H : EqOn F (fun _=>0) closedOrbitRect2 :=
    E.of_subset_closure fs.smooth.continuous.continuousOn continuous_const.continuousOn
      (by rw [←cl];exact subset_closure) (by rw [cl])
  have Z := signed_zero_extension fs (by norm_num) (by norm_num) (fun z hz=>H hz) p
  have sy := (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  unfold F at Z
  change _=0
  linear_combination (norm:=(field_simp [sy];ring)) (Real.sin p.2)⁻¹*Z

def microscopicPolarBand : Set OrbitPlane := {z | z.2∈Ioo (0:ℝ) Real.pi}

theorem microscopicPolarBand_open : IsOpen microscopicPolarBand :=
  isOpen_Ioo.preimage continuous_snd

theorem microscopic_target_p_smooth (S : Space) (T : GlobalTwist S) :
    ContDiffOn ℝ ∞ (actualTargetBackground S T).p microscopicPolarBand := by
  change ContDiffOn ℝ ∞ (fun z=>Real.log ((nativeRegularFields S T).axial z)) _
  rw [nativeRegularFields_axial]
  exact (V_smooth S).contDiffOn.log (fun z hz=>(mul_pos
    (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2) (vProfile_pos S z)).ne')

theorem microscopic_target_q_smooth (S : Space) (T : GlobalTwist S) :
    ContDiffOn ℝ ∞ (actualTargetBackground S T).q microscopicPolarBand :=
  (microscopic_target_p_smooth S T).add S.a_smooth.contDiffOn

private theorem microscopic_q_rate (S : Space) (T : GlobalTwist S) {z : OrbitPlane}
    (hz : z∈microscopicPolarBand) (i : OrbitSlot) :
    orbD i (actualTargetBackground S T).q z=
      orbD i (regularLogV S) z+orbD i S.a z+
      (if i=1 then Real.cos z.2/Real.sin z.2 else 0) := by
  let A := actualTargetBackground S T
  have ps := (microscopic_target_p_smooth S T).contDiffAt (microscopicPolarBand_open.mem_nhds hz)
  have D := (ps.differentiableAt (by simp)).hasFDerivAt.add
    (S.a_smooth.differentiable (by simp) z).hasFDerivAt
  have E : orbD i A.q z = orbD i A.p z+orbD i S.a z := by
    unfold orbD
    change fderiv ℝ ((actualTargetBackground S T).p+S.a) z (planarBasis i)=_
    rw [D.fderiv]
    rfl
  rw [E,target_log_rate S T hz]
  ring

private theorem microscopic_q_second (S : Space) (T : GlobalTwist S) {z : OrbitPlane}
    (hz : z∈microscopicPolarBand) (i : OrbitSlot) :
    orbD i (orbD i (actualTargetBackground S T).q) z=
      orbD i (orbD i (regularLogV S)) z+orbD i (orbD i S.a) z-
      (if i=1 then (Real.sin z.2)⁻¹^2 else 0) := by
  have eq : orbD i (actualTargetBackground S T).q =ᶠ[𝓝 z]
    fun w=>orbD i (regularLogV S) w+orbD i S.a w+
      (if i=1 then Real.cos w.2/Real.sin w.2 else 0) := by
    filter_upwards [microscopicPolarBand_open.mem_nhds hz] with w hw
    exact microscopic_q_rate S T hw i
  have E := congrArg (fun D:OrbitPlane→L[ℝ]ℝ=>D (planarBasis i)) eq.fderiv_eq
  change orbD i (orbD i (actualTargetBackground S T).q) z=orbD i _ z at E
  rw [E]
  have vs := orbD_smooth (regularLogV_smooth S) i
  have ws := orbD_smooth S.a_smooth i
  have sx := (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
  rcases (show i=0∨i=1 by fin_cases i <;> simp) with rfl | rfl
  · simp only [zero_ne_one,ite_false]
    rw [orbD_add (vs.add ws) contDiff_const,orbD_add vs ws]
    simp [orbD]
  · simp only [ite_true]
    have si : ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2) := sineCoord_smooth 1
    have co : ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.cos p.2) := cosineCoord_smooth 1
    have cotd : DifferentiableAt ℝ (fun p:OrbitPlane=>Real.cos p.2/Real.sin p.2) z := by
      simp only [div_eq_mul_inv]
      exact (co.differentiable (by simp) z).mul
        ((hasDerivAt_inv sx).differentiableAt.comp z (si.differentiable (by simp) z))
    unfold orbD
    rw [fderiv_fun_add ((vs.add ws).differentiable (by simp) z) cotd]
    change orbD 1 (fun p=>orbD 1 (regularLogV S) p+orbD 1 S.a p) z+
      orbD 1 (fun p=>Real.cos p.2/Real.sin p.2) z=_
    rw [orbD_add vs ws,orbD_div_at (co.differentiable (by simp) z) (si.differentiable (by simp) z) sx,
      show orbD 1 (fun p:OrbitPlane=>Real.cos p.2) z= -Real.sin z.2 from cosineCoord_first 1 1 z,
      show orbD 1 (fun p:OrbitPlane=>Real.sin p.2) z=Real.cos z.2 from sineCoord_first 1 1 z]
    field_simp [sx]
    nlinarith [Real.sin_sq_add_cos_sq z.2]

/-- Genuine q equation on the whole reflected longitudinal band. -/
theorem microscopic_reflected_q_equation (S : Space) (T : GlobalTwist S)
    {z : OrbitPlane} (hz : z∈microscopicPolarBand) :
    let A := actualTargetBackground S T
    laplacian S.μ A.q z = -targetGradientDot S.μ A.p A.p z-
      (∑ i:Fin 2,(targetB S.μ A i z)^2)-targetPotential A z := by
  let A := actualTargetBackground S T
  change laplacian S.μ A.q z = _
  have qs := (microscopic_target_q_smooth S T).contDiffAt (microscopicPolarBand_open.mem_nhds hz)
  have eqL : laplacian S.μ A.q z=lap S.μ A.q z := by
    exact (laplacian_eq_dsum S.μ qs).symm
  have G : targetGradientDot S.μ A.p A.p z=
      S.μ⁻¹^2*(orbD 0 (regularLogV S) z)^2+
      (orbD 1 (regularLogV S) z+Real.cos z.2/Real.sin z.2)^2 := by
    unfold targetGradientDot
    simp only [Fin.sum_univ_two,d0,d1,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
    rw [target_log_rate S T hz 0,target_log_rate S T hz 1]
    norm_num
    ring
  have vpos : 0<S.V z := mul_pos (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2) (vProfile_pos S z)
  have PE : A.p z=Real.log (S.V z) := by
    change Real.log ((nativeRegularFields S T).axial z)=_
    rw [nativeRegularFields_axial]
  have B : (∑i:Fin 2,(targetB S.μ A i z)^2)=twistEnergy S T z := by
    rw [Fin.sum_univ_two]
    unfold targetB twistEnergy conformalDot
    rw [d0,d1,PE]
    have ex : Real.exp (2*Real.log (S.V z))=S.V z^2 := by
      rw [show 2*Real.log (S.V z)=Real.log (S.V z)+Real.log (S.V z) by ring,
        Real.exp_add,Real.exp_log vpos,pow_two]
    rw [ex]
    change (S.μ⁻¹*orbD 0 T.Y z/(2*S.V z^2))^2+(orbD 1 T.Y z/(2*S.V z^2))^2=_
    simp only [show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
    field_simp [vpos.ne']
    ring
  have L : targetPotential A z=S.Λ*Real.exp (2*S.a z) := by
    unfold targetPotential
    change S.Λ*Real.exp (2*(A.p z+S.a z-A.p z))=_
    congr 2
    ring
  rw [eqL,G,B,L]
  unfold lap
  have h0 := microscopic_q_second S T hz 0
  have h1 := microscopic_q_second S T hz 1
  change orbDD 0 0 A.q z=_ at h0
  change orbDD 1 1 A.q z=_ at h1
  rw [h0,h1]
  norm_num
  have H := microscopic_area_residual_all S T hz
  unfold lap compactnessEnergy conformalDot at H
  simp only [show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl] at H
  have sy := (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
  have E : (Real.cos z.2/Real.sin z.2)^2-(Real.sin z.2)⁻¹^2= -1 := by
    field_simp [sy]
    nlinarith [Real.sin_sq_add_cos_sq z.2]
  dsimp only [orbDD] at H
  linear_combination H+E

namespace RadialLift

def microscopicP (S : Space) (T : GlobalTwist S) (c : ℝ) :=
  microscopicPull S c (actualTargetBackground S T).p

def microscopicQ (S : Space) (T : GlobalTwist S) (c : ℝ) :=
  microscopicPull S c (actualTargetBackground S T).q

def microscopicSource (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) : ℝ :=
  let A := actualTargetBackground S T
  (∑ i:Fin 2,(partialDeriv i (microscopicP S T c) z)^2)+
    (S.μ*Real.pi)^2*((∑ i:Fin 2,(targetB S.μ A i (microscopicPoint S c z))^2)+
      targetPotential A (microscopicPoint S c z))

theorem microscopicSource_nonneg (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    0≤microscopicSource S T c z := by
  let A := actualTargetBackground S T
  have L : 0≤targetPotential A (microscopicPoint S c z) := mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  change 0≤(∑ i:Fin 2,(partialDeriv i (microscopicP S T c) z)^2)+
    (S.μ*Real.pi)^2*((∑ i:Fin 2,(targetB S.μ A i (microscopicPoint S c z))^2)+targetPotential A (microscopicPoint S c z))
  positivity

/-- Literal rescaled equation (6.13) using Mathlib's Euclidean Laplacian,
including points across the reflected horizons. -/
theorem microscopic_q_equation (S : Space) (T : GlobalTwist S) (c : ℝ)
    {z : E₂} (hz : microscopicPoint S c z∈microscopicPolarBand) :
    -(Δ (microscopicQ S T c) z)=microscopicSource S T c z := by
  let A := actualTargetBackground S T
  have ps := (microscopic_target_p_smooth S T).contDiffAt (microscopicPolarBand_open.mem_nhds hz)
  have L := microscopicPull_laplacian S c microscopicPolarBand_open (microscopic_target_q_smooth S T) hz
  have G := microscopicPull_gradient S c (ps.differentiableAt (by simp))
  change -(Δ (microscopicPull S c A.q) z)=_
  rw [L,microscopic_reflected_q_equation S T hz]
  unfold microscopicSource microscopicP
  rw [G]
  ring

end RadialLift
end TruthMines.Results.KerrDeSitterUniqueness
