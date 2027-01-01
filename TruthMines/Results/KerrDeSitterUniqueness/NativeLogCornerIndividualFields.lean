/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Bounds for the regular entries of one actual smooth corner
chart. There is deliberately no uniform bound as the background
solution varies. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem logCornerMap_mem_collar (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi){z:OrbitPlane}
    (ht:0≤z.1)(hθ:z.2∈Ioo 0 (Real.pi/2)):
    logCornerMap S.μ left north r0 z∈relativeAxisCollar north r0:=by
  have H:=logCornerMap_interior S.μ_pos hr hrx hry left north ht hθ
  have hrad:=logCornerRadius_pos hr z
  have hy0:0≤logCornerY r0 z:=mul_nonneg hrad.le
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2,Real.pi_pos]))
  have hy1:logCornerY r0 z≤r0:=(by
    unfold logCornerY
    simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one z.2) hrad.le :
    logCornerY r0 z≤logCornerRadius r0 z).trans (logCornerRadius_le hr.le ht)
  refine ⟨Ioo_subset_Icc_self H.1,?_⟩
  change (logCornerSide north+logCornerSign north*logCornerY r0 z)∈
    Icc (relativeAxisCollarLower north r0) (relativeAxisCollarUpper north r0)
  cases north <;> simp [logCornerSide,logCornerSign,relativeAxisCollarLower,relativeAxisCollarUpper]
  · exact ⟨by linarith,by linarith⟩
  · exact ⟨hy0,hy1⟩

private theorem collar_compact (north:Bool)(r0:ℝ):IsCompact (relativeAxisCollar north r0):=by
  unfold relativeAxisCollar orbitRect
  exact isCompact_Icc.prod isCompact_Icc

private theorem collar_den_nonzero (north:Bool){r0:ℝ}(hry:r0≤Real.pi/2)
    {p:OrbitPlane}(hp:p∈relativeAxisCollar north r0):
    1+relativeAxisSign north*Real.cos p.2≠0:=by
  cases north
  · have hy:p.2∈Icc (Real.pi-r0) Real.pi:=hp.2
    have hc:Real.cos p.2≤0:=Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [hy.1]) (by linarith [hy.2,Real.pi_pos])
    simp [relativeAxisSign]
    linarith
  · have hy:p.2∈Icc 0 r0:=hp.2
    have hc:0≤Real.cos p.2:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1,Real.pi_pos],hy.2.trans hry⟩
    simp [relativeAxisSign]
    linarith

/-- Each of the smooth regular first-derivative energies is bounded
on the actual compact collar of a single background solution. -/
theorem logCornerIndividual_regular_energy_bounds (S:Space)(T:GlobalTwist S)
    (north:Bool){r0:ℝ}(hry:r0≤Real.pi/2):
    ∃ C≥0,∀p∈relativeAxisCollar north r0,
      Real.exp (2*S.a p)≤C ∧
      (∑i:Fin 2,(d S.μ i S.a p)^2)≤C ∧
      (∑i:Fin 2,(d S.μ i (regularLogU S) p)^2)≤C ∧
      (∑i:Fin 2,(d S.μ i (regularLogV S) p)^2)≤C ∧
      (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2)≤C ∧
      (∑i:Fin 2,(nativeCurrentTwist S T i p)^2)≤C:=by
  let K:=relativeAxisCollar north r0
  let bs:=nativeAxisNormalizedTwist S T north
  let E(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=∑i:Fin 2,(d S.μ i f p)^2
  let Z(p:OrbitPlane):ℝ:=∑i:Fin 2,(nativeCurrentTwist S T i p)^2
  have hE(f:OrbitPlane→ℝ)(hf:∀p∈K,ContDiffAt ℝ ∞ f p):ContinuousOn (E f) K:=by
    intro p hp
    simp only [E,Fin.sum_univ_two]
    exact (((d_smoothAt S.μ 0 (hf p hp)).pow 2).continuousAt.add
      ((d_smoothAt S.μ 1 (hf p hp)).pow 2).continuousAt).continuousWithinAt
  have hbs(p:OrbitPlane)(hp:p∈K):ContDiffAt ℝ ∞ bs p:=
    nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S p).ne' (collar_den_nonzero north hry hp)
  have hZ:ContinuousOn Z K:=by
    intro p hp
    simp only [Z,Fin.sum_univ_two]
    exact (((nativeCurrentTwist_smooth S T 0).pow 2).continuous.continuousAt.add
      ((nativeCurrentTwist_smooth S T 1).pow 2).continuous.continuousAt).continuousWithinAt
  let F(p:OrbitPlane):ℝ:=Real.exp (2*S.a p)+E S.a p+E (regularLogU S) p+
    E (regularLogV S) p+E bs p+Z p
  have hF:ContinuousOn F K:=
    (((((Real.continuous_exp.comp (continuous_const.mul S.a_smooth.continuous)).continuousOn.add
      (hE S.a (fun _ _=>S.a_smooth.contDiffAt))).add
      (hE (regularLogU S) (fun _ _=>(regularLogU_smooth S).contDiffAt))).add
      (hE (regularLogV S) (fun _ _=>(regularLogV_smooth S).contDiffAt))).add (hE bs hbs)).add hZ
  obtain ⟨C,hC⟩:=(collar_compact north r0).exists_bound_of_continuousOn hF
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp
  have hC':|F p|≤C:=by simpa [Real.norm_eq_abs] using hC p hp
  have H:F p≤max C 0:=(le_abs_self _).trans (hC'.trans (le_max_left _ _))
  have h0:0≤E S.a p:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h1:0≤E (regularLogU S) p:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h2:0≤E (regularLogV S) p:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h3:0≤E bs p:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h4:0≤Z p:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  change Real.exp (2*S.a p)≤max C 0 ∧ E S.a p≤max C 0 ∧ E (regularLogU S) p≤max C 0 ∧
    E (regularLogV S) p≤max C 0 ∧ E bs p≤max C 0 ∧ Z p≤max C 0
  dsimp [F] at H
  have h5:=Real.exp_nonneg (2*S.a p)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

private theorem scaled_cot_le_pi {r k s x:ℝ}(hr:0<r)(hk:0<k)
    (hs:0<s)(hsπ:s≤Real.pi/2)(hscale:r*k≤2*s)(hsin:Real.sin x=Real.sin s):
    |r*k*(Real.cos x/Real.sin x)|≤Real.pi:=by
  have hsinpos:0<Real.sin x:=by rw [hsin]; exact Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  have h:=mul_le_mul_of_nonneg_left (Real.mul_le_sin hs.le hsπ) Real.pi_pos.le
  have h2:2*s≤Real.pi*Real.sin x:=by
    rw [hsin]
    have E:Real.pi*(2/Real.pi*s)=2*s:=by field_simp [Real.pi_ne_zero]
    rwa [E] at h
  rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hk,abs_div,abs_of_pos hsinpos]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_cos_le_one x) hsinpos.le)
    (mul_nonneg hr.le hk.le)).trans
  rw [one_div,←div_eq_mul_inv]
  exact (div_le_iff₀ hsinpos).mpr (hscale.trans h2)

private theorem logCorner_scaled_cot_axis (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0)(hrx:r0≤S.μ*Real.pi/2){z:OrbitPlane}(ht:0≤z.1)
    (hθ:z.2∈Ioo 0 (Real.pi/2))(hθax:z.2≤Real.pi/3):
    let p:=logCornerMap S.μ left north r0 z
    |logCornerRadius r0 z*S.μ⁻¹*(Real.cos p.1/Real.sin p.1)|≤Real.pi:=by
  let r:=logCornerRadius r0 z
  let s:=r*Real.cos z.2/S.μ
  have hrp:0<r:=logCornerRadius_pos hr z
  have hco:1/2≤Real.cos z.2:=by
    rw [←Real.cos_pi_div_three]
    exact Real.antitoneOn_cos ⟨hθ.1.le,by linarith [hθ.2,Real.pi_pos]⟩
      ⟨by positivity,by linarith [Real.pi_pos]⟩ hθax
  have hsp:0<s:=div_pos (mul_pos hrp (by linarith)) S.μ_pos
  have hrle:r≤r0:=logCornerRadius_le hr.le ht
  have hsπ:s≤Real.pi/2:=by
    dsimp [s]
    apply (div_le_iff₀ S.μ_pos).2
    have H:=mul_le_mul_of_nonneg_left (Real.cos_le_one z.2) hrp.le
    nlinarith only [H,hrle,hrx]
  have hsc:r*S.μ⁻¹≤2*s:=by
    dsimp [s]
    rw [←div_eq_mul_inv]
    have H: r≤2*(r*Real.cos z.2):=by nlinarith [mul_le_mul_of_nonneg_left hco hrp.le]
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right H S.μ_pos.le
  have he:Real.sin (logCornerMap S.μ left north r0 z).1=Real.sin s:=by
    cases left
    · have E:(logCornerMap S.μ false north r0 z).1=Real.pi-s:=by
        simp [logCornerMap,logCornerSide,logCornerSign,logCornerX,s,r,neg_div,sub_eq_add_neg]
      rw [E,Real.sin_pi_sub]
    · simp [logCornerMap,logCornerSide,logCornerSign,logCornerX,s,r]
  exact scaled_cot_le_pi hrp (inv_pos.mpr S.μ_pos) hsp hsπ hsc he

private theorem logCorner_scaled_cot_horizon (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0)(hry:r0≤Real.pi/2){z:OrbitPlane}(ht:0≤z.1)
    (hθ:z.2∈Ioo 0 (Real.pi/2))(hθho:Real.pi/6≤z.2):
    let p:=logCornerMap S.μ left north r0 z
    |logCornerRadius r0 z*(Real.cos p.2/Real.sin p.2)|≤Real.pi:=by
  let r:=logCornerRadius r0 z
  let s:=r*Real.sin z.2
  have hrp:0<r:=logCornerRadius_pos hr z
  have hsi:1/2≤Real.sin z.2:=by
    rw [←Real.sin_pi_div_six]
    exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ.1,Real.pi_pos],hθ.2.le⟩ hθho
  have hsp:0<s:=by dsimp [s];positivity
  have hrle:r≤r0:=logCornerRadius_le hr.le ht
  have hsπ:s≤Real.pi/2:=by
    have H:=mul_le_mul_of_nonneg_left (Real.sin_le_one z.2) hrp.le
    dsimp [s]
    linarith
  have hsc:r*1≤2*s:=by dsimp [s];nlinarith [mul_le_mul_of_nonneg_left hsi hrp.le]
  have he:Real.sin (logCornerMap S.μ left north r0 z).2=Real.sin s:=by
    cases north
    · have E:(logCornerMap S.μ left false r0 z).2=Real.pi-s:=by
        simp [logCornerMap,logCornerSide,logCornerSign,logCornerY,s,r,sub_eq_add_neg]
      rw [E,Real.sin_pi_sub]
    · simp [logCornerMap,logCornerSide,logCornerSign,logCornerY,s,r]
  simpa using scaled_cot_le_pi hrp (by norm_num:0<(1:ℝ)) hsp hsπ hsc he

private theorem native_logU_rates (S:Space){p:OrbitPlane}(hp:p∈Exterior):
    d S.μ 0 (nativeAxisLogLapse S) p=d S.μ 0 (regularLogU S) p+
      S.μ⁻¹*(Real.cos p.1/Real.sin p.1) ∧
    d S.μ 1 (nativeAxisLogLapse S) p=d S.μ 1 (regularLogU S) p:=by
  have hU:DifferentiableAt ℝ S.U p:=(U_smooth S).differentiable (by simp) _
  have hs:Real.sin p.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  have H(i:Fin 2):orbD i (nativeAxisLogLapse S) p=
      orbD i (regularLogU S) p+(if i=0 then Real.cos p.1/Real.sin p.1 else 0):=by
    change orbD i (fun z=>Real.log (S.U z)) p=_
    rw [orbD_log_at hU (U_pos S hp).ne',nativeU_sineExp]
    exact sineExp_ratio (regularLogU_smooth S) 0 i hs
  constructor
  · rw [d0,d0,show dxConformal=orbD 0 from rfl,H 0]
    simp
    ring
  · rw [d1,d1,show dyConformal=orbD 1 from rfl,H 1]
    simp

private theorem native_logV_rates (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    d S.μ 0 (actualTargetBackground S T).p p=d S.μ 0 (regularLogV S) p ∧
    d S.μ 1 (actualTargetBackground S T).p p=d S.μ 1 (regularLogV S) p+
      Real.cos p.2/Real.sin p.2:=by
  have hV:DifferentiableAt ℝ S.V p:=(V_smooth S).differentiable (by simp) _
  have hs:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have E:(actualTargetBackground S T).p=fun z=>Real.log (S.V z):=by
    change (nativeRegularFields S T).logAxial=_
    unfold RegularTrialFields.logAxial
    rw [nativeRegularFields_axial]
  have H(i:Fin 2):orbD i (actualTargetBackground S T).p p=
      orbD i (regularLogV S) p+(if i=1 then Real.cos p.2/Real.sin p.2 else 0):=by
    rw [E,orbD_log_at hV (V_pos S hp).ne',nativeV_sineExp]
    exact sineExp_ratio (regularLogV_smooth S) 1 i hs
  constructor
  · rw [d0,d0,show dxConformal=orbD 0 from rfl,H 0]
    simp
  · rw [d1,d1,show dyConformal=orbD 1 from rfl,H 1]
    simp

private theorem scaled_energy_le {r r0 C v:ℝ}(hr:0≤r)(hr0:r≤r0)
    (_hC:0≤C)(hv:0≤v)(hb:v≤C):r^2*v≤r0^2*C:=
  mul_le_mul (pow_le_pow_left₀ hr hr0 2) hb hv (sq_nonneg _)

private theorem scaled_logU_bound (S:Space)(left north:Bool){r0 C:ℝ}
    (hr:0<r0)(hrx:r0≤S.μ*Real.pi/2){z:OrbitPlane}(ht:0≤z.1)
    (hθ:z.2∈Ioo 0 (Real.pi/2))(hθax:z.2≤Real.pi/3)
    (hp:logCornerMap S.μ left north r0 z∈Exterior)(hC:0≤C)
    (hc:(∑i:Fin 2,(d S.μ i (regularLogU S) (logCornerMap S.μ left north r0 z))^2)≤C):
    (logCornerRadius r0 z)^2*(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S)
      (logCornerMap S.μ left north r0 z))^2)≤2*r0^2*C+2*Real.pi^2:=by
  let p:=logCornerMap S.μ left north r0 z
  let r:=logCornerRadius r0 z
  have hR:=scaled_energy_le (logCornerRadius_pos hr z).le (logCornerRadius_le hr.le ht)
    hC (Finset.sum_nonneg fun _ _=>sq_nonneg _) hc
  have hc0:=logCorner_scaled_cot_axis S left north hr hrx ht hθ hθax
  have hcot:(r*S.μ⁻¹*(Real.cos p.1/Real.sin p.1))^2≤Real.pi^2:=by
    have H:=sq_le_sq.mpr (show |r*S.μ⁻¹*(Real.cos p.1/Real.sin p.1)|≤|Real.pi| by
      rw [abs_of_pos Real.pi_pos];exact hc0)
    exact H
  obtain ⟨h0,h1⟩:=native_logU_rates S hp
  change r^2*(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)≤_
  rw [Fin.sum_univ_two,h0,h1]
  change r^2*(∑i:Fin 2,(d S.μ i (regularLogU S) p)^2)≤_ at hR
  rw [Fin.sum_univ_two] at hR
  have H:=sq_nonneg (r*d S.μ 0 (regularLogU S) p-r*S.μ⁻¹*(Real.cos p.1/Real.sin p.1))
  nlinarith only [hR,hcot,H,sq_nonneg (r*d S.μ 1 (regularLogU S) p)]

private theorem scaled_logV_bound (S:Space)(T:GlobalTwist S)(left north:Bool){r0 C:ℝ}
    (hr:0<r0)(hry:r0≤Real.pi/2){z:OrbitPlane}(ht:0≤z.1)
    (hθ:z.2∈Ioo 0 (Real.pi/2))(hθho:Real.pi/6≤z.2)
    (hp:logCornerMap S.μ left north r0 z∈Exterior)(hC:0≤C)
    (hc:(∑i:Fin 2,(d S.μ i (regularLogV S) (logCornerMap S.μ left north r0 z))^2)≤C):
    (logCornerRadius r0 z)^2*(∑i:Fin 2,(d S.μ i (actualTargetBackground S T).p
      (logCornerMap S.μ left north r0 z))^2)≤2*r0^2*C+2*Real.pi^2:=by
  let p:=logCornerMap S.μ left north r0 z
  let r:=logCornerRadius r0 z
  have hR:=scaled_energy_le (logCornerRadius_pos hr z).le (logCornerRadius_le hr.le ht)
    hC (Finset.sum_nonneg fun _ _=>sq_nonneg _) hc
  have hc0:=logCorner_scaled_cot_horizon S left north hr hry ht hθ hθho
  have hcot:(r*(Real.cos p.2/Real.sin p.2))^2≤Real.pi^2:=by
    apply sq_le_sq.mpr
    rwa [abs_of_pos Real.pi_pos]
  obtain ⟨h0,h1⟩:=native_logV_rates S T hp
  change r^2*(∑i:Fin 2,(d S.μ i (actualTargetBackground S T).p p)^2)≤_
  rw [Fin.sum_univ_two,h0,h1]
  change r^2*(∑i:Fin 2,(d S.μ i (regularLogV S) p)^2)≤_ at hR
  rw [Fin.sum_univ_two] at hR
  have H:=sq_nonneg (r*d S.μ 1 (regularLogV S) p-r*(Real.cos p.2/Real.sin p.2))
  nlinarith only [hR,hcot,H,sq_nonneg (r*d S.μ 0 (regularLogV S) p)]

private theorem logCornerSigma_gradient_bound (S:Space)(left north:Bool){r0 C:ℝ}
    (hr:0<r0){z:OrbitPlane}(ht:0≤z.1)(hC:0≤C)
    (hc:(∑i:Fin 2,(d S.μ i S.a (logCornerMap S.μ left north r0 z))^2)≤C):
    conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) z≤2*r0^2*C+2:=by
  let f:=S.a∘logCornerMap S.μ left north r0
  let g:=fun w:OrbitPlane=>Real.log (logCornerRadius r0 w)
  have fs:ContDiff ℝ ∞ f:=S.a_smooth.comp (logCornerMap_smooth _ _ _ _)
  have gs:ContDiff ℝ ∞ g:=logCorner_logRadius_smooth hr
  have hg0:orbD 0 g z= -1:=by
    rw [show g=(fun w:OrbitPlane=>Real.log r0-w.1) from funext (logCorner_logRadius_eq hr)]
    have D:HasDerivAt (fun t=>Real.log r0-t) (-1) z.1:=by
      convert (hasDerivAt_const z.1 (Real.log r0)).sub (hasDerivAt_id z.1) using 1
      · rfl
      · norm_num
    exact (sliceX_hasDeriv (contDiff_const.sub contDiff_fst) z.1 z.2).unique D
  have hg1:orbD 1 g z=0:=by
    rw [show g=(fun w:OrbitPlane=>Real.log r0-w.1) from funext (logCorner_logRadius_eq hr)]
    exact (sliceY_hasDeriv (contDiff_const.sub contDiff_fst) z.1 z.2).unique
      (hasDerivAt_const z.2 (Real.log r0-z.1))
  have H:=logCornerPull_dot S.μ r0 left north (z:=z) (f:=S.a) (g:=S.a)
    (S.a_smooth.differentiable (by simp) _) (S.a_smooth.differentiable (by simp) _)
  have hB:=scaled_energy_le (logCornerRadius_pos hr z).le (logCornerRadius_le hr.le ht)
    hC (Finset.sum_nonneg fun _ _=>sq_nonneg _) hc
  have hF:conformalDot 1 f f z≤r0^2*C:=by
    change conformalDot 1 f f z=_ at H
    rw [H]
    unfold targetGradientDot
    simp only [←pow_two]
    exact hB
  have E(i:Fin 2):orbD i (logCornerSigma S left north r0) z=orbD i f z+orbD i g z:=
    orbD_add fs gs z i
  change (1:ℝ)⁻¹^2*(orbD 0 (logCornerSigma S left north r0) z*
    orbD 0 (logCornerSigma S left north r0) z)+orbD 1 (logCornerSigma S left north r0) z*
    orbD 1 (logCornerSigma S left north r0) z≤_
  rw [E 0,E 1,hg0,hg1]
  change (1:ℝ)⁻¹^2*(orbD 0 f z*orbD 0 f z)+orbD 1 f z*orbD 1 f z≤_ at hF
  norm_num at hF ⊢
  nlinarith only [hF,sq_nonneg (orbD 0 f z+1),sq_nonneg (orbD 1 f z)]

/-- For one actual smooth background the logarithmic cylinder
energy densities are bounded all the way down the cylinder.
The constant may depend on the entire background and on the
chosen collar; no uniform bound over a solution family is asserted. -/
theorem logCornerIndividual_pointwise_bound (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 B:ℝ}(hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)
    (hB:0≤B)(hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B):
    ∃ C≥0,∀z:OrbitPlane,0≤z.1→z.2∈Ioo 0 (Real.pi/2)→
      conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) z≤C ∧
      (z.2≤Real.pi/3→0≤-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z ∧
        -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z≤C) ∧
      (Real.pi/6≤z.2→0≤-conformalLaplacian 1 (logCornerw S T left north r0) z ∧
        -conformalLaplacian 1 (logCornerw S T left north r0) z≤C):=by
  obtain ⟨K,hK,HK⟩:=logCornerIndividual_regular_energy_bounds S T north hry
  let A:=r0^2*K
  have hA:0≤A:=mul_nonneg (sq_nonneg _) hK
  let C:=max (2*A+2) (max (40*(2*S.Λ*A+4*A+2*Real.pi^2)) (S.Λ*A+3*A+2*Real.pi^2))
  refine ⟨C,(by dsimp [A];positivity:0≤2*A+2).trans (le_max_left _ _),?_⟩
  intro z ht hθ
  let p:=logCornerMap S.μ left north r0 z
  let r:=logCornerRadius r0 z
  have hrp:0<r:=logCornerRadius_pos hr z
  have hrle:r≤r0:=logCornerRadius_le hr.le ht
  have hpx:r0<S.μ*Real.pi:=by nlinarith [S.μ_pos,Real.pi_pos,mul_pos S.μ_pos Real.pi_pos]
  have hpy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hp:p∈Exterior:=logCornerMap_interior S.μ_pos hr hpx hpy left north ht hθ
  have hc:p∈relativeAxisCollar north r0:=logCornerMap_mem_collar S left north hr hpx hpy ht hθ
  obtain ⟨hσ,hDσ,hDU,hDV,hDb,hBz⟩:=HK p hc
  have hQ:r^2*targetPotential (actualTargetBackground S T) p≤S.Λ*A:=by
    have E:(actualTargetBackground S T).q p-(actualTargetBackground S T).p p=S.a p:=by
      change (nativeRegularFields S T).conformalLogField p-(nativeRegularFields S T).logAxial p=_
      rw [nativeRegularFields_conformalLogField]
      unfold RegularTrialFields.logAxial
      rw [nativeRegularFields_axial]
      ring
    unfold targetPotential
    rw [E,show (actualTargetBackground S T).Λ=S.Λ from rfl]
    rw [show r^2*(S.Λ*Real.exp (2*S.a p))=S.Λ*(r^2*Real.exp (2*S.a p)) by ring]
    exact mul_le_mul_of_nonneg_left (scaled_energy_le hrp.le hrle hK (Real.exp_nonneg _) hσ) S.Λ_pos.le
  have hQ0:0≤targetPotential (actualTargetBackground S T) p:=by
    unfold targetPotential
    exact mul_nonneg S.Λ_pos.le (Real.exp_nonneg _)
  have hTw:r^2*(∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2)≤A:=by
    simp_rw [←nativeCurrentTwist_eq_target S T _ (V_pos S hp)]
    exact scaled_energy_le hrp.le hrle hK (Finset.sum_nonneg fun _ _=>sq_nonneg _) hBz
  have hBgrad:r^2*(∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2)≤A:=
    scaled_energy_le hrp.le hrle hK (Finset.sum_nonneg fun _ _=>sq_nonneg _) hDb
  constructor
  · have H:conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) z≤2*A+2:=by
      simpa [A,mul_assoc] using logCornerSigma_gradient_bound S left north hr ht hK hDσ
    exact H.trans (le_max_left _ _)
  constructor
  · intro hθax
    have hU:=scaled_logU_bound S left north hr hrx ht hθ hθax hp hK hDU
    obtain ⟨L,U⟩:=logCorner_coercivity S T left north r0 hB hr hp (hb p hc)
    change axisSquareEta B/10*(r^2*(2*targetPotential (actualTargetBackground S T) p+
      (∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
      (∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2)+
      (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2)))≤_ at L
    refine ⟨(mul_nonneg (by unfold axisSquareEta;positivity)
      (mul_nonneg (sq_nonneg _) (by positivity))).trans L,?_⟩
    apply U.trans
    apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    change 40*(r^2*(2*targetPotential (actualTargetBackground S T) p+
      (∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
      (∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2)+
      (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2)))≤40*(2*S.Λ*A+4*A+2*Real.pi^2)
    dsimp [A] at hU hTw hBgrad hQ ⊢
    nlinarith only [hU,hTw,hBgrad,hQ]
  · intro hθho
    have hV:=scaled_logV_bound S T left north hr hry ht hθ hθho hp hK hDV
    have G:=logCorner_horizonPotential_equation S T left north r0 hr hp
    change -conformalLaplacian 1 (logCornerw S T left north r0) z=
      r^2*(targetPotential (actualTargetBackground S T) p+
        (∑i:Fin 2,(d S.μ i (actualTargetBackground S T).p p)^2)+
        (∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2)) at G
    rw [G]
    refine ⟨by positivity,?_⟩
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    dsimp [A] at hV hTw hQ ⊢
    nlinarith only [hV,hTw,hQ]


end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
