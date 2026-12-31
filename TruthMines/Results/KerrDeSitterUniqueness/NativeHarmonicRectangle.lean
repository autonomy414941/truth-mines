/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAnalyticTwistContinuation
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalMinimumSecond
import Mathlib.Tactic

/-! # The mixed Dirichlet/even-reflection rectangle uniqueness

The bounded harmonic function has constant values at the two polar
sides. At either nonpolar horizon, reflection makes a boundary maximum
a genuine local maximum. Adding ε y² gives a strictly subharmonic
function, excluding such a maximum in the whole nonpolar strip.
The argument needs only continuity at the polar sides, not a fictitious
smooth extension across the zero of the axial radius.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.Comparison

theorem directionalSecond_nonpos_of_localMax {f:OrbitPlane→ℝ}{p v:OrbitPlane}
    (hf:ContDiffAt ℝ 2 f p)(hm:IsLocalMax f p):
    directional v (directional v f) p≤0:=by
  let line:=fun t:ℝ=>p+t•v
  have l0:line 0=p:=by simp [line]
  have D(t:ℝ):HasDerivAt line v t:=by simpa [line] using ((hasDerivAt_id t).smul_const v).const_add p
  have tend:Tendsto line (𝓝 0) (𝓝 p):=l0 ▸ (D 0).continuousAt.tendsto
  let g:=fun t=>-f (line t)
  have gm:IsLocalMin g 0:=by
    filter_upwards [tend.eventually hm] with t ht
    change -f (line 0)≤-f (line t)
    rw [l0]
    exact neg_le_neg ht
  have reg:∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ 2 f (line t):=tend.eventually (hf.eventually (by norm_num))
  have gd:∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ g t:=reg.mono fun t ht=>
    ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (D t)).neg.differentiableAt
  have eq:deriv g=ᶠ[𝓝 0] fun t=>-directional v f (line t):=reg.mono fun t ht=>
    ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (D t)).neg.deriv
  have H:HasFDerivAt (directional v f) (fderiv ℝ (directional v f) p) (line 0):=by
    rw [l0]
    exact ((directional_contDiffAt (n:=1) v hf).differentiableAt (by norm_num)).hasFDerivAt
  have D₂:HasDerivAt (deriv g) (-(directional v (directional v f) p)) 0:=
    (H.comp_hasDerivAt 0 (D 0)).neg.congr_of_eventuallyEq eq
  linarith only [localMinimum_second_nonneg gm gd D₂]

theorem conformalLap_nonpos_of_localMax {f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ 2 f p)(hm:IsLocalMax f p)(μ:ℝ):
    conformalLaplacian μ f p≤0:=by
  unfold conformalLaplacian dxConformal dyConformal
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (directionalSecond_nonpos_of_localMax hf hm)) (directionalSecond_nonpos_of_localMax hf hm)

def nonpolarClosedStrip:Set OrbitPlane:=Icc 0 Real.pi×ˢIoo 0 Real.pi

private theorem localMaximum_reflectedRectangle {f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hp:p∈nonpolarClosedStrip)(hm:IsMaxOn f closedOrbitRect2 p)
    (hleft:∀x y,f (-x,y)=f (x,y))(hright:∀x y,f (2*Real.pi-x,y)=f (x,y)):
    IsLocalMax f p:=by
  rcases eq_or_lt_of_le hp.1.1 with l|l
  · have O:IsOpen (Ioo (-Real.pi) Real.pi×ˢIoo (0:ℝ) Real.pi):=isOpen_Ioo.prod isOpen_Ioo
    have H:p∈Ioo (-Real.pi) Real.pi×ˢIoo (0:ℝ) Real.pi:=
      ⟨⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,hp.2⟩
    filter_upwards [O.mem_nhds H] with q hq
    rcases le_total 0 q.1 with e|e
    · exact hm ⟨⟨e,hq.1.2.le⟩,Ioo_subset_Icc_self hq.2⟩
    · have z:(-q.1,q.2)∈closedOrbitRect2:=⟨⟨by linarith,by linarith [hq.1.1]⟩,Ioo_subset_Icc_self hq.2⟩
      have H:=hm z
      change f (-q.1,q.2)≤f p at H
      rw [hleft] at H
      exact H
  · rcases lt_or_eq_of_le hp.1.2 with r|r
    · filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show p∈Exterior from ⟨⟨l,r⟩,hp.2⟩)] with q hq
      exact hm ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
    · have O:IsOpen (Ioo 0 (2*Real.pi)×ˢIoo (0:ℝ) Real.pi):=isOpen_Ioo.prod isOpen_Ioo
      have H:p∈Ioo 0 (2*Real.pi)×ˢIoo (0:ℝ) Real.pi:=
        ⟨⟨l,by linarith [Real.pi_pos]⟩,hp.2⟩
      filter_upwards [O.mem_nhds H] with q hq
      rcases le_total q.1 Real.pi with e|e
      · exact hm ⟨⟨hq.1.1.le,e⟩,Ioo_subset_Icc_self hq.2⟩
      · have z:(2*Real.pi-q.1,q.2)∈closedOrbitRect2:=
          ⟨⟨by linarith [hq.1.2],by linarith⟩,Ioo_subset_Icc_self hq.2⟩
        have H:=hm z
        change f (2*Real.pi-q.1,q.2)≤f p at H
        rw [hright] at H
        exact H

theorem lap_ySq (μ:ℝ)(p:OrbitPlane):
    conformalLaplacian μ (fun q:OrbitPlane=>q.2^2) p=2:=by
  unfold conformalLaplacian dxConformal dyConformal
  have dy:directional (directions 1) (fun q:OrbitPlane=>q.2^2) = fun q=>2*q.2:=by
    funext q
    unfold directional
    have H:=((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=q)).pow 2
    change HasFDerivAt (fun q:OrbitPlane=>q.2^2) _ q at H
    rw [H.fderiv]
    simp [directions,polar]
  have dx:directional (directions 0) (fun q:OrbitPlane=>q.2^2) = fun _=>0:=by
    funext q
    unfold directional
    have H:=((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=q)).pow 2
    change HasFDerivAt (fun q:OrbitPlane=>q.2^2) _ q at H
    rw [H.fderiv]
    simp [directions,radial]
  rw [dy,dx,directional_const]
  unfold directional
  have H:=((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=p)).const_mul 2
  change HasFDerivAt (fun q:OrbitPlane=>2*q.2) _ p at H
  rw [H.fderiv]
  simp [directions,polar]

/-- The homogeneous mixed-boundary maximum principle for the real
closed orbit rectangle. -/
theorem harmonicRectangle_nonpos (μ:ℝ){f:OrbitPlane→ℝ}
    (hc:ContinuousOn f closedOrbitRect2)
    (hs:∀p∈nonpolarClosedStrip,ContDiffAt ℝ 2 f p)
    (hleft:∀x y,f (-x,y)=f (x,y))(hright:∀x y,f (2*Real.pi-x,y)=f (x,y))
    (hbot:∀x∈Icc 0 Real.pi,f (x,0)≤0)(htop:∀x∈Icc 0 Real.pi,f (x,Real.pi)≤0)
    (hLap:∀p∈nonpolarClosedStrip,conformalLaplacian μ f p=0):
    ∀p∈closedOrbitRect2,f p≤0:=by
  have compact:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  have nonempty:closedOrbitRect2.Nonempty:=⟨(0,0),⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩⟩
  have H(ε:ℝ)(he:0<ε):∀p∈closedOrbitRect2,f p≤ε*Real.pi^2:=by
    let g:=fun q:OrbitPlane=>f q+ε*q.2^2
    have gc:ContinuousOn g closedOrbitRect2:=hc.add ((continuous_snd.pow 2).const_mul ε).continuousOn
    obtain ⟨p,hp,hm⟩:=compact.exists_isMaxOn nonempty gc
    have bd:g p≤ε*Real.pi^2:=by
      by_contra! hn
      have y0:p.2≠0:=by
        intro h
        have H:=hbot p.1 hp.1
        change f p+ε*p.2^2>ε*Real.pi^2 at hn
        rw [h,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,add_zero] at hn
        have e':f p=f (p.1,0):=by conv_lhs=>rw [show p=(p.1,p.2) from rfl,h]
        rw [e'] at hn
        nlinarith [mul_nonneg he.le (sq_nonneg Real.pi)]
      have yπ:p.2≠Real.pi:=by
        intro h
        have H:=htop p.1 hp.1
        change f p+ε*p.2^2>ε*Real.pi^2 at hn
        have e':f p=f (p.1,Real.pi):=by conv_lhs=>rw [show p=(p.1,p.2) from rfl,h]
        rw [e',h] at hn
        linarith
      have hn':p∈nonpolarClosedStrip:=⟨hp.1,⟨lt_of_le_of_ne hp.2.1 (Ne.symm y0),lt_of_le_of_ne hp.2.2 yπ⟩⟩
      have gm:IsLocalMax g p:=localMaximum_reflectedRectangle hn' hm
        (fun x y=>by simp [g,hleft]) (fun x y=>by simp [g,hright])
      have gs:ContDiffAt ℝ 2 g p:=(hs p hn').add (contDiffAt_const.mul (contDiffAt_snd.pow 2))
      have N:=conformalLap_nonpos_of_localMax gs gm μ
      have F:conformalLaplacian μ g p=2*ε:=by
        -- Actual linearity of the two directional second derivatives.
        have hs':ContDiffAt ℝ 2 (fun q:OrbitPlane=>q.2^2) p:=contDiffAt_snd.pow 2
        have D(v:OrbitPlane):directional v (directional v g) p=
            directional v (directional v f) p+ε*directional v (directional v (fun q:OrbitPlane=>q.2^2)) p:=by
          have e:directional v g=ᶠ[𝓝 p]
              fun q=>directional v f q+ε*directional v (fun q:OrbitPlane=>q.2^2) q:=by
            filter_upwards [(hs p hn').eventually (by norm_num)] with q hq
            unfold g directional
            change fderiv ℝ (f+(fun q:OrbitPlane=>ε*q.2^2)) q v=_
            rw [fderiv_add (hq.differentiableAt (by norm_num))
              ((show ContDiffAt ℝ 2 (fun q:OrbitPlane=>ε*q.2^2) q from contDiffAt_const.mul (contDiffAt_snd.pow 2)).differentiableAt (by norm_num)),
              fderiv_const_mul ((show ContDiffAt ℝ 2 (fun q:OrbitPlane=>q.2^2) q from contDiffAt_snd.pow 2).differentiableAt (by norm_num)) ε]
            simp
          rw [directional_congr v e]
          unfold directional
          change fderiv ℝ (directional v f+(fun q=>ε*directional v (fun q:OrbitPlane=>q.2^2) q)) p v=_
          rw [fderiv_add ((directional_contDiffAt (n:=1) v (hs p hn')).differentiableAt (by norm_num))
            ((contDiffAt_const.mul (directional_contDiffAt (n:=1) v hs')).differentiableAt (by norm_num)),
            fderiv_const_mul ((directional_contDiffAt (n:=1) v hs').differentiableAt (by norm_num)) ε]
          simp
          rfl
        unfold conformalLaplacian dxConformal dyConformal
        rw [D,D]
        have E:=hLap p hn'
        have F:=lap_ySq μ p
        unfold conformalLaplacian dxConformal dyConformal at E F
        linear_combination E+ε*F
      rw [F] at N
      linarith
    intro q hq
    have M:=hm hq
    change f q+ε*q.2^2≤g p at M
    exact (le_add_of_nonneg_right (mul_nonneg he.le (sq_nonneg _))).trans (M.trans bd)
  intro p hp
  by_contra! hn
  have π2:0<Real.pi^2:=sq_pos_of_pos Real.pi_pos
  have h:=H (f p/(2*Real.pi^2)) (by positivity) p hp
  have eq:f p/(2*Real.pi^2)*Real.pi^2=f p/2:=by field_simp [π2.ne']
  rw [eq] at h
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.Comparison
