/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import Mathlib.Tactic

/-! # Finite unit-window energy of the actual conditional axial remainder

For the positive mixed first-sine density limit, the regular remainder
h=P-log(sin θ) is expressed by P on the upper half and by the other
regular logarithm on the lower half. The actual centered Fatou bounds
and elementary smooth logarithmic factors give integrable values and
gradients on the entire unit window, without asserting edge smoothness.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def energyMixedH (A B x:ℝ):ℝ:=A*Real.exp (2*x)+B*Real.exp (-2*x)

private theorem energyMixedH_pos {A B:ℝ}(hA:0≤A)(hB:0≤B)(hAB:0<A+B)(x:ℝ):
    0<energyMixedH A B x:=by
  unfold energyMixedH
  by_cases H:0<A
  · exact add_pos_of_pos_of_nonneg (mul_pos H (Real.exp_pos _)) (by positivity)
  · have HB:0<B:=by linarith
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos HB (Real.exp_pos _))

private theorem energyMixedLog_deriv {A B:ℝ}(hA:0≤A)(hB:0≤B)(hAB:0<A+B)(x:ℝ):
    let d:=(2*A*Real.exp (2*x)-2*B*Real.exp (-2*x))/energyMixedH A B x
    HasDerivAt (fun y=>Real.log (energyMixedH A B y)) d x∧|d|≤2:=by
  intro d
  have hD:HasDerivAt (energyMixedH A B) (2*A*Real.exp (2*x)-2*B*Real.exp (-2*x)) x:=by
    have HA:=(((((hasDerivAt_id x).const_mul 2).exp).const_mul A))
    have HB:=(((((hasDerivAt_id x).const_mul (-2)).exp).const_mul B))
    have F:energyMixedH A B=(fun y=>A*Real.exp (2*id y))+(fun y=>B*Real.exp (-2*id y)):=rfl
    rw [F]
    convert HA.add HB using 1
    simp
    ring
  have hH:=energyMixedH_pos hA hB hAB x
  refine ⟨?_,?_⟩
  · exact hD.log hH.ne'
  · dsimp [d]
    rw [abs_div,abs_of_pos hH]
    apply (div_le_iff₀ hH).2
    apply abs_le.mpr
    unfold energyMixedH
    constructor <;> nlinarith only [mul_nonneg hA (Real.exp_pos (2*x)).le,mul_nonneg hB (Real.exp_pos (-2*x)).le]

private theorem realCoord_deriv_norm_bound {u:ℝ→ℝ}{d:ℝ}{z:E₂}(i:Fin 2)
    (h:HasDerivAt u d (z i)):‖fderiv ℝ (fun y:E₂=>u (y i)) z‖≤|d|:=by
  have H:=h.hasFDerivAt.comp z ((EuclideanSpace.proj i):E₂→L[ℝ]ℝ).hasFDerivAt
  change ‖fderiv ℝ (u∘((EuclideanSpace.proj i):E₂→L[ℝ]ℝ)) z‖≤|d|
  rw [H.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg d)
  intro y
  change |y i*d| ≤ |d| * ‖y‖
  rw [abs_mul,mul_comm (|y i|) (|d|)]
  exact mul_le_mul_of_nonneg_left (microscopic_coordinate_abs_le y i) (abs_nonneg d)

private theorem angular_log_sin_half {θ:ℝ}(hθ:θ∈Icc (Real.pi/4) (Real.pi/2)):
    let d:=Real.cos θ/Real.sin θ
    HasDerivAt (fun y=>Real.log (Real.sin y)) d θ∧|d|≤2∧
    |Real.log (Real.sin θ)-Real.log (Real.sin (Real.pi/4))|≤|Real.log (Real.sin (Real.pi/4))|:=by
  have hmin:1/2≤Real.sin (Real.pi/4):=by
    rw [Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
  have hSin:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ.2 hθ.1
  have hpos:0<Real.sin θ:=by linarith
  have h0:0<Real.sin (Real.pi/4):=by linarith
  intro d
  refine ⟨(Real.hasDerivAt_sin θ).log hpos.ne',?_,?_⟩
  · dsimp [d]
    rw [abs_div,abs_of_pos hpos]
    exact (div_le_iff₀ hpos).2 (by linarith [(show |Real.cos θ|≤1 from abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩)])
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h0 hSin))]
    have hhi:Real.log (Real.sin θ)≤0:=Real.log_nonpos hpos.le (Real.sin_le_one θ)
    linarith only [hhi,neg_abs_le (Real.log (Real.sin (Real.pi/4)))]

private theorem angular_log_cos_half {θ:ℝ}(hθ:θ∈Icc 0 (Real.pi/4)):
    let d:= -Real.sin θ/Real.cos θ
    HasDerivAt (fun y=>Real.log (Real.cos y)) d θ∧|d|≤2∧
    |Real.log (Real.cos θ)-Real.log (Real.cos (Real.pi/4))|≤|Real.log (Real.cos (Real.pi/4))|:=by
  have hmin:1/2≤Real.cos (Real.pi/4):=by
    rw [Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
  have hCos:=Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos]) hθ.2
  have hpos:0<Real.cos θ:=by linarith
  have h0:0<Real.cos (Real.pi/4):=by linarith
  intro d
  refine ⟨(Real.hasDerivAt_cos θ).log hpos.ne',?_,?_⟩
  · dsimp [d]
    rw [abs_div,abs_neg,abs_of_pos hpos]
    exact (div_le_iff₀ hpos).2 (by linarith [(show |Real.sin θ|≤1 from abs_le.mpr ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩)])
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h0 hCos))]
    have hhi:Real.log (Real.cos θ)≤0:=Real.log_nonpos hpos.le (Real.cos_le_one θ)
    linarith only [hhi,neg_abs_le (Real.log (Real.cos (Real.pi/4)))]

private theorem halfWindow_volume_le (s:ℝ)(upper:Bool):
    (volume:Measure E₂).real (cornerRegularHalfWindow s upper)≤Real.pi*9:=by
  let c:=cornerRegularWindowAnchor s
  have hsub:cornerRegularHalfWindow s upper⊆ball c 3:=by
    intro z hz
    change z 0∈Icc s (s+1)∧z 1∈Icc (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4) at hz
    have h0:|z 0-c 0|≤1/2:=abs_le.mpr ⟨by change -(1/2:ℝ)≤z 0-(s+1/2);linarith [hz.1.1],
      by change z 0-(s+1/2)≤1/2;linarith [hz.1.2]⟩
    have h1:|z 1-c 1|≤Real.pi/4:=by
      apply abs_le.mpr
      cases upper
      · simp at hz
        change -(Real.pi/4)≤z 1-Real.pi/4∧z 1-Real.pi/4≤Real.pi/4
        exact ⟨by linarith [hz.2.1],by linarith [hz.2.2,Real.pi_pos]⟩
      · simp at hz
        change -(Real.pi/4)≤z 1-Real.pi/4∧z 1-Real.pi/4≤Real.pi/4
        exact ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2]⟩
    have E:z-c=microscopicEuclidean (z 0-c 0,z 1-c 1):=by ext i;fin_cases i<;>rfl
    rw [mem_ball,dist_eq_norm,E]
    exact (microscopicEuclidean_norm_le _).trans_lt (by linarith [Real.pi_lt_four])
  exact (measureReal_mono hsub measure_ball_lt_top.ne).trans_eq (by rw [plane_ball_real_volume c (by norm_num:0≤(3:ℝ))];norm_num)

private theorem two_half_integral {f:E₂→ℝ}(hf:∀z,0≤f z)(s N:ℝ)
    (h0:IntegrableOn f (cornerRegularHalfWindow s false))
    (h1:IntegrableOn f (cornerRegularHalfWindow s true))
    (h0b:(∫z in cornerRegularHalfWindow s false,f z)≤N)
    (h1b:(∫z in cornerRegularHalfWindow s true,f z)≤N):
    IntegrableOn f (cornerPackedRect s (s+1) 0 (Real.pi/2))∧
      (∫z in cornerPackedRect s (s+1) 0 (Real.pi/2),f z)≤2*N:=by
  let K0:=cornerRegularHalfWindow s false
  let K1:=cornerRegularHalfWindow s true
  have K0m:MeasurableSet K0:=(cornerPackedRect_compact _ _ _ _).measurableSet
  have K1m:MeasurableSet K1:=(cornerPackedRect_compact _ _ _ _).measurableSet
  have E:cornerPackedRect s (s+1) 0 (Real.pi/2)=K0∪K1:=by
    ext z
    change (z 0∈Icc s (s+1)∧z 1∈Icc 0 (Real.pi/2))↔
      (z 0∈Icc s (s+1)∧z 1∈Icc 0 (Real.pi/4))∨(z 0∈Icc s (s+1)∧z 1∈Icc (Real.pi/4) (Real.pi/2))
    constructor
    · rintro ⟨hx,hy⟩
      rcases le_total (z 1) (Real.pi/4) with H|H
      · exact Or.inl ⟨hx,hy.1,H⟩
      · exact Or.inr ⟨hx,H,hy.2⟩
    · rintro (⟨hx,hy⟩|⟨hx,hy⟩)
      · exact ⟨hx,hy.1,by linarith [hy.2,Real.pi_pos]⟩
      · exact ⟨hx,by linarith [hy.1,Real.pi_pos],hy.2⟩
  rw [E]
  refine ⟨h0.union h1,?_⟩
  have E':K0∪K1=K0∪(K1\K0):=by ext z;simp only [Set.mem_union,Set.mem_sdiff];tauto
  have hd:Disjoint K0 (K1\K0):=by rw [Set.disjoint_left];intro z hz h;exact h.2 hz
  rw [E',setIntegral_union hd (K1m.diff K0m) h0 (h1.mono_set sdiff_subset)]
  have H:=setIntegral_mono_set h1 (Eventually.of_forall hf) (sdiff_subset : K1\K0⊆K1).eventuallySubset
  linarith only [H,h0b,h1b]

set_option maxHeartbeats 900000 in
/-- Actual conditional finite energy uniformly on every unit principal
window for the true mixed-density axial remainder. The premise is
actual local C¹ convergence, not a weak field equation or edge
extension assumption. -/
theorem nativeCornerD0Normalized_h_finite_energy_uniform
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    {A B₀:ℝ}(hA:0≤A)(hB₀:0≤B₀)(hAB:0<A+B₀)(v pLim:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ 1 pLim (nativeCornerStrip 0 (Real.pi/2)))
    (hform:∀z∈nativeCornerStrip 0 (Real.pi/2),v z=(A*Real.exp (2*z 0)+B₀*Real.exp (-2*z 0))*Real.sin (2*z 1))
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) pLim atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ pLim) atTop K):
    let h:=fun z:E₂=>pLim z-Real.log (Real.sin (z 1))
    ∃N≥0,∀s:ℝ,
      let m:=h (cornerRegularWindowAnchor s)
      let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>(h z-m)^2) K∧(∫z in K,(h z-m)^2)≤N∧
      IntegrableOn (fun z=>‖planarGradient h z‖^2) K∧(∫z in K,‖planarGradient h z‖^2)≤N:=by
  intro h
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let H:=energyMixedH A B₀
  let aLim:=fun z=>Real.log (v z)-pLim z
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hvpos(z:E₂)(hz:z∈U):0<v z:=by
    rw [hform z hz]
    exact mul_pos (energyMixedH_pos hA hB₀ hAB _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hz.1]) (by linarith [hz.2]))
  have hls(z:E₂)(hz:z∈U):0<Real.sin (z 1):=Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2,Real.pi_pos])
  have hlc(z:E₂)(hz:z∈U):0<Real.cos (z 1):=Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1,Real.pi_pos],hz.2⟩
  have hC:ContDiffOn ℝ 1 h U:=by
    intro z hz
    have hs0:ContDiffAt ℝ 1 (fun y:E₂=>Real.sin (y 1)) z:=
      Real.contDiff_sin.contDiffAt.comp z ((EuclideanSpace.proj (1:Fin 2)):E₂→L[ℝ]ℝ).contDiff.contDiffAt
    exact ((hp.contDiffAt (hU.mem_nhds hz)).sub (hs0.log (hls z hz).ne')).contDiffWithinAt
  have haC:ContDiffOn ℝ 1 aLim U:=fun z hz=>
    (((hv.contDiffAt (hU.mem_nhds hz)).log (hvpos z hz).ne').sub (hp.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  obtain ⟨N,hN,HN⟩:=nativeCornerD0Normalized_regular_limit_centered_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hclass v pLim hv hp hvpos hlim
  let C:=2+|Real.log (Real.sin (Real.pi/4))|+|Real.log (Real.cos (Real.pi/4))|
  have hC0:0≤C:=by positivity
  let N0:=2*(N+C^2*(Real.pi*9))+2*(N+16*(Real.pi*9))
  have hN0:0≤N0:=by positivity
  have hLogH(x y:ℝ):|Real.log (H x)-Real.log (H y)|≤2*|x-y|:=by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ) (f:=fun x=>Real.log (H x)) (C:=2)
        (fun x _=>(energyMixedLog_deriv hA hB₀ hAB x).1.differentiableAt)
        (fun x _=>by rw [(energyMixedLog_deriv hA hB₀ hAB x).1.deriv,Real.norm_eq_abs];exact (energyMixedLog_deriv hA hB₀ hAB x).2)
        convex_univ trivial trivial : ‖Real.log (H x)-Real.log (H y)‖≤2*‖x-y‖)
  have hlo(z:E₂)(hz:z∈U):h z=Real.log 2+(Real.log (H (z 0))+Real.log (Real.cos (z 1)))-aLim z:=by
    have hs:=hls z hz
    have hc:=hlc z hz
    have hH:=energyMixedH_pos hA hB₀ hAB (z 0)
    have E:v z=2*H (z 0)*Real.sin (z 1)*Real.cos (z 1):=by
      rw [hform z hz,Real.sin_two_mul];dsimp [H,energyMixedH];ring
    dsimp [h,aLim]
    rw [E,Real.log_mul (by positivity) hc.ne',Real.log_mul (by positivity) hs.ne',
      Real.log_mul (by norm_num: (2:ℝ)≠0) hH.ne']
    ring
  have Hhalf(s:ℝ)(upper:Bool):
      let K:=cornerRegularHalfWindow s upper
      let c:=cornerRegularWindowAnchor s
      IntegrableOn (fun z=>(h z-h c)^2) K∧(∫z in K,(h z-h c)^2)≤N0∧
      IntegrableOn (fun z=>‖fderiv ℝ h z‖^2) K∧(∫z in K,‖fderiv ℝ h z‖^2)≤N0:=by
    intro K c
    let f:=if upper then pLim else aLim
    let b:=if upper then (fun z:E₂=>Real.log (Real.sin (z 1))) else
      (fun z:E₂=>Real.log (H (z 0))+Real.log (Real.cos (z 1)))
    have hc:c∈U:=by change 0<Real.pi/4∧Real.pi/4<Real.pi/2;exact ⟨by positivity,by linarith [Real.pi_pos]⟩
    have hfC:ContDiffOn ℝ 1 f U:=by
      cases upper
      · exact haC
      · exact hp
    have hn:=HN s upper
    have h0(z:E₂)(hz:z∈K)(hzu:z∈U):
        |h z-h c|≤|f z-f c|+C∧‖fderiv ℝ h z‖≤‖fderiv ℝ f z‖+4:=by
      change z 0∈Icc s (s+1)∧z 1∈Icc (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4) at hz
      cases upper
      · let l:=fun z:E₂=>Real.log (H (z 0))
        let k:=fun z:E₂=>Real.log (Real.cos (z 1))
        have hcθ:z 1∈Icc 0 (Real.pi/4):=hz.2
        have hCos:=angular_log_cos_half hcθ
        have hLong:=energyMixedLog_deriv hA hB₀ hAB (z 0)
        have hLval:|l z-l c|≤2:=by
          have hD:|z 0-c 0|≤1:=abs_le.mpr ⟨by change -1≤z 0-(s+1/2);linarith [hz.1.1],
            by change z 0-(s+1/2)≤1;linarith [hz.1.2]⟩
          exact (hLogH (z 0) (c 0)).trans (by linarith)
        have hKval:|k z-k c|≤|Real.log (Real.cos (Real.pi/4))|:=hCos.2.2
        have hV:|h z-h c|≤|aLim z-aLim c|+C:=by
          rw [hlo z hzu,hlo c hc]
          have E:Real.log 2+(l z+k z)-aLim z-(Real.log 2+(l c+k c)-aLim c)=
            (l z-l c)+(k z-k c)-(aLim z-aLim c):=by ring
          change |Real.log 2+(l z+k z)-aLim z-(Real.log 2+(l c+k c)-aLim c)|≤_
          rw [E,sub_eq_add_neg]
          have G:=abs_add_le ((l z-l c)+(k z-k c)) (-(aLim z-aLim c))
          rw [abs_neg] at G
          dsimp [C];linarith only [G,abs_add_le (l z-l c) (k z-k c),hLval,hKval,abs_nonneg (Real.log (Real.sin (Real.pi/4)))]
        have hLder:‖fderiv ℝ l z‖≤2:=(realCoord_deriv_norm_bound 0 hLong.1).trans hLong.2
        have hKder:‖fderiv ℝ k z‖≤2:=(realCoord_deriv_norm_bound 1 hCos.1).trans hCos.2.1
        have hLd:DifferentiableAt ℝ l z:=by
          change DifferentiableAt ℝ ((fun y=>Real.log (H y))∘((EuclideanSpace.proj (0:Fin 2)):E₂→L[ℝ]ℝ)) z
          exact hLong.1.differentiableAt.comp z ((EuclideanSpace.proj (0:Fin 2)):E₂→L[ℝ]ℝ).differentiableAt
        have hKd:DifferentiableAt ℝ k z:=by
          change DifferentiableAt ℝ ((fun y=>Real.log (Real.cos y))∘((EuclideanSpace.proj (1:Fin 2)):E₂→L[ℝ]ℝ)) z
          exact hCos.1.differentiableAt.comp z ((EuclideanSpace.proj (1:Fin 2)):E₂→L[ℝ]ℝ).differentiableAt
        have had:DifferentiableAt ℝ aLim z:=(haC.contDiffAt (hU.mem_nhds hzu)).differentiableAt (by norm_num)
        have he:h=ᶠ[𝓝 z] (fun y=>Real.log 2+(l y+k y)-aLim y):=by
          filter_upwards [hU.mem_nhds hzu] with y hy
          exact hlo y hy
        have hDer:fderiv ℝ h z=fderiv ℝ l z+fderiv ℝ k z-fderiv ℝ aLim z:=by
          rw [he.fderiv_eq]
          exact (((hLd.hasFDerivAt.add hKd.hasFDerivAt).const_add (Real.log 2)).sub had.hasFDerivAt).fderiv
        refine ⟨hV,?_⟩
        rw [hDer]
        change ‖fderiv ℝ l z+fderiv ℝ k z-fderiv ℝ aLim z‖≤‖fderiv ℝ aLim z‖+4
        exact (norm_sub_le _ _).trans (by linarith only [norm_add_le (fderiv ℝ l z) (fderiv ℝ k z),hLder,hKder])
      · have hSin:=angular_log_sin_half (show z 1∈Icc (Real.pi/4) (Real.pi/2) from hz.2)
        let k:=fun z:E₂=>Real.log (Real.sin (z 1))
        have hV:|h z-h c|≤|pLim z-pLim c|+C:=by
          change |pLim z-k z-(pLim c-k c)|≤_
          rw [show pLim z-k z-(pLim c-k c)=(pLim z-pLim c)-(k z-k c) by ring,sub_eq_add_neg]
          have G:=abs_add_le (pLim z-pLim c) (-(k z-k c))
          rw [abs_neg] at G
          have hKval:|k z-k c|≤|Real.log (Real.sin (Real.pi/4))|:=hSin.2.2
          dsimp [C];linarith only [G,hKval,abs_nonneg (Real.log (Real.cos (Real.pi/4)))]
        have hKder:‖fderiv ℝ k z‖≤2:=(realCoord_deriv_norm_bound 1 hSin.1).trans hSin.2.1
        have hKd:DifferentiableAt ℝ k z:=by
          change DifferentiableAt ℝ ((fun y=>Real.log (Real.sin y))∘((EuclideanSpace.proj (1:Fin 2)):E₂→L[ℝ]ℝ)) z
          exact hSin.1.differentiableAt.comp z ((EuclideanSpace.proj (1:Fin 2)):E₂→L[ℝ]ℝ).differentiableAt
        have hpd:DifferentiableAt ℝ pLim z:=(hp.contDiffAt (hU.mem_nhds hzu)).differentiableAt (by norm_num)
        have hDer:fderiv ℝ h z=fderiv ℝ pLim z-fderiv ℝ k z:=(hpd.hasFDerivAt.sub hKd.hasFDerivAt).fderiv
        refine ⟨hV,?_⟩
        rw [hDer]
        change ‖fderiv ℝ pLim z-fderiv ℝ k z‖≤‖fderiv ℝ pLim z‖+4
        exact (norm_sub_le _ _).trans (by linarith only [hKder])
    have hKcomp:IsCompact K:=cornerPackedRect_compact _ _ _ _
    have hμ:(volume:Measure E₂).restrict K=volume.restrict (K∩U):=cornerHalfWindow_restrict_interior s upper
    have hCK:MeasurableSet (K∩U):=hKcomp.measurableSet.inter hU.measurableSet
    have hAE:∀ᵐ z∂volume.restrict K,z∈K∧z∈U:=by rw [hμ];exact ae_restrict_mem hCK
    have hMv:AEStronglyMeasurable (fun z=>(h z-h c)^2) (volume.restrict K):=by
      rw [hμ];exact (((hC.continuousOn.sub continuousOn_const).pow 2).mono inter_subset_right).aestronglyMeasurable hCK
    have hMd:AEStronglyMeasurable (fun z=>‖fderiv ℝ h z‖^2) (volume.restrict K):=by
      rw [hμ];exact (((hC.continuousOn_fderiv_of_isOpen hU le_rfl).norm.pow 2).mono inter_subset_right).aestronglyMeasurable hCK
    have hV0:∀ᵐ z∂volume.restrict K,(h z-h c)^2≤2*((f z-f c)^2+C^2):=by
      filter_upwards [hAE] with z hz
      have H:=pow_le_pow_left₀ (abs_nonneg _) (h0 z hz.1 hz.2).1 2
      rw [sq_abs] at H
      nlinarith only [H,sq_nonneg (|f z-f c|-C),sq_abs (f z-f c)]
    have hD0:∀ᵐ z∂volume.restrict K,‖fderiv ℝ h z‖^2≤2*(‖fderiv ℝ f z‖^2+16):=by
      filter_upwards [hAE] with z hz
      have H:=pow_le_pow_left₀ (norm_nonneg _) (h0 z hz.1 hz.2).2 2
      nlinarith only [H,sq_nonneg (‖fderiv ℝ f z‖-4)]
    have hconstV:IntegrableOn (fun _:E₂=>C^2) K:=integrableOn_const hKcomp.measure_lt_top.ne
    have hconstD:IntegrableOn (fun _:E₂=>(16:ℝ)) K:=integrableOn_const hKcomp.measure_lt_top.ne
    have Hval:IntegrableOn (fun z=>2*((f z-f c)^2+C^2)) K:=(hn.1.add hconstV).const_mul 2
    have Hder:IntegrableOn (fun z=>2*(‖fderiv ℝ f z‖^2+16)) K:=(hn.2.2.1.add hconstD).const_mul 2
    have hiV:IntegrableOn (fun z=>(h z-h c)^2) K:=Hval.mono' hMv (hV0.mono fun z hz=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hz)
    have hiD:IntegrableOn (fun z=>‖fderiv ℝ h z‖^2) K:=Hder.mono' hMd (hD0.mono fun z hz=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hz)
    have Hv:=integral_mono_ae hiV Hval hV0
    have Hd:=integral_mono_ae hiD Hder hD0
    change (∫z in K,(h z-h c)^2)≤∫z in K,2*((f z-f c)^2+C^2) at Hv
    change (∫z in K,‖fderiv ℝ h z‖^2)≤∫z in K,2*(‖fderiv ℝ f z‖^2+16) at Hd
    rw [integral_const_mul,integral_add hn.1 hconstV,setIntegral_const,smul_eq_mul] at Hv
    rw [integral_const_mul,integral_add hn.2.2.1 hconstD,setIntegral_const,smul_eq_mul] at Hd
    have hVol:=halfWindow_volume_le s upper
    refine ⟨hiV,?_,hiD,?_⟩
    · dsimp [N0];nlinarith only [Hv,hn.2.1,mul_le_mul_of_nonneg_right hVol (sq_nonneg C),hN,Real.pi_pos]
    · dsimp [N0];nlinarith only [Hd,hn.2.2.2,hVol,hN,show 0≤C^2*(Real.pi*9) by positivity]
  refine ⟨2*N0,by positivity,?_⟩
  intro s m K
  have H0:=Hhalf s false
  have H1:=Hhalf s true
  have V:=two_half_integral (f:=fun z=>(h z-m)^2) (fun _=>sq_nonneg _) s N0 H0.1 H1.1 H0.2.1 H1.2.1
  have D:=two_half_integral (f:=fun z=>‖fderiv ℝ h z‖^2) (fun _=>sq_nonneg _) s N0 H0.2.2.1 H1.2.2.1 H0.2.2.2 H1.2.2.2
  have Eq:(fun z=>‖planarGradient h z‖^2)=(fun z=>‖fderiv ℝ h z‖^2):=by
    funext z;rw [planarGradient_sq_eq_gradSq,←gradientMagnitude_sq_eq_gradSq];rfl
  rw [Eq]
  exact ⟨V.1,V.2,D.1,D.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
