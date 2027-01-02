/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0PSigmaC1Limit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import Mathlib.Tactic

/-! # Actual centered regular-field energy on the two half windows

At the physical central point of each unit window the two matched
regular fields are uniformly bounded. Centering at this point removes
the exact D0 logarithmic gauge and preserves the actual gradient. The
native two-patch moments therefore bound the centered values and
derivatives on both half windows.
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

/-- Closed half windows with their shared regular interior anchor. -/
def cornerRegularHalfWindow (s:ℝ)(upper:Bool):Set E₂:=
  cornerPackedRect s (s+1) (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)

def cornerRegularWindowAnchor (s:ℝ):E₂:=microscopicEuclidean (s+1/2,Real.pi/4)

private theorem centered_fatou_bound {X:Type*}[MeasurableSpace X]
    {μ:Measure X}{f:ℕ→X→ℝ}{g:X→ℝ}{N:ℝ}(hN:0≤N)
    (hn:∀n x,0≤f n x)(hg:∀x,0≤g x)
    (hgm:AEStronglyMeasurable g μ)
    (hI:∀ᶠ n in atTop,Integrable (f n) μ∧∫x,f n x ∂μ≤N)
    (hconv:∀ᵐ x ∂μ,Tendsto (fun n=>f n x) atTop (𝓝 (g x))):
    Integrable g μ∧∫x,g x ∂μ≤N:=by
  obtain ⟨k,hk⟩:=eventually_atTop.mp hI
  let F:=fun n x=>ENNReal.ofReal (f (n+k) x)
  have hInt(n:ℕ):Integrable (f (n+k)) μ∧∫x,f (n+k) x ∂μ≤N:=hk (n+k) (by omega)
  have hMeas(n:ℕ):AEMeasurable (F n) μ:=(ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hInt n).1.aemeasurable)
  have hlim:(fun x=>liminf (fun n=>F n x) atTop)=ᵐ[μ](fun x=>ENNReal.ofReal (g x)):=by
    filter_upwards [hconv] with x hx
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.comp (tendsto_add_atTop_nat k)))).liminf_eq
  have hL:(∫⁻x,ENNReal.ofReal (g x)∂μ)≤ENNReal.ofReal N:=by
    calc
      _=∫⁻x,liminf (fun n=>F n x) atTop ∂μ:=lintegral_congr_ae hlim.symm
      _≤liminf (fun n=>∫⁻x,F n x∂μ) atTop:=lintegral_liminf_le' hMeas
      _≤ENNReal.ofReal N:=liminf_le_of_frequently_le' (Frequently.of_forall fun n=>by
        change (∫⁻x,ENNReal.ofReal (f (n+k) x)∂μ)≤ENNReal.ofReal N
        rw [←ofReal_integral_eq_lintegral_ofReal (hInt n).1 (Eventually.of_forall (hn (n+k)))]
        exact ENNReal.ofReal_le_ofReal (hInt n).2)
  have hIg:Integrable g μ:=(lintegral_ofReal_ne_top_iff_integrable hgm (Eventually.of_forall hg)).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL)
  refine ⟨hIg,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hIg (Eventually.of_forall hg)] at hL
  exact (ENNReal.ofReal_le_ofReal_iff hN).1 hL

set_option maxHeartbeats 600000 in
/-- Genuine uniform squared centered values and derivatives of the
appropriate actual D0-normalized regular field on either half window. -/
theorem nativeCornerD0Normalized_regular_centered_moments {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax):
    ∃N≥0,∀(s:ℝ)(upper:Bool),
      let K:=cornerRegularHalfWindow s upper
      let c:=cornerRegularWindowAnchor s
      let f:=fun n=>if upper then nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
        else nativeCornerD0NormalizedA (S n) (T n) left north r0 (t n)
      ∀ᶠ n in atTop,
        IntegrableOn (fun z=>(f n z-f n c)^2) K∧
        (∫z in K,(f n z-f n c)^2)≤N∧
        IntegrableOn (fun z=>‖fderiv ℝ (f n) z‖^2) K∧
        (∫z in K,‖fderiv ℝ (f n) z‖^2)≤N:=by
  obtain ⟨tA,htA,N,hN,HA⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨tP,htP,rP,hrP,MP,hMP,HP,GP⟩:=nativeCorner_matchedP_interior_C1_Holder_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (by norm_num:0≤(0:ℝ))
    (η:=Real.pi/8) (by positivity) (by linarith [Real.pi_pos]) left north
  obtain ⟨tR,htR,cR,hcR,CR,hCR,HR⟩:=nativeCornerMatchedWindow_density_sine_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let L:=MP+|Real.log cR|+|Real.log CR|
  have hL:0≤L:=by positivity
  let K0:=fun upper=>cornerPackedRect (-1) 1 (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)
  let V:=max (volume.real (K0 false)) (volume.real (K0 true))
  have hV:0≤V:=measureReal_nonneg.trans (le_max_left _ _)
  have hVK(upper:Bool):(volume:Measure E₂).real (K0 upper)≤V:=by
    cases upper
    · exact le_max_left _ _
    · exact le_max_right _ _
  let tmin:=max tA (max tP tR)
  refine ⟨2*(N+L^2*V)+N,by positivity,?_⟩
  intro s upper K c f
  let z0:=microscopicEuclidean (0,Real.pi/4)
  let a:=s+1/2
  let Φ:=horizonAffineEquiv a 0 false
  have hΦ(z:E₂):Φ z=microscopicEuclidean (a,0)+z:=cornerInterior_time_translate a z
  have hcE:Φ z0=c:=by
    rw [hΦ];ext i;fin_cases i
    · rw [PiLp.add_apply];change a+0=s+1/2;dsimp [a];ring
    · rw [PiLp.add_apply];change 0+Real.pi/4=Real.pi/4;ring
  have hpre:Φ ⁻¹' K⊆K0 upper:=by
    intro z hz
    change (Φ z) 0∈Icc s (s+1)∧(Φ z) 1∈Icc (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4) at hz
    rw [hΦ,PiLp.add_apply,PiLp.add_apply] at hz
    change a+z 0∈Icc s (s+1)∧0+z 1∈Icc (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4) at hz
    change z 0∈Icc (-1) 1∧z 1∈Icc (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)
    refine ⟨⟨by dsimp [a] at hz;linarith [hz.1.1],by dsimp [a] at hz;linarith [hz.1.2]⟩,?_⟩
    cases upper <;> simp [cornerAnchorLower,cornerAnchorWidth] at hz ⊢ <;> constructor <;> linarith [hz.2.1,hz.2.2,Real.pi_pos]
  filter_upwards [ht.eventually_ge_atTop (tmin-a),hclass] with n hn hcl
  let S₀:=S n
  let T₀:=T n
  let τ:=t n+a
  have hτ:tmin≤τ:=by dsimp [τ];linarith
  have hτA:tA≤τ:=(le_max_left _ _).trans hτ
  have hτP:tP≤τ:=(le_max_left _ _).trans ((le_max_right _ _).trans hτ)
  have hτR:tR≤τ:=(le_max_right _ _).trans ((le_max_right _ _).trans hτ)
  have hτ2:2≤τ:=htA.trans hτA
  let m:=nativeCornerRetainedReference S₀ T₀ left north r0 τ
  let D:=nativeCornerDensityMoment S₀ T₀ left north r0 (t n)
  let g:=fun z:E₂=>cornerNormalizedPull 1 τ (cornerRetainedOrbitA S₀ T₀ left north upper r0) z-m/2
  let p:=fun z:E₂=>cornerNormalizedPull 1 τ (logCornerP S₀ T₀ left north r0) z-m/2
  let A:=fun z:E₂=>cornerNormalizedPull 1 τ (logCornerA S₀ left north r0) z-m/2
  have h0:z0∈cornerPackedRect 0 0 (Real.pi/8) (Real.pi/2-Real.pi/8):=by
    change (0:ℝ)∈Icc 0 0∧Real.pi/4∈Icc (Real.pi/8) (Real.pi/2-Real.pi/8)
    exact ⟨⟨le_rfl,le_rfl⟩,by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hp0:|p z0|≤MP:=(GP S₀ T₀ τ hτP hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2 z0 (by simpa using h0)).2.1 z0 (mem_closedBall_self hrP.le) |>.1
  have hR:=HR S₀ T₀ τ hτR hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2 0 (by norm_num)
    (Real.pi/4) ⟨by positivity,by linarith [Real.pi_pos]⟩
  let ρ:=logCornerMatchedR S₀ T₀ left north r0 m (τ,Real.pi/4)
  have hsin:Real.sin (2*(Real.pi/4))=1:=by rw [show 2*(Real.pi/4)=Real.pi/2 by ring,Real.sin_pi_div_two]
  dsimp only at hR
  rw [add_zero,hsin,mul_one,mul_one] at hR
  have hρ:0<ρ:=hcR.trans_le hR.1
  have hlog:|Real.log ρ|≤|Real.log cR|+|Real.log CR|:=by
    have lo:=Real.log_le_log hcR hR.1
    have hi:=Real.log_le_log hρ hR.2.1
    exact abs_le.mpr ⟨by linarith only [lo,neg_abs_le (Real.log cR),abs_nonneg (Real.log CR)],
      by linarith only [hi,le_abs_self (Real.log CR),abs_nonneg (Real.log cR)]⟩
  have hx:r0<S₀.μ*Real.pi:=by linarith [hcl.2.1,mul_pos S₀.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hphys:logCornerMap S₀.μ left north r0 (τ,Real.pi/4)∈Exterior:=
    logCornerMap_interior S₀.μ_pos hr hx hy left north (by linarith) ⟨by positivity,by linarith [Real.pi_pos]⟩
  have hρeq:Real.log ρ=A z0+p z0:=by
    dsimp [ρ,logCornerMatchedR,A,p,cornerNormalizedPull]
    rw [cornerShiftEquiv_apply]
    change Real.log (logCornerR S₀ T₀ left north r0 (τ,Real.pi/4)/Real.exp m)=
      logCornerA S₀ left north r0 (τ+0,Real.pi/4)/1-m/2+
        (logCornerP S₀ T₀ left north r0 (τ+0,Real.pi/4)/1-m/2)
    rw [add_zero,div_one,div_one,Real.log_div (logCornerR_pos S₀ T₀ left north r0 hphys).ne'
      (Real.exp_ne_zero _),Real.log_exp,logCorner_density_log_eq S₀ T₀ left north r0 hphys]
    ring
  have hA0:|A z0|≤L:=by
    have E:A z0=Real.log ρ-p z0:=by linarith
    rw [E,sub_eq_add_neg]
    have H:=abs_add_le (Real.log ρ) (-p z0)
    rw [abs_neg] at H
    dsimp [L];linarith only [H,hlog,hp0]
  have hga:|g z0|≤L:=by
    cases upper
    · exact hA0
    · exact hp0.trans (by dsimp [L];linarith [abs_nonneg (Real.log cR),abs_nonneg (Real.log CR)])
  have HN:=HA S₀ T₀ left north upper τ hτA hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2
  have hgi:IntegrableOn (fun z=>g z^2) (K0 upper):=HN.2.2.1.1
  have hgm:(∫z in K0 upper,g z^2)≤N:=HN.2.2.1.2
  have hdi:IntegrableOn (fun z=>‖planarGradient g z‖^2) (K0 upper):=by
    convert HN.2.2.2.1.1 using 2
    unfold g planarGradient partialDeriv
    simp [fderiv_sub_const]
  have hdm:(∫z in K0 upper,‖planarGradient g z‖^2)≤N:=by
    convert HN.2.2.2.1.2 using 2
    unfold g planarGradient partialDeriv
    simp [fderiv_sub_const]
  have hgs(z:E₂)(hz:z∈K0 upper):ContDiffAt ℝ ∞ g z:=by
    have H0:0≤τ+z 0:=by linarith [hz.1.1]
    have ho:ContDiffAt ℝ ∞ (cornerRetainedOrbitA S₀ T₀ left north upper r0) (cornerShiftEquiv τ z):=by
      rw [cornerShiftEquiv_apply]
      cases upper
      · exact logCornerA_reflected_smoothAt S₀ T₀ left north hr hx hy H0
          ⟨by simp [K0,cornerAnchorLower] at hz;linarith [hz.2.1,Real.pi_pos],
            by simp [K0,cornerAnchorWidth,cornerAnchorLower] at hz;linarith [hz.2.2,Real.pi_pos]⟩
      · exact logCornerP_reflected_smoothAt S₀ T₀ left north hr hx hy H0
          ⟨by simp [K0,cornerAnchorLower] at hz;linarith [hz.2.1,Real.pi_pos],
            by simp [K0,cornerAnchorWidth,cornerAnchorLower] at hz;linarith [hz.2.2,Real.pi_pos]⟩
    exact (cornerNormalizedPull_smoothAt 1 τ ho).sub contDiffAt_const
  have hKcomp:IsCompact (K0 upper):=cornerPackedRect_compact _ _ _ _
  have hgc:ContinuousOn g (K0 upper):=fun z hz=>(hgs z hz).continuousAt.continuousWithinAt
  have hgcen:IntegrableOn (fun z=>(g z-g z0)^2) (K0 upper):=
    ((hgc.sub continuousOn_const).pow 2).integrableOn_compact hKcomp
  have hgcenM:(∫z in K0 upper,(g z-g z0)^2)≤2*(N+L^2*V):=by
    have hconst:IntegrableOn (fun _:E₂=>L^2) (K0 upper):=integrableOn_const hKcomp.measure_lt_top.ne
    have H:=setIntegral_mono_on hgcen ((hgi.add hconst).const_mul 2) hKcomp.measurableSet (fun z _=>by
      change (g z-g z0)^2≤2*(g z^2+L^2)
      have H0:(g z0)^2≤L^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hga 2
      nlinarith only [sq_nonneg (g z+g z0),H0])
    change (∫z in K0 upper,(g z-g z0)^2)≤∫z in K0 upper,2*(g z^2+L^2) at H
    rw [integral_const_mul,integral_add hgi hconst,setIntegral_const,smul_eq_mul] at H
    exact H.trans (by nlinarith only [hgm,mul_le_mul_of_nonneg_right (hVK upper) (sq_nonneg L)])
  have heq:∀z:E₂,f n (Φ z)=g z+(m-Real.log D)/2:=by
    intro z
    have HH:=horizonAffine_coords a 0 false z
    simp only [Bool.false_eq_true,ite_false,zero_add] at HH
    have H0:cornerShiftEquiv (t n) (Φ z)=cornerShiftEquiv τ z:=by
      rw [cornerShiftEquiv_apply,cornerShiftEquiv_apply]
      change (t n+horizonAffine a 0 false z 0,horizonAffine a 0 false z 1)=_
      rw [HH.1,HH.2];dsimp [τ];congr 1;ring
    cases upper <;> dsimp [f,g,nativeCornerD0NormalizedA,nativeCornerD0NormalizedP,nativeCornerShiftedRawP,cornerRetainedOrbitA,cornerNormalizedPull,S₀,T₀,D] <;> rw [H0] <;> ring
  have hd_eq(z:E₂):fderiv ℝ (f n) (Φ z)=fderiv ℝ g z:=by
    have E:(fun z=>f n (Φ z))=(fun z=>g z+(m-Real.log D)/2):=funext heq
    have F: (fun z=>f n (Φ z))=fun z=>f n (z+microscopicEuclidean (a,0)):=by
      funext z;rw [hΦ,add_comm]
    have H:=congrArg (fun u:E₂→ℝ=>fderiv ℝ u z) E
    rw [F,fderiv_comp_add_right,fderiv_add_const] at H
    rw [hΦ,add_comm];exact H
  have hfval(z:E₂):(f n (Φ z)-f n c)^2=(g z-g z0)^2:=by
    rw [←hcE,heq,heq];ring
  have hfd(z:E₂):‖fderiv ℝ (f n) (Φ z)‖^2=‖planarGradient g z‖^2:=by
    rw [hd_eq,planarGradient_sq_eq_gradSq,←gradientMagnitude_sq_eq_gradSq]
    rfl
  have hC:MeasurePreserving Φ volume volume:=horizonAffine_preserving _ _ _
  have hValI:IntegrableOn (fun z=>(f n z-f n c)^2) K:=by
    apply (hC.integrableOn_comp_preimage Φ.measurableEmbedding).mp
    have E:((fun z=>(f n z-f n c)^2)∘Φ)=(fun z=>(g z-g z0)^2):=funext hfval
    rw [E];exact hgcen.mono_set hpre
  have hDerI:IntegrableOn (fun z=>‖fderiv ℝ (f n) z‖^2) K:=by
    apply (hC.integrableOn_comp_preimage Φ.measurableEmbedding).mp
    have E:((fun z=>‖fderiv ℝ (f n) z‖^2)∘Φ)=(fun z=>‖planarGradient g z‖^2):=funext hfd
    rw [E];exact hdi.mono_set hpre
  refine ⟨hValI,?_,hDerI,?_⟩
  · have H:=hC.setIntegral_preimage_emb Φ.measurableEmbedding (fun z=>(f n z-f n c)^2) K
    rw [←H]
    simp only [hfval]
    exact ((setIntegral_mono_set hgcen (Eventually.of_forall fun _=>sq_nonneg _) hpre.eventuallySubset).trans hgcenM).trans (le_add_of_nonneg_right hN)
  · have H:=hC.setIntegral_preimage_emb Φ.measurableEmbedding (fun z=>‖fderiv ℝ (f n) z‖^2) K
    rw [←H]
    simp only [hfd]
    exact ((setIntegral_mono_set hdi (Eventually.of_forall fun _=>sq_nonneg _) hpre.eventuallySubset).trans hdm).trans (le_add_of_nonneg_left (by positivity))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
