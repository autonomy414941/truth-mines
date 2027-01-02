/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticConformalOddSource
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitSigmaMoments
import Mathlib.Tactic

/-! # Actual positive-window conformal odd weak data

All fields and moments are the actual compact limits of the same
admissible sequence. Both regular representatives are obtained with a
common positive width. The scalar difference has its genuine L¹ trace
and true fourth source bounds before odd weak reflection. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 1000000 in
theorem nativeCornerD0Normalized_positive_limit_conformal_odd_weak
    {Λ r0 δ B d Mmax dstar Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(hDstar:0<Dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v p σ:E₂→ℝ)
    (hlimq:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
        (fderiv ℝ v) atTop K)
    (hv1:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hS:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ σ z= -cornerStaticDrift v p z-‖planarGradient p z‖^2)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (hHolder:∀z∈nativeCornerStrip (-(Real.pi/2)) Real.pi,
      ∃r>0,closedBall z r⊆nativeCornerStrip (-(Real.pi/2)) Real.pi∧∃H:ℝ≥0,
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall z r))
    (hlimp:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ p) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n))) (fderiv ℝ σ) atTop K):
    ∃r>0,r≤Real.pi/8∧∃M≥0,∃W≥0,∃L≥0,∃D≥0,∃K:ℝ≥0,∃g:Bool→E₂→ℝ,∀upper:Bool,
      let h:=g upper
      let G:=staticEdgeGlobalLogDensity v upper
      let u:=staticCornerConformalDifference v σ h upper
      let w:=zeroTraceOddExtension r u
      let f:=zeroTraceOddExtension r (Δ u)
      ContDiffOn ℝ 1 h (nativeCornerStrip (-(2*r)) (2*r))∧
      (∀z:E₂,|z 1|≤2*r→|h z|≤M∧‖fderiv ℝ h z‖≤W)∧
      (∀z∈nativeCornerStrip 0 (2*r),h z=cornerStaticRegularField v p upper
        (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀t:ℝ,partialDeriv 1 h (microscopicEuclidean (t,0))=0∧
        HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ h) (closedBall (microscopicEuclidean (t,0)) (2*r)))∧
      ContDiffOn ℝ 1 G (nativeCornerStrip (-(2*r)) (2*r))∧
      (∀z:E₂,|z 1|≤2*r→|G z|≤L∧‖fderiv ℝ G z‖≤D)∧
      (∀t:ℝ,G (microscopicEuclidean (t,0))=Real.log (cornerInwardDerivative v upper t)∧
        partialDeriv 1 G (microscopicEuclidean (t,0))=0)∧
      (∃H:ℝ≥0,∀t:ℝ,HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ G)
        (closedBall (microscopicEuclidean (t,0)) (2*r)))∧
      ContDiffOn ℝ ∞ u (nativeCornerStrip 0 (2*r))∧
      (∀z∈nativeCornerStrip 0 (2*r),Δ u z=
        -‖fderiv ℝ h z‖^2-staticEdgeGlobalPotential Λ Dstar σ upper z/2-Δ G z)∧
      ZeroLineL1Trace r u∧
      (∀φ:E₂→ℝ,IsSmoothTestOn (nativeCornerStrip (-r) r) φ→
        Integrable (fun z=>w z*Δ φ z)∧Integrable (fun z=>f z*φ z)∧
        (∫z,w z*Δ φ z)=∫z,f z*φ z)∧
      ∃N₁≥0,∃N₄≥0,∀R:ℝ,0<R→8*R≤r→16*R≤1→∀t:ℝ,
        let A:=ball (microscopicEuclidean (t,0)) (8*R)
        IntegrableOn w A∧(∫z in A,|w z|)≤2*N₁∧
        IntegrableOn f A∧(∫z in A,|f z|)≤2*(r+N₄)∧
        MemLp f (ENNReal.ofReal 4) (volume.restrict A)∧
        (∫z in A,|f z|^(4:ℝ))≤2*N₄:=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  have hUV:U⊆V:=by
    intro z hz
    exact ⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
  have hlim:=fun K hK hKV=>(hlimq K hK hKV).2
  have hlimReg(K:Set E₂)(hK:IsCompact K)(hKU:K⊆U):
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ p) atTop K:=
    ⟨(hlimq K hK (hKU.trans hUV)).1,(hlimq K hK (hKU.trans hUV)).2,
      (hlimp K hK hKU).1,(hlimp K hK hKU).2.1⟩
  have hlimσ:=fun K hK hKU=>(hlimp K hK hKU).2.2.1
  have hE(a b:ℝ)(upper:Bool)(_hab:a<b):
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K:=by
    have H:=nativeCornerD0Normalized_regular_limit_finite_energy hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north S T t ht hclass v p (hv.of_le (by simp)) (hp.of_le (by simp)) hpos hlimReg a b upper
    exact ⟨H.1,H.2.1⟩
  have hQall(k:ℝ)(hk:0<k):=
    nativeCorner_positive_limit_potential_moments hΛ hr hry hrδ hδ hδπ hB hd hMmax hDstar hk
      left north S T t ht hclass hD σ hσ.continuousOn hlimσ
  obtain ⟨ρh,hρh,W,hW,M,hM,K,g,Hh⟩:=nativeCornerD0Normalized_positive_limit_regular_global_signed_C1
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hD hlimReg hlimσ
  obtain ⟨ρG,hρG,hρGπ,L,hL,D,hD',HG⟩:=nativeCornerD0Normalized_positive_limit_global_log_density_C1
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE
    (fun k hk=>(hQall k hk).2) (fun k hk=>(hQall k hk).1)
  obtain ⟨δG,hδG,hδGπ,HGs⟩:=nativeCornerD0Normalized_positive_limit_global_log_source
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE
    (fun k hk=>(hQall k hk).2) (fun k hk=>(hQall k hk).1)
  obtain ⟨NS,hNS,Hσ⟩:=nativeCornerD0Normalized_positive_limit_sigma_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin σ
    (hσ.of_le (by simp)) (fun K hK hKU=>(hlimp K hK hKU).2.2)
  obtain ⟨NQ,hNQ,HQ⟩:=(hQall 4 (by norm_num)).1
  have HQ':∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^(4:ℕ)) K∧
      (∫z in K,|cornerStaticPotential Λ Dstar σ z|^4)≤NQ:=by
    intro s K
    simpa only [K,cornerStaticPotential,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using HQ s
  let r:=min (ρh/16) (min (ρG/4) (δG/2))
  have hr':0<r:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrh:r≤ρh/16:=min_le_left _ _
  have hrG:r≤ρG/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hrδG:r≤δG/2:=(min_le_right _ _).trans (min_le_right _ _)
  have hrπ:r≤Real.pi/8:=by linarith
  have hsH:nativeCornerStrip (-(2*r)) (2*r)⊆nativeCornerStrip (-ρh/4) (ρh/4):=
    fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hsG:nativeCornerStrip (-(2*r)) (2*r)⊆nativeCornerStrip (-ρG) ρG:=
    fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hsGs:nativeCornerStrip 0 (2*r)⊆nativeCornerStrip 0 (2*δG):=
    fun z hz=>⟨hz.1,by linarith [hz.2]⟩
  have hm:0<4*c/Real.pi:=by positivity
  have hInward(s:ℝ)(upper:Bool):4*c/Real.pi≤cornerInwardDerivative v upper s:=
    (cornerStatic_inwardDerivative_bounds v hv1 hHolder hzero hodd₀ hodd₁ hc hC hsine s upper).1
  refine ⟨r,hr',hrπ,M,hM,W,hW,L,hL,D,hD',K,g,?_⟩
  intro upper h G u w f
  obtain ⟨hh,hBh,hN,hH,he⟩:=Hh upper
  obtain ⟨hG,hBG,hNG,HGc,HHG⟩:=HG upper
  obtain ⟨hGs,_,haxis,NG,hNG',HM⟩:=HGs upper
  have he':∀z∈nativeCornerStrip 0 (2*r),h z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z):=by
    intro z hz
    change g upper z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z)
    rw [he z hz.1]
    unfold staticRegularTimeNormal
    congr 1
    ext i
    fin_cases i
    · simpa [microscopicEuclidean] using (polarAffine_coords 0 (cornerNormalOffset upper) upper z).1.symm
    · have H:=(polarAffine_coords 0 (cornerNormalOffset upper) upper z).2
      cases upper <;> simpa [cornerNormalOffset,microscopicEuclidean,sub_eq_add_neg] using H.symm
  have hMomG(s:ℝ):let K:=cornerPackedRect s (s+1) 0 r
      IntegrableOn (fun z=>|Δ G z|^4) K∧(∫z in K,|Δ G z|^4)≤NG:=by
    intro K
    have H:=HM s
    have hs:K⊆cornerPackedRect s (s+1) 0 δG:=fun z hz=>⟨hz.1,hz.2.1,by linarith [hz.2.2]⟩
    exact ⟨H.1.mono_set hs,(setIntegral_mono_set H.1 (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _) hs.eventuallySubset).trans H.2⟩
  obtain ⟨hu,hPu⟩:=staticCornerConformalDifference_equation (Λ:=Λ) (Dstar:=Dstar)
    (by positivity:0<2*r) (by linarith:2*r≤Real.pi/2) v p σ h upper hv hp hσ hpos hQ hP hS he' (hGs.mono hsGs)
  obtain ⟨N₁,hN₁,N₄,hN₄,Hmom⟩:=staticCornerConformalDifference_unit_moments (Λ:=Λ) (Dstar:=Dstar)
    hr' (by linarith:r<2*r) (by linarith:r≤Real.pi/2) hM hL hW hNS hNQ hNG' v σ h upper
    (fun z hz=>hBh z (by linarith)) (fun z hz=>(hBG z (by linarith)).1)
    (fun s=>⟨(Hσ s).1,(Hσ s).2.1⟩) HQ' hMomG hu hPu
  have htrace:ZeroLineL1Trace r u:=staticCorner_zeroLineL1Trace_sigma_regular_minus_log_density
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hDstar left north S T t ht hclass hD v p σ hv1
    hp.continuousOn hσ.continuousOn hpos hlimq
    (fun K hK hKU=>⟨(hlimp K hK hKU).1,(hlimp K hK hKU).2.2.1⟩)
    hm hInward upper hr' (by linarith:r≤ρG/2) hrπ hG (fun z hz=>(hBG z hz).2)
    haxis h (fun z hz=>he' z ⟨hz.1,by linarith [hz.2]⟩)
  have J:=staticCornerConformalDifference_odd_weak hr' u
    (hu.mono (fun z hz=>⟨hz.1,by linarith [hz.2]⟩)) htrace Hmom
  refine ⟨hh.mono hsH,fun z hz=>hBh z (by linarith),he',fun s=>⟨hN s,(hH s).mono
    (closedBall_subset_closedBall (by linarith))⟩,hG.mono hsG,
    fun z hz=>hBG z (by linarith),fun s=>⟨haxis s,hNG s⟩,
    ⟨HGc,fun s=>(HHG s).mono (closedBall_subset_closedBall (by linarith))⟩,
    hu,hPu,htrace,J.1,N₁,hN₁,N₄,hN₄,J.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
