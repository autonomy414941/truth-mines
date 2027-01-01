/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticConformalNeumann
import Mathlib.Tactic

/-! # Actual conformal Neumann condition

The new signed extension of the same original compact limit has
the true vanishing normal derivative, via the signed C² density
and the original positive-side traceless constraint. No higher
regularity or old axis value is manufactured. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 800000 in
theorem nativeCornerD0Normalized_positive_limit_conformal_normal_zero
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
    (hTF:∀z∈nativeCornerStrip 0 (Real.pi/2),tracelessSecond v z=cornerStaticTracelessSource v p σ z):
    ∃r>0,r≤Real.pi/8∧∃R>0,8*R≤r∧16*R≤1∧
      ∃M≥0,∃W≥0,∃L≥0,∃D≥0,∃K:ℝ≥0,∃g:Bool→E₂→ℝ,∀upper:Bool,
      let h:=g upper
      let G:=staticEdgeGlobalLogDensity v upper
      let u:=staticCornerConformalDifference v σ h upper
      let w:=zeroTraceOddExtension r u
      let Sconf:=staticCornerSignedConformalExtension r v σ h upper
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
      ∃H:ℝ≥0, (∀t:ℝ,HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ G)
        (closedBall (microscopicEuclidean (t,0)) (2*r)))∧
      ∃C₀:ℝ≥0,
      ContDiffOn ℝ 1 w (nativeCornerStrip (-R/2) (R/2))∧
      (∀z:E₂,|z 1|≤R/2→|w z|≤(C₀:ℝ)∧‖fderiv ℝ w z‖≤(C₀:ℝ))∧
      (∀t:ℝ,w (microscopicEuclidean (t,0))=0)∧
      (∀t:ℝ,HolderOnWith C₀ (1/4:ℝ≥0) (fderiv ℝ w)
        (closedBall (microscopicEuclidean (t,0)) (R/2)))∧
      ContDiffOn ℝ 1 Sconf (nativeCornerStrip (-R/2) (R/2))∧
      (∀z:E₂,|z 1|≤R/4→|Sconf z|≤(C₀:ℝ)+L+M∧‖fderiv ℝ Sconf z‖≤(C₀:ℝ)+D+W)∧
      (∀t:ℝ,HolderOnWith (C₀+K+H) (1/4:ℝ≥0) (fderiv ℝ Sconf)
        (closedBall (microscopicEuclidean (t,0)) (R/4)))∧
      (∀z∈nativeCornerStrip 0 (R/2),Sconf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀t:ℝ,Sconf (microscopicEuclidean (t,0))+h (microscopicEuclidean (t,0))=
        Real.log (cornerInwardDerivative v upper t))∧
      (∀t:ℝ,partialDeriv 1 Sconf (microscopicEuclidean (t,0))=0):=by
  obtain ⟨a,ha,_,HC2⟩:=nativeCornerD0Normalized_positive_limit_density_radial_C2
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hS hD hHolder hlimp
  obtain ⟨r,hr',hrπ,R,hR,hR8,hR16,M,hM,W,hW,L,hL,D,hD',K,g,J⟩:=
    nativeCornerD0Normalized_positive_limit_signed_conformal_extension
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
      v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hS hD hHolder hlimp
  refine ⟨r,hr',hrπ,R,hR,hR8,hR16,M,hM,W,hW,L,hL,D,hD',K,g,?_⟩
  intro upper h G u w Sconf
  obtain ⟨hh,hB,he,hH,hG,hBG,haxis,H,hHG,C₀,hw,hBw,hw0,hHw,hSc,hBSc,hHSc,heSc,htrace⟩:=J upper
  refine ⟨hh,hB,he,hH,hG,hBG,haxis,H,hHG,C₀,hw,hBw,hw0,hHw,hSc,hBSc,hHSc,heSc,htrace,?_⟩
  intro s
  have hIn:0<cornerInwardDerivative v upper s:=
    (by positivity:0<4*c/Real.pi).trans_le
      (cornerStatic_inwardDerivative_bounds v hv1 hHolder hzero hodd₀ hodd₁ hc hC hsine s upper).1
  exact staticCornerSignedConformalExtension_normal_of_density_C2 hr' hrπ hR hR8 ha
    v p σ h Sconf s upper hv hp hσ hpos hQ hP hS hTF hodd₀ hodd₁ hIn (HC2 s upper).2.2.2
    hh (hH s).1 he hSc heSc

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
