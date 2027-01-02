/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticConformalLocalRepresentative
import Mathlib.Tactic

/-! # Actual positive-window conformal local representatives

The true odd weak data give quantitative representatives around both
edges. The same signed regular field and true logarithmic density are
retained. Equality with the original scalar difference is proved only
on the open positive side, where the original conformal field also
has bounded value and gradient. -/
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
theorem nativeCornerD0Normalized_positive_limit_conformal_local_rep_and_bounds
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
    ∃r>0,r≤Real.pi/8∧∃R>0,8*R≤r∧16*R≤1∧
      ∃M≥0,∃W≥0,∃L≥0,∃D≥0,∃K:ℝ≥0,∃g:Bool→E₂→ℝ,∀upper:Bool,
      let h:=g upper
      let G:=staticEdgeGlobalLogDensity v upper
      let u:=staticCornerConformalDifference v σ h upper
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
      ∃C₀:ℝ≥0,
        (∀t:ℝ,let c:=microscopicEuclidean (t,0)
          let O:=ball c (3*R/4)∩nativeCornerStrip 0 r
          ∃w:E₂→ℝ,ContDiff ℝ 1 w∧
            zeroTraceOddExtension r u=ᵐ[volume.restrict (ball c (3*R/4))]w∧
            (∀z∈closedBall c (R/2),|w z|≤(C₀:ℝ)∧‖fderiv ℝ w z‖≤(C₀:ℝ))∧
            HolderOnWith C₀ (1/4:ℝ≥0) (fderiv ℝ w) (closedBall c (R/2))∧
            EqOn u w O∧(∀z∈O,fderiv ℝ u z=fderiv ℝ w z))∧
        (∀z∈nativeCornerStrip 0 (R/2),
          let E:=polarAffine 0 (cornerNormalOffset upper) upper
          |σ (E z)|≤(C₀:ℝ)+L+M∧‖fderiv ℝ σ (E z)‖≤(C₀:ℝ)+D+W):=by
  obtain ⟨r,hr',hrπ,M,hM,W,hW,L,hL,D,hD',K,g,H⟩:=
    nativeCornerD0Normalized_positive_limit_conformal_odd_weak
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
      v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hS hD hHolder hlimp
  let R:=min (r/16) (1/32:ℝ)
  have hR:0<R:=lt_min (by positivity) (by norm_num)
  have hRr:R≤r/16:=min_le_left _ _
  have hR1:R≤1/32:=min_le_right _ _
  have hR8:8*R≤r:=by linarith
  have hR16:16*R≤1:=by linarith
  refine ⟨r,hr',hrπ,R,hR,hR8,hR16,M,hM,W,hW,L,hL,D,hD',K,g,?_⟩
  intro upper h G u
  obtain ⟨hh,hB,hEq,hH,hG,hBG,haxis,hHG,hu,_,_,hweak,N₁,hN₁,N₄,hN₄,HM⟩:=H upper
  have hu':ContDiffOn ℝ ∞ u (nativeCornerStrip 0 r):=hu.mono
    (fun z hz=>⟨hz.1,by linarith [hz.2]⟩)
  obtain ⟨C₀,HL⟩:=staticCornerConformalDifference_odd_local_rep hr' hR hR8 hN₁ hN₄ u hu'
    (fun φ hφ=>(hweak φ hφ).2.2) (HM R hR hR8 hR16)
  refine ⟨hh,hB,hEq,hH,hG,hBG,haxis,hHG,C₀,HL,?_⟩
  exact staticCornerConformalDifference_sigma_bounds_of_local_rep hR (by linarith:R/2<r)
    v σ h upper C₀ hσ hrπ hh hG hB hBG hu' (by
      intro t c O u
      obtain ⟨w,_,_,hBw,_,heq,hder⟩:=HL t
      exact ⟨w,hBw,heq,hder⟩)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
