/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEvenConformalC2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitConformalNeumann
import Mathlib.Tactic

/-! # Actual positive-limit even C² conformal field

The original admissible sequence supplies the same new normal-zero
conformal and regular fields. The verified regular C² lift and genuine
Neumann reflection yield even C² fields on a common signed strip,
including the true elementary-flat trace. No uniform Hessian bound,
higher regularity, or filled metric is inferred. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 1000000 in
theorem nativeCornerD0Normalized_positive_limit_even_conformal_C2_data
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
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n))) (fderiv ℝ σ) atTop K)
    (hTF:∀z∈nativeCornerStrip 0 (Real.pi/2),tracelessSecond v z=cornerStaticTracelessSource v p σ z):
    ∃r>0,r≤Real.pi/8∧∃ρ>0,ρ≤r∧∃R>0,8*R≤r∧16*R≤1∧64*ρ≤R∧
      ∃M₀≥0,∃W₀≥0,∃g:Bool→E₂→ℝ,∀upper:Bool,
      let conf:=staticCornerSignedConformalExtension r v σ (g upper) upper
      let H:=staticCornerRegularEvenFold (g upper)
      let Snew:=evenLineExtension conf
      let Wnew:=evenLineExtension (conf+g upper)
      let U:=nativeCornerStrip (-ρ/2) (ρ/2)
      ContDiffOn ℝ 1 (g upper) (nativeCornerStrip (-(2*r)) (2*r))∧
      (∀z∈nativeCornerStrip 0 (2*r),g upper z=cornerStaticRegularField v p upper
        (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀t:ℝ,partialDeriv 1 (g upper) (microscopicEuclidean (t,0))=0)∧
      ContDiffOn ℝ 1 conf (nativeCornerStrip (-R/2) (R/2))∧
      (∀z:E₂,|z 1|≤R/4→|conf z|≤M₀∧‖fderiv ℝ conf z‖≤W₀)∧
      (∀z∈nativeCornerStrip 0 (R/2),conf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀t:ℝ,partialDeriv 1 conf (microscopicEuclidean (t,0))=0)∧
      ContDiffOn ℝ 2 H U∧ContDiffOn ℝ 2 Snew U∧ContDiffOn ℝ 2 Wnew U∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 H)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 Snew)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 Wnew)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀z∈U,Δ Wnew z=staticCornerEvenConformalSource Λ Dstar conf H z)∧
      (∀z∈nativeCornerStrip 0 (ρ/2),Snew z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)∧
        H z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀t:ℝ,Snew (microscopicEuclidean (t,0))+H (microscopicEuclidean (t,0))=
        Real.log (cornerInwardDerivative v upper t))∧
      (∀t d:ℝ,Snew (microscopicEuclidean (t,-d))=Snew (microscopicEuclidean (t,d))∧
        H (microscopicEuclidean (t,-d))=H (microscopicEuclidean (t,d))):=by
  obtain ⟨r,hr',hrπ,R,hR,hR8,hR16,M,hM,W,hW,L,hL,D,hD',K,g,J⟩:=
    nativeCornerD0Normalized_positive_limit_conformal_normal_zero
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
      v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hS hD hHolder hlimp hTF
  let conf:=fun upper:Bool=>staticCornerSignedConformalExtension r v σ (g upper) upper
  have hData(upper:Bool):
      ∃H C₀:ℝ≥0,
      ContDiffOn ℝ 1 (conf upper) (nativeCornerStrip (-R/2) (R/2))∧
      (∀z:E₂,|z 1|≤R/4→|conf upper z|≤(C₀:ℝ)+L+M∧‖fderiv ℝ (conf upper) z‖≤(C₀:ℝ)+D+W)∧
      (∀t:ℝ,HolderOnWith (C₀+K+H) (1/4:ℝ≥0) (fderiv ℝ (conf upper))
        (closedBall (microscopicEuclidean (t,0)) (R/4)))∧
      (∀z∈nativeCornerStrip 0 (R/2),conf upper z=σ (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀t:ℝ,conf upper (microscopicEuclidean (t,0))+g upper (microscopicEuclidean (t,0))=
        Real.log (cornerInwardDerivative v upper t))∧
      (∀t:ℝ,partialDeriv 1 (conf upper) (microscopicEuclidean (t,0))=0):=by
    obtain ⟨_,_,_,_,_,_,_,H,_,C₀,_,_,_,_,hSc,hBSc,hHSc,heSc,htrace,hN⟩:=J upper
    exact ⟨H,C₀,hSc,hBSc,hHSc,heSc,htrace,hN⟩
  choose H C₀ hSc hBSc hHSc heSc hTrace hNSc using hData
  let B₀:=max (C₀ false) (C₀ true)
  let M₀:ℝ:=(B₀:ℝ)+L+M
  let W₀:ℝ:=(B₀:ℝ)+D+W
  have hM₀:0≤M₀:=by dsimp [M₀];positivity
  have hW₀:0≤W₀:=by dsimp [W₀];positivity
  have hB₀(upper:Bool):(C₀ upper:ℝ)≤(B₀:ℝ):=by
    cases upper
    · exact_mod_cast (le_max_left (C₀ false) (C₀ true))
    · exact_mod_cast (le_max_right (C₀ false) (C₀ true))
  have hBconf(upper:Bool)(z:E₂)(hz:|z 1|≤R/4):
      |conf upper z|≤M₀∧‖fderiv ℝ (conf upper) z‖≤W₀:=by
    have H₀:=hBSc upper z hz
    dsimp [M₀,W₀]
    exact ⟨H₀.1.trans (by linarith [hB₀ upper]),H₀.2.trans (by linarith [hB₀ upper])⟩
  have hg(upper:Bool):ContDiffOn ℝ 1 (g upper) (nativeCornerStrip (-(2*r)) (2*r)):=(J upper).1
  have he(upper:Bool)(z:E₂)(hz:z∈nativeCornerStrip 0 (2*r)):
      g upper z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z):=
    (J upper).2.2.1 z hz
  have hNg(upper:Bool)(s:ℝ):partialDeriv 1 (g upper) (microscopicEuclidean (s,0))=0:=
    ((J upper).2.2.2.1 s).1
  have hHg(upper:Bool)(s:ℝ):HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ (g upper))
      (closedBall (microscopicEuclidean (s,0)) (2*r)):=
    ((J upper).2.2.2.1 s).2
  obtain ⟨a,ha,har,Heven⟩:=nativeCornerD0Normalized_positive_limit_regular_even_C2
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hD hlimp
    (r:=2*r) (width:=R) (M:=M₀) (W:=W₀) (by positivity) hR hM₀ hW₀ g conf
    hg he hSc hBconf heSc
  let ρ:=min (r/16) (min (R/64) (min (a/32) (1/16:ℝ)))
  have hρ:0<ρ:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hρr:ρ≤r/16:=min_le_left _ _
  have hρR:ρ≤R/64:=(min_le_right _ _).trans (min_le_left _ _)
  have hρa:ρ≤a/32:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1:ρ≤1/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,hr',hrπ,ρ,hρ,by linarith,R,hR,hR8,hR16,by linarith,M₀,hM₀,W₀,hW₀,g,?_⟩
  intro upper conf' H' Snew Wnew U
  obtain ⟨hEvenC,hEvenH,_,_⟩:=Heven upper
  refine ⟨hg upper,he upper,hNg upper,hSc upper,hBconf upper,heSc upper,hNSc upper,?_⟩
  exact staticCornerEvenConformal_C2_of_selected hΛ hDstar hr' hrπ hR hρ
    (by linarith:2*ρ<2*r) (by linarith:4*ρ≤R/4) (by linarith:2*ρ<a/2) (by linarith:4*ρ≤1)
    hM₀ hW₀ v p σ (conf upper) (g upper) upper (C₀ upper+K+H upper) K hv hp hσ hpos hQ hP hS
    (hSc upper) (hBconf upper) (heSc upper) (hNSc upper) (hHSc upper)
    (hg upper) (he upper) (hNg upper) (hHg upper) hEvenC hEvenH (hTrace upper)

/-- Original even C² theorem, with its unchanged public interface. -/
set_option maxHeartbeats 1000000 in
theorem nativeCornerD0Normalized_positive_limit_even_conformal_C2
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
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n))) (fderiv ℝ σ) atTop K)
    (hTF:∀z∈nativeCornerStrip 0 (Real.pi/2),tracelessSecond v z=cornerStaticTracelessSource v p σ z):
    ∃r>0,r≤Real.pi/8∧∃ρ>0,ρ≤r∧∃g:Bool→E₂→ℝ,∀upper:Bool,
      let conf:=staticCornerSignedConformalExtension r v σ (g upper) upper
      let H:=staticCornerRegularEvenFold (g upper)
      let Snew:=evenLineExtension conf
      let Wnew:=evenLineExtension (conf+g upper)
      let U:=nativeCornerStrip (-ρ/2) (ρ/2)
      ContDiffOn ℝ 2 H U∧ContDiffOn ℝ 2 Snew U∧ContDiffOn ℝ 2 Wnew U∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 H)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 Snew)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 Wnew)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀z∈U,Δ Wnew z=staticCornerEvenConformalSource Λ Dstar conf H z)∧
      (∀z∈nativeCornerStrip 0 (ρ/2),Snew z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)∧
        H z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀t:ℝ,Snew (microscopicEuclidean (t,0))+H (microscopicEuclidean (t,0))=
        Real.log (cornerInwardDerivative v upper t))∧
      (∀t d:ℝ,Snew (microscopicEuclidean (t,-d))=Snew (microscopicEuclidean (t,d))∧
        H (microscopicEuclidean (t,-d))=H (microscopicEuclidean (t,d))):=by
  obtain ⟨r,hr',hrπ,ρ,hρ,hρr,R,hR,hR8,hR16,hρR,M₀,hM₀,W₀,hW₀,g,H⟩:=
    nativeCornerD0Normalized_positive_limit_even_conformal_C2_data
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
      v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hS hD hHolder hlimp hTF
  refine ⟨r,hr',hrπ,ρ,hρ,hρr,g,?_⟩
  intro upper conf He Se We U
  obtain ⟨_,_,_,_,_,_,_,J⟩:=H upper
  exact J

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
