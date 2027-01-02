/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSelectedSmooth
import Mathlib.Tactic

/-! # The actual smooth edge profiles of the original static limit

Use the same fields chosen by the common C² theorem and the
verified all-order local gain. Both actual edges have smooth
even signed profiles, true positive quotient, elementary-flat
trace, and actual positive-side agreement. No filled manifold
or completeness is yet asserted. -/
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
theorem nativeCornerD0Normalized_positive_limit_smooth_edge_profiles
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
    ∃r>0,r≤Real.pi/8∧∃a>0,a≤r∧∃g:Bool→E₂→ℝ,∀upper:Bool,
      let conf:=staticCornerSignedConformalExtension r v σ (g upper) upper
      let H:=staticCornerRegularEvenFold (g upper)
      let Snew:=evenLineExtension conf
      let G:=staticEdgeGlobalCoefficient v upper
      let U:=nativeCornerStrip (-(2*a)) (2*a)
      ContDiffOn ℝ ∞ G U∧ContDiffOn ℝ ∞ H U∧ContDiffOn ℝ ∞ Snew U∧
      (∀z∈U,4*c/Real.pi≤G z∧G z≤2*C)∧
      (∀z∈U,G (microscopicEuclidean (z 0,-z 1))=G z)∧
      (∀s d:ℝ,H (microscopicEuclidean (s,-d))=H (microscopicEuclidean (s,d))∧
        Snew (microscopicEuclidean (s,-d))=Snew (microscopicEuclidean (s,d)))∧
      (∀z∈U,v (polarAffine 0 (cornerNormalOffset upper) upper z)=z 1*G z)∧
      (∀z∈nativeCornerStrip 0 (2*a),Snew z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)∧
        H z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀s:ℝ,Snew (microscopicEuclidean (s,0))+H (microscopicEuclidean (s,0))=
        Real.log (G (microscopicEuclidean (s,0)))):=by
  obtain ⟨r,hr',hrπ,a,ha,har,g,J⟩:=nativeCornerD0Normalized_positive_limit_coupled_C2
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hS hD hHolder hlimp hTF
  refine ⟨r,hr',hrπ,a,ha,har,g,?_⟩
  intro upper conf H Snew G U
  let W:=evenLineExtension (conf+g upper)
  obtain ⟨_,hHC,_,hWC,_,_,_,hWH,hGB,hGE,hEven,hSum,hFact,hMatch,hTrace,hWEq,hRad⟩:=J upper
  have hRad'(s:ℝ):
      let G4:=staticCornerGlobalDensityRadial4 v upper s
      let G3:=staticCornerGlobalDensityRadial3 v upper s
      let H3:=staticCornerRegularEvenRadial3 H s
      StaticLocalHolderRep 4 2 (1/4:ℝ≥0) G4 0 (2*a)∧
      (∀z∈ball (0:E₄) (2*a),Δ G4 z= -staticCornerEvenPotential4 Λ Dstar s conf z*G4 z)∧
      StaticLocalHolderRep 3 2 (1/3:ℝ≥0) H3 0 (2*a)∧
      (∀z∈ball (0:E₃) (2*a),Δ H3 z= -staticCornerEvenPotential3 Λ Dstar s conf z/2-
        ∑i:Fin 3,partialDeriv i G3 z*partialDeriv i H3 z/G3 z):=by
    obtain ⟨_,hG4,hG4Eq,_,hH3,hH3Eq⟩:=hRad s
    exact ⟨hG4,hG4Eq,hH3,hH3Eq⟩
  obtain ⟨hG,hH,hS⟩:=staticCorner_selected_profiles_smooth ha (by linarith [Real.pi_pos]) hc
    v p σ H W conf upper hv hp hσ hpos hHC hWC hWH (fun z hz=>(hGB z hz).1) hGE
    (fun s d=>(hEven s d).1) (fun s d=>(hEven s d).2) hSum hFact hMatch hWEq hRad'
  exact ⟨hG,hH,hS,hGB,hGE,hEven,hFact,hMatch,hTrace⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
