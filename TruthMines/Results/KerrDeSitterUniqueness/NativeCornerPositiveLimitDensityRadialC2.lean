/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticDensityRadialC2
import Mathlib.Tactic

/-! # Actual positive-limit C² density

The already verified uniform radial weak equations, quantitative C¹
density estimates, and new signed conformal extension supply the
actual inputs of local interior weak Schauder. The original density
function in the true edge chart is a signed distance times the
verified quotient. No conformal normal condition is inferred. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 1000000 in
theorem nativeCornerD0Normalized_positive_limit_density_radial_C2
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
    ∃a>0,a≤Real.pi/8∧∀t0:ℝ,∀upper:Bool,
      let gp:=staticEdgeCoefficient v t0 upper
      let u:=lift4 gp
      let f:=signedRadialDensity gp
      let q:=fun z:E₂=>v (staticEdgeOrbitChart t0 upper (z 0,z 1))
      ContDiffOn ℝ 2 u (ball (0:E₄) a)∧
      (∃U:BoundedHolder E₄ ℝ 2 (1/4:ℝ≥0),EqOn U u (ball (0:E₄) a))∧
      ContDiffOn ℝ 2 f (ball (0:E₂) a)∧ContDiffOn ℝ 2 q (ball (0:E₂) a):=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  have hUV:U⊆V:=fun z hz=>⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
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
  obtain ⟨rA,hrA,hA,HA,HWeak⟩:=nativeCornerD0Normalized_positive_limit_uniform_radial_weak
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE (fun k hk=>(hQall k hk).2)
  obtain ⟨rC,hrC,hCπ,K,HC⟩:=nativeCornerD0Normalized_positive_limit_uniform_density_C1_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE
    (fun k hk=>(hQall k hk).2) (fun k hk=>(hQall k hk).1)
  have H0:=nativeCornerD0Normalized_positive_limit_uniform_edge_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin v hlim
  obtain ⟨rB,hrB,hBπ,HB,HEven⟩:=cornerStatic_edge_density_quotient_uniform v hv1 H0 hzero hodd₀ hodd₁ hc hC hsine
  obtain ⟨r,hr',hrπ,R,hR,hR8,hR16,M,hM,W,hW,L,hL,D,hD',KH,g,HS⟩:=
    nativeCornerD0Normalized_positive_limit_signed_conformal_extension
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
      v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hS hD hHolder hlimp
  let a:=min (rA/8) (min (rC/64) (min rB (min (R/64) (1/8))))
  have ha:0<a:=lt_min (by positivity) (lt_min (by positivity) (lt_min hrB (lt_min (by positivity) (by norm_num))))
  have haA:a≤rA/8:=min_le_left _ _
  have haC:a≤rC/64:=(min_le_right _ _).trans (min_le_left _ _)
  have haB:a≤rB:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haR:a≤R/64:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha1:a≤1/8:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨a,ha,haB.trans hBπ,?_⟩
  intro t0 upper gp u f q
  obtain ⟨_,_,_,_,_,_,_,_,hfact,_,_,_,hsol,_⟩:=HWeak t0 upper
  obtain ⟨hu,hBu,hHu,_,_,_,_⟩:=HC t0 upper
  obtain ⟨_,_,_,_,_,_,_,H,hHG,C₀,_,_,_,_,hSc,hBSc,_,heSc,_⟩:=HS upper
  let Sconf:=staticCornerSignedConformalExtension r v σ (g upper) upper
  obtain ⟨hC2,hRep,_⟩:=staticCorner_density_radial_C2_at_radius hΛ hDstar hR hrA ha
    (by linarith:8*a≤R/4) (by linarith:2*a≤rA/2) (by linarith:4*a≤1)
    (by positivity:0≤(C₀:ℝ)+L+M) (by positivity:0≤(C₀:ℝ)+D+W)
    v σ Sconf t0 upper K hSc hBSc heSc
    (hu.mono (ball_subset_ball (by linarith))) (fun z hz=>hBu z (closedBall_subset_closedBall (by linarith) hz))
    (hHu.mono (closedBall_subset_closedBall (by linarith))) hsol
  obtain ⟨_,_,_,_,_,heven,_⟩:=HEven t0 upper
  have hBsub:Icc (-a) a⊆Icc (-rB) rB:=fun x hx=>⟨by linarith [hx.1],hx.2.trans haB⟩
  have hEV:∀s∈Icc (-a) a,∀d∈Icc (-a) a,gp (-d,s)=gp (d,s):=
    fun s hs d hd=>heven s (hBsub hs) d (hBsub hd)
  have hf2:ContDiffOn ℝ 2 f (ball (0:E₂) a):=signedRadialDensity_C2_of_lift4 gp hEV hC2
  refine ⟨hC2,hRep,hf2,?_⟩
  let P:E₂→L[ℝ]ℝ:=EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)
  have hcoord:ContDiff ℝ 2 (fun z:E₂=>z 0):=P.contDiff
  apply (hcoord.contDiffOn.mul hf2).congr
  intro z hz
  have hn:‖z‖<a:=mem_ball_zero_iff.mp hz
  have hCz(i:Fin 2):z i∈Icc (-rA) rA:=abs_le.mp ((microscopic_coordinate_abs_le z i).trans (by linarith))
  exact hfact (z 0,z 1) ⟨hCz 0,hCz 1⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
