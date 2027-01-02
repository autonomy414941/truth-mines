/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowEinsteinLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitPotentialMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitFiniteEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0EdgeSliceLimit
import Mathlib.Tactic

/-! # Actual positive-window static limit with its edge integrabilities

The genuine sequence and common interior Einstein limit retain the
ordinary finite energy of the regular fields, all finite positive
moments of the actual limiting potential, the positive signed
inward density derivative, and the L1 trace of the regular plus
conformal interior field. No pointwise edge regularity or filled
metric geometry is asserted.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeCornerD0Normalized_positive_window_edge_data
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)(Tstar:ℝ)
    (hfail:∀L:ℝ,0<L→∃(S:Space)(T:GlobalTwist S)(a:ℝ),Tstar≤a∧
      S.Λ=Λ∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      ∀t∈Icc a (a+2*L),dstar≤nativeCornerDensityMoment S T left north r0 t):
    let U:=nativeCornerStrip 0 (Real.pi/2)
    let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
    ∃Dstar≥dstar,0<Dstar∧∃(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ),
      (∀n,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
        nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)∧
      Tendsto t atTop atTop∧
      Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar)∧
      (∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
        dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))∧
      ∃v p σ:E₂→ℝ, ContDiffOn ℝ 1 v V∧ContDiffOn ℝ ∞ v U∧ContDiffOn ℝ ∞ p U∧ContDiffOn ℝ ∞ σ U∧
        (∀z∈U,0<v z)∧
        (∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)∧
        (∀c∈V,∃r>0,closedBall c r⊆V∧∃H:ℝ≥0,
          HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall c r))∧
        (∀s θ:ℝ,microscopicEuclidean (s,θ)∈V→microscopicEuclidean (s,-θ)∈V→
          v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))∧
        (∀s θ:ℝ,microscopicEuclidean (s,θ)∈V→microscopicEuclidean (s,Real.pi-θ)∈V→
          v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))∧
        (∀K:Set E₂,IsCompact K→K⊆V→
          let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
          TendstoUniformlyOn q v atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K)∧
        (∀K:Set E₂,IsCompact K→K⊆U→
          let P:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
          let sConf:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
          TendstoUniformlyOn P p atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (P n)) (fderiv ℝ p) atTop K∧
          TendstoUniformlyOn sConf σ atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (sConf n)) (fderiv ℝ σ) atTop K)∧
        (∃c>0,∃C≥0,∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
          c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
          v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))∧
        let Q:=fun z=>2*Λ*Dstar*Real.exp (2*σ z)
        (∀z∈U,Δ v z= -Q z*v z)∧
        (∀z∈U,Δ p z=cornerStaticDrift v p z-Q z/2)∧
        (∀z∈U,Δ σ z= -cornerStaticDrift v p z-‖planarGradient p z‖^2)∧
        (∀z∈U,tracelessSecond v z=cornerStaticTracelessSource v p σ z∧
          mixedSecond v z=cornerStaticMixedSource v p σ z)∧
        let g:=StaticCircular.staticMetric (v∘microscopicEuclidean) (p∘microscopicEuclidean) (σ∘microscopicEuclidean)
        (∀(x:Vec4),orbitProj x∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2)→∀i j:Fin 4,
          ricci4 g x i j=(Λ*Dstar)*g x i j)∧
        (∀k:ℝ,0<k→
          (∃N≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
            IntegrableOn (fun z=>|Q z|^k) K∧(∫z in K,|Q z|^k)≤N)∧
          ∀a b:ℝ,IntegrableOn (fun z=>|Q z|^k) (cornerPackedRect a b 0 (Real.pi/2)))∧
        (∀a b:ℝ,∀upper:Bool,let f:=if upper then p else fun z=>Real.log (v z)-p z
          let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
          IntegrableOn (fun z=>(f z)^2) K∧IntegrableOn (fun z=>‖planarGradient f z‖^2) K∧
            IntegrableOn f K∧IntegrableOn (fun z=>‖planarGradient f z‖) K)∧
        (∃m>0,∃M≥0,∀s:ℝ,∀upper:Bool,m≤cornerInwardDerivative v upper s∧cornerInwardDerivative v upper s≤M)∧
        (∀a b:ℝ,a<b→∀upper:Bool,∃N≥0,∀y∈Ioc 0 (Real.pi/8),
          IntegrableOn (fun s=>|cornerStaticEdgeSlice v p σ upper s y-
            Real.log (cornerInwardDerivative v upper s)|) (Icc a b)∧
          (∫s in Icc a b,|cornerStaticEdgeSlice v p σ upper s y-
            Real.log (cornerInwardDerivative v upper s)|)≤((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ)):=by
  intro U V
  obtain ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv,hvSmooth,hp,hσ,hpos,hedge,hHolder,hodd₀,hodd₁,
    hlimq,hlimp,Hsin,hQ,hP,hS,hTF,hRic⟩:=
    nativeCornerD0Normalized_positive_window_einstein_limit hΛ hr hry hrδ hδ hδπ hB hd hMmax
      hdstar left north Tstar hfail
  let Q:=fun z=>2*Λ*Dstar*Real.exp (2*σ z)
  have hUV:U⊆V:=by
    intro z hz
    change -(Real.pi/2)<z 1∧z 1<Real.pi
    exact ⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
  have hQmom(k:ℝ)(hk:0<k):
      (∃N≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
        IntegrableOn (fun z=>|Q z|^k) K∧(∫z in K,|Q z|^k)≤N)∧
      ∀a b:ℝ,IntegrableOn (fun z=>|Q z|^k) (cornerPackedRect a b 0 (Real.pi/2)):=
    nativeCorner_positive_limit_potential_moments hΛ hr hry hrδ hδ hδπ hB hd hMmax hDp hk
      left north S T t ht (Eventually.of_forall hclass) hD σ hσ.continuousOn
      (fun K hK hKU=>(hlimp K hK hKU).2.2.1)
  have hreg(a b:ℝ)(upper:Bool):let f:=if upper then p else fun z=>Real.log (v z)-p z
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      IntegrableOn (fun z=>(f z)^2) K∧IntegrableOn (fun z=>‖planarGradient f z‖^2) K∧
        IntegrableOn f K∧IntegrableOn (fun z=>‖planarGradient f z‖) K:=
    nativeCornerD0Normalized_regular_limit_finite_energy hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north S T t ht (Eventually.of_forall hclass) v p (hv.mono hUV) (hp.of_le (by simp))
      hpos (fun K hK hKU=>⟨(hlimq K hK (hKU.trans hUV)).1,(hlimq K hK (hKU.trans hUV)).2,
        (hlimp K hK hKU).1,(hlimp K hK hKU).2.1⟩) a b upper
  obtain ⟨c,hc,C,hC,Hsine⟩:=Hsin
  have hm:0<4*c/Real.pi:=by positivity
  have hM:0≤2*C:=by positivity
  have hder(s:ℝ)(upper:Bool):
      4*c/Real.pi≤cornerInwardDerivative v upper s∧cornerInwardDerivative v upper s≤2*C:=
    cornerStatic_inwardDerivative_bounds v hv hHolder hedge hodd₀ hodd₁ hc hC Hsine s upper
  have htrace(a b:ℝ)(hab:a<b)(upper:Bool):∃N≥0,∀y∈Ioc 0 (Real.pi/8),
      IntegrableOn (fun s=>|cornerStaticEdgeSlice v p σ upper s y-Real.log (cornerInwardDerivative v upper s)|) (Icc a b)∧
      (∫s in Icc a b,|cornerStaticEdgeSlice v p σ upper s y-Real.log (cornerInwardDerivative v upper s)|)≤
        ((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ):=
    nativeCornerD0Normalized_static_edge_slice_L1 hΛ hr hry hrδ hδ hδπ hB hd hMmax hDp
      left north S T t ht (Eventually.of_forall hclass) hD v p σ hv hp.continuousOn hσ.continuousOn hpos
      hlimq (fun K hK hKU=>⟨(hlimp K hK hKU).1,(hlimp K hK hKU).2.2.1⟩)
      hm (fun s upper=>(hder s upper).1) hab upper
  exact ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv,hvSmooth,hp,hσ,hpos,hedge,hHolder,hodd₀,hodd₁,
    hlimq,hlimp,⟨c,hc,C,hC,Hsine⟩,hQ,hP,hS,hTF,hRic,hQmom,hreg,⟨4*c/Real.pi,hm,2*C,hM,hder⟩,htrace⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
