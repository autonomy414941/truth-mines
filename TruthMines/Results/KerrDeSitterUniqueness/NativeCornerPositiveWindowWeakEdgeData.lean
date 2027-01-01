/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowEdgeData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitUniformMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitSigmaMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeRadialForce
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeDensityRadialWeak
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticConditionalNeumann
import Mathlib.Tactic

/-! # Genuine static positive-window limit with weak lifted edge equations

All local energy, trace, and weak radial data belong to one actual
limit of original long positive windows. The two lift equations
are native weak equations on genuine cylinders, with the actual
positive coefficient and all ordinary forcing moments. No weak
elliptic regularity or filled complete Einstein metric is inferred.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 800000 in
theorem nativeCornerD0Normalized_positive_window_weak_edge_data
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
            Real.log (cornerInwardDerivative v upper s)|)≤((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ))∧
        (∃N≥0,∀s:ℝ,∀upper:Bool,let K:=cornerRegularHalfWindow s upper
          let h:=cornerStaticRegularField v p upper
          IntegrableOn (fun z=>(h z)^2) K∧(∫z in K,(h z)^2)≤N∧
          IntegrableOn (fun z=>‖fderiv ℝ h z‖^2) K∧(∫z in K,‖fderiv ℝ h z‖^2)≤N)∧
        (∃N≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
          IntegrableOn (fun z=>|σ z|^(3/2:ℝ)) K∧(∫z in K,|σ z|^(3/2:ℝ))≤N∧
          IntegrableOn (fun z=>‖planarGradient σ z‖^(3/2:ℝ)) K∧
            (∫z in K,‖planarGradient σ z‖^(3/2:ℝ))≤N)∧
        (∀z∈U,∀upper:Bool,let h:=cornerStaticRegularField v p upper;
          -(Δ (fun w=>σ w+h w) z)=‖planarGradient h z‖^2+Q z/2)∧
        (∃c>0,∃C≥0,
          (∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
            c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
            v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))∧
          ∀t0:ℝ,∀upper:Bool,
            let E:=staticEdgeOrbitChart t0 upper
            let h:=cornerStaticRegularField v p upper∘E
            let gp:=staticEdgeCoefficient v t0 upper
            let Qe:=cornerStaticPotential Λ Dstar σ∘E
            (∃r>0,r≤Real.pi/4∧∃H:ℝ≥0,
              let Z:=radialOpenCylinder r (-r) r
              let u:=lift3 h
              let coeff:=lift3 gp
              let F:=lift3 (fun w=>gp w*Qe w/2)
              (∀z∈Z,4*c/Real.pi≤coeff z∧coeff z≤2*C)∧
              HolderOnWith H (1/3:ℝ≥0) coeff Z∧
              IntegrableOn F Z∧HasH1GradOn Z u (fun i=>partialDeriv i u)∧
              (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn Z F u (fun i=>partialDeriv i u)∧
              (∀k:ℝ,0<k→IntegrableOn (fun z=>|F z|^k) Z∧MemLp F (ENNReal.ofReal k) (volume.restrict Z)))∧
            (∃r>0,r≤Real.pi/4∧
              let Z:=radialOpenCylinder4 r (-r) r
              let A:=Icc (-r) r×ˢIcc (-r) r
              let F:=lift4 (fun w=>Qe w*gp w)
              ContinuousOn gp A∧
              (∀w∈A,4*c/Real.pi≤gp w∧gp w≤2*C)∧
              (∀w∈A,v (E w)=w.1*gp w)∧
              (∀k:ℝ,0<k→IntegrableOn (fun z=>|lift4 Qe z|^k) Z)∧
              IntegrableOn F Z∧HasH1GradOn Z (lift4 gp) (fun i=>partialDeriv i (lift4 gp))∧
              (scalarConductivityOperator (fun _:E₄=>1)).IsWeakSolutionWithGradOn Z F (lift4 gp)
                (fun i=>partialDeriv i (lift4 gp))∧
              (∀k:ℝ,0<k→IntegrableOn (fun z=>|F z|^k) Z∧MemLp F (ENNReal.ofReal k) (volume.restrict Z)))):=by
  intro U V
  obtain ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv,hvSmooth,hp,hσ,hpos,hedge,hHolder,hodd₀,hodd₁,
    hlimq,hlimp,Hsin,hQ,hP,hS,hTF,hRic,hQmom,hreg,hder,htrace⟩:=
    nativeCornerD0Normalized_positive_window_edge_data hΛ hr hry hrδ hδ hδπ hB hd hMmax
      hdstar left north Tstar hfail
  have hUV:U⊆V:=by
    intro z hz
    change -(Real.pi/2)<z 1∧z 1<Real.pi
    exact ⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
  let Q:=cornerStaticPotential Λ Dstar σ
  obtain ⟨c,hc,C,hC,Hsine⟩:=Hsin
  have hRegMom:=nativeCornerD0Normalized_regular_limit_uniform_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht (Eventually.of_forall hclass)
    hwin v p (hv.mono hUV) (hp.of_le (by simp)) hpos
    (fun K hK hKU=>⟨(hlimq K hK (hKU.trans hUV)).1,(hlimq K hK (hKU.trans hUV)).2,
      (hlimp K hK hKU).1,(hlimp K hK hKU).2.1⟩) hc hC Hsine
  have hSigmaMom:=nativeCornerD0Normalized_positive_limit_sigma_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht (Eventually.of_forall hclass)
    hwin σ (hσ.of_le (by simp)) (fun K hK hKU=>⟨(hlimp K hK hKU).2.2.1,(hlimp K hK hKU).2.2.2⟩)
  have hQk(k:ℝ)(hk:0<k)(a b:ℝ):IntegrableOn (fun z=>|Q z|^k) (cornerPackedRect a b 0 (Real.pi/2)):=
    (hQmom k hk).2 a b
  have hQ0(z:E₂):0≤Q z:=by dsimp [Q,cornerStaticPotential];positivity
  have hQ1(a b:ℝ)(_hab:a<b):IntegrableOn Q (cornerPackedRect a b 0 (Real.pi/2)):=by
    have H:=hQk 1 one_pos a b
    simpa only [Real.rpow_one,abs_of_nonneg (hQ0 _)] using H
  have hE(a b:ℝ)(upper:Bool)(_hab:a<b):
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K:=
    ⟨(hreg a b upper).1,(hreg a b upper).2.1⟩
  have hDir(z:E₂)(hz:z∈U)(upper:Bool):let h:=cornerStaticRegularField v p upper;
      -(Δ (fun w=>σ w+h w) z)=‖planarGradient h z‖^2+Q z/2:=by
    have J:=cornerStatic_regularFields_energy_traceless (nativeCornerStrip_open _ _) hvSmooth hp hσ hpos hQ hP hS
    cases upper
    · exact (J z hz).1
    · exact (J z hz).2.1
  have hWeak(t0:ℝ)(upper:Bool):
      let E:=staticEdgeOrbitChart t0 upper
      let h:=cornerStaticRegularField v p upper∘E
      let gp:=staticEdgeCoefficient v t0 upper
      let Qe:=cornerStaticPotential Λ Dstar σ∘E
      (∃r>0,r≤Real.pi/4∧∃H:ℝ≥0,
        let Z:=radialOpenCylinder r (-r) r
        let u:=lift3 h
        let coeff:=lift3 gp
        let F:=lift3 (fun w=>gp w*Qe w/2)
        (∀z∈Z,4*c/Real.pi≤coeff z∧coeff z≤2*C)∧
        HolderOnWith H (1/3:ℝ≥0) coeff Z∧
        IntegrableOn F Z∧HasH1GradOn Z u (fun i=>partialDeriv i u)∧
        (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn Z F u (fun i=>partialDeriv i u)∧
        (∀k:ℝ,0<k→IntegrableOn (fun z=>|F z|^k) Z∧MemLp F (ENNReal.ofReal k) (volume.restrict Z)))∧
      (∃r>0,r≤Real.pi/4∧
        let Z:=radialOpenCylinder4 r (-r) r
        let A:=Icc (-r) r×ˢIcc (-r) r
        let F:=lift4 (fun w=>Qe w*gp w)
        ContinuousOn gp A∧
        (∀w∈A,4*c/Real.pi≤gp w∧gp w≤2*C)∧
        (∀w∈A,v (E w)=w.1*gp w)∧
        (∀k:ℝ,0<k→IntegrableOn (fun z=>|lift4 Qe z|^k) Z)∧
        IntegrableOn F Z∧HasH1GradOn Z (lift4 gp) (fun i=>partialDeriv i (lift4 gp))∧
        (scalarConductivityOperator (fun _:E₄=>1)).IsWeakSolutionWithGradOn Z F (lift4 gp)
          (fun i=>partialDeriv i (lift4 gp))∧
        (∀k:ℝ,0<k→IntegrableOn (fun z=>|F z|^k) Z∧MemLp F (ENNReal.ofReal k) (volume.restrict Z))):=by
    intro E h gp Qe
    constructor
    · obtain ⟨r,hr,hrπ,H,hb,hhold,hF,hH1,hsol⟩:=
        cornerStatic_regular_radial_weak v p σ hΛ hDp hc hC hv hHolder hedge hodd₀ hodd₁ Hsine
          hvSmooth hp hσ hpos hQ hP hE hQ1 t0 upper
      refine ⟨r,hr,hrπ,H,hb,hhold,hF,hH1,hsol,?_⟩
      exact cornerStatic_radial_force_moments v σ hc hC hr hrπ hσ.continuousOn
        (fun k hk a b _=>hQk k hk a b) t0 upper hb hhold
    · obtain ⟨r,hr,hrπ,hgC,hgB,hfact,hQ4,hF4,hH4,hsol4⟩:=
        cornerStatic_edge_density_radial_weak hΛ hDp v σ hv hvSmooth hσ hHolder hedge hodd₀ hodd₁
          hc hC Hsine hQ hQk t0 upper
      refine ⟨r,hr,hrπ,hgC,hgB,hfact,hQ4,hF4,hH4,hsol4,?_⟩
      intro k hk
      let Z:=radialOpenCylinder4 r (-r) r
      let F:=lift4 (fun w=>Qe w*gp w)
      have hFI0:IntegrableOn F Z:=hF4
      have hFm:AEStronglyMeasurable F (volume.restrict Z):=hFI0.aestronglyMeasurable
      have hW:Continuous (fun x:ℝ=>|x|^k):=continuous_iff_continuousAt.mpr fun x=>
        (Real.continuousAt_rpow_const _ _ (Or.inr hk.le)).comp continuous_abs.continuousAt
      have hMF:IntegrableOn (fun z=>|F z|^k) Z:=by
        apply ((hQ4 k hk).const_mul ((2*C)^k)).mono' (hW.comp_aestronglyMeasurable hFm)
        filter_upwards [ae_restrict_mem (μ:=volume) (radialOpenCylinder4_open _ _ _).measurableSet] with z hz
        have hz':‖radialProj4 z‖<r∧z 3∈Ioo (-r) r:=hz
        have hp':radialPoint4 z∈Icc (-r) r×ˢIcc (-r) r:=
          ⟨⟨by change -r≤‖radialProj4 z‖;linarith [norm_nonneg (radialProj4 z)],hz'.1.le⟩,
            ⟨hz'.2.1.le,hz'.2.2.le⟩⟩
        have H:=hgB (radialPoint4 z) hp'
        have hgp0:0≤gp (radialPoint4 z):=(by positivity : 0≤4*c/Real.pi).trans H.1
        have hFA:|F z|≤(2*C)*|lift4 Qe z|:=by
          change |Qe (radialPoint4 z)*gp (radialPoint4 z)|≤(2*C)*|Qe (radialPoint4 z)|
          rw [abs_mul,abs_of_nonneg hgp0,mul_comm (2*C)]
          exact mul_le_mul_of_nonneg_left H.2 (abs_nonneg _)
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        calc
          _≤((2*C)*|lift4 Qe z|)^k:=Real.rpow_le_rpow (abs_nonneg _) hFA hk.le
          _=(2*C)^k*|lift4 Qe z|^k:=Real.mul_rpow (by positivity) (abs_nonneg _)
      refine ⟨hMF,?_⟩
      apply (integrable_norm_rpow_iff hFm (by simp [hk]) ENNReal.ofReal_ne_top).mp
      simpa [IntegrableOn,Real.norm_eq_abs,ENNReal.toReal_ofReal hk.le] using hMF
  exact ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv,hvSmooth,hp,hσ,hpos,hedge,hHolder,hodd₀,hodd₁,
    hlimq,hlimp,⟨c,hc,C,hC,Hsine⟩,hQ,hP,hS,hTF,hRic,hQmom,hreg,hder,htrace,hRegMom,hSigmaMom,
    hDir,⟨c,hc,C,hC,Hsine,hWeak⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
