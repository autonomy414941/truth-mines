/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitGlobalDensityC2
import Mathlib.Tactic

/-! # Actual common C² Hölder starting data for the static system

The original limit chooses one pair of new conformal and regular
fields. The global density quotient and both actual radial lifts
are tied to these same fields. All three equations hold through
the radial axes on common local balls; no uniform Hessian or
higher-order regularity is assumed or concluded. -/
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
theorem nativeCornerD0Normalized_positive_limit_coupled_C2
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
      let Wnew:=evenLineExtension (conf+g upper)
      let G:=staticEdgeGlobalCoefficient v upper
      let U:=nativeCornerStrip (-(2*a)) (2*a)
      ContDiffOn ℝ 2 G U∧ContDiffOn ℝ 2 H U∧ContDiffOn ℝ 2 Snew U∧ContDiffOn ℝ 2 Wnew U∧
      (∀s:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 G)
        (closedBall (microscopicEuclidean (s,0)) (2*a)))∧
      (∀s:ℝ,∃K:ℝ≥0,HolderOnWith K (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 H)
        (closedBall (microscopicEuclidean (s,0)) (2*a)))∧
      (∀s:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 Snew)
        (closedBall (microscopicEuclidean (s,0)) (2*a)))∧
      (∀s:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 Wnew)
        (closedBall (microscopicEuclidean (s,0)) (2*a)))∧
      (∀z∈U,4*c/Real.pi≤G z∧G z≤2*C)∧
      (∀z∈U,G (microscopicEuclidean (z 0,-z 1))=G z)∧
      (∀s d:ℝ,H (microscopicEuclidean (s,-d))=H (microscopicEuclidean (s,d))∧
        Snew (microscopicEuclidean (s,-d))=Snew (microscopicEuclidean (s,d)))∧
      (∀z:E₂,Wnew z=Snew z+H z)∧
      (∀z∈U,v (polarAffine 0 (cornerNormalOffset upper) upper z)=z 1*G z)∧
      (∀z∈nativeCornerStrip 0 (2*a),Snew z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)∧
        H z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀s:ℝ,Snew (microscopicEuclidean (s,0))+H (microscopicEuclidean (s,0))=
        Real.log (G (microscopicEuclidean (s,0))))∧
      (∀z∈U,Δ Wnew z=staticCornerEvenConformalSource Λ Dstar conf H z)∧
      (∀s:ℝ,
        let G4:=staticCornerGlobalDensityRadial4 v upper s
        let G3:=staticCornerGlobalDensityRadial3 v upper s
        let H3:=staticCornerRegularEvenRadial3 H s
        ContDiffOn ℝ 2 G4 (ball (0:E₄) (2*a))∧
        (∃U4:BoundedHolder E₄ ℝ 2 (1/4:ℝ≥0),EqOn U4 G4 (ball (0:E₄) (2*a)))∧
        (∀z∈ball (0:E₄) (2*a),Δ G4 z= -staticCornerEvenPotential4 Λ Dstar s conf z*G4 z)∧
        ContDiffOn ℝ 2 H3 (ball (0:E₃) (2*a))∧
        (∃U3:BoundedHolder E₃ ℝ 2 (1/3:ℝ≥0),EqOn U3 H3 (ball (0:E₃) (2*a)))∧
        (∀z∈ball (0:E₃) (2*a),Δ H3 z= -staticCornerEvenPotential3 Λ Dstar s conf z/2-
          ∑i:Fin 3,partialDeriv i G3 z*partialDeriv i H3 z/G3 z)):=by
  obtain ⟨r,hr',hrπ,ρ,hρ,hρr,R,hR,hR8,hR16,hρR,M₀,hM₀,W₀,hW₀,g,HConf⟩:=
    nativeCornerD0Normalized_positive_limit_even_conformal_C2_data
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
      v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hS hD hHolder hlimp hTF
  let conf:=fun upper:Bool=>staticCornerSignedConformalExtension r v σ (g upper) upper
  have hg(upper:Bool):ContDiffOn ℝ 1 (g upper) (nativeCornerStrip (-(2*r)) (2*r)):=(HConf upper).1
  have he(upper:Bool):∀z∈nativeCornerStrip 0 (2*r),g upper z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z):=(HConf upper).2.1
  have hSc(upper:Bool):ContDiffOn ℝ 1 (conf upper) (nativeCornerStrip (-R/2) (R/2)):=
    (HConf upper).2.2.2.1
  have hBSc(upper:Bool):∀z:E₂,|z 1|≤R/4→|conf upper z|≤M₀∧‖fderiv ℝ (conf upper) z‖≤W₀:=
    (HConf upper).2.2.2.2.1
  have heSc(upper:Bool):∀z∈nativeCornerStrip 0 (R/2),conf upper z=σ (polarAffine 0 (cornerNormalOffset upper) upper z):=
    (HConf upper).2.2.2.2.2.1
  obtain ⟨aG,haG,haGπ,HG⟩:=nativeCornerD0Normalized_positive_limit_global_density_C2_of_selected
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hD hlimp
    hR hM₀ hW₀ conf hSc hBSc heSc
  obtain ⟨aH,haH,haHr,HH⟩:=nativeCornerD0Normalized_positive_limit_regular_even_C2_with_radial
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hD hlimp
    (r:=2*r) (width:=R) (M:=M₀) (W:=W₀) (by positivity) hR hM₀ hW₀
    g conf hg he hSc hBSc heSc
  let a:=min (ρ/8) (min (aG/8) (aH/8))
  have ha:0<a:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hab:a≤ρ/8:=min_le_left _ _
  have hag:a≤aG/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hah:a≤aH/8:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr',hrπ,a,ha,by linarith,g,?_⟩
  intro upper conf' H Snew Wnew G U
  obtain ⟨_,_,_,_,_,_,_,hHC,hSC,hWC,hHH,hSH,hWH,hWPDE,hmatch,hTrace,hEven⟩:=HConf upper
  obtain ⟨hGC,hGH,hGE,hGB,hFact,hAxis,hG4⟩:=HG upper
  obtain ⟨_,_,_,_,hH3⟩:=HH upper
  have hSubρ:U⊆nativeCornerStrip (-ρ/2) (ρ/2):=fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hSubG:U⊆nativeCornerStrip (-aG/2) (aG/2):=fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hSubP:nativeCornerStrip 0 (2*a)⊆nativeCornerStrip 0 (ρ/2):=fun z hz=>⟨hz.1,by linarith [hz.2]⟩
  refine ⟨hGC.mono hSubG,hHC.mono hSubρ,hSC.mono hSubρ,hWC.mono hSubρ,?_,?_,?_,?_,
    fun z hz=>hGB z (hSubG hz),fun z hz=>hGE z (hSubG hz),?_,?_,fun z hz=>hFact z (hSubG hz),
    fun z hz=>hmatch z (hSubP hz),?_,fun z hz=>hWPDE z (hSubρ hz),?_⟩
  · intro s
    obtain ⟨K,hK⟩:=hGH s
    exact ⟨K,hK.mono (closedBall_subset_closedBall (by linarith))⟩
  · intro s
    obtain ⟨K,hK⟩:=hHH s
    exact ⟨K,hK.mono (closedBall_subset_closedBall (by linarith))⟩
  · intro s
    obtain ⟨K,hK⟩:=hSH s
    exact ⟨K,hK.mono (closedBall_subset_closedBall (by linarith))⟩
  · intro s
    obtain ⟨K,hK⟩:=hWH s
    exact ⟨K,hK.mono (closedBall_subset_closedBall (by linarith))⟩
  · intro s d
    exact ⟨(hEven s d).2,(hEven s d).1⟩
  · intro z
    rfl
  · intro s
    rw [show G (microscopicEuclidean (s,0))=cornerInwardDerivative v upper s from hAxis s]
    exact hTrace s
  · intro s G4 G3 H3
    have hsub4:ball (0:E₄) (2*a)⊆ball (0:E₄) aG:=ball_subset_ball (by linarith)
    have hsub3:ball (0:E₃) (2*a)⊆ball (0:E₃) aH:=ball_subset_ball (by linarith)
    obtain ⟨hG4C,⟨U4,hU4⟩,hG4E⟩:=hG4 s
    obtain ⟨U3,hU3,hH3E⟩:=hH3 s
    have hG3eq:EqOn G3 (lift3 (staticEdgeCoefficient v s upper)) (ball (0:E₃) (2*a)):=
      staticCornerGlobalDensityRadial3_eq v hv1 upper s (by linarith [hrπ,hρr,Real.pi_pos])
    refine ⟨hG4C.mono hsub4,⟨U4,hU4.mono hsub4⟩,fun z hz=>hG4E z (hsub4 hz),
      U3.contDiff.contDiffOn.congr (hU3.mono hsub3).symm,⟨U3,hU3.mono hsub3⟩,?_⟩
    intro z hz
    have hE3: (U3:E₃→ℝ)=ᶠ[𝓝 z]H3:=hU3.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub3 hz))
    have hEg:G3=ᶠ[𝓝 z]lift3 (staticEdgeCoefficient v s upper):=
      hG3eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [←(InnerProductSpace.laplacian_congr_nhds hE3).eq_of_nhds]
    have hP:=hH3E z (hsub3 hz)
    have hDG(i:Fin 3):partialDeriv i G3 z=partialDeriv i (lift3 (staticEdgeCoefficient v s upper)) z:=by
      unfold partialDeriv
      rw [hEg.fderiv_eq]
    have hDH(i:Fin 3):partialDeriv i H3 z=partialDeriv i (U3:E₃→ℝ) z:=by
      unfold partialDeriv
      rw [←hE3.fderiv_eq]
    simp_rw [hDG,hDH,hG3eq hz]
    exact hP

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
