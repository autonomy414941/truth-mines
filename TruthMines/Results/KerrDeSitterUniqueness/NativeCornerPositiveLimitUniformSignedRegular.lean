/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitUniformWeakRadius
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticUniformSignedGlobalRegular
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitPotentialMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitUniformMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitFiniteEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowWeakEdgeData
import Mathlib.Tactic

/-! # Actual positive-window uniform signed regular representatives

The actual moment and weak-radius estimates supply all inputs of the
uniform radial Schauder and signed global gluing results. The new
representatives agree with the regular fields only in the genuine
positive inward region; no original value at the collapsed edge is used. -/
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


/-- Genuine uniform signed regular data for both full edges of the actual limit. -/
theorem nativeCornerD0Normalized_positive_limit_regular_global_signed_C1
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
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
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
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (hlimReg:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ p) atTop K)
    (hlimσ:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K):
    ∃ρ>0,∃W≥0,∃M≥0,∃K:ℝ≥0,∃g:Bool→E₂→ℝ,∀upper:Bool,
      ContDiffOn ℝ 1 (g upper) (nativeCornerStrip (-ρ/4) (ρ/4))∧
      (∀z:E₂,|z 1|≤ρ/4→|g upper z|≤M∧‖fderiv ℝ (g upper) z‖≤W)∧
      (∀s:ℝ,partialDeriv 1 (g upper) (microscopicEuclidean (s,0))=0)∧
      (∀s:ℝ,HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ (g upper))
        (closedBall (microscopicEuclidean (s,0)) (ρ/4)))∧
      (∀z:E₂,0<z 1→g upper z=staticRegularTimeNormal v p upper (z 0,z 1)):=by
  have hvC:ContDiffOn ℝ 1 v (nativeCornerStrip 0 (Real.pi/2)):=hv.of_le (by simp)
  have hpC:ContDiffOn ℝ 1 p (nativeCornerStrip 0 (Real.pi/2)):=hp.of_le (by simp)
  have hE(a b:ℝ)(upper:Bool)(_hab:a<b):
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K:=by
    have J:=nativeCornerD0Normalized_regular_limit_finite_energy hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north S T t ht hclass v p hvC hpC hpos hlimReg a b upper
    exact ⟨J.1,J.2.1⟩
  have hQall(k:ℝ)(hk:0<k):
      (∃N≥0,∀s:ℝ,
        let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
        IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k) K∧
          (∫z in K,|cornerStaticPotential Λ Dstar σ z|^k)≤N)∧
      ∀a b:ℝ,IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k)
        (cornerPackedRect a b 0 (Real.pi/2)):=by
    exact nativeCorner_positive_limit_potential_moments hΛ hr hry hrδ hδ hδπ hB hd hMmax hDstar hk
      left north S T t ht hclass hD σ hσ.continuousOn hlimσ
  obtain ⟨N,hN,hMom⟩:=nativeCornerD0Normalized_regular_limit_uniform_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin
    v p hvC hpC hpos hlimReg hc hC hsine
  obtain ⟨NQ,hNQ,hQmom⟩:=(hQall (9/2) (by norm_num)).1
  obtain ⟨r,hr',hrπ,H,Weak⟩:=nativeCornerD0Normalized_positive_limit_uniform_radial_weak
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlim hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE
    (fun k hk=>(hQall k hk).2)
  obtain ⟨ρ,hρ,W,hW,M,hM,K,Local⟩:=cornerStatic_regular_radial_C1_rep_uniform_at_radius
    (Λ:=Λ) (Dstar:=Dstar) hr' hrπ hc hC hN hNQ v p σ H hv hp hσ.continuousOn hpos hMom hQmom
    (by
      intro t0 upper
      obtain ⟨hb,hH,hFI,hH1,hsol,hmom,hgc,hgb,_⟩:=Weak t0 upper
      exact ⟨hb,hH,hFI,hH1,hsol,(hmom (9/2) (by norm_num)).2,hgc,hgb⟩)
  obtain ⟨g,hg⟩:=cornerStatic_regular_uniform_signed_global_of_radial (S:=M) (W:=W) hρ.1 v p K
    (by
      intro t0 upper
      obtain ⟨w,_,hCw,_,hH,hB,heq,hrad⟩:=Local t0 upper
      exact ⟨w,hCw,hH,hB,heq,hrad⟩)
  exact ⟨ρ,hρ.1,W,hW,M,hM,K,g,hg⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
