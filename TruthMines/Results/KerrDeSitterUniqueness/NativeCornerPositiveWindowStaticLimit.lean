/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowC1Limit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0PositiveStaticLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerActualTracelessLimit
import Mathlib.Tactic

/-! # The actual positive long-window static fields

The genuine simultaneous C1 limit of the positive-density sequence
has the actual interior static scalar equations and both trace-free
constraints. The signed density inherits its odd reflections and
local Holder first derivative from the actual sequence. No boundary
extension of the other fields, complete manifold, or exclusion of
the positive-density intervals is proved here.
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

/-- The failure of the actual long positive-window exclusion yields
a static positive interior solution with the two true traceless
constraints and signed density data. This is a conditional limit,
not the geometric contradiction or an edge-regularity theorem. -/
theorem nativeCornerD0Normalized_positive_window_static_limit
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
          mixedSecond v z=cornerStaticMixedSource v p σ z):=by
  intro U V
  have hUV:U⊆V:=by
    intro z hz
    have H:0<z 1∧z 1<Real.pi/2:=hz
    exact ⟨by linarith [H.1,Real.pi_pos],by linarith [H.2,Real.pi_pos]⟩
  obtain ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv,hp,hσ,hpos,hedge,hHolder,hlimq,hlimp,c,hc,C,hC,Hsin⟩:=
    nativeCornerD0Normalized_positive_window_C1_limit hΛ hr hry hrδ hδ hδπ hB hd hMmax
      hdstar left north Tstar hfail
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  have hlim:∀K:Set E₂,IsCompact K→K⊆U→
      let P:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
      let sConf:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
      TendstoUniformlyOn q v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn P p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (P n)) (fderiv ℝ p) atTop K∧
      TendstoUniformlyOn sConf σ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (sConf n)) (fderiv ℝ σ) atTop K:=by
    intro K hK hKU P sConf
    have Hq:=hlimq K hK (hKU.trans hUV)
    exact ⟨Hq.1,Hq.2,hlimp K hK hKU⟩
  have hstatic:=nativeCornerD0Normalized_positive_static_limit
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hDp left north S T t ht (Eventually.of_forall hclass) hD
      v p σ (hv.mono hUV) hp hσ hpos hHolder hlim
  have htrace:=nativeCornerD0Normalized_static_both_components_limit
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht (Eventually.of_forall hclass)
      v p σ hstatic.1 hp hσ hlim
  have hHolderV:∀c∈V,∃r>0,closedBall c r⊆V∧∃H:ℝ≥0,
      HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall c r):=by
    apply nativeCornerStrip_local_holder_of_uniform_limit (fun n=>fderiv ℝ (q n)) (fderiv ℝ v)
    · intro c hc
      obtain ⟨tmin,_,r,hr',M,hM,H,HL⟩:=nativeCornerD0Normalized_signed_local_C1_Holder_uniform
        hΛ hr hry hrδ hδ hδπ hB hd hMmax left north c hc
      refine ⟨r,hr',H,?_⟩
      filter_upwards [ht.eventually_ge_atTop tmin] with n hn
      exact (HL (S n) (T n) (t n) hn (hclass n).1 (hclass n).2.1 (hclass n).2.2.1 (hclass n).2.2.2).2
    · intro K hK hKV
      exact (hlimq K hK hKV).2
  have hpoint(z:E₂)(hz:z∈V):Tendsto (fun n=>q n z) atTop (𝓝 (v z)):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp ((hlimq {z} isCompact_singleton
      (singleton_subset_iff.mpr hz)).1)) ε hε] with n hn
    simpa only [q,dist_comm] using hn z (by simp)
  have hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈V→microscopicEuclidean (s,-θ)∈V→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)):=by
    intro s θ h₀ h₁
    have E:(fun n=>q n (microscopicEuclidean (s,-θ)))=
        fun n=> -q n (microscopicEuclidean (s,θ)):=funext fun n=>
      nativeCornerD0NormalizedDensity_odd_axis (S n) (T n) left north r0 (t n) s θ
    have H:=hpoint _ h₁
    rw [E] at H
    exact tendsto_nhds_unique H (hpoint _ h₀).neg
  have hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈V→microscopicEuclidean (s,Real.pi-θ)∈V→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)):=by
    intro s θ h₀ h₁
    have E:(fun n=>q n (microscopicEuclidean (s,Real.pi-θ)))=
        fun n=> -q n (microscopicEuclidean (s,θ)):=funext fun n=>
      nativeCornerD0NormalizedDensity_odd_horizon (S n) (T n) left north r0 (t n) s θ
    have H:=hpoint _ h₁
    rw [E] at H
    exact tendsto_nhds_unique H (hpoint _ h₀).neg
  exact ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv,hstatic.1,hstatic.2.1,hstatic.2.2.1,hpos,hedge,
    hHolderV,hodd₀,hodd₁,hlimq,hlimp,⟨c,hc,C,hC,Hsin⟩,hstatic.2.2.2.1,hstatic.2.2.2.2.1,
    hstatic.2.2.2.2.2,htrace⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end

