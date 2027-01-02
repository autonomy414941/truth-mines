/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Tactic
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0C1Limit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0StaticPLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0PSigmaC1Limit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerActualTracelessLimit

/-! # Actual simultaneous interior static limit of a turning sequence

The genuine density C1 subsequence and the genuine joint axial and
conformal C1 subsequence are combined by strict reindexing. The
static drift and traceless limit equations are then consequences of
the actual compact-uniform limits, not extra hypotheses.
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

private theorem corner_uniform_reindex {α:Type*}[PseudoMetricSpace α]
    {K:Set E₂}{q:ℕ→E₂→α}{v:E₂→α}
    (h:TendstoUniformlyOn q v atTop K)(ψ:ℕ→ℕ)(hψ:StrictMono ψ):
    TendstoUniformlyOn (fun n=>q (ψ n)) v atTop K:=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact hψ.tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.mp h) ε hε)

private theorem corner_uniform_congr_target {α:Type*}[PseudoMetricSpace α]
    {K:Set E₂}{q:ℕ→E₂→α}{v w:E₂→α}
    (h:TendstoUniformlyOn q v atTop K)(he:EqOn v w K):
    TendstoUniformlyOn q w atTop K:=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) ε hε] with n hn z hz
  rw [←he hz]
  exact hn z hz

/-- Actual compactness of all three normalized fields in a vanishing
turning sequence, together with its genuine static limit equations.
The angular finite-energy projection and the contradiction are
separate conclusions, not assumptions of this theorem. -/
theorem nativeCornerD0Normalized_turning_static_subsequence
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0))
    (hturn:∀ᶠ n in atTop,|deriv (nativeCornerDensityMoment (S n) (T n) left north r0) (t n)|≤
      nativeCornerDensityMoment (S n) (T n) left north r0 (t n)):
    let U:=nativeCornerStrip 0 (Real.pi/2)
    let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
    let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
    let σ:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v w τ:E₂→ℝ,
      ContDiffOn ℝ ∞ v U∧ContDiffOn ℝ ∞ w U∧ContDiffOn ℝ 1 τ U∧
      (∀z∈U,0<v z)∧
      (∀K:Set E₂,IsCompact K→K⊆U→
        TendstoUniformlyOn (fun n=>q (ψ n)) v atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (fderiv ℝ v) atTop K∧
        TendstoUniformlyOn (fun n=>p (ψ n)) w atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (p (ψ n))) (fderiv ℝ w) atTop K∧
        TendstoUniformlyOn (fun n=>σ (ψ n)) τ atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (σ (ψ n))) (fderiv ℝ τ) atTop K)∧
      (∀z∈U,Δ v z=0)∧(∀z∈U,Δ w z=cornerStaticDrift v w z)∧
      (∀z∈U,tracelessSecond v z-2*cornerTracelessFirstPair τ v z-
        2*v z*cornerTracelessFirstPair (fun z=>Real.log (v z)-w z) w z=0)∧
      ∃A≥(1/4:ℝ),∃B₀≥(1/4:ℝ),A+B₀=1∧
        (∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
          v (microscopicEuclidean (s,θ))=(A*Real.exp (2*s)+B₀*Real.exp (-2*s))*Real.sin (2*θ))∧
        Tendsto (fun n=>deriv (nativeCornerDensityMoment (S (ψ n)) (T (ψ n)) left north r0) (t (ψ n))/
          nativeCornerDensityMoment (S (ψ n)) (T (ψ n)) left north r0 (t (ψ n))) atTop (𝓝 (2*(A-B₀))):=by
  intro U q p σ
  let Ubig:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  have hsub:U⊆Ubig:=by
    intro z hz
    have H:0<z 1∧z 1<Real.pi/2:=hz
    exact ⟨by linarith [H.1,Real.pi_pos],by linarith [H.2,Real.pi_pos]⟩
  obtain ⟨ψ₀,hψ₀,v,g,hv,hg,hvg,hHv,hlimv,A,hA,B₀,hB₀,hAB,hform,hratio⟩:=
    nativeCornerD0Normalized_mixed_subsequence_of_turning hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north S T t ht hclass hD hturn
  obtain ⟨ψ₁,hψ₁,w,τ,j,k,hw,hj,hwj,hτ,hk,hτk,hHw,hHτ,hlimP⟩:=
    nativeCornerD0Normalized_PSigma_C1_subsequence hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north (fun n=>S (ψ₀ n)) (fun n=>T (ψ₀ n)) (fun n=>t (ψ₀ n))
      (ht.comp hψ₀.tendsto_atTop) (hψ₀.tendsto_atTop.eventually hclass)
  let ψ:=fun n=>ψ₀ (ψ₁ n)
  have hψ:StrictMono ψ:=hψ₀.comp hψ₁
  have hpos:∀z∈U,0<v z:=by
    intro z hz
    have H:0<z 1∧z 1<Real.pi/2:=hz
    have he:v z=(A*Real.exp (2*z 0)+B₀*Real.exp (-2*z 0))*Real.sin (2*z 1):=by
      calc
        v z=v (microscopicEuclidean (z 0,z 1)):=by rw [show microscopicEuclidean (z 0,z 1)=z from microscopicEuclidean_leftInv z]
        _=_:=hform _ _ ⟨H.1.le,H.2.le⟩
    rw [he]
    exact mul_pos (add_pos (mul_pos (by linarith [hA]:0<A) (Real.exp_pos _))
      (mul_pos (by linarith) (Real.exp_pos _)))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [H.1]) (by linarith [H.2]))
  have hlim:∀K:Set E₂,IsCompact K→K⊆U→
        TendstoUniformlyOn (fun n=>q (ψ n)) v atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (fderiv ℝ v) atTop K∧
        TendstoUniformlyOn (fun n=>p (ψ n)) w atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (p (ψ n))) (fderiv ℝ w) atTop K∧
        TendstoUniformlyOn (fun n=>σ (ψ n)) τ atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (σ (ψ n))) (fderiv ℝ τ) atTop K:=by
    intro K hK hKU
    have Hv:=hlimv K hK (hKU.trans hsub)
    have Hp:=hlimP K hK hKU
    refine ⟨corner_uniform_reindex Hv.1 ψ₁ hψ₁,
      corner_uniform_congr_target (corner_uniform_reindex Hv.2 ψ₁ hψ₁) ?_,
      Hp.1,corner_uniform_congr_target Hp.2.1 ?_,Hp.2.2.1,
      corner_uniform_congr_target Hp.2.2.2 ?_⟩
    · exact fun z hz=>(hvg z (hsub (hKU hz))).fderiv.symm
    · exact fun z hz=>(hwj z (hKU hz)).fderiv.symm
    · exact fun z hz=>(hτk z (hKU hz)).fderiv.symm
  have hHolder:∀z∈U,∃r>0,closedBall z r⊆U∧∃Cv Cw:ℝ≥0,
      HolderOnWith Cv (1/3:ℝ≥0) (fderiv ℝ v) (closedBall z r)∧
      HolderOnWith Cw (1/3:ℝ≥0) (fderiv ℝ w) (closedBall z r):=by
    intro z hz
    obtain ⟨r,hr',hrU,C,Hv⟩:=hHv z (hsub hz)
    obtain ⟨s,hs',hsU,D,Hw⟩:=hHw z hz
    let ρ:=min r s
    have hr₀:ρ≤r:=min_le_left _ _
    have hs₀:ρ≤s:=min_le_right _ _
    have hρ:0<ρ:=lt_min hr' hs'
    refine ⟨ρ,hρ,(closedBall_subset_closedBall hs₀).trans hsU,C,D,?_ ,?_⟩
    · intro x hx y hy
      have hxU:=hrU (closedBall_subset_closedBall hr₀ hx)
      have hyU:=hrU (closedBall_subset_closedBall hr₀ hy)
      rw [(hvg x hxU).fderiv,(hvg y hyU).fderiv]
      exact Hv x (closedBall_subset_closedBall hr₀ hx) y (closedBall_subset_closedBall hr₀ hy)
    · intro x hx y hy
      have hxU:=hsU (closedBall_subset_closedBall hs₀ hx)
      have hyU:=hsU (closedBall_subset_closedBall hs₀ hy)
      rw [(hwj x hxU).fderiv,(hwj y hyU).fderiv]
      exact Hw x (closedBall_subset_closedBall hs₀ hx) y (closedBall_subset_closedBall hs₀ hy)
  have Hp:=nativeCornerD0NormalizedP_static_limit hΛ hr hry hrδ hδ hδπ hB hd hMmax
    left north (fun n=>S (ψ n)) (fun n=>T (ψ n)) (fun n=>t (ψ n)) (ht.comp hψ.tendsto_atTop)
    (hψ.tendsto_atTop.eventually hclass) (hD.comp hψ.tendsto_atTop)
    v w (hv.mono hsub) hw hpos hHolder (fun K hK hKU=>by
      have H:=hlim K hK hKU
      exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩)
  have HC:=nativeCornerD0Normalized_static_traceless_limit hΛ hr hry hrδ hδ hδπ hB hd hMmax
    left north (fun n=>S (ψ n)) (fun n=>T (ψ n)) (fun n=>t (ψ n)) (ht.comp hψ.tendsto_atTop)
    (hψ.tendsto_atTop.eventually hclass) (hD.comp hψ.tendsto_atTop) v w τ
    Hp.1 hw hτ hpos hlim
  exact ⟨ψ,hψ,v,w,τ,Hp.1,Hp.2.1,hτ,hpos,hlim,Hp.2.2.1,Hp.2.2.2,HC,A,hA,B₀,hB₀,hAB,hform,
    hratio.comp hψ₁.tendsto_atTop⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
