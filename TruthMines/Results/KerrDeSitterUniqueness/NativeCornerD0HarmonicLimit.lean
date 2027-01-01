/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSignedDensitySource
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskUniformHarmonicLimit
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicAnalytic
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDiskCover

/-! # Actual D0-normalized corner harmonic limit

Given compact-local uniform convergence of the actual signed normalized
densities, their verified vanishing fourth source moments identify the
limit as genuinely harmonic and analytic across both reflected edges.
The actual edge zeros and positive sine bounds pass to the same limit.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function InnerProductSpace
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- An explicit compact-local value limit of the actual signed
D0-normalized densities has the claimed harmonic and sine properties.
The vanishing D0 and the actual convergence are genuine inputs. -/
theorem nativeCornerD0Normalized_limit_harmonic {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0))
    (v:E₂→ℝ)
    (hv:ContinuousOn v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))
        v atTop K):
    let U:=nativeCornerStrip (-(Real.pi/2)) Real.pi
    HarmonicOnNhd v U∧AnalyticOnNhd ℝ v U∧
      (∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)∧
      ∀L:ℝ,0≤L→∃c>0,∃C≥0,∀s∈Icc (-L) L,∀θ∈Icc 0 (Real.pi/2),
        c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
          v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ) :=by
  intro U
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  have hq(n:ℕ):ContDiff ℝ ∞ (q n):=nativeCornerD0NormalizedDensity_smooth _ _ _ _ _ _
  have hsrc:∀K:Set E₂,IsCompact K→K⊆U→
      Tendsto (fun n=>∫z in K,|Δ (q n) z|^(4:ℕ)) atTop (𝓝 0):=by
    intro K hK hKU
    obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:E₂)
    let L:=|R|+1
    have hL:0≤L:=by positivity
    let E:=cornerPackedRect (-L) L (-(Real.pi/2)) Real.pi
    have hKE:K⊆E:=by
      intro z hz
      have hN:‖z‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hR hz
      have h0:|z 0|≤L:=(microscopic_coordinate_abs_le z 0).trans
        (hN.trans (by dsimp [L];linarith [le_abs_self R]))
      have H:=hKU hz
      change -(Real.pi/2)<z 1∧z 1<Real.pi at H
      exact ⟨abs_le.mp h0,⟨H.1.le,H.2.le⟩⟩
    obtain ⟨hI,hM⟩:=nativeCornerD0NormalizedDensity_signed_source_tendsto_zero
      hΛ hr hry hrδ hδ hδπ hB hd hMmax (p:=4) (by norm_num) hL left north S T t ht hclass hD
    have hIn(n:ℕ):IntegrableOn (fun z=>|Δ (q n) z|^(4:ℕ)) E:=by
      simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hI n
    have hMn:Tendsto (fun n=>∫z in E,|Δ (q n) z|^(4:ℕ)) atTop (𝓝 0):=by
      simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hM
    refine squeeze_zero (g:=fun n=>∫z in E,|Δ (q n) z|^(4:ℕ))
      (fun _=>setIntegral_nonneg hK.measurableSet (fun _ _=>pow_nonneg (abs_nonneg _) _))
      (fun n=>setIntegral_mono_set (hIn n) (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hKE)) hMn
  have hh:HarmonicOnNhd v U:=harmonicOnNhd_of_compact_uniform_fourth_source_zero
    (nativeCornerStrip_open _ _) q v hq hv hlim hsrc
  have han:AnalyticOnNhd ℝ v U:=fun z hz=>plane_harmonicAt_analyticAt (hh z hz)
  have hat(z:E₂)(hz:z∈U):Tendsto (fun n=>q n z) atTop (𝓝 (v z)):=
    (hlim {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
  have hU(s θ:ℝ)(hθ:θ∈Icc 0 (Real.pi/2)):microscopicEuclidean (s,θ)∈U:=by
    change -(Real.pi/2)<θ∧θ<Real.pi
    exact ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,Real.pi_pos]⟩
  refine ⟨hh,han,?_,?_⟩
  · intro s
    have hz0:=hU s 0 ⟨le_rfl,by positivity⟩
    have hz1:=hU s (Real.pi/2) ⟨by positivity,le_rfl⟩
    have h0:=hat _ hz0
    have h1:=hat _ hz1
    have h0':Tendsto (fun n=>q n (microscopicEuclidean (s,0))) atTop (𝓝 0):=by
      have H:(fun n=>q n (microscopicEuclidean (s,0)))=fun _=>0:=
        funext fun n=>(nativeCornerD0NormalizedDensity_edges_zero (S n) (T n) left north r0 (t n) s).1
      rw [H];exact tendsto_const_nhds
    have h1':Tendsto (fun n=>q n (microscopicEuclidean (s,Real.pi/2))) atTop (𝓝 0):=by
      have H:(fun n=>q n (microscopicEuclidean (s,Real.pi/2)))=fun _=>0:=
        funext fun n=>(nativeCornerD0NormalizedDensity_edges_zero (S n) (T n) left north r0 (t n) s).2
      rw [H];exact tendsto_const_nhds
    exact ⟨tendsto_nhds_unique h0 h0',tendsto_nhds_unique h1 h1'⟩
  · intro L hL
    obtain ⟨tmin,_,c,hc,C,hC,H⟩:=nativeCornerD0NormalizedDensity_uniform
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north
    refine ⟨c,hc,C,hC,?_⟩
    intro s hs θ hθ
    have Hn:∀ᶠ n in atTop,
        c*Real.sin (2*θ)≤q n (microscopicEuclidean (s,θ))∧
          q n (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ):=by
      filter_upwards [ht.eventually_ge_atTop tmin,hclass] with n hn hcn
      have h:=((H (S n) (T n) (t n) hn hcn.1 hcn.2.1 hcn.2.2.1 hcn.2.2.2).2 s hs θ hθ)
      exact ⟨h.1,h.2.1⟩
    exact ⟨ge_of_tendsto (hat _ (hU s θ hθ)) (Hn.mono fun _ h=>h.1),
      le_of_tendsto (hat _ (hU s θ hθ)) (Hn.mono fun _ h=>h.2)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
