/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0MomentLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0HarmonicLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicCornerClassification
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityMoment
import Mathlib.Tactic

/-! # Actual conditional mixed harmonic density limit

The genuine D0-normalized density has unit first sine moment.
A compact-local C1 limit with vanishing D0 and a derivative ratio
bounded by one must have both first-mode terms strictly positive.
The actual convergence and derivative regime are explicit hypotheses.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerSineMoment_const_mul (c:ℝ):
    (4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,(c*Real.sin (2*θ))*Real.sin (2*θ))=c:=by
  have E:(fun θ:ℝ=>(c*Real.sin (2*θ))*Real.sin (2*θ))=
      fun θ=>c*Real.sin (2*θ)^2:=by funext θ;ring
  rw [E,intervalIntegral.integral_const_mul,corner_sine_square_integral]
  field_simp

/-- The true time derivative of a smooth local limit is determined
by a two-mode expression on the entire principal strip. -/
theorem cornerMixedMode_center_time_derivative {v:E₂→ℝ}{g:E₂→DiskJet1}{A B:ℝ}
    (hder:∀z∈nativeCornerStrip (-(Real.pi/2)) Real.pi,HasFDerivAt v (g z) z)
    (he:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      v (microscopicEuclidean (s,θ))=(A*Real.exp (2*s)+B*Real.exp (-2*s))*Real.sin (2*θ))
    {θ:ℝ}(hθ:θ∈Icc 0 (Real.pi/2)):
    g (microscopicEuclidean (0,θ)) (stdBasis 0)=2*(A-B)*Real.sin (2*θ):=by
  let x:=microscopicEuclidean (0,θ)
  have hx:x∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=nativeCornerCenterSlice_subset
    (nativeCornerCenterSlice_mem hθ)
  have hp:HasDerivAt (fun s:ℝ=>(s,θ)) ((1:ℝ),0) 0:=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 θ)
  have hZ:microscopicEuclideanCLM ((1:ℝ),0)=stdBasis 0:=by
    ext i;fin_cases i <;> simp [microscopicEuclideanCLM,stdBasis]
  have hX:HasDerivAt (fun s:ℝ=>microscopicEuclidean (s,θ)) (stdBasis 0) 0:=by
    simpa only [hZ,Function.comp_def,microscopicEuclideanCLM_apply] using
      (microscopicEuclideanCLM.hasFDerivAt.comp_hasDerivAt 0 hp)
  have D:HasDerivAt (fun s:ℝ=>v (microscopicEuclidean (s,θ))) (g x (stdBasis 0)) 0:=
    (hder x hx).comp_hasDerivAt 0 hX
  have E:(fun s:ℝ=>v (microscopicEuclidean (s,θ)))=
      fun s=>(A*Real.exp (2*s)+B*Real.exp (-2*s))*Real.sin (2*θ):=funext fun s=>he s θ hθ
  rw [E] at D
  have D₁:=(((hasDerivAt_id (0:ℝ)).const_mul 2).exp.const_mul A).add
    (((hasDerivAt_id (0:ℝ)).const_mul (-2)).exp.const_mul B)
  have D₂:HasDerivAt (fun s:ℝ=>(A*Real.exp (2*s)+B*Real.exp (-2*s))*Real.sin (2*θ))
      (2*(A-B)*Real.sin (2*θ)) 0:=by
    convert D₁.mul_const (Real.sin (2*θ)) using 1
    all_goals simp [id] <;> ring <;> simp
  exact D.unique D₂

/-- A vanishing-density compact-local C1 limit in the turning regime
is genuinely mixed. The two coefficients are each at least one quarter.
No compactness or turning-sequence existence is asserted here. -/
theorem nativeCornerD0Normalized_limit_mixed_harmonic
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0))
    (hturn:∀ᶠ n in atTop,|deriv (nativeCornerDensityMoment (S n) (T n) left north r0) (t n)|≤
      nativeCornerDensityMoment (S n) (T n) left north r0 (t n))
    (v:E₂→ℝ)(g:E₂→DiskJet1)
    (hv:ContinuousOn v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hg:ContinuousOn g (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hder:∀z∈nativeCornerStrip (-(Real.pi/2)) Real.pi,HasFDerivAt v (g z) z)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))
        v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ
        (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) g atTop K):
    ∃A≥(1/4:ℝ),∃B₀≥(1/4:ℝ),A+B₀=1∧
      (∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
        v (microscopicEuclidean (s,θ))=(A*Real.exp (2*s)+B₀*Real.exp (-2*s))*Real.sin (2*θ))∧
      Tendsto (fun n=>deriv (nativeCornerDensityMoment (S n) (T n) left north r0) (t n)/
        nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 (2*(A-B₀))):=by
  obtain ⟨hharm,_,hzero,hcompar⟩:=nativeCornerD0Normalized_limit_harmonic
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hclass hD v hv
      (fun K hK hKU=>(hlim K hK hKU).1)
  let R:=nativeCornerHarmonicCutoff v
  have hs:ContDiff ℝ ∞ R:=nativeCornerHarmonicCutoff_smooth hharm
  have h0:∀s,R (s,0)=0:=by
    intro s
    rw [show R (s,0)=v (microscopicEuclidean (s,0)) from nativeCornerHarmonicCutoff_eq v _ ⟨le_rfl,by positivity⟩]
    exact (hzero s).1
  have hL:∀s,R (s,Real.pi/2)=0:=by
    intro s
    rw [show R (s,Real.pi/2)=v (microscopicEuclidean (s,Real.pi/2)) from
      nativeCornerHarmonicCutoff_eq v _ ⟨by positivity,le_rfl⟩]
    exact (hzero s).2
  have hpos:∀s θ:ℝ,θ∈Ioo 0 (Real.pi/2)→0<R (s,θ):=by
    intro s θ hθ
    obtain ⟨c,hc,C,hC,H⟩:=hcompar |s| (abs_nonneg s)
    have Hc:0<c*Real.sin (2*θ):=mul_pos hc (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
    rw [show R (s,θ)=v (microscopicEuclidean (s,θ)) from nativeCornerHarmonicCutoff_eq v _ (Ioo_subset_Icc_self hθ)]
    exact Hc.trans_le (H s (abs_le.mp (le_rfl:|s|≤|s|)) θ (Ioo_subset_Icc_self hθ)).1
  obtain ⟨A,hA,B₀,hB₀,_,HE⟩:=positive_harmonic_corner_classification hs h0 hL hpos
    (fun s θ hθ=>nativeCornerHarmonicCutoff_laplacian_zero hharm (p:=(s,θ)) hθ)
  have he:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      v (microscopicEuclidean (s,θ))=(A*Real.exp (2*s)+B₀*Real.exp (-2*s))*Real.sin (2*θ):=by
    intro s θ hθ
    rw [←nativeCornerHarmonicCutoff_eq v (s,θ) hθ]
    exact HE _ _ hθ
  have H:=hlim nativeCornerCenterSlice nativeCornerCenterSlice_compact nativeCornerCenterSlice_subset
  obtain ⟨Hval,Hder⟩:=nativeCornerD0Normalized_center_moments_limit
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hclass v g
    (hv.mono nativeCornerCenterSlice_subset) (hg.mono nativeCornerCenterSlice_subset) H.1 H.2
  have Hcenter:(∫θ in (0:ℝ)..Real.pi/2,v (microscopicEuclidean (0,θ))*Real.sin (2*θ))=
      ∫θ in (0:ℝ)..Real.pi/2,((A+B₀)*Real.sin (2*θ))*Real.sin (2*θ):=by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by positivity:0≤Real.pi/2)] at hθ
    change v (microscopicEuclidean (0,θ))*Real.sin (2*θ)=((A+B₀)*Real.sin (2*θ))*Real.sin (2*θ)
    rw [he 0 θ hθ]
    simp
  rw [Hcenter,cornerSineMoment_const_mul] at Hval
  have HDcenter:(∫θ in (0:ℝ)..Real.pi/2,g (microscopicEuclidean (0,θ)) (stdBasis 0)*Real.sin (2*θ))=
      ∫θ in (0:ℝ)..Real.pi/2,((2*(A-B₀))*Real.sin (2*θ))*Real.sin (2*θ):=by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by positivity:0≤Real.pi/2)] at hθ
    change g (microscopicEuclidean (0,θ)) (stdBasis 0)*Real.sin (2*θ)=((2*(A-B₀))*Real.sin (2*θ))*Real.sin (2*θ)
    rw [cornerMixedMode_center_time_derivative hder he hθ]
  rw [HDcenter,cornerSineMoment_const_mul] at Hder
  obtain ⟨tmin,_,_,_,_,_,Hpos⟩:=nativeCornerD0NormalizedDensity_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (L:=0) le_rfl left north
  have hratiob:∀ᶠ n in atTop,|deriv (nativeCornerDensityMoment (S n) (T n) left north r0) (t n)/
      nativeCornerDensityMoment (S n) (T n) left north r0 (t n)|≤1:=by
    filter_upwards [ht.eventually_ge_atTop tmin,hclass,hturn] with n hn hc htn
    have hp:0<nativeCornerDensityMoment (S n) (T n) left north r0 (t n):=
      (Hpos (S n) (T n) (t n) hn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).1
    rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr htn
  have hbound:|2*(A-B₀)|≤1:=le_of_tendsto (continuous_abs.continuousAt.tendsto.comp Hder) hratiob
  have hdiff:=abs_le.mp hbound
  exact ⟨A,by linarith [hdiff.1,hdiff.2],B₀,by linarith [hdiff.1,hdiff.2],Hval,he,Hder⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
