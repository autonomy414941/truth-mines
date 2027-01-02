/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHarmonicLimitInput
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHolderC1StripExhaustion
import Mathlib.Tactic

/-! # Continuity of the actual first sine moments under local C1 limits

The actual normalized first density moment is one. Uniform
convergence of the values and time derivatives on the compact
central angular interval transfers both of these ordinary
weighted integrals to the limiting functions.
-/
@[expose] public noncomputable section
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

/-- Uniform convergence is sufficient for the true compact angular
sine moment, with its native normalization. -/
theorem cornerSineMoment_tendsto_of_uniform (f:ℕ→ℝ→ℝ)(v:ℝ→ℝ)
    (hf:∀n,ContinuousOn (f n) (Icc 0 (Real.pi/2)))
    (hv:ContinuousOn v (Icc 0 (Real.pi/2)))
    (hlim:TendstoUniformlyOn f v atTop (Icc 0 (Real.pi/2))):
    Tendsto (fun n=>(4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,f n θ*Real.sin (2*θ)))
      atTop (𝓝 ((4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,v θ*Real.sin (2*θ)))):=by
  let ℓ:ℝ:=Real.pi/2
  have hℓ:0<ℓ:=by dsimp [ℓ];positivity
  have hℓ0:0≤ℓ:=hℓ.le
  have hs:Continuous (fun θ:ℝ=>Real.sin (2*θ)):=Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hi(n:ℕ):IntervalIntegrable (fun θ=>f n θ*Real.sin (2*θ)) volume 0 ℓ:=
    ((hf n).mul hs.continuousOn).intervalIntegrable_of_Icc hℓ0
  have hiv:IntervalIntegrable (fun θ=>v θ*Real.sin (2*θ)) volume 0 ℓ:=
    (hv.mul hs.continuousOn).intervalIntegrable_of_Icc hℓ0
  have H:Tendsto (fun n=>∫θ in (0:ℝ)..ℓ,f n θ*Real.sin (2*θ))
      atTop (𝓝 (∫θ in (0:ℝ)..ℓ,v θ*Real.sin (2*θ))) :=by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ:=ε/(ℓ+1)
    have hδ:0<δ:=div_pos hε (by positivity)
    have hδL:δ*ℓ<ε:=by
      have E:δ*(ℓ+1)=ε:=by dsimp [δ];field_simp
      linarith
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) δ hδ] with n hn
    rw [Real.dist_eq,←intervalIntegral.integral_sub (hi n) hiv]
    have hB:(∀x∈uIcc 0 ℓ,‖f n x*Real.sin (2*x)-v x*Real.sin (2*x)‖≤δ):=by
      intro x hx
      rw [uIcc_of_le hℓ0] at hx
      rw [←sub_mul,Real.norm_eq_abs,abs_mul]
      have Hx:|f n x-v x|≤δ:=by
        have hh:=hn x hx
        rw [Real.dist_eq,abs_sub_comm] at hh
        exact hh.le
      exact (mul_le_mul_of_nonneg_right Hx (abs_nonneg _)).trans
        (mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _))
    have Hb:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=ℓ) (C:=δ)
      (f:=fun x=>f n x*Real.sin (2*x)-v x*Real.sin (2*x)) (fun x hx=>hB x (uIoc_subset_uIcc hx))
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos hℓ] at Hb
    exact Hb.trans_lt hδL
  exact H.const_mul _

def nativeCornerCenterSlice:Set E₂:=
  microscopicEuclidean '' (({0}:Set ℝ) ×ˢ Icc 0 (Real.pi/2))

theorem nativeCornerCenterSlice_compact:IsCompact nativeCornerCenterSlice:=
  ((isCompact_singleton.prod isCompact_Icc).image microscopicEuclidean_smooth.continuous)

theorem nativeCornerCenterSlice_subset:
    nativeCornerCenterSlice⊆nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
  rintro _ ⟨⟨s,θ⟩,hp,rfl⟩
  change -(Real.pi/2)<θ∧θ<Real.pi
  exact ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩

theorem nativeCornerCenterSlice_mem {θ:ℝ}(hθ:θ∈Icc 0 (Real.pi/2)):
    microscopicEuclidean (0,θ)∈nativeCornerCenterSlice:=
  ⟨(0,θ),⟨mem_singleton 0,hθ⟩,rfl⟩

/-- Actual value and derivative moments of the D0-normalized family
pass to the true compact angular limits. The convergence remains an
explicit hypothesis; no compactness conclusion is smuggled in. -/
theorem nativeCornerD0Normalized_center_moments_limit
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (v:E₂→ℝ)(g:E₂→DiskJet1)
    (hv:ContinuousOn v nativeCornerCenterSlice)(hg:ContinuousOn g nativeCornerCenterSlice)
    (hval:TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))
      v atTop nativeCornerCenterSlice)
    (hgrad:TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
      g atTop nativeCornerCenterSlice):
    (4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,v (microscopicEuclidean (0,θ))*Real.sin (2*θ))=1 ∧
      Tendsto (fun n=>deriv (nativeCornerDensityMoment (S n) (T n) left north r0) (t n)/
        nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop
        (𝓝 ((4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,g (microscopicEuclidean (0,θ)) (stdBasis 0)*Real.sin (2*θ)))):=by
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  let x:=fun θ:ℝ=>microscopicEuclidean (0,θ)
  have hx:Continuous x:=microscopicEuclidean_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hxS:MapsTo x (Icc 0 (Real.pi/2)) nativeCornerCenterSlice:=fun _ h=>nativeCornerCenterSlice_mem h
  have hs(n:ℕ):ContDiff ℝ ∞ (q n):=nativeCornerD0NormalizedDensity_smooth _ _ _ _ _ _
  have hvU:ContinuousOn (v∘x) (Icc 0 (Real.pi/2)):=hv.comp hx.continuousOn hxS
  have hgU:ContinuousOn (fun θ=>g (x θ) (stdBasis 0)) (Icc 0 (Real.pi/2)):=
    ((ContinuousLinearMap.apply ℝ ℝ (stdBasis 0)).continuous.comp_continuousOn (hg.comp hx.continuousOn hxS))
  have hvlim:TendstoUniformlyOn (fun n θ=>q n (x θ)) (v∘x) atTop (Icc 0 (Real.pi/2)):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hval) ε hε] with n hn θ hθ
    exact hn (x θ) (hxS hθ)
  have hglim:TendstoUniformlyOn (fun n θ=>fderiv ℝ (q n) (x θ) (stdBasis 0))
      (fun θ=>g (x θ) (stdBasis 0)) atTop (Icc 0 (Real.pi/2)):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hgrad) ε hε] with n hn θ hθ
    have H:=hn (x θ) (hxS hθ)
    have HD:=ContinuousLinearMap.le_opNorm (g (x θ)-fderiv ℝ (q n) (x θ)) (stdBasis 0)
    rw [norm_stdBasis,mul_one,sub_apply] at HD
    rw [Real.dist_eq,←Real.norm_eq_abs]
    exact HD.trans_lt (by simpa only [dist_eq_norm] using H)
  have hvm:=cornerSineMoment_tendsto_of_uniform (fun n θ=>q n (x θ)) (v∘x)
    (fun n=>((hs n).continuous.comp hx).continuousOn) hvU hvlim
  obtain ⟨tmin,_,_,_,_,_,H⟩:=nativeCornerD0NormalizedDensity_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (L:=0) le_rfl left north
  have h1:∀ᶠ n in atTop,(4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,q n (x θ)*Real.sin (2*θ))=1:=by
    filter_upwards [ht.eventually_ge_atTop tmin,hclass] with n hn hc
    exact nativeCornerD0NormalizedDensity_center_moment _ _ _ _ _ _
      (H (S n) (T n) (t n) hn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).1
  refine ⟨tendsto_nhds_unique hvm (tendsto_const_nhds.congr' (h1.mono fun _ h=>h.symm)),?_⟩
  have hgm:=cornerSineMoment_tendsto_of_uniform (fun n θ=>fderiv ℝ (q n) (x θ) (stdBasis 0))
    (fun θ=>g (x θ) (stdBasis 0))
    (fun n=>((ContinuousLinearMap.apply ℝ ℝ (stdBasis 0)).continuous.comp
      (((hs n).fderiv_right (m:=∞) (by simp)).continuous.comp hx)).continuousOn) hgU hglim
  have hEq(n:ℕ):(4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,fderiv ℝ (q n) (x θ) (stdBasis 0)*Real.sin (2*θ))=
      deriv (nativeCornerDensityMoment (S n) (T n) left north r0) (t n)/
        nativeCornerDensityMoment (S n) (T n) left north r0 (t n):=
    nativeCornerD0NormalizedDensity_center_derivative_integral _ _ _ _ _ _
  exact hgm.congr' (Eventually.of_forall hEq)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
