/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowEinsteinLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPotentialDensityMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularCenteredMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerFiniteEnergyOrbitTransfer
import Mathlib.Tactic

/-! # All finite potential moments of the actual positive limit

Every shifted unit window has the same actual prelimit moment
bound: the scale is bounded by the uniform density-moment ceiling.
The potential is the exact exponential of the normalized conformal
field. Pointwise convergence on the interior and the null angular
boundary allow ordinary Fatou on each closed unit window.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The real potential on a positive-density limit has every finite
positive moment on the whole closed unit window, with a uniform
bound in the time centre. Only the true compact interior convergence
of the actual normalized conformal field is required. -/
theorem nativeCorner_positive_limit_potential_moments
    {Λ r0 δ B d Mmax Dstar k:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hDstar:0<Dstar)(hk:0<k)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (σ:E₂→ℝ)(hs:ContinuousOn σ (nativeCornerStrip 0 (Real.pi/2)))
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K):
    let Q:=fun z=>2*Λ*Dstar*Real.exp (2*σ z)
    (∃N≥0,∀s:ℝ,
      let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|Q z|^k) K∧(∫z in K,|Q z|^k)≤N)∧
    ∀a b:ℝ,IntegrableOn (fun z=>|Q z|^k) (cornerPackedRect a b 0 (Real.pi/2)):=by
  intro Q
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let D:=fun n u=>nativeCornerDensityMoment (S n) (T n) left north r0 u
  let Qn:=fun n=>cornerNormalizedPull 1 (t n) (logCornerQ (S n) left north r0)
  let W:=fun x:ℝ=>|x|^k
  have hW:Continuous W:=continuous_iff_continuousAt.mpr fun x=>
    (Real.continuousAt_rpow_const _ _ (Or.inr hk.le)).comp continuous_abs.continuousAt
  have hQc:ContinuousOn Q U:=continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hs))
  have hDpos:∀ᶠ n in atTop,0<D n (t n):=(tendsto_order.1 hD).1 0 hDstar
  have point(z:E₂)(hz:z∈U):Tendsto (fun n=>W (Qn n z)) atTop (𝓝 (W (Q z))):=by
    have hs₀:Tendsto (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n) z)
        atTop (𝓝 (σ z)):=
      (hlim {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (show z∈({z}:Set E₂) by simp)
    have hs₁:Tendsto (fun n=>2*nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n) z)
        atTop (𝓝 (2*σ z)):=tendsto_const_nhds.mul hs₀
    have he:=Real.continuous_exp.continuousAt.tendsto.comp hs₁
    have hQ₀:Tendsto (fun n=>2*Λ*D n (t n)*Real.exp (2*nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n) z))
        atTop (𝓝 (Q z)):=(tendsto_const_nhds.mul hD).mul he
    have hEq:∀ᶠ n in atTop,Qn n z=2*Λ*D n (t n)*Real.exp (2*nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n) z):=by
      filter_upwards [hclass,hDpos] with n hc hDn
      change logCornerQ (S n) left north r0 (cornerShiftEquiv (t n) z)/1=_
      rw [div_one,nativeCornerD0Normalized_potential_eq (S n) (T n) left north r0 (t n) hDn z,hc.1]
    exact hW.continuousAt.tendsto.comp (hQ₀.congr' (hEq.mono fun _ hn=>hn.symm))
  obtain ⟨t₀,_,N,hN,HN⟩:=nativeCorner_fullwindow_potential_moment_le_densityMoment
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hk left north
  obtain ⟨t₁,_,c,hc,_,_,M,hM,HM⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let C:=N*M^k
  have hC:0≤C:=by dsimp [C];positivity
  have hunit(s:ℝ):let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>W (Q z)) K∧(∫z in K,W (Q z))≤C:=by
    intro K
    let K₀:=cornerPackedRect (-1/2) (1/2) 0 (Real.pi/2)
    have hK:MeasurableSet K:=(cornerPackedRect_compact _ _ _ _).measurableSet
    have hμ:(volume:Measure E₂).restrict K=volume.restrict (K∩U):=by
      apply Measure.restrict_congr_set
      filter_upwards [ae_corner_angle_ne 0,ae_corner_angle_ne (Real.pi/2)] with z h0 h1
      apply propext
      constructor
      · intro hz
        exact ⟨hz,lt_of_le_of_ne hz.2.1 h0.symm,lt_of_le_of_ne hz.2.2 h1⟩
      · exact fun hz=>hz.1
    have hKU:MeasurableSet (K∩U):=hK.inter (nativeCornerStrip_open _ _).measurableSet
    have hgm:AEStronglyMeasurable (fun z=>W (Q z)) (volume.restrict K):=by
      rw [hμ]
      exact ((hW.comp_continuousOn hQc).mono inter_subset_right).aestronglyMeasurable hKU
    have haev:∀ᵐ z∂volume.restrict K,z∈U:=by
      rw [hμ]
      exact (ae_restrict_mem hKU).mono fun _ hz=>hz.2
    have hconv:∀ᵐ z∂volume.restrict K,Tendsto (fun n=>W (Qn n z)) atTop (𝓝 (W (Q z))):=
      haev.mono fun z hz=>point z hz
    have hI:∀ᶠ n in atTop,IntegrableOn (fun z=>W (Qn n z)) K∧
        (∫z in K,W (Qn n z))≤C:=by
      filter_upwards [hclass,ht.eventually_ge_atTop (t₀-s-1/2),ht.eventually_ge_atTop (t₁-s-1/2)] with n hn hn0 hn1
      let u:=t n+s+1/2
      let f:=fun y:OrbitPlane=>|logCornerQ (S n) left north r0 y|^k
      have hu₀:t₀≤u:=by dsimp [u];linarith
      have hu₁:t₁≤u:=by dsimp [u];linarith
      have HF:=HN (S n) (T n) u hu₀ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
      have HD:=HM (S n) (T n) u hu₁ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
      have hd₀:0<D n u:=(mul_pos hc (Real.exp_pos _)).trans_le HD.1
      have hdu:D n u≤M:=HD.2.2
      have H0:=potentialMoment_window_transport f u (-1/2) (1/2)
      have Hs:=potentialMoment_window_transport f (t n) s (s+1)
      have E0:u+(-1/2)=t n+s:=by dsimp [u];ring
      have E1:u+(1/2)=t n+(s+1):=by dsimp [u];ring
      rw [E0,E1] at H0
      have hF0:IntegrableOn (fun z=>f (cornerShiftEquiv u z)) K₀:=by
        simpa [f,cornerNormalizedPull,K₀] using HF.1
      have hB0:(∫z in K₀,f (cornerShiftEquiv u z))≤N*(D n u)^k:=by
        simpa [f,cornerNormalizedPull,D,K₀] using HF.2
      have hB1:(∫z in K₀,f (cornerShiftEquiv u z))≤C:=hB0.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₀.le hdu hk.le) hN)
      have Hf:IntegrableOn (fun z=>f (cornerShiftEquiv (t n) z)) K:=Hs.1.mpr (H0.1.mp hF0)
      have Hb:(∫z in K,f (cornerShiftEquiv (t n) z))≤C:=by
        rw [Hs.2,←H0.2]
        exact hB1
      exact ⟨by simpa [W,Qn,f,cornerNormalizedPull] using Hf,
        by simpa [W,Qn,f,cornerNormalizedPull] using Hb⟩
    exact centered_fatou_bound (μ:=volume.restrict K) hC
      (fun n z=>Real.rpow_nonneg (abs_nonneg _) _) (fun z=>Real.rpow_nonneg (abs_nonneg _) _)
      hgm hI hconv
  refine ⟨⟨C,hC,hunit⟩,?_⟩
  intro a b
  let f:OrbitPlane→ℝ:=fun z=>W (Q (microscopicEuclidean z))
  have H(s:ℝ):IntegrableOn f (rect s (s+1) (Real.pi/2)):=by
    have E:microscopicEuclidean ⁻¹' cornerPackedRect s (s+1) 0 (Real.pi/2)=rect s (s+1) (Real.pi/2):=by ext p;rfl
    rw [←E]
    exact (microscopicEuclidean_integrableOn (fun z=>W (Q z)) _).1 (hunit s).1
  have E:microscopicEuclidean ⁻¹' cornerPackedRect a b 0 (Real.pi/2)=rect a b (Real.pi/2):=by ext p;rfl
  rw [microscopicEuclidean_integrableOn,E]
  exact orbitRect_integrable_of_unit f H a b

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
