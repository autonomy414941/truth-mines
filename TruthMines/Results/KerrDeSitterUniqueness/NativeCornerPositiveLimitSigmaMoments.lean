/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitUniformMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularCenteredMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import Mathlib.Tactic

/-! # Uniform uncentered conformal three-halves moments in a positive limit

The common reference-to-D0 gauge bound converts the original
matched half-window value moments to genuine uncentered moments.
The time translation is the actual measure-preserving affine map,
and the added gauge constant changes no derivative. Fatou on each
half window uses only compact interior convergence and null angular
edges; the two half windows cover the full ordinary closed unit
window. No regularity of the limiting boundary fields is inferred. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function Metric
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem sigma_prelimit_moments_of_gauge
    {Λ r0 δ B d Mmax G:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hG:0≤G)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→ |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hgauge:∀a:ℝ,∀ᶠ n in atTop,
      |nativeCornerRetainedReference (S n) (T n) left north r0 (t n+a)-
        Real.log (nativeCornerDensityMoment (S n) (T n) left north r0 (t n))|≤G):
    ∃C≥0,∀(s:ℝ)(upper:Bool),
      let K:=cornerRegularHalfWindow s upper
      let f:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
      ∀ᶠ n in atTop,
        IntegrableOn (fun z=>|f n z|^(3/2:ℝ)) K∧(∫z in K,|f n z|^(3/2:ℝ))≤C∧
        IntegrableOn (fun z=>‖fderiv ℝ (f n) z‖^(3/2:ℝ)) K∧(∫z in K,‖fderiv ℝ (f n) z‖^(3/2:ℝ))≤C:=by
  obtain ⟨tA,_,N,hN,HA⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  let K0:=fun upper=>cornerPackedRect (-1) 1 (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)
  let V:=max (volume.real (K0 false)) (volume.real (K0 true))
  have hV:0≤V:=measureReal_nonneg.trans (le_max_left _ _)
  have hVK(upper:Bool):(volume:Measure E₂).real (K0 upper)≤V:=by
    cases upper
    · exact le_max_left _ _
    · exact le_max_right _ _
  let J:=(2:ℝ)^(3/2:ℝ)
  let Cval:=J*(N+V*(G/2)^(3/2:ℝ))
  let C:=Cval+N
  have hCval:0≤Cval:=by unfold Cval J;positivity
  refine ⟨C,add_nonneg hCval hN,?_⟩
  intro s upper K f
  let a:=s+1/2
  let Φ:=horizonAffineEquiv a 0 false
  have hΦ(z:E₂):Φ z=microscopicEuclidean (a,0)+z:=cornerInterior_time_translate a z
  have hpre:Φ ⁻¹' K⊆K0 upper:=by
    intro z hz
    change (Φ z) 0∈Icc s (s+1)∧(Φ z) 1∈Icc (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4) at hz
    rw [hΦ,PiLp.add_apply,PiLp.add_apply] at hz
    change a+z 0∈Icc s (s+1)∧0+z 1∈Icc (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4) at hz
    change z 0∈Icc (-1) 1∧z 1∈Icc (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)
    refine ⟨⟨by dsimp [a] at hz;linarith [hz.1.1],by dsimp [a] at hz;linarith [hz.1.2]⟩,?_⟩
    cases upper <;> simp [cornerAnchorLower,cornerAnchorWidth] at hz ⊢ <;> constructor <;> linarith [hz.2.1,hz.2.2,Real.pi_pos]
  filter_upwards [ht.eventually_ge_atTop (tA-a),hclass,hgauge a] with n hn hcl hgn
  let τ:=t n+a
  have hτ:tA≤τ:=by dsimp [τ];linarith
  let m:=nativeCornerRetainedReference (S n) (T n) left north r0 τ
  let D:=nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
  let raw:=cornerNormalizedPull 1 τ (logCornerSigma (S n) left north r0)
  let g:=fun z:E₂=>raw z-m/2
  let k:=(m-Real.log D)/2
  have hk:|k|≤G/2:=by
    unfold k
    rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
    exact div_le_div_of_nonneg_right hgn (by norm_num)
  have HN:=HA (S n) (T n) left north upper τ hτ hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2
  have hgi:IntegrableOn (fun z=>|g z|^(3/2:ℝ)) (K0 upper):=HN.2.2.2.2.1.1
  have hgm:(∫z in K0 upper,|g z|^(3/2:ℝ))≤N:=HN.2.2.2.2.1.2
  have hdi:IntegrableOn (fun z=>‖planarGradient raw z‖^(3/2:ℝ)) (K0 upper):=HN.2.2.2.2.2.1.1
  have hdm:(∫z in K0 upper,‖planarGradient raw z‖^(3/2:ℝ))≤N:=HN.2.2.2.2.2.1.2
  have hgS:ContDiff ℝ ∞ g:=by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (cornerNormalizedPull_smoothAt 1 τ (logCornerSigma_smooth_reflected (S n) left north hr).contDiffAt).sub contDiffAt_const
  have hKc:IsCompact (K0 upper):=cornerPackedRect_compact _ _ _ _
  have hW:Continuous (fun x:ℝ=>|x|^(3/2:ℝ)):=continuous_abs.rpow_const (fun _=>Or.inr (by norm_num))
  have hsi:IntegrableOn (fun z=>|g z+k|^(3/2:ℝ)) (K0 upper):=
    (hW.comp (hgS.continuous.add continuous_const)).continuousOn.integrableOn_compact hKc
  have hconst:IntegrableOn (fun _:E₂=>(G/2)^(3/2:ℝ)) (K0 upper):=integrableOn_const hKc.measure_lt_top.ne
  have hsm:(∫z in K0 upper,|g z+k|^(3/2:ℝ))≤Cval:=by
    have hpt(z:E₂):|g z+k|^(3/2:ℝ)≤J*(|g z|^(3/2:ℝ)+(G/2)^(3/2:ℝ)):=by
      have J₀:=Real.rpow_le_rpow (abs_nonneg (g z+k))
        ((abs_add_le (g z) k).trans (add_le_add (le_refl _) hk)) (by norm_num:0≤(3/2:ℝ))
      exact J₀.trans (NativeStrip.pow_add_bound (abs_nonneg (g z)) (by positivity:0≤G/2))
    have H:=setIntegral_mono_on hsi ((hgi.add hconst).const_mul J) hKc.measurableSet (fun z _=>hpt z)
    change (∫z in K0 upper,|g z+k|^(3/2:ℝ))≤∫z in K0 upper,J*(|g z|^(3/2:ℝ)+(G/2)^(3/2:ℝ)) at H
    rw [integral_const_mul,integral_add hgi hconst,setIntegral_const,smul_eq_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add hgm
      (mul_le_mul_of_nonneg_right (hVK upper) (by positivity))) (by unfold J;positivity))
  have heq:∀z:E₂,f n (Φ z)=g z+k:=by
    intro z
    have HH:=horizonAffine_coords a 0 false z
    simp only [Bool.false_eq_true,ite_false,zero_add] at HH
    have H0:cornerShiftEquiv (t n) (Φ z)=cornerShiftEquiv τ z:=by
      rw [cornerShiftEquiv_apply,cornerShiftEquiv_apply]
      change (t n+horizonAffine a 0 false z 0,horizonAffine a 0 false z 1)=_
      rw [HH.1,HH.2];dsimp [τ];congr 1;ring
    dsimp [f,g,k,raw,nativeCornerD0NormalizedSigma,cornerNormalizedPull,D]
    rw [H0]
    ring
  have hd_eq(z:E₂):fderiv ℝ (f n) (Φ z)=fderiv ℝ g z:=by
    have E:(fun z=>f n (Φ z))=(fun z=>g z+k):=funext heq
    have F:(fun z=>f n (Φ z))=fun z=>f n (z+microscopicEuclidean (a,0)):=by
      funext z;rw [hΦ,add_comm]
    have H:=congrArg (fun u:E₂→ℝ=>fderiv ℝ u z) E
    rw [F,fderiv_comp_add_right,fderiv_add_const] at H
    rw [hΦ,add_comm];exact H
  have hval(z:E₂):|f n (Φ z)|^(3/2:ℝ)=|g z+k|^(3/2:ℝ):=by rw [heq]
  have hfd(z:E₂):‖fderiv ℝ (f n) (Φ z)‖^(3/2:ℝ)=‖planarGradient raw z‖^(3/2:ℝ):=by
    rw [hd_eq,planarGradient_norm_fderiv]
    unfold g
    rw [fderiv_sub_const]
  have hC:MeasurePreserving Φ volume volume:=horizonAffine_preserving _ _ _
  have hValI:IntegrableOn (fun z=>|f n z|^(3/2:ℝ)) K:=by
    apply (hC.integrableOn_comp_preimage Φ.measurableEmbedding).mp
    have E:((fun z=>|f n z|^(3/2:ℝ))∘Φ)=(fun z=>|g z+k|^(3/2:ℝ)):=funext hval
    rw [E];exact hsi.mono_set hpre
  have hDerI:IntegrableOn (fun z=>‖fderiv ℝ (f n) z‖^(3/2:ℝ)) K:=by
    apply (hC.integrableOn_comp_preimage Φ.measurableEmbedding).mp
    have E:((fun z=>‖fderiv ℝ (f n) z‖^(3/2:ℝ))∘Φ)=(fun z=>‖planarGradient raw z‖^(3/2:ℝ)):=funext hfd
    rw [E];exact hdi.mono_set hpre
  refine ⟨hValI,?_,hDerI,?_⟩
  · have H:=hC.setIntegral_preimage_emb Φ.measurableEmbedding (fun z=>|f n z|^(3/2:ℝ)) K
    rw [←H]
    simp only [hval]
    exact ((setIntegral_mono_set hsi (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _) hpre.eventuallySubset).trans hsm).trans (le_add_of_nonneg_right hN)
  · have H:=hC.setIntegral_preimage_emb Φ.measurableEmbedding (fun z=>‖fderiv ℝ (f n) z‖^(3/2:ℝ)) K
    rw [←H]
    simp only [hfd]
    exact ((setIntegral_mono_set hdi (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _) hpre.eventuallySubset).trans hdm).trans (le_add_of_nonneg_left hCval)

private theorem sigma_limit_moments_of_gauge
    {Λ r0 δ B d Mmax G:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hG:0≤G)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→ |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hgauge:∀a:ℝ,∀ᶠ n in atTop,
      |nativeCornerRetainedReference (S n) (T n) left north r0 (t n+a)-
        Real.log (nativeCornerDensityMoment (S n) (T n) left north r0 (t n))|≤G)
    (σ:E₂→ℝ)(hs:ContDiffOn ℝ 1 σ (nativeCornerStrip 0 (Real.pi/2)))
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n))) (fderiv ℝ σ) atTop K):
    ∃N≥0,∀s:ℝ,
      let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|σ z|^(3/2:ℝ)) K∧(∫z in K,|σ z|^(3/2:ℝ))≤N∧
      IntegrableOn (fun z=>‖planarGradient σ z‖^(3/2:ℝ)) K∧(∫z in K,‖planarGradient σ z‖^(3/2:ℝ))≤N:=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let f:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hW:Continuous (fun x:ℝ=>|x|^(3/2:ℝ)):=continuous_abs.rpow_const (fun _=>Or.inr (by norm_num))
  have hPow:Continuous (fun x:ℝ=>x^(3/2:ℝ)):=continuous_id.rpow_const (fun _=>Or.inr (by norm_num))
  obtain ⟨C,hC,HC⟩:=sigma_prelimit_moments_of_gauge
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hG left north S T t ht hclass hgauge
  have half(s:ℝ)(upper:Bool):
      let K:=cornerRegularHalfWindow s upper
      IntegrableOn (fun z=>|σ z|^(3/2:ℝ)) K∧(∫z in K,|σ z|^(3/2:ℝ))≤C∧
      IntegrableOn (fun z=>‖planarGradient σ z‖^(3/2:ℝ)) K∧(∫z in K,‖planarGradient σ z‖^(3/2:ℝ))≤C:=by
    intro K
    have hK:MeasurableSet K:=(cornerPackedRect_compact _ _ _ _).measurableSet
    have hμ:(volume:Measure E₂).restrict K=volume.restrict (K∩U):=cornerHalfWindow_restrict_interior s upper
    have hKU:MeasurableSet (K∩U):=hK.inter hU.measurableSet
    have hvmeas:AEStronglyMeasurable (fun z=>|σ z|^(3/2:ℝ)) (volume.restrict K):=by
      rw [hμ]
      exact ((hW.comp_continuousOn hs.continuousOn).mono inter_subset_right).aestronglyMeasurable hKU
    have hdmeas:AEStronglyMeasurable (fun z=>‖fderiv ℝ σ z‖^(3/2:ℝ)) (volume.restrict K):=by
      rw [hμ]
      exact ((hPow.comp_continuousOn (hs.continuousOn_fderiv_of_isOpen hU le_rfl).norm).mono inter_subset_right).aestronglyMeasurable hKU
    have hae:∀ᵐ z∂volume.restrict K,z∈U:=by
      rw [hμ]
      exact (ae_restrict_mem hKU).mono fun z hz=>hz.2
    have hvconv:∀ᵐ z∂volume.restrict K,Tendsto (fun n=>|f n z|^(3/2:ℝ)) atTop (𝓝 (|σ z|^(3/2:ℝ))):=by
      filter_upwards [hae] with z hz
      have J:=hlim {z} isCompact_singleton (singleton_subset_iff.mpr hz)
      exact hW.continuousAt.tendsto.comp (J.1.tendsto_at (by simp))
    have hdconv:∀ᵐ z∂volume.restrict K,Tendsto (fun n=>‖fderiv ℝ (f n) z‖^(3/2:ℝ)) atTop
        (𝓝 (‖fderiv ℝ σ z‖^(3/2:ℝ))):=by
      filter_upwards [hae] with z hz
      have J:=hlim {z} isCompact_singleton (singleton_subset_iff.mpr hz)
      exact hPow.continuousAt.tendsto.comp ((J.2.tendsto_at (by simp)).norm)
    have hH:=HC s upper
    have hvbound:=centered_fatou_bound (μ:=volume.restrict K) hC
      (fun n z=>Real.rpow_nonneg (abs_nonneg (f n z)) _) (fun z=>Real.rpow_nonneg (abs_nonneg (σ z)) _)
      hvmeas (hH.mono fun n hn=>⟨hn.1,hn.2.1⟩) hvconv
    have hdbound:=centered_fatou_bound (μ:=volume.restrict K) hC
      (fun n z=>Real.rpow_nonneg (norm_nonneg (fderiv ℝ (f n) z)) _) (fun z=>Real.rpow_nonneg (norm_nonneg (fderiv ℝ σ z)) _)
      hdmeas (hH.mono fun n hn=>⟨hn.2.2.1,hn.2.2.2⟩) hdconv
    refine ⟨hvbound.1,hvbound.2,?_,?_⟩
    · change Integrable (fun z=>‖planarGradient σ z‖^(3/2:ℝ)) (volume.restrict K)
      simpa only [planarGradient_norm_fderiv] using hdbound.1
    · simpa only [planarGradient_norm_fderiv] using hdbound.2
  refine ⟨2*C,by positivity,?_⟩
  intro s K
  let L:=cornerRegularHalfWindow s false
  let R:=cornerRegularHalfWindow s true
  have hK:K=L∪R:=by
    ext z
    change (z 0∈Icc s (s+1)∧z 1∈Icc 0 (Real.pi/2)) ↔
      (z 0∈Icc s (s+1)∧z 1∈Icc 0 (Real.pi/4))∨(z 0∈Icc s (s+1)∧z 1∈Icc (Real.pi/4) (Real.pi/2))
    constructor
    · intro hz
      by_cases h:z 1≤Real.pi/4
      · exact Or.inl ⟨hz.1,hz.2.1,h⟩
      · exact Or.inr ⟨hz.1,(not_le.mp h).le,hz.2.2⟩
    · rintro (hz|hz)
      · exact ⟨hz.1,hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩
      · exact ⟨hz.1,by linarith [hz.2.1,Real.pi_pos],hz.2.2⟩
  obtain ⟨hLi,hLv,hLgi,hLgm⟩:=half s false
  obtain ⟨hRi,hRv,hRgi,hRgm⟩:=half s true
  have hLm:MeasurableSet L:=(cornerPackedRect_compact _ _ _ _).measurableSet
  have hRm:MeasurableSet R:=(cornerPackedRect_compact _ _ _ _).measurableSet
  obtain ⟨hvi,hvb⟩:=nonneg_integral_union_bound hLm hRm hLi hRi (fun z=>Real.rpow_nonneg (abs_nonneg (σ z)) _)
  obtain ⟨hgi,hgb⟩:=nonneg_integral_union_bound hLm hRm hLgi hRgi (fun z=>Real.rpow_nonneg (norm_nonneg (planarGradient σ z)) _)
  rw [hK]
  exact ⟨hvi,hvb.trans (by linarith),hgi,hgb.trans (by linarith)⟩

/-- The actual positive-window C¹ conformal limit has uniform
uncentered W^{1,3/2} moments on all full closed unit windows. -/
theorem nativeCornerD0Normalized_positive_limit_sigma_moments
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→ |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (σ:E₂→ℝ)(hs:ContDiffOn ℝ 1 σ (nativeCornerStrip 0 (Real.pi/2)))
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n))) (fderiv ℝ σ) atTop K):
    ∃N≥0,∀s:ℝ,
      let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|σ z|^(3/2:ℝ)) K∧(∫z in K,|σ z|^(3/2:ℝ))≤N∧
      IntegrableOn (fun z=>‖planarGradient σ z‖^(3/2:ℝ)) K∧(∫z in K,‖planarGradient σ z‖^(3/2:ℝ))≤N:=by
  obtain ⟨G,hG,HG⟩:=nativeCorner_positive_window_reference_gauge_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin
  exact sigma_limit_moments_of_gauge hΛ hr hry hrδ hδ hδπ hB hd hMmax hG
    left north S T t ht hclass HG σ hs hlim

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
