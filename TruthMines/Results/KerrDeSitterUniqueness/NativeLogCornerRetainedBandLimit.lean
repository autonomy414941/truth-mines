/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedBand

/-! # Actual fixed-band moments imply the conditional trace limit

From explicit ordinary moments of the actual source and gradient
on a fixed translated thick band, the already proved discard theorem
supplies the actual vanishing bad-set length. The retained-disc
comparison then gives the genuine measure limit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem retainedBand_thinWidth_tendsto (M : ℕ→ℝ) (hM1 : ∀n,1≤M n)
    (hM : Tendsto M atTop atTop) :
    Tendsto (fun n=>edgeThinWidth (M n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n=>inv_nonneg.mpr (pow_nonneg (by linarith [hM1 n]) 6))
    (fun n=>?_ ) (tendsto_inv_atTop_zero.comp hM)
  have hMp : 0<M n := by linarith [hM1 n]
  have hp : M n≤(M n)^6 := by simpa using pow_le_pow_right₀ (hM1 n) (by norm_num : 1≤6)
  simpa [edgeThinWidth,one_div] using one_div_le_one_div_of_le hMp hp

private theorem retainedBand_discard_ennreal_tendsto {a b ε A B : ℝ}
    (hab : a≤b) (hε : 0<ε) (hA : 0≤A) (hB : 0≤B)
    (M : ℕ→ℝ) (hM : Tendsto M atTop atTop) (f g : ℕ→E₂→ℝ)
    (hinputs : ∀ᶠ n in atTop,
      Measurable (f n) ∧ Measurable (g n) ∧ (∀z,0≤f n z) ∧ (∀z,0≤g n z) ∧
      IntegrableOn (f n) (edgeThickBand a b (edgeThinWidth (M n))) ∧
      IntegrableOn (g n) (edgeThickBand a b (edgeThinWidth (M n))) ∧
      IntegrableOn (fun z=>g n z^(3/2:ℝ)) (edgeThickBand a b (edgeThinWidth (M n))) ∧
      (∫ z in edgeThickBand a b (edgeThinWidth (M n)),f n z)≤A*M n ∧
      (∫ z in edgeThickBand a b (edgeThinWidth (M n)),g n z^(3/2:ℝ))≤B*(M n)^(3/2:ℝ)) :
    Tendsto (fun n=>volume (edgeDiscarded a b (edgeThinWidth (M n)) ε (f n) (g n))) atTop (𝓝 0) := by
  have hsub (n : ℕ) : edgeDiscarded a b (edgeThinWidth (M n)) ε (f n) (g n)⊆Icc a b :=
    fun _ hz=>hz.1
  have hfin (n : ℕ) : volume (edgeDiscarded a b (edgeThinWidth (M n)) ε (f n) (g n))≠⊤ :=
    (lt_of_le_of_lt (measure_mono (hsub n)) measure_Icc_lt_top).ne
  exact (ENNReal.tendsto_toReal_zero_iff hfin).mp
    (edgeDiscarded_thin_tendsto hab hε hA hB M hM f g hinputs)

/-- Actual fixed-band moments of the raw source and gradient are
sufficient for the genuine normalized trace convergence in measure.
The moment conditions themselves remain explicit. -/
theorem actualCorner_band_moments_trace_tendstoInMeasure
    (S : ℕ→Space) (T : ∀n,GlobalTwist (S n)) (left north upper : Bool)
    {r0 B A Bmoment a b h₀ : ℝ} (h0 : 0<r0) (h0x : ∀n,r0<(S n).μ*Real.pi)
    (h0y : r0<Real.pi) (hB : 0≤B) (hA : 0≤A) (hBm : 0≤Bmoment) (hab : a≤b)
    (hb : ∀n,∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (hh₀ : 0<h₀) (hsmall : h₀<Real.pi/16) (t_ref M : ℕ→ℝ)
    (htref : Tendsto t_ref atTop atTop) (hM1 : ∀n,1≤M n) (hM : Tendsto M atTop atTop)
    (hmom : ∀ᶠ n in atTop,
      let K := edgeThickBand a b h₀
      let f := cornerRetainedBandSource (S n) (T n) left north upper r0 B a b h₀ (t_ref n)
      let g := cornerRetainedBandGradient (S n) (T n) left north upper r0 B a b h₀ (t_ref n)
      IntegrableOn f K ∧ IntegrableOn g K ∧ IntegrableOn (fun z=>g z^(3/2:ℝ)) K ∧
      (∫ z in K,f z)≤A*M n ∧ (∫ z in K,g z^(3/2:ℝ))≤Bmoment*(M n)^(3/2:ℝ)) :
    TendstoInMeasure (volume.restrict (Icc a b))
      (fun n=>cornerRetainedNormalizedTrace (S n) (T n) left north upper r0 (t_ref n) (M n))
      atTop (fun _=>0) := by
  classical
  obtain ⟨ε,hε,_r,_hr,_hr₁,H⟩ := actualCorner_retained_trace_tendstoInMeasure hB
  let h (n : ℕ) := edgeThinWidth (M n)
  let K := edgeThickBand a b h₀
  let f (n : ℕ) := cornerRetainedBandSource (S n) (T n) left north upper r0 B a b h₀ (t_ref n)
  let g (n : ℕ) := cornerRetainedBandGradient (S n) (T n) left north upper r0 B a b h₀ (t_ref n)
  have hpos (n : ℕ) : 0<h n := inv_pos.mpr (pow_pos (by linarith [hM1 n]) 6)
  have hwidth : ∀ᶠ n in atTop,h n<h₀ :=
    (retainedBand_thinWidth_tendsto M hM1 hM).eventually (Iio_mem_nhds hh₀)
  have hlarge : ∀ᶠ n in atTop, Real.pi/2+|a|+4*h₀≤t_ref n :=
    (tendsto_atTop.1 htref) _
  have f_nonneg (n : ℕ) (z : E₂) : 0≤f n z :=
    cornerRetainedBandSource_nonneg (S n) (T n) left north upper r0 B a b h₀ (t_ref n) z
  have g_nonneg (n : ℕ) (z : E₂) : 0≤g n z :=
    cornerRetainedBandGradient_nonneg (S n) (T n) left north upper r0 B a b h₀ (t_ref n) z
  have hinputs : ∀ᶠ n in atTop,
      Measurable (f n) ∧ Measurable (g n) ∧ (∀z,0≤f n z) ∧ (∀z,0≤g n z) ∧
      IntegrableOn (f n) (edgeThickBand a b (h n)) ∧
      IntegrableOn (g n) (edgeThickBand a b (h n)) ∧
      IntegrableOn (fun z=>g n z^(3/2:ℝ)) (edgeThickBand a b (h n)) ∧
      (∫ z in edgeThickBand a b (h n),f n z)≤A*M n ∧
      (∫ z in edgeThickBand a b (h n),g n z^(3/2:ℝ))≤Bmoment*(M n)^(3/2:ℝ) := by
    filter_upwards [hwidth,hlarge,hmom] with n hn htn hm
    have htn' : 0≤t_ref n+a-4*h₀ := by linarith [neg_abs_le a,Real.pi_pos]
    obtain ⟨hf,hg⟩ := cornerRetainedBand_measurable (S n) (T n) left north upper
      h0 (h0x n) h0y hB (hb n) hsmall htn'
    change IntegrableOn (f n) K ∧ IntegrableOn (g n) K ∧
      IntegrableOn (fun z=>g n z^(3/2:ℝ)) K ∧ (∫ z in K,f n z)≤A*M n ∧
      (∫ z in K,g n z^(3/2:ℝ))≤Bmoment*(M n)^(3/2:ℝ) at hm
    obtain ⟨hfI,hgI,hgP,hF,hG⟩ := hm
    have hsub : edgeThickBand a b (h n)⊆K := retainedBand_subset hn.le
    exact ⟨hf,hg,f_nonneg n,g_nonneg n,hfI.mono_set hsub,hgI.mono_set hsub,
      hgP.mono_set hsub,(setIntegral_mono_set hfI (Eventually.of_forall (f_nonneg n))
        (Eventually.of_forall hsub)).trans hF,
      (setIntegral_mono_set hgP (Eventually.of_forall fun z=>Real.rpow_nonneg (g_nonneg n z) _)
        (Eventually.of_forall hsub)).trans hG⟩
  let D (n : ℕ) := edgeDiscarded a b (h n) ε (f n) (g n)
  let bad (n : ℕ) := if Measurable (f n) ∧ Measurable (g n) then D n else Icc a b
  have hbadmeas (n : ℕ) : MeasurableSet (bad n) := by
    unfold bad
    split
    · exact measurableSet_edgeDiscarded (hpos n) ‹Measurable (f n) ∧ Measurable (g n)›.1
        ‹Measurable (f n) ∧ Measurable (g n)›.2
    · exact measurableSet_Icc
  have hDlen : Tendsto (fun n=>volume (D n)) atTop (𝓝 0) :=
    retainedBand_discard_ennreal_tendsto hab hε hA hBm M hM f g hinputs
  have hbadlen : Tendsto (fun n=>volume (bad n∩Icc a b)) atTop (𝓝 0) := by
    apply hDlen.congr'
    filter_upwards [hinputs] with n hn
    have hE : bad n=D n := by simp [bad,hn.1,hn.2.1]
    rw [hE,inter_eq_left.mpr (show D n⊆Icc a b from fun _ hz=>hz.1)]
  have hgeom : ∀ᶠ n in atTop,Real.pi/2≤t_ref n ∧ ∀s∈Icc a b,
      Real.pi/2≤t_ref n+s ∧ 4*h n<t_ref n+s ∧ 4*h n<Real.pi/3 := by
    filter_upwards [hlarge,hwidth] with n htn hhn
    refine ⟨by linarith [abs_nonneg a],?_⟩
    intro s hs
    have ht : Real.pi/2≤t_ref n+s := by linarith [neg_abs_le a,hs.1]
    exact ⟨ht,by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hgood : ∀ᶠ n in atTop,∀ s∈Icc a b\bad n,
      (∫ z in ball (microscopicEuclidean (0,t_ref n+s)) (4*h n),
        cornerRetainedH (S n) (T n) left north upper r0 B z)≤ε ∧
      (h n)⁻¹*(∫ z in ball (microscopicEuclidean (0,t_ref n+s)) (4*h n),
        gradientMagnitude (cornerRetainedW (S n) (T n) left north upper r0 B) z)≤1 := by
    filter_upwards [hinputs,hlarge,hwidth] with n hi htn hhn
    intro s hs
    have hE : bad n=D n := by simp [bad,hi.1,hi.2.1]
    have hsnot : s∉D n := by rw [←hE]; exact hs.2
    have hF : edgeDiskMass (h n) (f n) s≤ε :=
      not_lt.mp (fun ht=>hsnot ⟨hs.1,Or.inl ht⟩)
    have hG : (h n)⁻¹*edgeDiskMass (h n) (g n) s≤1 :=
      not_lt.mp (fun ht=>hsnot ⟨hs.1,Or.inr ht⟩)
    have htn' : 0≤t_ref n+a-4*h₀ := by linarith [neg_abs_le a,Real.pi_pos]
    obtain ⟨hf,hg⟩ := cornerRetainedBand_disk_masses (S n) (T n) left north upper
      h0 (h0x n) h0y hB (hb n) hsmall htn' hhn.le hs.1
    exact ⟨hf ▸ hF,hg ▸ hG⟩
  exact H S T left north upper r0 a b t_ref M bad h0 h0x h0y hb hM1 hM hbadmeas
    hbadlen hgeom hgood

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
