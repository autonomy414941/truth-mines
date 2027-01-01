/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedBand

/-! # A fixed-radius retained subset on an actual corner edge

The ordinary unnormalized moments on a fixed enlarged band
are explicit hypotheses. A uniform positive radius makes the
discarded length at most half of the edge interval. On the
remaining measurable set the logarithmic inward density trace
is within a uniform constant of the same interior Whitney mean.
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

private theorem exists_fixed_discard_width {a b ε A Bmoment h₀ : ℝ}
    (hab : a<b) (hε : 0<ε) (hh₀ : 0<h₀) (hA : 0≤A) (hBm : 0≤Bmoment) :
    ∃ h>0, h≤h₀ ∧
      8*h*A/ε+8*Bmoment^(2/3:ℝ)*((b-a+8*h)*(8*h))^(1/3:ℝ)≤(b-a)/2 := by
  let F (h : ℝ) := 8*h*A/ε+8*Bmoment^(2/3:ℝ)*((b-a+8*h)*(8*h))^(1/3:ℝ)
  have hP : Continuous (fun h : ℝ => (b-a+8*h)*(8*h)) := by fun_prop
  have hF : Continuous F := by
    exact (show Continuous (fun h : ℝ => 8*h*A/ε) by fun_prop).add
      (continuous_const.mul ((Real.continuous_rpow_const (q:=1/3) (by norm_num)).comp hP))
  have hF0 : F 0=0 := by
    simp [F]
  have hL : 0<(b-a)/2 := by linarith
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x:=0))
    ((b-a)/2) hL
  let h := min (h₀/2) (δ/2)
  have hh : 0<h := lt_min (by positivity) (by positivity)
  have hh₁ : h≤h₀ := (min_le_left _ _).trans (by linarith)
  have hhδ : h<δ := (min_le_right _ _).trans_lt (by linarith)
  have Hh : dist h 0<δ := by simpa [Real.dist_eq,abs_of_pos hh] using hhδ
  have hb := H Hh
  rw [hF0,Real.dist_eq,sub_zero] at hb
  have hFh : 0≤F h := by dsimp [F]; positivity
  rw [abs_of_nonneg hFh] at hb
  exact ⟨h,hh,hh₁,hb.le⟩

/-- The same fixed width and error bound apply to either edge and to
all actual configurations satisfying the stated unweighted band moments. -/
theorem actualCorner_fixed_band_goodTrace {B A Bmoment a b h₀ : ℝ}
    (hB : 0≤B) (hA : 0≤A) (hBm : 0≤Bmoment) (hab : a<b)
    (hh₀ : 0<h₀) (hsmall : h₀<Real.pi/16) :
    ∃ h>0, h≤h₀ ∧ ∃ C≥0, ∀ (S : Space) (T : GlobalTwist S)
        (left north upper : Bool) (r0 t_ref : ℝ),
      0<r0 → r0<S.μ*Real.pi → r0<Real.pi →
      Real.pi/2≤t_ref → (∀s∈Icc a b, Real.pi/2≤t_ref+s) →
      (∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B) →
      let K := edgeThickBand a b h₀
      let f := cornerRetainedBandSource S T left north upper r0 B a b h₀ t_ref
      let g := cornerRetainedBandGradient S T left north upper r0 B a b h₀ t_ref
      IntegrableOn f K → IntegrableOn g K →
      IntegrableOn (fun z=>g z^(3/2:ℝ)) K →
      (∫ z in K,f z)≤A → (∫ z in K,g z^(3/2:ℝ))≤Bmoment →
      ∃ good : Set ℝ, MeasurableSet good ∧ good⊆Icc a b ∧
        (b-a)/2≤volume.real good ∧ ∀s∈good,
        |Real.log |orbD 1 (logCornerR S T left north r0)
          (t_ref+s,cornerNormalOffset upper)| -
          whitneyMean (logCornerLogDensityPlane S T left north r0) t_ref ((Real.pi/2)/4)|≤C := by
  classical
  obtain ⟨ε,hε,r,hr,hr₁,H⟩ := actualCorner_retained_trace_comparison hB
  obtain ⟨h,hh,hh₁,hlen⟩ := exists_fixed_discard_width
    (A:=A) (Bmoment:=Bmoment) hab hε hh₀ hA hBm
  let L := Real.pi/2
  let C := Real.log 2048+|Real.log (h*r/2)|+
    |whitneyCommonConstant (4*whitneyCutoffEnergy)| *
      (1+|Real.log ((h*r/4)/L)|+(|a|+|b|)/L)
  have hL : 0<L := by dsimp [L]; positivity
  have hC : 0≤C := by
    dsimp [C]
    positivity
  refine ⟨h,hh,hh₁,C,hC,?_⟩
  intro S T left north upper r0 t_ref h0 h0x h0y htr hts hb K f g hfI hgI hgP hF hG
  have hta := hts a (left_mem_Icc.mpr hab.le)
  have ht : 0≤t_ref+a-4*h₀ := by linarith [Real.pi_pos]
  obtain ⟨hf,hg⟩ := cornerRetainedBand_measurable S T left north upper
    h0 h0x h0y hB hb hsmall ht
  have hf0 : ∀z,0≤f z := cornerRetainedBandSource_nonneg S T left north upper r0 B a b h₀ t_ref
  have hg0 : ∀z,0≤g z := cornerRetainedBandGradient_nonneg S T left north upper r0 B a b h₀ t_ref
  have hsub : edgeThickBand a b h⊆K := retainedBand_subset hh₁
  have hF' : (∫z in edgeThickBand a b h,f z)≤A*(1:ℝ) := by
    simpa using (setIntegral_mono_set hfI (Eventually.of_forall hf0)
      (Eventually.of_forall hsub)).trans hF
  have hG' : (∫z in edgeThickBand a b h,g z^(3/2:ℝ))≤Bmoment*(1:ℝ)^(3/2:ℝ) := by
    simpa using (setIntegral_mono_set hgP
      (Eventually.of_forall fun z=>Real.rpow_nonneg (hg0 z) _)
      (Eventually.of_forall hsub)).trans hG
  let bad := edgeDiscarded a b h ε f g
  have hbad : MeasurableSet bad := measurableSet_edgeDiscarded hh hf hg
  have hbadsub : bad⊆Icc a b := fun _ hz=>hz.1
  have hbd : volume.real bad≤(b-a)/2 := by
    have Hv := edgeDiscarded_length_le (M:=1) hab.le hh hε hf hg hf0 hg0
      (hfI.mono_set hsub) (hgI.mono_set hsub) (hgP.mono_set hsub) hF' hG'
    have Hv' : volume.real bad≤8*h*A/ε+8*Bmoment^(2/3:ℝ)*((b-a+8*h)*(8*h))^(1/3:ℝ) := by
      simpa using Hv
    exact Hv'.trans hlen
  let good := Icc a b\bad
  have hgood : MeasurableSet good := measurableSet_Icc.diff hbad
  refine ⟨good,hgood,sdiff_subset,?_,?_⟩
  · have hv : volume (Icc a b)≠⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    change (b-a)/2≤volume.real (Icc a b\bad)
    rw [measureReal_sdiff hbadsub hbad hv,Real.volume_real_Icc_of_le hab.le]
    linarith
  intro s hs
  have hF'' : edgeDiskMass h f s≤ε :=
    not_lt.mp (fun Hs=>hs.2 ⟨hs.1,Or.inl Hs⟩)
  have hG'' : h⁻¹*edgeDiskMass h g s≤1 :=
    not_lt.mp (fun Hs=>hs.2 ⟨hs.1,Or.inr Hs⟩)
  obtain ⟨hfm,hgm⟩ := cornerRetainedBand_disk_masses S T left north upper
    h0 h0x h0y hB hb hsmall ht hh₁ hs.1
  have hts' := hts s hs.1
  obtain ⟨_,hdeq,hcmp⟩ := H S T left north upper r0 (t_ref+s) t_ref h
    h0 h0x h0y hts' htr hh (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    hb (hfm ▸ hF'') (hgm ▸ hG'')
  rw [hdeq] at hcmp
  have hsabs : |s|≤|a|+|b| := by
    rw [abs_le]
    exact ⟨by linarith [hs.1.1,neg_abs_le a,abs_nonneg b],
      by linarith [hs.1.2,le_abs_self b,abs_nonneg a]⟩
  have hδ : |t_ref+s-t_ref|/L≤(|a|+|b|)/L := by
    rw [show t_ref+s-t_ref=s by ring]
    exact div_le_div_of_nonneg_right hsabs hL.le
  have hmul :
      whitneyCommonConstant (4*whitneyCutoffEnergy)*
        (1+|Real.log ((h*r/4)/L)|+|t_ref+s-t_ref|/L) ≤
      |whitneyCommonConstant (4*whitneyCutoffEnergy)| *
        (1+|Real.log ((h*r/4)/L)|+(|a|+|b|)/L) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  exact hcmp.trans (add_le_add_right hmul (Real.log 2048+|Real.log (h*r/2)|))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
