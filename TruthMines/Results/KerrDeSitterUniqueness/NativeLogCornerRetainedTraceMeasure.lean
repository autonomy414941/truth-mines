/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedTrace
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWindowDiscard
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Conditional convergence in measure of the actual retained traces

This is the sequence inference in (3.6): a logarithmic bound on every
retained centre, at scale M⁻⁶, is negligible after division by M.
The bad-set measure and actual retained-disc bounds remain literal
premises. -/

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

private def retainedTraceC : ℝ := |whitneyCommonConstant (4*whitneyCutoffEnergy)|
private def retainedTraceA (r a b : ℝ) : ℝ :=
  Real.log 2048+|Real.log (r/2)|+
    retainedTraceC*(1+|Real.log (r/(4*(Real.pi/2)))|+(|a|+|b|)/(Real.pi/2))
private def retainedTraceMajorant (r a b M : ℝ) : ℝ :=
  retainedTraceA r a b+6*(1+retainedTraceC)*Real.log M

private theorem retainedThin_log {M c : ℝ} (hM : 1≤M) (hc : 0<c) :
    |Real.log (edgeThinWidth M*c)|≤6*Real.log M+|Real.log c| := by
  have hMp : 0<M := by linarith
  have hlog : 0≤Real.log M := Real.log_nonneg hM
  have E : Real.log (edgeThinWidth M*c)= -(6*Real.log M)+Real.log c := by
    unfold edgeThinWidth
    rw [Real.log_mul (inv_ne_zero (pow_ne_zero _ hMp.ne')) hc.ne',Real.log_inv,Real.log_pow]
    norm_num
  rw [E]
  calc
    _ ≤ |-(6*Real.log M)|+|Real.log c| := abs_add_le _ _
    _ = _ := by rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : 0≤(6:ℝ)),abs_of_nonneg hlog]

private theorem retainedTrace_majorant_bound {r a b M s : ℝ} (hr : 0<r) (hM : 1≤M)
    (hs : s∈Icc a b) :
    let h := edgeThinWidth M
    Real.log 2048+|Real.log (h*r/2)|+
      whitneyCommonConstant (4*whitneyCutoffEnergy)*
        (1+|Real.log ((h*r/4)/(Real.pi/2))|+|s|/(Real.pi/2))≤
      retainedTraceMajorant r a b M := by
  let h := edgeThinWidth M
  let C := whitneyCommonConstant (4*whitneyCutoffEnergy)
  let ℓ := Real.pi/2
  have hℓ : 0<ℓ := half_pos Real.pi_pos
  have hlog₁ := retainedThin_log hM (show 0<r/2 by positivity)
  have hlog₂ := retainedThin_log hM (show 0<r/(4*ℓ) by positivity)
  rw [show edgeThinWidth M*(r/2)=h*r/2 by dsimp [h];ring] at hlog₁
  rw [show edgeThinWidth M*(r/(4*ℓ))=(h*r/4)/ℓ by dsimp [h];ring] at hlog₂
  have hstab : |s|≤|a|+|b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a,abs_nonneg b,hs.1],by linarith [le_abs_self b,abs_nonneg a,hs.2]⟩
  have hstab' := div_le_div_of_nonneg_right hstab hℓ.le
  have hnon : 0≤1+|Real.log ((h*r/4)/ℓ)|+|s|/ℓ := by positivity
  have H : 1+|Real.log ((h*r/4)/ℓ)|+|s|/ℓ ≤
      1+(6*Real.log M+|Real.log (r/(4*ℓ))|)+(|a|+|b|)/ℓ := by linarith
  change Real.log 2048+|Real.log (h*r/2)|+C*(1+|Real.log ((h*r/4)/ℓ)|+|s|/ℓ)≤_
  calc
    _ ≤ Real.log 2048+|Real.log (h*r/2)|+|C| * (1+|Real.log ((h*r/4)/ℓ)|+|s|/ℓ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self C) hnon)
    _ ≤ Real.log 2048+(6*Real.log M+|Real.log (r/2)|)+
        |C| * (1+(6*Real.log M+|Real.log (r/(4*ℓ))|)+(|a|+|b|)/ℓ) :=
      add_le_add (add_le_add le_rfl hlog₁) (mul_le_mul_of_nonneg_left H (abs_nonneg C))
    _ = retainedTraceMajorant r a b M := by
      unfold retainedTraceMajorant retainedTraceA retainedTraceC C ℓ
      ring

private theorem retainedTrace_majorant_tendsto (r a b : ℝ) (M : ℕ→ℝ)
    (hM : Tendsto M atTop atTop) :
    Tendsto (fun n=>retainedTraceMajorant r a b (M n)/M n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n=>Real.log (M n)/M n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hM
  have hconst : Tendsto (fun n=>retainedTraceA r a b/M n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM
  simpa only [retainedTraceMajorant,add_div,mul_div_assoc,mul_zero,zero_add] using
    hconst.add (hlog.const_mul (6*(1+retainedTraceC)))

/-- Actual normal trace minus the same reference mean, divided by the
contradiction scale. The angular derivative is taken in magnitude. -/
def cornerRetainedNormalizedTrace (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 t_ref M s : ℝ) : ℝ :=
  (Real.log |orbD 1 (logCornerR S T left north r0) (t_ref+s,cornerNormalOffset upper)|-
    whitneyMean (logCornerLogDensityPlane S T left north r0) t_ref ((Real.pi/2)/4))/M

/-- Conditional actual convergence in measure (3.6) on a fixed translated
interval, at the true shrinking scale h=M⁻⁶. The bad sets have explicitly
vanishing true Lebesgue measure, and the retained points explicitly satisfy
both actual defect conditions. -/
theorem actualCorner_retained_trace_tendstoInMeasure {B : ℝ} (hB : 0≤B) :
    ∃ ε₀>0, ∃ r : ℝ, 0<r ∧ r≤1/8 ∧ ∀ (S : ℕ→Space) (T : ∀n,GlobalTwist (S n))
        (left north upper : Bool) (r0 a b : ℝ) (t_ref M : ℕ→ℝ) (bad : ℕ→Set ℝ),
      0<r0 → (∀n,r0<(S n).μ*Real.pi) → r0<Real.pi →
      (∀n,∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist (S n) (T n) north p|≤B) →
      (∀n,1≤M n) → Tendsto M atTop atTop →
      (∀n,MeasurableSet (bad n)) →
      Tendsto (fun n=>volume (bad n∩Icc a b)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, Real.pi/2≤t_ref n ∧ ∀s∈Icc a b,
        Real.pi/2≤t_ref n+s ∧ 4*edgeThinWidth (M n)<t_ref n+s ∧
          4*edgeThinWidth (M n)<Real.pi/3) →
      (∀ᶠ n in atTop, ∀s∈Icc a b\bad n,
        (∫ z in ball (microscopicEuclidean (0,t_ref n+s)) (4*edgeThinWidth (M n)),
          cornerRetainedH (S n) (T n) left north upper r0 B z)≤ε₀ ∧
        (edgeThinWidth (M n))⁻¹*
          (∫ z in ball (microscopicEuclidean (0,t_ref n+s)) (4*edgeThinWidth (M n)),
            gradientMagnitude (cornerRetainedW (S n) (T n) left north upper r0 B) z)≤1) →
      TendstoInMeasure (volume.restrict (Icc a b))
        (fun n=>cornerRetainedNormalizedTrace (S n) (T n) left north upper r0 (t_ref n) (M n))
        atTop (fun _=>0) := by
  obtain ⟨ε,hε,r,hr,hr₁,H⟩ := actualCorner_retained_trace_comparison hB
  refine ⟨ε,hε,r,hr,hr₁,?_⟩
  intro S T left north upper r0 a b tref M bad h0 h0x h0y hb hM1 hM hbadmeas hbadlen hgeom hgood
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hbadμ : Tendsto (fun n=>μ (bad n)) atTop (𝓝 0) := by
    have E (n : ℕ) : μ (bad n)=volume (bad n∩Icc a b) := Measure.restrict_apply (hbadmeas n)
    simpa only [E] using hbadlen
  let F (n : ℕ) := cornerRetainedNormalizedTrace (S n) (T n) left north upper r0 (tref n) (M n)
  have hlim := retainedTrace_majorant_tendsto r a b M hM
  change TendstoInMeasure μ F atTop (fun _=>0)
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  have hsmall : ∀ᶠ n in atTop,retainedTraceMajorant r a b (M n)/M n<δ :=
    hlim.eventually (Iio_mem_nhds hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbadμ
    (Eventually.of_forall fun _=>zero_le) ?_
  filter_upwards [hgeom,hgood,hsmall] with n hgeo hg hsm
  change μ {s|δ≤‖F n s-(0:ℝ)‖}≤μ (bad n)
  unfold μ
  rw [Measure.restrict_apply' measurableSet_Icc,Measure.restrict_apply (hbadmeas n)]
  apply measure_mono
  intro s hs
  have hsI := hs.2
  by_cases hsbad : s∈bad n
  · exact ⟨hsbad,hsI⟩
  exfalso
  have hMp : 0<M n := by linarith [hM1 n]
  have hh : 0<edgeThinWidth (M n) := inv_pos.mpr (pow_pos hMp 6)
  obtain ⟨ht,hht,hθ⟩ := hgeo.2 s hsI
  obtain ⟨hm,hg'⟩ := hg s ⟨hsI,hsbad⟩
  obtain ⟨_,hd,hpoint⟩ := H (S n) (T n) left north upper r0 (tref n+s) (tref n)
    (edgeThinWidth (M n)) h0 (h0x n) h0y ht hgeo.1 hh hht hθ (hb n) hm hg'
  rw [hd,add_sub_cancel_left] at hpoint
  have Hbound := hpoint.trans (retainedTrace_majorant_bound hr (hM1 n) hsI)
  have Hnorm : |F n s|≤retainedTraceMajorant r a b (M n)/M n := by
    unfold F cornerRetainedNormalizedTrace
    rw [abs_div,abs_of_pos hMp]
    exact div_le_div_of_nonneg_right Hbound hMp.le
  have Hlarge : δ≤|F n s| := by
    have HE : δ≤‖F n s-(0:ℝ)‖ := hs.1
    simpa only [sub_zero,Real.norm_eq_abs] using HE
  exact (not_lt_of_ge (Hlarge.trans Hnorm)) hsm

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
