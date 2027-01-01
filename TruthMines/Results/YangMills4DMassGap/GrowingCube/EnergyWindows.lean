/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.GrowingCube.EnergyVariance
public import TruthMines.Results.YangMills4DMassGap.GrowingCube.ThresholdCriterion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Energy cost of an actual finite-volume crossover window

The pointwise Gibbs variance dominates the squared angle derivative.
The integrated uncertainty inequality is obtained via a tangent
inequality and monotonicity; it does not assume measurability of
coupling-dependent choices of eigenbases. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open _root_.MeasureTheory Filter Set Finset
open scoped BigOperators Topology

/-- Squared angular displacement is bounded by the width times the
increase of the primitive energy. This version is independent of any
measurable spectral basis and uses only the ordinary derivative. -/
private theorem energy_angle_uncertainty {U θ:ℝ→ℝ} {a b:ℝ}
    (hab:a<b) (hU:ContinuousOn U (Icc a b)) (hθ:ContinuousOn θ (Icc a b))
    (hUd:∀x∈Ioo a b,DifferentiableAt ℝ U x)
    (hθd:∀x∈Ioo a b,DifferentiableAt ℝ θ x)
    (hineq:∀x∈Ioo a b,|deriv θ x|^2≤deriv U x) :
    (θ b-θ a)^2≤(b-a)*(U b-U a) := by
  let rate:ℝ:=(θ b-θ a)/(b-a)
  let f (x:ℝ):=U x-2*rate*θ x+rate^2*x
  have hD (x:ℝ)(hx:x∈Ioo a b) :
      HasDerivAt f (deriv U x-2*rate*deriv θ x+rate^2) x:=by
    have h := (((hUd x hx).hasDerivAt.sub ((hθd x hx).hasDerivAt.const_mul (2*rate))).add
      ((hasDerivAt_id x).const_mul (rate^2)))
    change HasDerivAt (fun y=>U y-(2*rate)*θ y+rate^2*y)
      (deriv U x-(2*rate)*deriv θ x+rate^2*1) x at h
    simpa only [f,mul_one] using h
  have hmono:MonotoneOn f (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (hU.sub (continuousOn_const.mul hθ)).add (continuousOn_const.mul continuous_id.continuousOn)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hD x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hD x hx).deriv]
      have h:=hineq x hx
      rw [sq_abs] at h
      nlinarith [sq_nonneg (deriv θ x-rate)]
  have h:=hmono ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab.le
  change U a-2*rate*θ a+rate^2*a≤U b-2*rate*θ b+rate^2*b at h
  have hrate:rate*(b-a)=θ b-θ a:=div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have h' : 2*rate*(θ b-θ a)-rate^2*(b-a)≤U b-U a:=by linarith
  have he:(b-a)*(2*rate*(θ b-θ a)-rate^2*(b-a))=(θ b-θ a)^2:=by
    calc
      _=2*(rate*(b-a))*(θ b-θ a)-(rate*(b-a))^2:=by ring
      _=_:=by rw [hrate];ring
  rw [←he]
  exact mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hab.le)

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N p : ℕ} [NeZero p]
local notation "Box" => (Fin.cons p S : Fin 4→ℕ)
variable [∀ i : Fin 4,NeZero ((Fin.cons p S : Fin 4→ℕ) i)]
variable [NeZero (2*p)] [∀ i,NeZero ((Fin.cons (2*p) S : Fin 4→ℕ) i)]

omit [∀ (j : Fin 3), NeZero (S j)] [NeZero p] [NeZero (2*p)] in
private theorem continuous_logPurity : Continuous (actualWilsonLogPurity (S:=S) (N:=N) (p:=p)) := by
  let F:=partitionFunction N Box
  let G:=partitionFunction N (Fin.cons (2*p) S)
  have hF:Continuous F:=continuous_iff_continuousAt.mpr fun x=>(wilsonPartition_derivative N _ x).continuousAt
  have hG:Continuous G:=continuous_iff_continuousAt.mpr fun x=>(wilsonPartition_derivative N _ x).continuousAt
  exact (continuous_const.mul (hF.log (fun x=>(partitionFunction_pos N _ x).ne'))).sub
    (hG.log (fun x=>(partitionFunction_pos N _ x).ne'))

private theorem continuous_angle_native : Continuous angle := by
  unfold angle
  fun_prop

/-- Actual finite-window inequality even if the log-purity dips below
the lower threshold in the interior. The last lower-level crossing
restricts the chain rule to an interval of strictly positive log-purity. -/
theorem actual_energy_window_uncertainty {a b:ℝ} (ha:0<a) (hab:a<b)
    (h0:actualWilsonLogPurity (S:=S) (N:=N) (p:=p) a=23/1000)
    (h1:actualWilsonLogPurity (S:=S) (N:=N) (p:=p) b=3/50)
    {m:ℕ}(hp:p=2*m+2)(hm:0<m) :
    (angle (3/50)-angle (23/1000))^2≤(b-a)*
      (fullMean (S:=S) (N:=N) (p:=p) b-fullMean (S:=S) (N:=N) (p:=p) a) := by
  let α:=actualWilsonLogPurity (S:=S) (N:=N) (p:=p)
  change α a=23/1000 at h0
  change α b=3/50 at h1
  let θ:=angle∘α
  let U:=fullMean (S:=S) (N:=N) (p:=p)
  have hα:Continuous α:=continuous_logPurity
  have hθ:Continuous θ:=continuous_angle_native.comp hα
  have hU:Continuous U:=continuous_iff_continuousAt.mpr fun x=>(fullMean_hasDerivAt x).continuousAt
  let C: Set ℝ:=Icc a b∩{x|α x=23/1000}
  have hC:IsCompact C:=isCompact_Icc.inter_right (isClosed_eq hα continuous_const)
  have hCa:a∈C:=⟨⟨le_rfl,hab.le⟩,h0⟩
  obtain ⟨d,hd,hmax⟩:=hC.exists_isGreatest ⟨a,hCa⟩
  have hdab:d∈Icc a b:=hd.1
  have hdα:α d=23/1000:=hd.2
  have hdb:d<b:=lt_of_le_of_ne hdab.2 (by intro h;rw [h,h1] at hdα;norm_num at hdα)
  have hpos (x:ℝ)(hx:x∈Ioo d b):0<α x:=by
    by_contra! h
    have hx' : α x≤23/1000:=h.trans (by norm_num)
    have hy' : (23/1000:ℝ)≤α b:=by rw [h1];norm_num
    obtain ⟨y,hy,hyα⟩:=intermediate_value_Icc hx.2.le hα.continuousOn ⟨hx',hy'⟩
    have hyC:y∈C:=⟨⟨hdab.1.trans (hx.1.le.trans hy.1),hy.2⟩,hyα⟩
    exact (not_lt_of_ge (hmax hyC)) (hx.1.trans_le hy.1)
  have hbound (x:ℝ)(hx:x∈Ioo d b): |deriv θ x|^2≤deriv U x:=by
    have h:=actual_energy_variance_hierarchy (S:=S) (N:=N) (p:=p) (b:=x)
      (ha.trans_le (hdab.1.trans hx.1.le)) hp hm
    exact h.1.trans (h.2.1.trans (h.2.2.1.trans_eq h.2.2.2))
  have htθ (x:ℝ)(hx:x∈Ioo d b):DifferentiableAt ℝ θ x:=
    ((hasDerivAt_angle (hpos x hx)).comp x
      (actualWilsonLogPurity_hasDerivAt (S:=S) (N:=N) (p:=p)
        (ha.trans_le (hdab.1.trans hx.1.le)) (by omega))).differentiableAt
  have h:=energy_angle_uncertainty hdb hU.continuousOn hθ.continuousOn
    (fun x _=>(fullMean_hasDerivAt x).differentiableAt) htθ hbound
  change (angle (α b)-angle (α d))^2≤(b-d)*(U b-U d) at h
  rw [h1,hdα] at h
  have hmono:Monotone U:=fullMean_mono
  exact h.trans (mul_le_mul (by linarith [hdab.1]) (by linarith [hmono hdab.1])
    (sub_nonneg.mpr (hmono hdb.le)) (by linarith))

omit [∀ (j : Fin 3), NeZero (S j)] [NeZero p] [NeZero (2*p)]
  [∀ i : Fin 4,NeZero ((Fin.cons (2*p) S : Fin 4→ℕ) i)] in
/-- The finite-volume variance is continuous, being the difference
between the second moment of the fixed bounded energy and the square
of its first moment. -/
theorem fullVariance_continuous :
    Continuous (fullVariance (S:=S) (N:=N) (p:=p)) := by
  let F:=fullEnergy (S:=S) (N:=N) (p:=p)
  let U:=fullMean (S:=S) (N:=N) (p:=p)
  have hf:Continuous F:=fullEnergy_continuous
  have hU:Continuous U:=continuous_iff_continuousAt.mpr fun x=>(fullMean_hasDerivAt x).continuousAt
  have hQ:Continuous (fun b=>∫ x,F x^2 ∂wilsonMeasure N Box b):=
    continuous_iff_continuousAt.mpr fun b=>(hasDerivAt_wilsonMeasure_integral N (hf.pow 2) b).continuousAt
  have he (b:ℝ):fullVariance (S:=S) (N:=N) (p:=p) b=
      (∫ x,F x^2 ∂wilsonMeasure N Box b)-U b^2:=by
    let μ:=wilsonMeasure N Box b
    have hf2:Integrable (fun x=>F x^2) μ:=(hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf1:Integrable F μ:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ x,(F x-U b)^2 ∂μ)=_
    simp_rw [show ∀ x,(F x-U b)^2=F x^2-(2*U b)*F x+U b^2 by intro;ring]
    have he1 : (∫ x,F x^2-(2*U b)*F x+U b^2 ∂μ)=
      (∫x,F x^2-(2*U b)*F x ∂μ)+(∫ _ : GaugeConfig N Box,U b^2 ∂μ):=
      integral_add (hf2.sub (hf1.const_mul (2*U b))) (integrable_const _)
    have he2 : (∫ x,F x^2-(2*U b)*F x ∂μ)=
      (∫x,F x^2 ∂μ)-(∫x,(2*U b)*F x ∂μ):=integral_sub hf2 (hf1.const_mul _)
    rw [he1,he2,integral_const_mul,integral_const,probReal_univ,one_smul]
    change _-(2*U b)*U b+U b^2=_
    ring
  rw [show fullVariance (S:=S) (N:=N) (p:=p) = fun b=>(∫ x,F x^2 ∂wilsonMeasure N Box b)-U b^2 from funext he]
  exact hQ.sub (hU.pow 2)

/-- The finite-window integral of the diagonal score variance, when it
is measurable for the chosen spectral bases, is bounded by the actual
energy change. The hypothesis concerns only the coupling-dependent
basis choices, not a claimed physical inequality. -/
theorem scoreVariance_window_integral_le {a b:ℝ} (ha:0<a)(hab:a<b)
    {m:ℕ}(hp:p=2*m+2)(hm:0<m)
    (V:ℝ→ℝ)
    (hV:∀t (ht:0<t), V t=scoreVariance (transfer N S ht.le) p
      (insertedWilsonSlabTransfer (S:=S) (N:=N) t slabScore))
    (hI:IntervalIntegrable V volume a b) :
    (∫ t in a..b,V t)≤fullMean (S:=S) (N:=N) (p:=p) b-fullMean (S:=S) (N:=N) (p:=p) a := by
  have hC:=fullVariance_continuous (S:=S) (N:=N) (p:=p)
  have hD:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>fullMean_hasDerivAt (S:=S) (N:=N) (p:=p) x) (hC.intervalIntegrable a b)
  rw [←hD]
  apply intervalIntegral.integral_mono_on hab.le hI (hC.intervalIntegrable a b)
  intro t ht
  have hpos:0<t:=ha.trans_le ht.1
  rw [hV t hpos]
  have h:=actual_energy_variance_hierarchy (S:=S) (N:=N) (p:=p) hpos hp hm
  exact h.2.1.trans h.2.2.1

end TruthMines.Results.YangMills4DMassGap.GrowingCube
