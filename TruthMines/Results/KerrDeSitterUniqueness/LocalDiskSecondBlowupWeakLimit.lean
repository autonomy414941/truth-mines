/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupC1Limit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # The actual second-scale weak limit with finite energy

The normalized finite-scale mass transfers to every disk by local uniform
convergence, then to the whole plane by monotone exhaustion. The weak
PDEs, C¹ regularity and local Hölder first derivatives are already
proved in the preceding module. The value one at the normalized center
is retained. No C²/C∞ conclusion is claimed at this stage.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- A nonnegative continuous density with uniformly bounded integrals on
exhausting disks is genuinely integrable on the whole plane. -/
theorem integrable_of_bounded_disk_integrals {f : Plane→ℝ} (hf : Continuous f)
    (hnon : ∀z,0≤f z) {M : ℝ} (hM : 0≤M)
    (hI : ∀R:ℝ,0<R→(∫ z in ball (0:Plane) R,f z)≤M) :
    Integrable f volume ∧ (∫ z,f z)≤M := by
  let B (n : ℕ) := ball (0:Plane) ((n:ℝ)+1)
  let F (n : ℕ) := (B n).indicator (fun z=>ENNReal.ofReal (f z))
  have hBM : Monotone B := by
    intro n m hnm
    exact ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hnm)
  have hmono : Monotone F := by
    intro n m hnm z
    by_cases hz : z∈B n
    · rw [show F n z=ENNReal.ofReal (f z) by exact indicator_of_mem hz _,
        show F m z=ENNReal.ofReal (f z) by exact indicator_of_mem (hBM hnm hz) _]
    · rw [show F n z=0 by exact indicator_of_notMem hz _]
      exact bot_le
  have hmeas (n : ℕ) : Measurable (F n) :=
    (ENNReal.measurable_ofReal.comp hf.measurable).indicator measurableSet_ball
  have hsup : (fun z=>ENNReal.ofReal (f z))=fun z=>⨆ n,F n z := by
    funext z
    apply le_antisymm
    · obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
      have hz : z∈B n := by
        apply mem_ball.mpr
        rw [dist_zero_right]
        linarith
      exact (show ENNReal.ofReal (f z)=F n z by rw [show F n z=ENNReal.ofReal (f z) from indicator_of_mem hz _]).le.trans
        (le_iSup (fun n=>F n z) n)
    · apply iSup_le
      intro n
      by_cases hz : z∈B n
      · rw [show F n z=ENNReal.ofReal (f z) from indicator_of_mem hz _]
      · rw [show F n z=0 from indicator_of_notMem hz _]
        exact bot_le
  have hle : (∫⁻ z,ENNReal.ofReal (f z))≤ENNReal.ofReal M := by
    rw [hsup,lintegral_iSup hmeas hmono]
    apply iSup_le
    intro n
    rw [show F n=(B n).indicator (fun z=>ENNReal.ofReal (f z)) from rfl,
      lintegral_indicator measurableSet_ball]
    have hfi : IntegrableOn f (B n) volume :=
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) ((n:ℝ)+1))).mono_set
        ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hnon)]
    exact ENNReal.ofReal_le_ofReal (hI _ (by positivity : 0<(n:ℝ)+1))
  have hInt : Integrable f volume :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnon)).2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hnon),
    ENNReal.toReal_ofReal (integral_nonneg hnon),ENNReal.toReal_ofReal hM] at h
  exact ⟨hInt,h⟩

namespace SecondHalfPlaneC1Limit

theorem energy_continuous {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A) :
    Continuous (hyperbolicEnergy L.P L.Y) := by
  simpa only [Function.comp_def,jetHalfPlaneEnergy_eq] using
    jetHalfPlaneEnergy_continuous.comp L.limit_jet_continuous

theorem energy_mass_on_disk {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    {R : ℝ} (hR : 0<R) : (∫ z in ball (0:Plane) R,hyperbolicEnergy L.P L.Y z)≤M := by
  let K := ball (0:Plane) R
  let μ := (volume : Measure Plane).restrict K
  have hm := L.strict.tendsto_atTop.eventually (A.mass R hR)
  have hB := L.strict.tendsto_atTop.eventually (A.energy_bound R hR)
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  have hT : Tendsto (fun n=>∫ z,hyperbolicEnergy (A.p (L.index n)) (A.Y (L.index n)) z ∂μ)
      atTop (𝓝 (∫ z,hyperbolicEnergy L.P L.Y z ∂μ)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact hm.mono fun _ hn=>hn.1.aestronglyMeasurable
    · refine ⟨4,?_⟩
      filter_upwards [hB] with n hn
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:Plane)) (ε:=R))] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (hyperbolicEnergy_nonneg _ _ _)]
      exact hn z (ball_subset_closedBall hz)
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:Plane)) (ε:=R))] with z hz
      exact (L.energy_limit R hR).tendsto_at (ball_subset_closedBall hz)
  exact le_of_tendsto hT (hm.mono fun _ hn=>hn.2)

theorem energy_integrable {M : ℝ} (hM : 0≤M) {A : NormalizedHalfPlaneSequence M}
    (L : SecondHalfPlaneC1Limit A) :
    Integrable (hyperbolicEnergy L.P L.Y) volume ∧
      (∫ z,hyperbolicEnergy L.P L.Y z)≤M :=
  integrable_of_bounded_disk_integrals L.energy_continuous (hyperbolicEnergy_nonneg _ _) hM
    (fun _R hR=>L.energy_mass_on_disk hR)

theorem energy_center {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A) :
    hyperbolicEnergy L.P L.Y 0=1 := by
  have h := (L.energy_limit 1 (by norm_num)).tendsto_at
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  exact tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
    (L.strict.tendsto_atTop.eventually A.center_energy)

theorem center_values {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A) :
    L.P 0=0∧L.Y 0=0 := by
  have hp := (L.p_values 1 (by norm_num)).tendsto_at
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  have hY := (L.Y_values 1 (by norm_num)).tendsto_at
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  exact ⟨tendsto_nhds_unique_of_eventuallyEq hp tendsto_const_nhds
      (Eventually.of_forall fun n=>(A.origin (L.index n)).1),
    tendsto_nhds_unique_of_eventuallyEq hY tendsto_const_nhds
      (Eventually.of_forall fun n=>(A.origin (L.index n)).2)⟩

end SecondHalfPlaneC1Limit

/-- Exact output of the second scale of the classical blow-up proof. The
remaining regularity/Bochner contradiction can be applied to these actual
weak fields; here C¹ and the local Hölder exponent are asserted only. -/
structure SecondHalfPlaneWeakLimit (M : ℝ) where
  P : Plane→ℝ
  Y : Plane→ℝ
  p_C1 : ContDiff ℝ 1 P
  Y_C1 : ContDiff ℝ 1 Y
  p_holder : ∀ R:ℝ,0<R→∃ C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ P) (closedBall 0 R)
  Y_holder : ∀ R:ℝ,0<R→∃ C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ Y) (closedBall 0 R)
  weak_p : ∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
    (∫ z,P z*Δ φ z)=∫ z,(-2*(∑ i : Fin 2,(hyperbolicZ P Y i z)^2))*φ z
  weak_Y : ∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
    (∫ z,Y z*Δ φ z)=∫ z,(4*physicalGradientDot P Y z)*φ z
  p_origin : P 0=0
  Y_origin : Y 0=0
  energy_integrable : Integrable (hyperbolicEnergy P Y) volume
  energy_mass : (∫ z,hyperbolicEnergy P Y z)≤M
  energy_origin : hyperbolicEnergy P Y 0=1

/-- Failure of eventual local hyperbolic gradient-energy boundedness
produces real entire weak harmonic-map coordinates, with finite energy
and a nonzero normalized gradient at the origin. The original sequence,
its actual equations, bounded drift/force and its finite energy are the
only analytical hypotheses. -/
theorem exists_secondHalfPlaneWeakLimit {M : ℝ} (hM : 0≤M)
    (A : ExhaustedHalfPlaneSequence M) {R : ℝ} (hR : 0<R)
    (hbad : ¬∃ C≥0,∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) R,
      hyperbolicEnergy (A.p n) (A.Y n) z≤C) :
    Nonempty (SecondHalfPlaneWeakLimit M) := by
  obtain ⟨N⟩ := exists_normalized_secondHalfPlaneSequence A hR hbad
  obtain ⟨L⟩ := exists_secondHalfPlaneC1Limit N
  have hw := L.weak_equations
  have hI := L.energy_integrable hM
  have ho := L.center_values
  exact ⟨⟨L.P,L.Y,L.p_smooth,L.Y_smooth,L.p_holder,L.Y_holder,hw.1,hw.2,
    ho.1,ho.2,hI.1,hI.2,L.energy_center⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
