/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicExponentialLimits
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicWeightedLimit
import Mathlib.Tactic

/-! # Actual oriented microscopic limits

Connect the measure-theoretic implications of (6.14)--(6.15) to
the actual native target fields, affine coordinates and lapse
potential. The local exponential moments and local L¹ convergence
(in particular trace convergence) remain explicit inputs. The
weighted estimate on the limit comes from the previous same-centre
full-period bound and the expanding actual windows. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def orientedMicroscopicOrbitPoint (S : Space) (c : ℝ) (p : OrbitPlane) : OrbitPlane :=
  microscopicPlane S c (if surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
    then p else (1-p.1,p.2))

theorem orientedMicroscopicOrbitPoint_eq (S : Space) (c : ℝ) (p : OrbitPlane) :
    orientedMicroscopicOrbitPoint S c p=microscopicPoint S c (microscopicOrient S (microscopicEuclidean p)) := by
  rcases p with ⟨x,y⟩
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simp [orientedMicroscopicOrbitPoint,microscopicPoint,microscopicOrient,H,microscopicEuclidean_plane]
  · simp [orientedMicroscopicOrbitPoint,microscopicPoint,microscopicOrient,H,microscopicReverse_euclidean,
      microscopicEuclidean_plane]

theorem orientedMicroscopicOrbitPoint_snd (S : Space) (c : ℝ) (p : OrbitPlane) :
    (orientedMicroscopicOrbitPoint S c p).2=c+(S.μ*Real.pi)*p.2 := by
  unfold orientedMicroscopicOrbitPoint
  split <;> rfl

theorem orientedMicroscopicOrbitPoint_continuous (S : Space) (c : ℝ) :
    Continuous (orientedMicroscopicOrbitPoint S c) := by
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · have E : orientedMicroscopicOrbitPoint S c=microscopicPlane S c :=
      funext fun p=>by simp [orientedMicroscopicOrbitPoint,H]
    rw [E]
    exact (microscopicPlane_smooth S c).continuous
  · have E : orientedMicroscopicOrbitPoint S c=microscopicPlane S c∘(fun p:OrbitPlane=>(1-p.1,p.2)) :=
      funext fun p=>by simp [orientedMicroscopicOrbitPoint,H]
    rw [E]
    exact (microscopicPlane_smooth S c).continuous.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)

def orientedMicroscopicOrbitP (S : Space) (T : GlobalTwist S) (c : ℝ) (p : OrbitPlane) : ℝ :=
  orientedMicroscopicP S T c (microscopicEuclidean p)

def orientedMicroscopicOrbitQ (S : Space) (T : GlobalTwist S) (c : ℝ) (p : OrbitPlane) : ℝ :=
  orientedMicroscopicQ S T c (microscopicEuclidean p)

def orientedMicroscopicOrbitV (S : Space) (T : GlobalTwist S) (c : ℝ) (p : OrbitPlane) : ℝ :=
  orientedMicroscopicPotential S T c (microscopicEuclidean p)

theorem orientedMicroscopicOrbitP_eq (S : Space) (T : GlobalTwist S) (c : ℝ) (p : OrbitPlane) :
    orientedMicroscopicOrbitP S T c p=(actualTargetBackground S T).p (orientedMicroscopicOrbitPoint S c p) := by
  rw [orientedMicroscopicOrbitPoint_eq]
  rfl

theorem orientedMicroscopicOrbitQ_eq (S : Space) (T : GlobalTwist S) (c : ℝ) (p : OrbitPlane) :
    orientedMicroscopicOrbitQ S T c p=(actualTargetBackground S T).q (orientedMicroscopicOrbitPoint S c p) := by
  rw [orientedMicroscopicOrbitPoint_eq]
  rfl

private theorem native_target_p_measurable (S : Space) (T : GlobalTwist S) :
    Measurable (actualTargetBackground S T).p := by
  change Measurable (fun p=>Real.log ((nativeRegularFields S T).axial p))
  rw [nativeRegularFields_axial]
  exact Real.measurable_log.comp (V_smooth S).continuous.measurable

theorem orientedMicroscopicOrbitP_measurable (S : Space) (T : GlobalTwist S) (c : ℝ) :
    Measurable (orientedMicroscopicOrbitP S T c) := by
  rw [funext (orientedMicroscopicOrbitP_eq S T c)]
  exact (native_target_p_measurable S T).comp (orientedMicroscopicOrbitPoint_continuous S c).measurable

theorem orientedMicroscopicOrbitQ_measurable (S : Space) (T : GlobalTwist S) (c : ℝ) :
    Measurable (orientedMicroscopicOrbitQ S T c) := by
  rw [funext (orientedMicroscopicOrbitQ_eq S T c)]
  exact ((native_target_p_measurable S T).add S.a_smooth.continuous.measurable).comp
    (orientedMicroscopicOrbitPoint_continuous S c).measurable

/-- (6.14) for the literal oriented potential and any fixed local
measure (e.g. Lebesgue measure restricted to a compact window).
The actual exponential moments are explicit. -/
theorem orientedMicroscopicPotential_lp_zero (S : ℕ→Space) (T : ∀ n,GlobalTwist (S n)) (c : ℕ→ℝ)
    {Λ s : ℝ} (hΛ : 0<Λ) (hs : 0<s) (hS : ∀ n,(S n).Λ=Λ)
    (hlim : Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0)) (μ : Measure OrbitPlane)
    (hMP : ∀ r>0,∃ C:ℝ,∀ᶠ n in atTop,
      Integrable (fun p=>Real.exp (r*|orientedMicroscopicOrbitP (S n) (T n) (c n) p|)) μ ∧
      (∫ p,Real.exp (r*|orientedMicroscopicOrbitP (S n) (T n) (c n) p|) ∂μ)≤C)
    (hMQ : ∀ r>0,∃ C:ℝ,∀ᶠ n in atTop,
      Integrable (fun p=>Real.exp (r*|orientedMicroscopicOrbitQ (S n) (T n) (c n) p|)) μ ∧
      (∫ p,Real.exp (r*|orientedMicroscopicOrbitQ (S n) (T n) (c n) p|) ∂μ)≤C) :
    (∀ᶠ n in atTop,MemLp (orientedMicroscopicOrbitV (S n) (T n) (c n)) (ENNReal.ofReal s) μ) ∧
      Tendsto (fun n=>lpNorm (orientedMicroscopicOrbitV (S n) (T n) (c n)) (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
  let P := fun n=>orientedMicroscopicOrbitP (S n) (T n) (c n)
  let Q := fun n=>orientedMicroscopicOrbitQ (S n) (T n) (c n)
  have H := microscopicScaledPotential_lp_zero (μ:=μ) (fun n=>(S n).μ*Real.pi) hΛ hs
    (fun n=>mul_pos (S n).μ_pos Real.pi_pos) hlim P Q
    (fun n=>orientedMicroscopicOrbitP_measurable (S n) (T n) (c n))
    (fun n=>orientedMicroscopicOrbitQ_measurable (S n) (T n) (c n)) hMP hMQ
  have E : microscopicScaledPotential (fun n=>(S n).μ*Real.pi) Λ P Q=
      fun n=>orientedMicroscopicOrbitV (S n) (T n) (c n) := by
    funext n p
    unfold microscopicScaledPotential orientedMicroscopicOrbitV P Q orientedMicroscopicOrbitP orientedMicroscopicOrbitQ
    rw [orientedMicroscopicPotential_eq,hS]
  rwa [E] at H

/-- (6.15) on either vertical line, once the actual logarithmic
trace convergence and its uniform exponential second moment hold.
The line coordinate measure may be any fixed finite measure. -/
theorem orientedMicroscopicTrace_exp_L1 (S : ℕ→Space) (T : ∀ n,GlobalTwist (S n))
    (c : ℕ→ℝ) (ξ qInf : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hL1 : ∀ᶠ n in atTop,Integrable (fun y=>|orientedMicroscopicOrbitQ (S n) (T n) (c n) (ξ,y)-qInf|) μ)
    (hlim : Tendsto (fun n=>∫ y,|orientedMicroscopicOrbitQ (S n) (T n) (c n) (ξ,y)-qInf| ∂μ) atTop (𝓝 0))
    {B : ℝ}
    (hM : ∀ᶠ n in atTop,Integrable (fun y=>Real.exp (2*orientedMicroscopicOrbitQ (S n) (T n) (c n) (ξ,y))) μ ∧
      (∫ y,Real.exp (2*orientedMicroscopicOrbitQ (S n) (T n) (c n) (ξ,y)) ∂μ)≤B) :
    (∀ᶠ n in atTop,Integrable (fun y=>|Real.exp (orientedMicroscopicOrbitQ (S n) (T n) (c n) (ξ,y))-Real.exp qInf|) μ) ∧
      Tendsto (fun n=>∫ y,|Real.exp (orientedMicroscopicOrbitQ (S n) (T n) (c n) (ξ,y))-Real.exp qInf| ∂μ) atTop (𝓝 0) :=
  microscopicExp_trace_L1 (fun n y=>orientedMicroscopicOrbitQ (S n) (T n) (c n) (ξ,y)) qInf
    (fun n=>(orientedMicroscopicOrbitQ_measurable (S n) (T n) (c n)).comp
      (measurable_const.prodMk measurable_id)) hL1 hlim hM

private theorem orientedMicroscopicOrbitPoint_mapsTo (S : Space) (c : ℝ) {a b : ℝ}
    (ha : 0<a) (hb : b<Real.pi) :
    MapsTo (orientedMicroscopicOrbitPoint S c) (microscopicRect S c a b 2) microscopicPolarBand := by
  intro p hp
  have ep := mul_pos S.μ_pos Real.pi_pos
  have lo := (div_le_iff₀ ep).1 hp.2.1
  have hi := (le_div_iff₀ ep).1 hp.2.2
  change (orientedMicroscopicOrbitPoint S c p).2∈Ioo (0:ℝ) Real.pi
  rw [orientedMicroscopicOrbitPoint_snd]
  constructor <;> linarith

private theorem orientedMicroscopicLog_integrable (S : Space) (T : GlobalTwist S) (c : ℝ)
    {a b : ℝ} (ha : 0<a) (hb : b<Real.pi) :
    IntegrableOn (fun p=>microscopicWeight p.2*
      (|orientedMicroscopicOrbitP S T c p|+|orientedMicroscopicOrbitQ S T c p|))
      (microscopicRect S c a b 2) volume := by
  simp_rw [orientedMicroscopicOrbitP_eq,orientedMicroscopicOrbitQ_eq]
  have hA := orientedMicroscopicOrbitPoint_mapsTo S c ha hb
  have hp := (microscopic_target_p_smooth S T).continuousOn.comp
    ((orientedMicroscopicOrbitPoint_continuous S c).continuousOn) hA
  have hq := (microscopic_target_q_smooth S T).continuousOn.comp
    ((orientedMicroscopicOrbitPoint_continuous S c).continuousOn) hA
  exact ((microscopicWeight_continuous.comp continuous_snd).continuousOn.mul
    (hp.abs.add hq.abs)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem microscopicRect_eventually_contains (S : ℕ→Space) (c : ℕ→ℝ)
    {a b u v : ℝ} (hu : a<u) (hv : v<b) (hc : ∀ n,c n∈Icc u v)
    (hlim : Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0)) (m : ℕ) :
    ∀ᶠ n in atTop,microscopicExhaustionRect m⊆microscopicRect (S n) (c n) a b 2 := by
  have hδ : 0<min (u-a) (b-v) := lt_min (sub_pos.mpr hu) (sub_pos.mpr hv)
  have h : Tendsto (fun n=>(S n).μ*Real.pi*(m:ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul (tendsto_const_nhds (x:=(m:ℝ)))
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with n hn
  have ep := mul_pos (S n).μ_pos Real.pi_pos
  have A := hn.trans_le (min_le_left _ _)
  have B := hn.trans_le (min_le_right _ _)
  intro p hp
  refine ⟨hp.1,?_⟩
  have lo : (a-c n)/((S n).μ*Real.pi)≤ -(m:ℝ) :=
    (div_le_iff₀ ep).2 (by nlinarith [(hc n).1])
  have hi : (m:ℝ)≤(b-c n)/((S n).μ*Real.pi) :=
    (le_div_iff₀ ep).2 (by nlinarith [(hc n).2])
  exact ⟨lo.trans hp.2.1,hp.2.2.trans hi⟩

/-- The actual same-centre full-period estimate (6.10) passes to a
measurable local L¹ limit of the oriented Q fields. The conclusion
is exactly the weighted hypothesis of the harmonic Liouville
theorem. No harmonicity or subsequence is manufactured here. -/
theorem orientedMicroscopicQ_weighted_limit_integrable
    (S : ℕ→Space) (T : ∀ n,GlobalTwist (S n)) (c : ℕ→ℝ)
    {a b u v C : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<Real.pi)
    (hu : a<u) (hv : v<b) (hc : ∀ n,c n∈Icc u v)
    (hlim : Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (hBound : ∀ n,(∫ p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      (|microscopicP (S n) (T n) (c n) (microscopicEuclidean p)|+
        |microscopicQ (S n) (T n) (c n) (microscopicEuclidean p)|))≤C)
    (Q : OrbitPlane→ℝ) (hQ : Measurable Q)
    (hQloc : ∀ m,IntegrableOn Q (microscopicExhaustionRect m) volume)
    (hDiff : ∀ m,∀ᶠ n in atTop,IntegrableOn (fun p=>|orientedMicroscopicOrbitQ (S n) (T n) (c n) p-Q p|)
      (microscopicExhaustionRect m) volume)
    (hLocal : ∀ m,Tendsto (fun n=>∫ p in microscopicExhaustionRect m,
      |orientedMicroscopicOrbitQ (S n) (T n) (c n) p-Q p|) atTop (𝓝 0)) :
    IntegrableOn (fun p:OrbitPlane=>|Q p|/(1+p.2^2)) (Icc (0:ℝ) 2 ×ˢ univ) volume := by
  let P := fun n=>orientedMicroscopicOrbitP (S n) (T n) (c n)
  let q := fun n=>orientedMicroscopicOrbitQ (S n) (T n) (c n)
  have hWi : ∀ m,∀ᶠ n in atTop,
      IntegrableOn (fun p=>microscopicWeight p.2*|q n p|) (microscopicExhaustionRect m) volume ∧
      (∫ p in microscopicExhaustionRect m,microscopicWeight p.2*|q n p|)≤C := by
    intro m
    filter_upwards [microscopicRect_eventually_contains S c hu hv hc hlim m] with n hn
    let F := fun p=>microscopicWeight p.2*(|P n p|+|q n p|)
    let R := microscopicRect (S n) (c n) a b 2
    have hi : IntegrableOn F R volume := orientedMicroscopicLog_integrable (S n) (T n) (c n) ha hb
    have hF (p : OrbitPlane) : 0≤F p :=
      mul_nonneg (microscopicWeight_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hle (p : OrbitPlane) : microscopicWeight p.2*|q n p|≤F p :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg (P n p))) (microscopicWeight_pos _).le
    have hj : IntegrableOn (fun p=>microscopicWeight p.2*|q n p|) (microscopicExhaustionRect m) volume := by
      have Hm := (microscopicWeight_continuous.measurable.comp measurable_snd).mul
        (continuous_abs.measurable.comp (orientedMicroscopicOrbitQ_measurable (S n) (T n) (c n)))
      apply (hi.mono_set hn).mono' Hm.aestronglyMeasurable
      filter_upwards with p
      change ‖microscopicWeight p.2*|q n p|‖≤F p
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (microscopicWeight_pos _).le (abs_nonneg _))]
      exact hle p
    refine ⟨hj,?_⟩
    apply (integral_mono hj (hi.mono_set hn) hle).trans
    apply (setIntegral_mono_set hi (Eventually.of_forall hF) hn.eventuallySubset).trans
    let ell := (S n).μ*Real.pi
    have ep : 0<ell := mul_pos (S n).μ_pos Real.pi_pos
    have e1 : c n+ell*((a-c n)/ell)=a := by field_simp [ep.ne'];ring
    have e2 : c n+ell*((b-c n)/ell)=b := by field_simp [ep.ne'];ring
    have E := orientedMicroscopicLog_integral (S n) (T n) (c n)
      (a:=(a-c n)/ell) (b:=(b-c n)/ell)
      (div_le_div_of_nonneg_right (sub_le_sub_right hab _) ep.le)
      (by change 0<c n+ell*((a-c n)/ell);rw [e1];exact ha)
      (by change c n+ell*((b-c n)/ell)<Real.pi;rw [e2];exact hb)
      microscopicWeight microscopicWeight_continuous
    change (∫ p in R,F p)=(∫ p in R,microscopicWeight p.2*
      (|microscopicP (S n) (T n) (c n) (microscopicEuclidean p)|+
        |microscopicQ (S n) (T n) (c n) (microscopicEuclidean p)|)) at E
    rw [E]
    exact hBound n
  have H := microscopicWeightedLimit_integrable q Q hQ hQloc hDiff hLocal hWi
  convert H using 1
  funext p
  unfold microscopicWeight
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
