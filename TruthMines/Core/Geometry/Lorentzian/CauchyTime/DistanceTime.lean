module

public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.DistanceOrder
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.DistanceSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A continuous strictly increasing time from the actual distance

The positive past and future sums of true distances to countably many
dense events replace volume functions. The logarithmic ratio uses the
same endpoint behavior as Geroch's time construction. Causal closedness
gives a separating dense event even for distinct null-related points.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} (T : TimeOrientation G) (u : ℕ → M)

/-- Weighted actual proper-time distances from dense past events. -/
def pastDistanceMass (p : M) : ℝ := distanceSum (fun n => realTimeSeparation T (u n) p)

/-- Weighted actual proper-time distances to dense future events. -/
def futureDistanceMass (p : M) : ℝ := distanceSum (fun n => realTimeSeparation T p (u n))

/-- Real time is the logarithmic ratio of past and future distance
masses. Its denominator and numerator are positive everywhere for
dense event sequences in globally hyperbolic spacetimes. -/
def distanceTime (p : M) : ℝ := Real.log (pastDistanceMass T u p / futureDistanceMass T u p)

variable {T u}
variable (strong : T.StronglyCausal)
variable (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
variable (dense : DenseRange u)
include strong compact dense

theorem pastDistanceMass_pos (p : M) : 0 < pastDistanceMass T u p := by
  let A : Set M := {x | T.Chronological x p}
  have oA : IsOpen A := T.isOpen_chronological.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨x,_,hx⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological p).2 univ Filter.univ_mem
  obtain ⟨i,hi⟩ := dense.exists_mem_open oA ⟨x,hx⟩
  exact distanceSum_pos (fun _ => ENNReal.toReal_nonneg)
    ((globallyHyperbolic_realTimeSeparation_pos_iff strong compact).2 hi)

theorem futureDistanceMass_pos (p : M) : 0 < futureDistanceMass T u p := by
  let A : Set M := {x | T.Chronological p x}
  have oA : IsOpen A := T.isOpen_chronological.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨x,_,hx⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological p).1 univ Filter.univ_mem
  obtain ⟨i,hi⟩ := dense.exists_mem_open oA ⟨x,hx⟩
  exact distanceSum_pos (fun _ => ENNReal.toReal_nonneg)
    ((globallyHyperbolic_realTimeSeparation_pos_iff strong compact).2 hi)

omit dense in
theorem pastDistanceMass_mono {p q : M} (h : T.Causal p q) :
    pastDistanceMass T u p ≤ pastDistanceMass T u q :=
  distanceSum_mono (fun _ => ENNReal.toReal_nonneg) (fun n =>
    ENNReal.toReal_mono (globallyHyperbolic_timeSeparation_finite strong compact (u n) q)
      (timeSeparation_mono_right h))

omit dense in
theorem futureDistanceMass_antitone {p q : M} (h : T.Causal p q) :
    futureDistanceMass T u q ≤ futureDistanceMass T u p :=
  distanceSum_mono (fun _ => ENNReal.toReal_nonneg) (fun n =>
    ENNReal.toReal_mono (globallyHyperbolic_timeSeparation_finite strong compact p (u n))
      (timeSeparation_mono_left h))

/-- Even for null-related distinct events the past distance mass
strictly increases, because a dense event can be chosen in the past
of the later point but outside the causal past of the earlier point. -/
theorem pastDistanceMass_strict {p q : M} (neq : p ≠ q) (h : T.Causal p q) :
    pastDistanceMass T u p < pastDistanceMass T u q := by
  have notqp : ¬ T.Causal q p := fun hqp => neq (stronglyCausal_antisymm strong h hqp)
  let O : Set M := {x | ¬ T.Causal x p}
  have oO : IsOpen O := (globallyHyperbolic_isClosed_causal strong compact).isOpen_compl.preimage
    (continuous_id.prodMk continuous_const)
  have oq : q ∈ O := notqp
  let A : Set M := {x | T.Chronological x q}
  have oA : IsOpen A := T.isOpen_chronological.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨x,hx,hxq⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological q).2 O (oO.mem_nhds oq)
  obtain ⟨i,hi⟩ := dense.exists_mem_open (oO.inter oA) ⟨x,hx,hxq⟩
  have zero : realTimeSeparation T (u i) p = 0 := by
    rw [realTimeSeparation,timeSeparation_of_not_causal hi.1,ENNReal.toReal_zero]
  have pos : 0 < realTimeSeparation T (u i) q :=
    (globallyHyperbolic_realTimeSeparation_pos_iff strong compact).2 hi.2
  refine distanceSum_strict (fun _ => ENNReal.toReal_nonneg) ?_ zero pos
  intro n
  exact ENNReal.toReal_mono (globallyHyperbolic_timeSeparation_finite strong compact (u n) q)
    (timeSeparation_mono_right h)

omit dense in
theorem pastDistanceMass_continuous : Continuous (pastDistanceMass T u) := by
  apply distanceSum_continuous
  · intro n
    exact (globallyHyperbolic_realDistance_continuous strong compact).comp
      (continuous_const.prodMk continuous_id)
  · intro n x
    exact ENNReal.toReal_nonneg

omit dense in
theorem futureDistanceMass_continuous : Continuous (futureDistanceMass T u) := by
  apply distanceSum_continuous
  · intro n
    exact (globallyHyperbolic_realDistance_continuous strong compact).comp
      (continuous_id.prodMk continuous_const)
  · intro n x
    exact ENNReal.toReal_nonneg

/-- Joint distance continuity and the uniformly summable construction
give an actual continuous time function on the whole manifold. -/
theorem distanceTime_continuous : Continuous (distanceTime T u) := by
  have pos (x : M) := div_pos (pastDistanceMass_pos strong compact dense x)
    (futureDistanceMass_pos strong compact dense x)
  exact (Continuous.div (pastDistanceMass_continuous strong compact)
    (futureDistanceMass_continuous strong compact) (fun x => (futureDistanceMass_pos strong compact dense x).ne')).log
      (fun x => (pos x).ne')

/-- This time is strictly increasing on all distinct native causal
pairs (not only chronological pairs). -/
theorem distanceTime_strict {p q : M} (neq : p ≠ q) (h : T.Causal p q) :
    distanceTime T u p < distanceTime T u q := by
  have Pp := pastDistanceMass_pos strong compact dense p
  have Fp := futureDistanceMass_pos strong compact dense p
  have Fq := futureDistanceMass_pos strong compact dense q
  have P := pastDistanceMass_strict strong compact dense neq h
  have F := futureDistanceMass_antitone (u := u) strong compact h
  apply Real.log_lt_log (div_pos Pp Fp)
  apply (div_lt_div_iff₀ Fp Fq).2
  exact (mul_le_mul_of_nonneg_left F Pp.le).trans_lt (mul_lt_mul_of_pos_right P Fp)

omit strong compact dense [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem futureDistanceMass_tendsto_zero {ι : Type*} {l : Filter ι} {γ : ι → M}
    (escape : ∀ n : ℕ, ∀ᶠ t in l, ¬ T.Causal (γ t) (u n)) :
    Tendsto (fun t => futureDistanceMass T u (γ t)) l (𝓝 0) := by
  apply distanceSum_tendsto_zero (d := fun t n => realTimeSeparation T (γ t) (u n)) (fun _ _ => ENNReal.toReal_nonneg)
  intro n
  filter_upwards [escape n] with t h
  rw [realTimeSeparation,timeSeparation_of_not_causal h,ENNReal.toReal_zero]

omit strong compact dense [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem pastDistanceMass_tendsto_zero {ι : Type*} {l : Filter ι} {γ : ι → M}
    (escape : ∀ n : ℕ, ∀ᶠ t in l, ¬ T.Causal (u n) (γ t)) :
    Tendsto (fun t => pastDistanceMass T u (γ t)) l (𝓝 0) := by
  apply distanceSum_tendsto_zero (d := fun t n => realTimeSeparation T (u n) (γ t)) (fun _ _ => ENNReal.toReal_nonneg)
  intro n
  filter_upwards [escape n] with t h
  rw [realTimeSeparation,timeSeparation_of_not_causal h,ENNReal.toReal_zero]

/-- Wherever events eventually remain to the causal future of a
fixed event and the future distance mass tends to zero, the time
tends to positive infinity. -/
theorem distanceTime_tendsto_atTop {ι : Type*} {l : Filter ι} {γ : ι → M}
    {p : M} (above : ∀ᶠ t in l, T.Causal p (γ t))
    (vanish : Tendsto (fun t => futureDistanceMass T u (γ t)) l (𝓝 0)) :
    Tendsto (fun t => distanceTime T u (γ t)) l atTop := by
  apply tendsto_atTop.2
  intro b
  have hp := pastDistanceMass_pos strong compact dense p
  have δpos := div_pos hp (Real.exp_pos b)
  have small := (tendsto_order.1 vanish).2 _ δpos
  filter_upwards [small,above] with t small ht
  have F := futureDistanceMass_pos strong compact dense (γ t)
  have P := pastDistanceMass_pos strong compact dense (γ t)
  have leP := pastDistanceMass_mono (u := u) strong compact ht
  apply le_of_lt
  apply (Real.lt_log_iff_exp_lt (div_pos P F)).2
  apply (lt_div_iff₀ F).2
  have lt := (lt_div_iff₀ (Real.exp_pos b)).1 small
  linarith only [lt,leP]

/-- The dual past condition forces the same time to negative infinity. -/
theorem distanceTime_tendsto_atBot {ι : Type*} {l : Filter ι} {γ : ι → M}
    {p : M} (below : ∀ᶠ t in l, T.Causal (γ t) p)
    (vanish : Tendsto (fun t => pastDistanceMass T u (γ t)) l (𝓝 0)) :
    Tendsto (fun t => distanceTime T u (γ t)) l atBot := by
  apply tendsto_atBot.2
  intro b
  have hp := futureDistanceMass_pos strong compact dense p
  have δpos := mul_pos hp (Real.exp_pos b)
  have small := (tendsto_order.1 vanish).2 _ δpos
  filter_upwards [small,below] with t small ht
  have F := futureDistanceMass_pos strong compact dense (γ t)
  have P := pastDistanceMass_pos strong compact dense (γ t)
  have leF := futureDistanceMass_antitone (u := u) strong compact ht
  apply le_of_lt
  apply (Real.log_lt_iff_lt_exp (div_pos P F)).2
  apply (div_lt_iff₀ F).2
  exact small.trans_le (by simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right leF (Real.exp_pos b).le)

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
