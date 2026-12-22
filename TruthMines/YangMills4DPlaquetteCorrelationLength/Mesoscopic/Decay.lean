module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Theorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the entire stationary component

A small decay rate inferred from positive correlations could come from
a nonzero plateau. Restrict the original measure to transfer parameters
strictly below one. Its moments decay and are still log-convex.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

/-- The complement of the stationary transfer value. -/
def moving : Set unitInterval := {t | t.val < 1}

theorem measurable_moving : MeasurableSet moving :=
  measurableSet_lt measurable_subtype_coe measurable_const

def decaying (ν : Measure unitInterval) (n : ℕ) :=
  ∫ t in moving, t.val ^ n ∂ν

variable (ν : Measure unitInterval) [IsFiniteMeasure ν]

private theorem power_int (n : ℕ) : Integrable (fun t : unitInterval => t.val ^ n) ν :=
  (continuous_subtype_val.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem split_moment (n : ℕ) :
    (∫ t, t.val ^ n ∂ν) = decaying ν n + ν.real {1} := by
  have he : movingᶜ = ({1} : Set unitInterval) := by
    ext t
    simp only [moving, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (le_antisymm t.property.2 h), fun h => by subst t; exact le_rfl⟩
  rw [← integral_add_compl measurable_moving (power_int ν n), he]
  have hs : Set.EqOn (fun t : unitInterval => t.val ^ n) (fun _ => (1 : ℝ)) {1} := by
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    simp [ht]
  rw [setIntegral_congr_fun (measurableSet_singleton _) hs, setIntegral_const]
  simp [decaying]

theorem tending_to_zero : Tendsto (decaying ν) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := ν.restrict moving)
    (F := fun n : ℕ => fun t : unitInterval => t.val ^ n) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ))
    (fun n => (power_int _ n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (pow_nonneg t.property.1 _)]
      exact pow_le_one₀ t.property.1 t.property.2)
    (by
      filter_upwards [ae_restrict_mem measurable_moving] with t ht
      exact tendsto_pow_atTop_nhds_zero_of_lt_one t.property.1 ht)
  rw [integral_zero] at h
  exact h

theorem decay_antitone (n : ℕ) : decaying ν (n + 1) ≤ decaying ν n := by
  apply integral_mono (power_int _ _) (power_int _ _)
  intro t
  dsimp only
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg t.property.1 n) t.property.2

private theorem square_integral (n : ℕ) (a b : ℝ) :
    0 ≤ a ^ 2 * decaying ν (n + 2) - 2 * a * b * decaying ν (n + 1) + b ^ 2 * decaying ν n := by
  let P := ν.restrict moving
  have hi : Integrable (fun t : unitInterval => a ^ 2 * t.val ^ (n + 2) -
      2 * a * b * t.val ^ (n + 1)) P :=
    ((power_int P _).const_mul _).sub ((power_int P _).const_mul _)
  unfold decaying
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((power_int P _).const_mul _) ((power_int P _).const_mul _),
    ← integral_add hi ((power_int P _).const_mul _)]
  refine integral_nonneg fun t => ?_
  have ht := mul_nonneg (pow_nonneg t.property.1 n) (sq_nonneg (a * t.val - b))
  dsimp only
  change (0 : ℝ) ≤ _
  rw [pow_add t.val n 2, pow_succ t.val n]
  linarith only [ht]

theorem decay_log_convex (hp : ∀ n, 0 < decaying ν n) (n : ℕ) (hn : 1 ≤ n) :
    decaying ν n ^ 2 ≤ decaying ν (n - 1) * decaying ν (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  apply le_of_mul_le_mul_left _ (hp k)
  have hs := square_integral ν k (decaying ν k) (decaying ν (k + 1))
  simp only [Nat.succ_eq_add_one]
  linarith only [hs]

theorem band_lower (r n : ℕ) :
    ν.real (band r 0 1) * Real.exp (-1 / (r : ℝ)) ^ n ≤ decaying ν n := by
  let E := band r 0 1
  have hs : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have he : E ⊆ moving := fun t ht => by
    change t.val < 1
    simpa using ht.2
  rw [← smul_eq_mul, ← setIntegral_const]
  refine le_trans ?_ (setIntegral_mono_set (s := E) (t := moving) (power_int ν n).integrableOn
    (Eventually.of_forall fun t => pow_nonneg t.property.1 _) (Eventually.of_forall he))
  exact setIntegral_mono_on (integrableOn_const (by simp)) (power_int ν n).integrableOn hs
    fun t ht => pow_le_pow_left₀ (Real.exp_pos _).le ht.1 _

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

/-!
## A bound on the decay rate after plateau subtraction

Every positive band of weight w at energy at most 1/r contributes
at least w exp(−n/r) at time n. Here r is fixed while n tends to
infinity. The resulting rate bound is independent of w.
-/

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ν : Measure unitInterval} [IsFiniteMeasure ν] {r : ℕ}

private theorem rate_le (hp : 0 < ν.real (band r 0 1)) {M : ℝ}
    (ht : Tendsto (fun n : ℕ => -Real.log (decaying ν n) / n) atTop (𝓝 M)) :
    M ≤ 1 / (r : ℝ) := by
  let w := ν.real (band r 0 1)
  have hg : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv := (tendsto_const_nhds (x := -Real.log w) |>.div_atTop hg).add_const (1 / (r : ℝ))
  rw [zero_add] at hv
  apply le_of_tendsto_of_tendsto ht hv
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb := Real.log_le_log (mul_pos hp (pow_pos (Real.exp_pos _) n)) (band_lower ν r n)
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow, Real.log_exp, neg_div] at hb
  change _ ≤ -Real.log w / n + 1 / (r : ℝ)
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  unfold w
  linarith only [hb]

theorem decay_rate_of_band (hp : 0 < ν.real (band r 0 1)) :
    (∀ n, 0 < decaying ν n) ∧ ∃ M : ℝ, 0 ≤ M ∧ M ≤ 1 / r ∧
      Tendsto (fun n : ℕ => -Real.log (decaying ν n) / n) atTop (𝓝 M) := by
  have hpos (n : ℕ) : 0 < decaying ν n :=
    (mul_pos hp (pow_pos (Real.exp_pos _) n)).trans_le (band_lower ν r n)
  obtain ⟨_, _, q, hq, hq1, _, ht, _⟩ := logConvex_antitone_pos_and_rate_le
    (decay_antitone ν) (decay_log_convex ν hpos) le_rfl (hpos 1)
  exact ⟨hpos, -Real.log q, neg_nonneg.mpr (Real.log_nonpos hq.le hq1), rate_le hp ht, ht⟩

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- Rate bound for the part of the actual correlation tending to zero.
The plateau itself may be nonzero. -/
def DecayBound (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (B : ℝ) : Prop :=
  ∃ a M : ℝ, 0 ≤ a ∧ Tendsto (plaquetteAxialCorrelator β μ) atTop (𝓝 a) ∧
    (∀ n, a < plaquetteAxialCorrelator β μ n) ∧ 0 ≤ M ∧ M ≤ B ∧
    Tendsto (fun n : ℕ => -Real.log (plaquetteAxialCorrelator β μ n - a) / n) atTop (𝓝 M)

theorem decay_of_weight (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)
    (hp : 0 < (plaquetteMeasure hμ hβ).real (band r 0 1))
    {B : ℝ} (hB : 1 / (r : ℝ) ≤ B) : DecayBound β μ B := by
  let ν := plaquetteMeasure hμ hβ
  let a := ν.real {1}
  have hc (n : ℕ) : plaquetteAxialCorrelator β μ n = decaying ν n + a :=
    (plaquette_moment hμ hβ n).symm.trans (split_moment ν n)
  obtain ⟨hpos, M, hM, hle, ht⟩ := decay_rate_of_band hp
  refine ⟨a, M, measureReal_nonneg, ?_, ?_, hM, hle.trans hB, ?_⟩
  · have hs := (tending_to_zero ν).add_const a
    rw [zero_add] at hs
    exact hs.congr fun n => (hc n).symm
  · intro n
    rw [hc]
    exact lt_add_of_pos_left _ (hpos n)
  · simp_rw [hc, add_sub_cancel_right]
    exact ht

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

/-!
## Choosing a separation along a putative sequence of exceptions

If the decay rate exceeded all multiples of δ^(2/15), choose a
separation just below 1/(k δ^(2/15)). The spectrum there is already
resolved, yet this separation still contradicts the proposed rate.
-/

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

/-- Upper-bound scale for the inverse correlation length in lattice units. -/
def inverseScale (β : ℝ) := rate β ^ ((2 : ℝ) / 15)

theorem inverseScale_zero : Tendsto inverseScale atTop (𝓝 0) := by
  have h := rate_tendsto.rpow_const (p := (2 : ℝ) / 15) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (2 : ℝ) / 15 ≠ 0)] at h
  exact h

private theorem inverseScale_pow {β : ℝ} (hb : Real.exp 1 < β) :
    inverseScale β ^ 15 = rate β ^ 2 := by
  rw [inverseScale, ← Real.rpow_mul_natCast (rate_positive hb).le]
  norm_num

theorem choose_radius {β : ℝ} (hb : Real.exp 1 < β) {n : ℕ} (hn : 0 < n)
    (hh : (n : ℝ) ^ 2 * inverseScale β ≤ 1) :
    ∃ r : ℕ, n ≤ r ∧ (r : ℝ) ^ 15 * rate β ^ 2 ≤ (1 / (n : ℝ)) ^ 15 ∧
      1 / (r : ℝ) ≤ 2 * n * inverseScale β := by
  have hs : 0 < inverseScale β := by unfold inverseScale; have := rate_positive hb; positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let x : ℝ := 1 / (n * inverseScale β)
  let r := ⌊x⌋₊
  have hx : n ≤ r := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity), ← mul_assoc, ← sq]
    exact hh
  have hl : (r : ℝ) * inverseScale β ≤ 1 / n := by
    rw [le_div_iff₀ hn', mul_right_comm, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by unfold x; positivity : 0 ≤ x))
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (hn.trans_le hx)
  refine ⟨r, hx, ?_, ?_⟩
  · rw [← inverseScale_pow hb, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hl _
  · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (hn.trans_le hx)
    have h2 : x ≤ 2 * r := (Nat.lt_floor_add_one x).le.trans (by
      change (r : ℝ) + 1 ≤ 2 * r
      linarith only [h1])
    rw [div_le_iff₀ hr]
    unfold x at h2
    rw [div_le_iff₀ (by positivity)] at h2
    linarith only [h2]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

/-!
## Slow exponential decay after subtracting the full time plateau

This concerns the original real plaquette channel of the four-dimensional
Wilson law. The time-asymptotic rate is bounded uniformly over even-time
periodic thermodynamic limits. The upper bound tends to zero in lattice
units. It allows a zero rate at fixed coupling and says nothing about a
positive physical gap after renormalization.
-/

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ}

private theorem resolved_weight (hN : 2 ≤ N) {β : ℕ → ℝ} {r : ℕ → ℕ}
    (h : Scale β r) {μ : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k)) (hb : ∀ k, 0 ≤ β k) :
    ∀ᶠ k in atTop, 0 < (plaquetteMeasure (hμ k) (hb k)).real (band (r k) 0 1) := by
  obtain ⟨hp, ht⟩ := positive_band_limit hN h hμ hb le_rfl zero_lt_one
  filter_upwards [ht.eventually (lt_mem_nhds hp)] with k hk
  exact pos_of_mul_pos_right hk (by positivity)

private theorem small_sequence {β : ℕ → ℝ} {r : ℕ → ℕ}
    (hb : ∀ k : ℕ, (k : ℝ) ≤ β k) (hr : ∀ k, k + 1 ≤ r k)
    (hs : ∀ k, (r k : ℝ) ^ 15 * rate (β k) ^ 2 ≤ (1 / ((k + 1 : ℕ) : ℝ)) ^ 15) :
    Scale β r := by
  have hg : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have ht := (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hg).pow 15
  rw [zero_pow (by decide : 15 ≠ 0)] at ht
  exact ⟨tendsto_atTop_mono hb tendsto_natCast_atTop_atTop,
    tendsto_atTop_mono hr (tendsto_add_atTop_nat 1),
    squeeze_zero (fun k => by positivity) hs ht⟩

/-- The decaying remainder is strictly positive at every time and has
an asymptotic exponential rate between zero and C_N δ^(2/15). Here
δ=log β / β^(1/48), so the order is (log β)^(2/15) / β^(1/360).
The limit in time is taken at fixed β first. -/
theorem nonstationary_rate (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, IsEvenTimePeriodicLimit N β μ →
        DecayBound β μ (C * inverseScale β) := by
  by_contra! h
  have bad (k : ℕ) : ∃ (b : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N)),
      (k : ℝ) ≤ b ∧ Real.exp 1 < b ∧ ((k + 1 : ℕ) : ℝ) ^ 2 * inverseScale b ≤ 1 ∧
      IsEvenTimePeriodicLimit N b μ ∧ ¬ DecayBound b μ (2 * (k + 1 : ℕ) * inverseScale b) := by
    have ht := inverseScale_zero.const_mul (((k + 1 : ℕ) : ℝ) ^ 2)
    rw [mul_zero] at ht
    have hf := h (2 * ((k + 1 : ℕ) : ℝ)) (by positivity)
    obtain ⟨b, ⟨μ, hμ, hbad⟩, hk, he, hs⟩ :=
      (hf.and_eventually ((eventually_ge_atTop (k : ℝ)).and
        ((eventually_gt_atTop (Real.exp 1)).and (ht.eventually (Iic_mem_nhds zero_lt_one))))).exists
    exact ⟨b, μ, hk, he, hs, hμ, hbad⟩
  choose β μ hk he hs hμ hbad using bad
  choose r hr hl hu using fun k => choose_radius (he k) (Nat.succ_pos k) (hs k)
  have hb : ∀ k, 0 ≤ β k := fun k => (Nat.cast_nonneg k).trans (hk k)
  have hw := resolved_weight hN (small_sequence hk hr hl) hμ hb
  obtain ⟨k, hpos⟩ := hw.exists
  exact hbad k (decay_of_weight (hμ k) (hb k) hpos (hu k))

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
