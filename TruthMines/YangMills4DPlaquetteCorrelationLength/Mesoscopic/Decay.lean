module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.RestrictedMoments

/-!
# Slow plaquette decay at every time after removing the entire stationary component

A small decay rate inferred from positive correlations could come from
a nonzero plateau. Restrict the original measure to transfer parameters
strictly below one. Its moments decay and are still log-convex.

The weak-coupling question in Chatterjee, *Yang–Mills for probabilists*,
Problem 5.1 (second limit) concerns the full connected correlation.
Here we strengthen the axial result by bounding the rate even after
subtracting its asymptotic value. This agrees with the full rate when
that value vanishes. A positive plateau gives full rate zero automatically.

| Parameter | Scope here |
| --- | --- |
| Group and observable | SU(N), N ≥ 2, real trace (full trace for N = 2) |
| Geometry | fixed magnetic (1,2) plaquette, time separation |
| Limits | growing periodic tori, even time only |
| At fixed sufficiently large β | existence of the rate, possibly zero |
| As β grows | rate tends to zero even after plateau subtraction |

General directions, finite-cube boundary conditions, fixed-coupling
mass-gap positivity and the continuum theory remain open here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- Quantitative lower bound at every separation and time-asymptotic
rate for the same remainder. The time plateau is at most B⁸. -/
def DecayBound (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (c B : ℝ) : Prop :=
  ∃ a M : ℝ, 0 ≤ a ∧ a ≤ B ^ 8 ∧ Tendsto (plaquetteAxialCorrelator β μ) atTop (𝓝 a) ∧
    (∀ n, a < plaquetteAxialCorrelator β μ n) ∧
    (∀ n : ℕ, c * Real.exp (-(n : ℝ) * B) ≤
      ((n : ℝ) + 1) ^ 8 * (plaquetteAxialCorrelator β μ n - a)) ∧
    0 ≤ M ∧ M ≤ B ∧
    Tendsto (fun n : ℕ => -Real.log (plaquetteAxialCorrelator β μ n - a) / n) atTop (𝓝 M)

/-- A resolved band and an upper bound for the stationary atom. -/
private def Resolved (ν : Measure unitInterval) (c : ℝ) (r : ℕ) : Prop :=
  c ≤ (r : ℝ) ^ 8 * ν.real (band r 0 1) ∧ (r : ℝ) ^ 8 * ν.real {1} ≤ 1

private theorem decay_of_weight (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)
    {j R : ℕ} (hj : 0 < j) (hR : j ≤ R) {B c : ℝ} (hB : 1 / (R : ℝ) ≤ B) (hc : 0 < c)
    (hw : ∀ r : ℕ, j ≤ r → r ≤ R → Resolved (plaquetteMeasure hμ hβ) c r) :
    DecayBound β μ (c * Real.exp (-1) / (j : ℝ) ^ 8) B := by
  let ν := plaquetteMeasure hμ hβ
  let a := ν.real {1}
  have hc' (n : ℕ) : plaquetteAxialCorrelator β μ n = decaying ν n + a :=
    (plaquette_moment hμ hβ n).symm.trans (split_moment ν n)
  have hp : 0 < ν.real (band R 0 1) :=
    pos_of_mul_pos_right (hc.trans_le (hw R hR le_rfl).1) (by positivity)
  obtain ⟨hpos, M, hM, hle, ht⟩ := decay_rate_of_band hp
  refine ⟨a, M, measureReal_nonneg, ?_, ?_, ?_, ?_, hM, hle.trans hB, ?_⟩
  · have hr : (0 : ℝ) < R := Nat.cast_pos.mpr (hj.trans_le hR)
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hB 8)
    rw [div_pow, one_pow, le_div_iff₀ (by positivity), mul_comm]
    exact (hw R hR le_rfl).2
  · have hs := (tending_to_zero ν).add_const a
    rw [zero_add] at hs
    exact hs.congr fun n => (hc' n).symm
  · intro n
    rw [hc']
    exact lt_add_of_pos_left _ (hpos n)
  · intro n
    rw [hc', add_sub_cancel_right]
    exact all_time_lower hj hR hB hc.le (fun r hl hu => (hw r hl hu).1) n
  · simp_rw [hc', add_sub_cancel_right]
    exact ht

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

/-!
## Uniform band estimates

If no window j ≤ r ≤ 1/(j δ^(2/15)) worked, then bad separations
with j → ∞ would form an admissible scale. This would contradict the
positive-band limit and the vanishing scaled plateau on that scale.
-/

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

private theorem resolved_limit (hN : 2 ≤ N) {β : ℕ → ℝ} {r : ℕ → ℕ}
    (h : Scale β r) {μ : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k)) (hb : ∀ k, 0 ≤ β k) :
    ∀ᶠ k in atTop, Resolved (plaquetteMeasure (hμ k) (hb k))
      (amplitude N / 80640) (r k) := by
  obtain ⟨hp, ht⟩ := positive_band_limit hN h hμ hb le_rfl zero_lt_one
  have h0 := low_energy_limit hN h hμ hb (le_refl (0 : ℝ))
  have hs (m : ℕ) : {t : unitInterval | Real.exp (-0 / (m : ℝ)) ≤ t.val} = {1} := by
    ext t
    simp only [Set.mem_ofPred_eq, neg_zero, zero_div, Real.exp_zero, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (le_antisymm t.property.2 h), fun h => by subst t; exact le_rfl⟩
  simp_rw [hs, zero_pow (by decide : 8 ≠ 0), zero_div, mul_zero] at h0
  have ha : amplitude N / 80640 < amplitude N * (((1 : ℝ) ^ 8 - 0 ^ 8) / 40320) := by
    norm_num
    linarith only [amplitude_pos hN]
  filter_upwards [ht.eventually (Ici_mem_nhds ha), h0.eventually (Iic_mem_nhds zero_lt_one)]
    with k h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem uniform_window (hN : 2 ≤ N) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)
        (hb : 0 ≤ β) (r : ℕ), j ≤ r → (r : ℝ) ^ 15 * rate β ^ 2 ≤ (1 / (j : ℝ)) ^ 15 →
        Resolved (plaquetteMeasure hμ hb) (amplitude N / 80640) r := by
  by_contra! h
  have bad (k : ℕ) : ∃ (b : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (r : ℕ)
      (hμ : IsEvenTimePeriodicLimit N b μ) (hb : 0 ≤ b),
      (k : ℝ) ≤ b ∧ k + 1 ≤ r ∧ (r : ℝ) ^ 15 * rate b ^ 2 ≤ (1 / ((k + 1 : ℕ) : ℝ)) ^ 15 ∧
      ¬ Resolved (plaquetteMeasure hμ hb) (amplitude N / 80640) r := by
    obtain ⟨b, ⟨μ, hμ, hb, r, hr, hs, hf⟩, hk⟩ :=
      ((h _ (Nat.succ_pos k)).and_eventually (eventually_ge_atTop (k : ℝ))).exists
    exact ⟨b, μ, r, hμ, hb, hk, hr, hs, hf⟩
  choose β μ r hμ hb hk hr hs hf using bad
  obtain ⟨k, hw⟩ := (resolved_limit hN (small_sequence hk hr hs) hμ hb).exists
  exact hf k hw

/-- For all sufficiently large β, uniformly over the choice of the periodic
limit, the remainder is strictly positive at every time n. It is bounded
below by c exp(−nB)/(n+1)⁸ and has a time-asymptotic exponential rate
between zero and B, where B = C (log β)^(2/15) β^(−1/360). The time
plateau itself is at most B⁸. -/
theorem nonstationary_rate (hN : 2 ≤ N) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, IsEvenTimePeriodicLimit N β μ →
        DecayBound β μ c (C * inverseScale β) := by
  obtain ⟨j, hj, hw⟩ := uniform_window hN
  have ht := inverseScale_zero.const_mul ((j : ℝ) ^ 2)
  rw [mul_zero] at ht
  have hc : 0 < amplitude N / 80640 := div_pos (amplitude_pos hN) (by norm_num)
  refine ⟨amplitude N / 80640 * Real.exp (-1) / (j : ℝ) ^ 8, 2 * j,
    by positivity, by positivity, ?_⟩
  filter_upwards [hw, eventually_gt_atTop (Real.exp 1), ht.eventually
    (Iic_mem_nhds zero_lt_one)] with β h he hs
  intro μ hμ
  have hb := ((Real.exp_pos 1).trans he).le
  obtain ⟨R, hR, hl, hu⟩ := choose_radius he hj hs
  refine decay_of_weight hμ hb hj hR hu hc fun r hr hr' => h hμ hb r hr (le_trans ?_ hl)
  gcongr

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
