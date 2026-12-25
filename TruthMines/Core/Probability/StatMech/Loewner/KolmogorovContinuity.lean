module

public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Kolmogorov's continuity criterion on the half-line

A process `X` on `[0, ∞)` with values in a complete metric space and with
`E d(X_s, X_t) ^ p ≤ M |s - t| ^ q` for some `p > 0` and `q > 1` has a modification with continuous
paths (`exists_continuous_modification`).

The modification is the limit of `X` along the dyadic numbers `⌊2 ^ n t⌋ / 2 ^ n`. The increments of
`X` between neighbours in `2 ^ (-n) ℕ ∩ [0, N]` are at most `C ρ ^ n` for some `ρ < 1`, so the limit
exists locally uniformly in `t`, and it is continuous.

Reference: D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
Theorem I.2.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The largest multiple of `2 ^ (-n)` which is at most `t`. -/
noncomputable def dyadicFloor (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ⌊2 ^ n * t⌋₊ / 2 ^ n

theorem dyadicFloor_le (n : ℕ) (t : ℝ≥0) : dyadicFloor n t ≤ t := by
  rw [dyadicFloor, div_le_iff₀ (by positivity), mul_comm t]
  exact Nat.floor_le zero_le

theorem le_dyadicFloor_add (n : ℕ) (t : ℝ≥0) : t ≤ dyadicFloor n t + (2 ^ n)⁻¹ := by
  rw [dyadicFloor, ← one_div, ← add_div, le_div_iff₀ (by positivity), mul_comm t]
  exact (Nat.lt_floor_add_one _).le

theorem edist_dyadicFloor_le (n : ℕ) (t : ℝ≥0) :
    edist (dyadicFloor n t) t ≤ ENNReal.ofReal (2⁻¹ ^ n) := by
  rw [edist_dist, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg
    (sub_nonneg.2 (NNReal.coe_le_coe.2 (dyadicFloor_le n t)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := NNReal.coe_le_coe.2 (le_dyadicFloor_add n t)
  push_cast at this
  rw [inv_pow]
  linarith

/-- A path whose increments along the dyadic numbers of level `n` decay like `ρ ^ n`, locally
uniformly, converges along `dyadicFloor n t`, and the limit is continuous in `t`. -/
theorem exists_continuous_of_dyadic_increments {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    {x : ℝ≥0 → E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ N : ℕ, ∃ C ≥ 0, ∀ n k : ℕ, k < N * 2 ^ n →
      dist (x (k / 2 ^ n)) (x ((k + 1 : ℕ) / 2 ^ n)) ≤ C * ρ ^ n) :
    ∃ y : ℝ≥0 → E, Continuous y ∧ ∀ t, Tendsto (fun n ↦ x (dyadicFloor n t)) atTop (𝓝 (y t)) := by
  choose C hC h using h
  have hfloor {N n i : ℕ} {t : ℝ≥0} (ht : t < N) (h1 : i ≤ ⌊2 ^ n * t⌋₊)
      (h2 : ⌊2 ^ n * t⌋₊ ≤ i + 1) :
      dist (x (i / 2 ^ n)) (x (dyadicFloor n t)) ≤ C N * ρ ^ n := by
    rcases h1.eq_or_lt with h3 | h3
    · rw [dyadicFloor, ← h3, dist_self]
      exact mul_nonneg (hC N) (by positivity)
    · rw [dyadicFloor, show ⌊2 ^ n * t⌋₊ = i + 1 by omega]
      refine h N n i (h3.trans ?_)
      rw [Nat.floor_lt zero_le, mul_comm]
      push_cast
      gcongr
  have hstep {N : ℕ} {t : ℝ≥0} (ht : t < N) (n : ℕ) :
      dist (x (dyadicFloor n t)) (x (dyadicFloor (n + 1) t)) ≤ C N * ρ * ρ ^ n := by
    have h1 : dyadicFloor n t = (2 * ⌊2 ^ n * t⌋₊ : ℕ) / 2 ^ (n + 1) := by
      rw [dyadicFloor, pow_succ']
      push_cast
      rw [mul_div_mul_left _ _ two_ne_zero]
    have h2 := Nat.floor_le (a := 2 ^ n * t) zero_le
    have h3 := Nat.lt_floor_add_one (2 ^ n * t)
    rw [h1, mul_assoc, ← pow_succ']
    refine hfloor ht (Nat.le_floor ?_) (Nat.lt_succ_iff.1 ((Nat.floor_lt zero_le).2 ?_))
    · push_cast
      rw [pow_succ', mul_assoc]
      gcongr
    · push_cast
      calc 2 ^ (n + 1) * t = 2 * (2 ^ n * t) := by ring
        _ < 2 * (⌊2 ^ n * t⌋₊ + 1) := by gcongr
        _ = _ := by ring
  have hlim (t : ℝ≥0) : ∃ y, Tendsto (fun n ↦ x (dyadicFloor n t)) atTop (𝓝 y) := by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hρ1 (hstep hN))
  choose y hy using hlim
  refine ⟨y, continuous_iff_continuousAt.2 fun t ↦ ?_, hy⟩
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hy' {s : ℝ≥0} (hs : s < N) (n : ℕ) :
      dist (x (dyadicFloor n s)) (y s) ≤ C N * ρ * ρ ^ n / (1 - ρ) :=
    dist_le_of_le_geometric_of_tendsto _ _ hρ1 (hstep hs) (hy s) n
  have hxs {n : ℕ} {s s' : ℝ≥0} (hs' : s' < N) (h1 : s ≤ s') (h2 : s' ≤ s + (2 ^ n)⁻¹) :
      dist (x (dyadicFloor n s)) (x (dyadicFloor n s')) ≤ C N * ρ ^ n := by
    refine hfloor hs' (Nat.floor_mono (by gcongr)) ?_
    rw [← Nat.floor_add_one zero_le]
    refine Nat.floor_mono ?_
    calc 2 ^ n * s' ≤ 2 ^ n * (s + (2 ^ n)⁻¹) := by gcongr
      _ = 2 ^ n * s + 1 := by rw [mul_add, mul_inv_cancel₀ (by positivity)]
  have hbound (n : ℕ) : ∀ᶠ s in 𝓝 t,
      dist (y s) (y t) ≤ (2 * (C N * ρ / (1 - ρ)) + C N) * ρ ^ n := by
    have h1 : ∀ᶠ s in 𝓝 t, dist s t < (2 ^ n)⁻¹ := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [h1, Iio_mem_nhds hN] with s hs hsN
    have h2 : dist (x (dyadicFloor n s)) (x (dyadicFloor n t)) ≤ C N * ρ ^ n := by
      rw [NNReal.dist_eq, abs_lt] at hs
      rcases le_total s t with hst | hst
      · refine hxs hN hst (NNReal.coe_le_coe.1 ?_)
        push_cast
        linarith [hs.1]
      · rw [dist_comm]
        refine hxs hsN hst (NNReal.coe_le_coe.1 ?_)
        push_cast
        linarith [hs.2]
    have h3 := hy' hsN n
    have h4 := hy' hN n
    calc dist (y s) (y t) ≤ dist (y s) (x (dyadicFloor n s)) +
          dist (x (dyadicFloor n s)) (x (dyadicFloor n t)) + dist (x (dyadicFloor n t)) (y t) :=
        dist_triangle4 _ _ _ _
      _ ≤ C N * ρ * ρ ^ n / (1 - ρ) + C N * ρ ^ n + C N * ρ * ρ ^ n / (1 - ρ) := by
        rw [dist_comm (y s)]
        gcongr
      _ = _ := by ring
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun n ↦ (2 * (C N * ρ / (1 - ρ)) + C N) * ρ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul
      (2 * (C N * ρ / (1 - ρ)) + C N)
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact (hbound n).mono fun s hs ↦ hs.trans_lt hn

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MetricSpace E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {X : ℝ≥0 → Ω → E} {p q : ℝ} {M : ℝ≥0}

/-- **Kolmogorov's continuity criterion**: a process on `[0, ∞)` with values in a complete metric
space and with `E d(X_s, X_t) ^ p ≤ M |s - t| ^ q` for some `p > 0` and `q > 1` has a modification
with continuous paths. The modification is measurable, and all its paths are continuous. -/
theorem exists_continuous_modification (hX : IsKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ t, Y t =ᵐ[P] X t := by
  classical
  have hp := hX.p_pos
  set α : ℝ := 2 ^ ((q - 1) / 2) with hα
  have hα1 : 1 < α := Real.one_lt_rpow (by norm_num) (by linarith)
  have hα0 : 0 < α := one_pos.trans hα1
  have hratio (n : ℕ) : α ^ n * (2 ^ n * (2⁻¹ ^ n : ℝ) ^ q) = α⁻¹ ^ n := by
    have h1 : (2⁻¹ ^ n : ℝ) ^ q = ((2 : ℝ) ^ q)⁻¹ ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast, Real.inv_rpow (by norm_num)]
    have h2 : (2 : ℝ) ^ q = 2 * (α * α) := by
      rw [hα, ← Real.rpow_add (by norm_num), ← Real.rpow_one_add' (by norm_num) (by linarith)]
      congr 1
      ring
    rw [h1, h2, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have hgeom : ∑' n : ℕ, ENNReal.ofReal (α⁻¹ ^ n) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hα1))]
    exact ENNReal.ofReal_lt_top
  -- the weighted sum of the increments
  let S (N : ℕ) (ω : Ω) : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (α ^ n) *
    ∑ k ∈ Finset.range (N * 2 ^ n), edist (X (k / 2 ^ n) ω) (X ((k + 1 : ℕ) / 2 ^ n) ω) ^ p
  have hSm (N : ℕ) : Measurable (S N) := by
    refine Measurable.tsum fun n ↦ Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun k _ ↦ hX.measurable_edist.pow_const p
  have hedist (n k : ℕ) : edist ((k : ℝ≥0) / 2 ^ n) ((k + 1 : ℕ) / 2 ^ n) =
      ENNReal.ofReal (2⁻¹ ^ n) := by
    rw [edist_dist, NNReal.dist_eq]
    congr 1
    push_cast
    rw [← sub_div, sub_add_cancel_left, neg_div, abs_neg, abs_of_pos (by positivity), inv_pow,
      one_div]
  have hSint (N : ℕ) : ∫⁻ ω, S N ω ∂P < ∞ := by
    calc ∫⁻ ω, S N ω ∂P
        = ∑' n : ℕ, ENNReal.ofReal (α ^ n) * ∑ k ∈ Finset.range (N * 2 ^ n),
            ∫⁻ ω, edist (X (k / 2 ^ n) ω) (X ((k + 1 : ℕ) / 2 ^ n) ω) ^ p ∂P := by
          rw [lintegral_tsum fun n ↦ ((Finset.measurable_sum _ fun k _ ↦
            hX.measurable_edist.pow_const p).const_mul _).aemeasurable]
          refine tsum_congr fun n ↦ ?_
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦
            hX.measurable_edist.pow_const p),
            lintegral_finsetSum _ fun k _ ↦ hX.measurable_edist.pow_const p]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (α ^ n) * ∑ _k ∈ Finset.range (N * 2 ^ n),
            M * ENNReal.ofReal (2⁻¹ ^ n) ^ q := by
          gcongr with n k _
          rw [← hedist n k]
          exact hX.kolmogorovCondition _ _
      _ = ∑' n : ℕ, (N * M : ℝ≥0∞) * ENNReal.ofReal (α⁻¹ ^ n) := by
          refine tsum_congr fun n ↦ ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hratio n,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
          push_cast
          rw [ENNReal.ofReal_pow (p := (2 : ℝ)) (by norm_num), ENNReal.ofReal_ofNat]
          ring
      _ < ∞ := by
          rw [ENNReal.tsum_mul_left]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) hgeom
  let G : Set Ω := ⋂ N, {ω | S N ω < ∞}
  have hG : MeasurableSet G :=
    MeasurableSet.iInter fun N ↦ measurableSet_lt (hSm N) measurable_const
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    simp only [G, Set.mem_iInter]
    exact ae_all_iff.2 fun N ↦ ae_lt_top (hSm N) (hSint N).ne
  -- on `G` the path converges along the dyadic numbers to a continuous function
  have hpath (ω : Ω) (hω : ω ∈ G) : ∃ y : ℝ≥0 → E, Continuous y ∧
      ∀ t, Tendsto (fun n ↦ X (dyadicFloor n t) ω) atTop (𝓝 (y t)) := by
    refine exists_continuous_of_dyadic_increments (x := fun t ↦ X t ω) (ρ := α⁻¹ ^ p⁻¹)
      (by positivity)
      (Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hα1) (by positivity)) fun N ↦
      ⟨(S N ω).toReal ^ p⁻¹, by positivity, fun n k hk ↦ ?_⟩
    have hS : S N ω < ∞ := Set.mem_iInter.1 hω N
    set d := dist (X (k / 2 ^ n) ω) (X ((k + 1 : ℕ) / 2 ^ n) ω) with hd
    have h1 : ENNReal.ofReal (α ^ n * d ^ p) ≤ S N ω := by
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le,
        ← edist_dist]
      refine le_trans ?_ (ENNReal.le_tsum n)
      gcongr
      exact Finset.single_le_sum (f := fun k : ℕ ↦
        edist (X (k / 2 ^ n) ω) (X ((k + 1 : ℕ) / 2 ^ n) ω) ^ p) (fun _ _ ↦ zero_le)
        (Finset.mem_range.2 hk)
    rw [ENNReal.ofReal_le_iff_le_toReal hS.ne] at h1
    have h2 : d ^ p ≤ (S N ω).toReal * α⁻¹ ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h1
    calc d = (d ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv dist_nonneg hp.ne').symm
      _ ≤ ((S N ω).toReal * α⁻¹ ^ n) ^ p⁻¹ :=
        Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = (S N ω).toReal ^ p⁻¹ * (α⁻¹ ^ p⁻¹) ^ n := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
          (by positivity), mul_comm (n : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
  choose y hyc hyt using hpath
  refine ⟨fun t ω ↦ if hω : ω ∈ G then y ω hω t else X 0 ω, fun t ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_⟩
  · refine measurable_of_tendsto_metrizable (f := fun n ω ↦
      if ω ∈ G then X (dyadicFloor n t) ω else X 0 ω) (fun n ↦
      Measurable.ite hG (hX.measurable _) (hX.measurable _)) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simpa [hω] using hyt ω hω t
    · simp [hω]
  · by_cases hω : ω ∈ G
    · simpa [hω] using hyc ω hω
    · simpa [hω] using continuous_const
  · -- `X (dyadicFloor n t)` converges to `X t` almost surely
    have h1 : ∫⁻ ω, ∑' n : ℕ, edist (X (dyadicFloor n t) ω) (X t ω) ^ p ∂P < ∞ := by
      rw [lintegral_tsum fun n ↦ (hX.measurable_edist.pow_const p).aemeasurable]
      calc ∑' n : ℕ, ∫⁻ ω, edist (X (dyadicFloor n t) ω) (X t ω) ^ p ∂P
          ≤ ∑' n : ℕ, M * ENNReal.ofReal (α⁻¹ ^ n) := by
            refine ENNReal.tsum_le_tsum fun n ↦ (hX.kolmogorovCondition _ _).trans ?_
            gcongr
            calc edist (dyadicFloor n t) t ^ q ≤ ENNReal.ofReal (2⁻¹ ^ n) ^ q := by
                  gcongr
                  exact edist_dyadicFloor_le n t
              _ = ENNReal.ofReal ((2⁻¹ ^ n) ^ q) :=
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)
              _ ≤ _ := by
                  rw [← hratio n]
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [← mul_assoc]
                  exact le_mul_of_one_le_left (by positivity)
                    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hα1.le)
                      (one_le_pow₀ (by norm_num)))
        _ < ∞ := by
            rw [ENNReal.tsum_mul_left]
            exact ENNReal.mul_lt_top (by simp) hgeom
    have h2 := ae_lt_top (Measurable.tsum fun n ↦
      hX.measurable_edist.pow_const p) h1.ne
    filter_upwards [hGae, h2] with ω hω h3
    simp only [hω, dite_true]
    refine tendsto_nhds_unique (hyt ω hω t) ?_
    have h4 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h3.ne
    rw [tendsto_iff_edist_tendsto_0]
    have h5 := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp h4
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h5
    refine h5.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [ENNReal.rpow_rpow_inv hp.ne']

end TruthMines.Core.Probability.StatMech
