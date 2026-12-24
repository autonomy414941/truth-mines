module

public import TruthMines.Results.MorreyAnisotropicDM.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Morrey Quasiconvexity Implies Rank-One Convexity (`QC → RC`)

For every continuous function `f : ℝ^{2×2} → ℝ`, Morrey quasiconvexity (`Quasiconvex f`, tested
against `C¹` maps `φ : ℝ² → ℝ²` compactly supported in `(0, 1)²`) implies rank-one convexity
(`RankOneConvex f`).

The proof avoids piecewise discontinuous laminates or Sobolev mollification by combining:
1. Smooth 1-periodic arcsine-modulated waves
   `wave δ u = -(1 / (2 π)) arcsin((1 - δ) cos(2 π u))` (`δ ∈ (0, 1)`), whose derivative
   `wave' δ u` is globally `C^∞`, bounded by `1`, 1-periodic, and converges pointwise to `±1` on
   `(0, 1/2)` and `(1/2, 1)` as `δ → 0⁺`;
2. Phase-averaging `θ ∈ [0, 1]` via Fubini's theorem and `1`-periodicity on the interior plateau of
   a `C¹` cubic Hermite cutoff on `(0, 1)²`, yielding midpoint convexity along every rank-one line;
3. Dyadic midpoint induction + continuity to upgrade midpoint convexity on `ℝ` to `ConvexOn ℝ univ`.
-/

@[expose] public section
noncomputable section

open Filter Function Matrix MeasureTheory Set Topology
open scoped Interval

namespace TruthMines.Results.MorreyAnisotropicDM

/-! ### 1. Continuous midpoint-convex functions on `ℝ` are `ConvexOn ℝ Set.univ` -/

private lemma dyadic_convex_of_midpoint {g : ℝ → ℝ}
    (hmid : ∀ x y : ℝ, g ((x + y) / 2) ≤ (g x + g y) / 2) :
    ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n → ∀ x y : ℝ,
      g ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * g x + ((k : ℝ) / (2 : ℝ) ^ n) * g y := by
  intro n
  induction n with
  | zero =>
    intro k hk x y
    interval_cases k
    · norm_num
    · norm_num
  | succ n ih =>
    intro k hk x y
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : j ≤ 2 ^ n := by omega
      have hdiv : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j : ℝ) / (2 : ℝ) ^ n := by
        push_cast; rw [pow_succ']; field_simp
      rw [hdiv]
      exact ih j hj x y
    · have hj1 : j + 1 ≤ 2 ^ n := by omega
      have hj0 : j ≤ 2 ^ n := Nat.le_of_succ_le hj1
      set t₀ : ℝ := (j : ℝ) / (2 : ℝ) ^ n
      set t₁ : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      have ht_avg : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (t₀ + t₁) / 2 := by
        dsimp [t₀, t₁]; push_cast; rw [pow_succ']; ring
      rw [ht_avg]
      have hpt : (1 - (t₀ + t₁) / 2) * x + (t₀ + t₁) / 2 * y =
          (((1 - t₀) * x + t₀ * y) + ((1 - t₁) * x + t₁ * y)) / 2 := by ring
      rw [hpt]
      have hm := hmid ((1 - t₀) * x + t₀ * y) ((1 - t₁) * x + t₁ * y)
      have h0 := ih j hj0 x y
      have h1 := ih (j + 1) hj1 x y
      linarith

private lemma convexOn_univ_of_midpoint {g : ℝ → ℝ} (hg : Continuous g)
    (hmid : ∀ x y : ℝ, g ((x + y) / 2) ≤ (g x + g y) / 2) :
    ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  have hb1 : b ≤ 1 := by linarith
  let t : ℕ → ℝ := fun n => (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
  have hle_n : ∀ n : ℕ,
      g ((1 - t n) * x + t n * y) ≤ (1 - t n) * g x + t n * g y := by
    intro n
    have hk_le : Nat.floor (b * (2 : ℝ) ^ n) ≤ 2 ^ n := by
      apply Nat.floor_le_of_le
      calc b * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hb1 (by positivity)
        _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    exact dyadic_convex_of_midpoint hmid n _ hk_le x y
  have ht_lim : Tendsto t atTop (𝓝 b) := by
    have hlow : ∀ n : ℕ, b - (1 / 2 : ℝ) ^ n ≤ t n := by
      intro n
      dsimp [t]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : b * (2 : ℝ) ^ n - 1 ≤ (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) := by
        linarith [Nat.lt_floor_add_one (b * (2 : ℝ) ^ n)]
      rw [one_div_pow]
      calc b - 1 / (2 : ℝ) ^ n = (b * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by field_simp
        _ ≤ (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hlt h2pos.le
    have hhigh : ∀ n : ℕ, t n ≤ b := by
      intro n
      dsimp [t]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_le_iff₀ h2pos]
      exact Nat.floor_le (mul_nonneg hb h2pos.le)
    have hhalf : Tendsto (fun n : ℕ => b - (1 / 2 : ℝ) ^ n) atTop (𝓝 b) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hhalf tendsto_const_nhds hlow hhigh
  have hlhs : Tendsto (fun n => g ((1 - t n) * x + t n * y)) atTop
      (𝓝 (g ((1 - b) * x + b * y))) :=
    (hg.tendsto _).comp
      (((tendsto_const_nhds.sub ht_lim).mul_const x).add (ht_lim.mul_const y))
  have hrhs : Tendsto (fun n => (1 - t n) * g x + t n * g y) atTop
      (𝓝 ((1 - b) * g x + b * g y)) :=
    (((tendsto_const_nhds.sub ht_lim).mul_const (g x)).add (ht_lim.mul_const (g y)))
  have hfin := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle_n)
  simpa only [smul_eq_mul, ha_eq] using hfin

/-! ### 2. `C¹` 1D and 2D cubic Hermite cutoffs on `(0, 1)²` -/

private def hRamp (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3

private def hRamp' (s : ℝ) : ℝ :=
  max 0 (6 * s * (1 - s))

private lemma hRamp_bounds (s : ℝ) : 0 ≤ hRamp s ∧ hRamp s ≤ 1 := by
  unfold hRamp
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · rw [not_le] at h0 h1
    refine ⟨?_, ?_⟩
    · have : 0 ≤ s ^ 2 * (3 - 2 * s) := mul_nonneg (sq_nonneg s) (by linarith)
      linarith
    · have : 0 ≤ (1 - s) ^ 2 * (1 + 2 * s) := mul_nonneg (sq_nonneg (1 - s)) (by linarith)
      linarith

private lemma hRamp'_bounds (s : ℝ) : 0 ≤ hRamp' s ∧ hRamp' s ≤ 3 / 2 := by
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have hsq : 0 ≤ 6 * (s - 1 / 2) ^ 2 := by positivity
  linarith

private lemma hasDerivAt_polyRamp (s : ℝ) :
    HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) (6 * s * (1 - s)) s := by
  have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul 3
  have h3 : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (2 * (3 * s ^ 2)) s :=
    (hasDerivAt_pow 3 s).const_mul 2
  convert h2.sub h3 using 1
  ring

private lemma hasDerivAt_hRamp (s : ℝ) : HasDerivAt hRamp (hRamp' s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs_pos
  · have heq : hRamp =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hs0] with t ht
      simp [hRamp, ht.le]
    have hval : hRamp' s = 0 := max_eq_left (by nlinarith)
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
  · have hval : hRamp' 0 = 0 := by simp [hRamp']
    rw [hval]
    have hL : HasDerivWithinAt hRamp 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun t ht => ?_) (by simp [hRamp])
      simp [hRamp, mem_Iic.mp ht]
    have hR : HasDerivWithinAt hRamp 0 (Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) 0 (Icc 0 1) 0 := by
        simpa using (hasDerivAt_polyRamp 0).hasDerivWithinAt
      have hp' : HasDerivWithinAt hRamp 0 (Icc 0 1) 0 := by
        refine hp.congr (fun t ht => ?_) (by simp [hRamp])
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · simp [hRamp]
        · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
          · norm_num [hRamp]
          · simp [hRamp, not_le.mpr hpos, not_le.mpr hlt1]
      exact hp'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs_gt1
    · have heq : hRamp =ᶠ[𝓝 s] fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3 := by
        filter_upwards [Ioo_mem_nhds hs_pos hs1] with t ht
        simp [hRamp, not_le.mpr ht.1, not_le.mpr ht.2]
      have hval : hRamp' s = 6 * s * (1 - s) := max_eq_right (by nlinarith)
      rw [hval]
      exact (hasDerivAt_polyRamp s).congr_of_eventuallyEq heq
    · have hval : hRamp' 1 = 0 := by simp [hRamp']
      rw [hval]
      have hL : HasDerivWithinAt hRamp 0 (Iic 1) 1 := by
        have hp : HasDerivWithinAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) 0 (Icc 0 1) 1 := by
          simpa using (hasDerivAt_polyRamp 1).hasDerivWithinAt
        have hp' : HasDerivWithinAt hRamp 0 (Icc 0 1) 1 := by
          refine hp.congr (fun t ht => ?_) (by norm_num [hRamp])
          rcases eq_or_lt_of_le ht.1 with rfl | hpos
          · simp [hRamp]
          · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
            · norm_num [hRamp]
            · simp [hRamp, not_le.mpr hpos, not_le.mpr hlt1]
        exact hp'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
      have hR : HasDerivWithinAt hRamp 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (1 : ℝ)).congr
          (fun t ht => ?_) (by norm_num [hRamp])
        have ht1 : 1 ≤ t := mem_Ici.mp ht
        have hnot0 : ¬ t ≤ 0 := by linarith
        simp [hRamp, hnot0, ht1]
      exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    · have heq : hRamp =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hs_gt1] with t ht
        have hnot0 : ¬ t ≤ 0 := by linarith
        simp [hRamp, hnot0, ht.le]
      have hval : hRamp' s = 0 := max_eq_left (by nlinarith)
      rw [hval]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq heq

private lemma contDiff_hRamp : ContDiff ℝ 1 hRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_hRamp s).differentiableAt, ?_⟩
  have hderiv : deriv hRamp = hRamp' := funext fun s => (hasDerivAt_hRamp s).deriv
  rw [hderiv]
  unfold hRamp'
  exact continuous_const.max (by continuity)

private def cutoff1D (m t : ℝ) : ℝ :=
  hRamp (m * t - 1) * hRamp (m * (1 - t) - 1)

private def cutoff1D' (m t : ℝ) : ℝ :=
  m * hRamp' (m * t - 1) * hRamp (m * (1 - t) - 1) -
    hRamp (m * t - 1) * (m * hRamp' (m * (1 - t) - 1))

private lemma hasDerivAt_cutoff1D (m t : ℝ) :
    HasDerivAt (cutoff1D m) (cutoff1D' m t) t := by
  have h1 : HasDerivAt (fun s : ℝ => m * s - 1) m t := by
    simpa using ((hasDerivAt_id t).const_mul m).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => m * (1 - s) - 1) (-m) t := by
    have hs : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      simpa [Pi.sub_def] using hsub
    have hms := (hs.const_mul m).sub_const 1
    have heq : m * -1 = -m := by ring
    rw [heq] at hms
    exact hms
  have hc1 := (hasDerivAt_hRamp (m * t - 1)).comp t h1
  have hc2 := (hasDerivAt_hRamp (m * (1 - t) - 1)).comp t h2
  have hmul : HasDerivAt (cutoff1D m)
      (hRamp' (m * t - 1) * m * hRamp (m * (1 - t) - 1) +
        hRamp (m * t - 1) * (hRamp' (m * (1 - t) - 1) * -m)) t := hc1.mul hc2
  have hval : hRamp' (m * t - 1) * m * hRamp (m * (1 - t) - 1) +
      hRamp (m * t - 1) * (hRamp' (m * (1 - t) - 1) * -m) = cutoff1D' m t := by
    unfold cutoff1D'; ring
  rwa [hval] at hmul

private lemma contDiff_cutoff1D (m : ℝ) : ContDiff ℝ 1 (cutoff1D m) := by
  unfold cutoff1D
  exact (contDiff_hRamp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_hRamp.comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

private lemma cutoff1D_bounds (m t : ℝ) : 0 ≤ cutoff1D m t ∧ cutoff1D m t ≤ 1 := by
  unfold cutoff1D
  have h1 := hRamp_bounds (m * t - 1)
  have h2 := hRamp_bounds (m * (1 - t) - 1)
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

private lemma abs_cutoff1D'_le {m : ℝ} (hm : 0 ≤ m) (t : ℝ) : |cutoff1D' m t| ≤ 3 * m := by
  unfold cutoff1D'
  have b1 := hRamp_bounds (m * t - 1)
  have b2 := hRamp_bounds (m * (1 - t) - 1)
  have d1 := hRamp'_bounds (m * t - 1)
  have d2 := hRamp'_bounds (m * (1 - t) - 1)
  have p1 : 0 ≤ m * hRamp' (m * t - 1) * hRamp (m * (1 - t) - 1) :=
    mul_nonneg (mul_nonneg hm d1.1) b2.1
  have p2 : 0 ≤ hRamp (m * t - 1) * (m * hRamp' (m * (1 - t) - 1)) :=
    mul_nonneg b1.1 (mul_nonneg hm d2.1)
  have u1 : m * hRamp' (m * t - 1) * hRamp (m * (1 - t) - 1) ≤ (3 / 2) * m := by
    calc m * hRamp' (m * t - 1) * hRamp (m * (1 - t) - 1)
        ≤ m * (3 / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left d1.2 hm) b2.2 b2.1 (mul_nonneg hm (by norm_num))
      _ = (3 / 2) * m := by ring
  have u2 : hRamp (m * t - 1) * (m * hRamp' (m * (1 - t) - 1)) ≤ (3 / 2) * m := by
    calc hRamp (m * t - 1) * (m * hRamp' (m * (1 - t) - 1))
        ≤ 1 * (m * (3 / 2)) :=
          mul_le_mul b1.2 (mul_le_mul_of_nonneg_left d2.2 hm) (mul_nonneg hm d2.1) zero_le_one
      _ = (3 / 2) * m := by ring
  rw [abs_le]
  constructor <;> linarith

private lemma cutoff1D_eq_zero_of_not_mem {m t : ℝ} (hm : 0 < m)
    (ht : t ∉ Icc (1 / m) (1 - 1 / m)) : cutoff1D m t = 0 := by
  unfold cutoff1D
  by_cases hL : t < 1 / m
  · have hle : m * t - 1 ≤ 0 := by
      have : m * t < m * (1 / m) := mul_lt_mul_of_pos_left hL hm
      rw [mul_one_div_cancel (ne_of_gt hm)] at this
      linarith
    simp [hRamp, hle]
  · have hR : 1 - 1 / m < t := by
      by_contra hle
      exact ht ⟨not_lt.mp hL, not_lt.mp hle⟩
    have hle : m * (1 - t) - 1 ≤ 0 := by
      have : m * (1 - t) < m * (1 / m) := mul_lt_mul_of_pos_left (by linarith) hm
      rw [mul_one_div_cancel (ne_of_gt hm)] at this
      linarith
    simp [hRamp, hle]

private lemma cutoff1D_plateau {m t : ℝ} (hm : 0 < m)
    (ht1 : 2 / m ≤ t) (ht2 : t ≤ 1 - 2 / m) :
    cutoff1D m t = 1 ∧ cutoff1D' m t = 0 := by
  have hs1 : 1 ≤ m * t - 1 := by
    have : m * (2 / m) ≤ m * t := mul_le_mul_of_nonneg_left ht1 hm.le
    rw [mul_div_cancel₀ _ (ne_of_gt hm)] at this
    linarith
  have hs2 : 1 ≤ m * (1 - t) - 1 := by
    have : m * (2 / m) ≤ m * (1 - t) := mul_le_mul_of_nonneg_left (by linarith) hm.le
    rw [mul_div_cancel₀ _ (ne_of_gt hm)] at this
    linarith
  have hr1 : hRamp (m * t - 1) = 1 := by
    simp [hRamp, show ¬ m * t - 1 ≤ 0 by linarith, hs1]
  have hr2 : hRamp (m * (1 - t) - 1) = 1 := by
    simp [hRamp, show ¬ m * (1 - t) - 1 ≤ 0 by linarith, hs2]
  have hd1 : hRamp' (m * t - 1) = 0 := max_eq_left (by nlinarith)
  have hd2 : hRamp' (m * (1 - t) - 1) = 0 := max_eq_left (by nlinarith)
  exact ⟨by simp [cutoff1D, hr1, hr2], by simp [cutoff1D', hd1, hd2]⟩

private def cutoff2D (m : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  cutoff1D m (x 0) * cutoff1D m (x 1)

private def cutoff2DPartial (m : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if j = 0 then cutoff1D' m (x 0) * cutoff1D m (x 1)
  else cutoff1D m (x 0) * cutoff1D' m (x 1)

private lemma contDiff_cutoff2D (m : ℝ) : ContDiff ℝ 1 (cutoff2D m) :=
  ((contDiff_cutoff1D m).comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).mul
    ((contDiff_cutoff1D m).comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1))

/-! ### 3. Smooth 1-periodic arcsine-modulated wave -/

private def wave (δ u : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * Real.arcsin ((1 - δ) * Real.cos (2 * Real.pi * u))

private def wave' (δ u : ℝ) : ℝ :=
  (1 - δ) * Real.sin (2 * Real.pi * u) /
    Real.sqrt (1 - ((1 - δ) * Real.cos (2 * Real.pi * u)) ^ 2)

private lemma abs_one_sub_mul_cos_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (u : ℝ) :
    |(1 - δ) * Real.cos (2 * Real.pi * u)| < 1 := by
  rw [abs_mul, abs_of_pos (by linarith)]
  calc (1 - δ) * |Real.cos (2 * Real.pi * u)|
      ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by linarith)
    _ < 1 := by linarith

private lemma hasDerivAt_wave {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (u : ℝ) :
    HasDerivAt (wave δ) (wave' δ u) u := by
  have hlt := abs_one_sub_mul_cos_lt_one hδ0 hδ1 u
  have hne1 : (1 - δ) * Real.cos (2 * Real.pi * u) ≠ -1 := by
    intro h; rw [h, abs_neg, abs_one] at hlt; exact lt_irrefl 1 hlt
  have hne2 : (1 - δ) * Real.cos (2 * Real.pi * u) ≠ 1 := by
    intro h; rw [h, abs_one] at hlt; exact lt_irrefl 1 hlt
  have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s : ℝ => (1 - δ) * Real.cos (2 * Real.pi * s))
      ((1 - δ) * (-Real.sin (2 * Real.pi * u) * (2 * Real.pi))) u :=
    ((Real.hasDerivAt_cos (2 * Real.pi * u)).comp u hlin).const_mul (1 - δ)
  have harc := (Real.hasDerivAt_arcsin hne1 hne2).comp u hcos
  have hmul : HasDerivAt (wave δ)
      (-(1 / (2 * Real.pi)) *
        (1 / Real.sqrt (1 - ((1 - δ) * Real.cos (2 * Real.pi * u)) ^ 2) *
          ((1 - δ) * (-Real.sin (2 * Real.pi * u) * (2 * Real.pi))))) u :=
    harc.const_mul (-(1 / (2 * Real.pi)))
  have hval : -(1 / (2 * Real.pi)) *
      (1 / Real.sqrt (1 - ((1 - δ) * Real.cos (2 * Real.pi * u)) ^ 2) *
        ((1 - δ) * (-Real.sin (2 * Real.pi * u) * (2 * Real.pi)))) = wave' δ u := by
    unfold wave'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rwa [hval] at hmul

private lemma continuous_wave' {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Continuous (wave' δ) := by
  unfold wave'
  refine Continuous.div (by continuity) (Real.continuous_sqrt.comp (by continuity)) fun u => ?_
  apply ne_of_gt (Real.sqrt_pos.mpr _)
  have hlt := abs_one_sub_mul_cos_lt_one hδ0 hδ1 u
  have hsq : ((1 - δ) * Real.cos (2 * Real.pi * u)) ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ((1 - δ) * Real.cos (2 * Real.pi * u))]
  linarith

private lemma contDiff_wave {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContDiff ℝ 1 (wave δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_wave hδ0 hδ1 u).differentiableAt, ?_⟩
  have hderiv : deriv (wave δ) = wave' δ := funext fun u => (hasDerivAt_wave hδ0 hδ1 u).deriv
  rw [hderiv]
  exact continuous_wave' hδ0 hδ1

private lemma abs_wave_le_one (δ u : ℝ) : |wave δ u| ≤ 1 := by
  unfold wave
  have harc : |Real.arcsin ((1 - δ) * Real.cos (2 * Real.pi * u))| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  calc (1 / (2 * Real.pi)) * |Real.arcsin ((1 - δ) * Real.cos (2 * Real.pi * u))|
      ≤ (1 / (2 * Real.pi)) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
    _ = 1 / 4 := by field_simp; ring
    _ ≤ 1 := by norm_num

private lemma abs_wave'_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (u : ℝ) :
    |wave' δ u| ≤ 1 := by
  unfold wave'
  set s : ℝ := Real.sin (2 * Real.pi * u)
  set c : ℝ := Real.cos (2 * Real.pi * u)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have hden_pos : 0 < 1 - ((1 - δ) * c) ^ 2 := by
    have hlt := abs_one_sub_mul_cos_lt_one hδ0 hδ1 u
    have hsq : ((1 - δ) * c) ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ((1 - δ) * c)]
    linarith
  have hnum_sq : ((1 - δ) * s) ^ 2 ≤ 1 - ((1 - δ) * c) ^ 2 := by
    have hdiff : 1 - ((1 - δ) * c) ^ 2 - ((1 - δ) * s) ^ 2 =
        1 - (1 - δ) ^ 2 * (s ^ 2 + c ^ 2) := by ring
    rw [hsc] at hdiff
    have hpos : 0 ≤ δ * (2 - δ) := mul_nonneg hδ0.le (by linarith)
    linarith
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hden_pos)]
  rw [div_le_one (Real.sqrt_pos.mpr hden_pos)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hnum_sq

private lemma periodic_wave' (δ : ℝ) : Periodic (wave' δ) 1 := by
  intro u
  unfold wave'
  have harg : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-! ### 4. Phase-averaged test maps and `Quasiconvex → RankOneConvex` -/

private def testWave (m δ : ℝ) (a b : Fin 2 → ℝ) (θ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => cutoff2D m x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ)) * a i

private lemma contDiff_testWave (m : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a b : Fin 2 → ℝ) (θ : ℝ) : ContDiff ℝ 1 (testWave m δ a b θ) := by
  refine contDiff_pi' fun i => ?_
  unfold testWave
  have harg : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => m * (b 0 * x 0 + b 1 * x 1) + θ) :=
    (contDiff_const.mul
      ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).add
       (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)))).add contDiff_const
  exact ((contDiff_cutoff2D m).mul
    (contDiff_const.mul ((contDiff_wave hδ0 hδ1).comp harg))).mul contDiff_const

private lemma tsupport_testWave_subset {m : ℝ} (hm : 5 ≤ m) (δ : ℝ)
    (a b : Fin 2 → ℝ) (θ : ℝ) :
    tsupport (testWave m δ a b θ) ⊆ unitSquare := by
  have hm_pos : 0 < m := by linarith
  let K : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ => Icc (1 / m) (1 - 1 / m)
  have hK_closed : IsClosed K := isClosed_set_pi fun _ _ => isClosed_Icc
  have hsupp_K : support (testWave m δ a b θ) ⊆ K := by
    intro x hx
    rw [mem_support] at hx
    intro i _
    by_contra hnot
    have hc0 : cutoff1D m (x i) = 0 := cutoff1D_eq_zero_of_not_mem hm_pos hnot
    have hc2 : cutoff2D m x = 0 := by
      fin_cases i <;> (dsimp at hc0; simp [cutoff2D, hc0])
    apply hx
    ext k
    simp [testWave, hc2]
  have htsupp_K : tsupport (testWave m δ a b θ) ⊆ K :=
    closure_minimal hsupp_K hK_closed
  refine htsupp_K.trans fun x hx i _ => ?_
  have hxi : x i ∈ Icc (1 / m) (1 - 1 / m) := hx i trivial
  have h1m_pos : 0 < 1 / m := by positivity
  have h1m_lt : 1 / m < 1 / 2 := by
    rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

private lemma jac_testWave {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a b : Fin 2 → ℝ) (θ : ℝ) (x : Fin 2 → ℝ) :
    jac (testWave m δ a b θ) x =
      Matrix.of fun i j =>
        a i * (cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b j) +
          cutoff2DPartial m j x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ))) := by
  ext i j
  simp only [jac, Matrix.of_apply]
  have hφ_diff : DifferentiableAt ℝ (testWave m δ a b θ) x :=
    ((contDiff_testWave m hδ0 hδ1 a b θ).differentiable one_ne_zero) x
  let γ : ℝ → (Fin 2 → ℝ) := fun t => x + t • Pi.single j (1 : ℝ)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_deriv : HasDerivAt γ (Pi.single j (1 : ℝ)) 0 := by
    let ej : Fin 2 → ℝ := Pi.single j 1
    have h1 : HasDerivAt (fun t : ℝ => id t • ej) ((1 : ℝ) • ej) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const ej
    have h2 := h1.const_add x
    simpa only [γ, ej, id_eq, one_smul] using h2
  have hcomp_vec : HasDerivAt (testWave m δ a b θ ∘ γ)
      (fderiv ℝ (testWave m δ a b θ) x (Pi.single j 1)) 0 := by
    have hf : HasFDerivAt (testWave m δ a b θ) (fderiv ℝ (testWave m δ a b θ) x) (γ 0) := by
      rw [hγ0]; exact hφ_diff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ_deriv
  have hcomp_i : HasDerivAt (fun t => testWave m δ a b θ (γ t) i)
      (fderiv ℝ (testWave m δ a b θ) x (Pi.single j 1) i) 0 := by
    let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
    exact proj_i.hasFDerivAt.comp_hasDerivAt 0 hcomp_vec
  have h1d : HasDerivAt (fun t => testWave m δ a b θ (γ t) i)
      (a i * (cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b j) +
        cutoff2DPartial m j x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ)))) 0 := by
    fin_cases j
    · dsimp only
      have hγ_coords : ∀ t, γ t 0 = x 0 + t ∧ γ t 1 = x 1 := fun t => by simp [γ]
      have hc2_deriv : HasDerivAt (fun t => cutoff2D m (γ t)) (cutoff2DPartial m 0 x) 0 := by
        have heq : (fun t => cutoff2D m (γ t)) = fun t => cutoff1D m (x 0 + t) * cutoff1D m (x 1) := by
          ext t; simp [cutoff2D, (hγ_coords t).1, (hγ_coords t).2]
        rw [heq]
        have hx0 : HasDerivAt (fun t : ℝ => x 0 + id t) 1 0 := by
          simpa only [zero_add] using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        have hc0 : HasDerivAt (fun t : ℝ => cutoff1D m (x 0 + t)) (cutoff1D' m (x 0)) 0 := by
          have h := (hasDerivAt_cutoff1D m (x 0 + 0)).comp 0 hx0
          simpa only [Function.comp_def, id_eq, add_zero, mul_one] using h
        simpa only [cutoff2DPartial, ↓reduceIte] using hc0.mul_const (cutoff1D m (x 1))
      have hw_deriv : HasDerivAt
          (fun t => (1 / m) * wave δ (m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ))
          (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0) 0 := by
        have heq : (fun t => m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ) =
            fun t => (m * (b 0 * x 0 + b 1 * x 1) + θ) + (m * b 0) * id t := by
          ext t; simp [id_eq, (hγ_coords t).1, (hγ_coords t).2]; ring
        have hlin : HasDerivAt (fun t => m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ) (m * b 0) 0 := by
          rw [heq]
          have h := ((hasDerivAt_id (0 : ℝ)).const_mul (m * b 0)).const_add
            (m * (b 0 * x 0 + b 1 * x 1) + θ)
          simpa only [mul_one] using h
        have hwc := (hasDerivAt_wave hδ0 hδ1 (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)).comp 0 hlin
        have hwcm : HasDerivAt
            (fun t => (1 / m) * wave δ (m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ))
            ((1 / m) * (wave' δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ) * (m * b 0))) 0 :=
          hwc.const_mul (1 / m)
        have hval : (1 / m) * (wave' δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ) * (m * b 0)) =
            wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0 := by
          rw [(hγ_coords 0).1, (hγ_coords 0).2, add_zero]
          have : m ≠ 0 := ne_of_gt hm
          field_simp
        rwa [hval] at hwcm
      have hprod : HasDerivAt (fun t => testWave m δ a b θ (γ t) i)
          ((cutoff2DPartial m 0 x * ((1 / m) * wave δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)) +
            cutoff2D m (γ 0) * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0)) * a i) 0 :=
        (hc2_deriv.mul hw_deriv).mul_const (a i)
      have hval : (cutoff2DPartial m 0 x * ((1 / m) * wave δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)) +
          cutoff2D m (γ 0) * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0)) * a i =
          a i * (cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0) +
            cutoff2DPartial m 0 x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ))) := by
        rw [hγ0]; ring
      rwa [hval] at hprod
    · dsimp only
      have hγ_coords : ∀ t, γ t 0 = x 0 ∧ γ t 1 = x 1 + t := fun t => by simp [γ]
      have hc2_deriv : HasDerivAt (fun t => cutoff2D m (γ t)) (cutoff2DPartial m 1 x) 0 := by
        have heq : (fun t => cutoff2D m (γ t)) = fun t => cutoff1D m (x 0) * cutoff1D m (x 1 + t) := by
          ext t; simp [cutoff2D, (hγ_coords t).1, (hγ_coords t).2]
        rw [heq]
        have hx1 : HasDerivAt (fun t : ℝ => x 1 + id t) 1 0 := by
          simpa only [zero_add] using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
        have hc1 : HasDerivAt (fun t : ℝ => cutoff1D m (x 1 + t)) (cutoff1D' m (x 1)) 0 := by
          have h := (hasDerivAt_cutoff1D m (x 1 + 0)).comp 0 hx1
          simpa only [Function.comp_def, id_eq, add_zero, mul_one] using h
        simpa only [cutoff2DPartial, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using
          hc1.const_mul (cutoff1D m (x 0))
      have hw_deriv : HasDerivAt
          (fun t => (1 / m) * wave δ (m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ))
          (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1) 0 := by
        have heq : (fun t => m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ) =
            fun t => (m * (b 0 * x 0 + b 1 * x 1) + θ) + (m * b 1) * id t := by
          ext t; simp [id_eq, (hγ_coords t).1, (hγ_coords t).2]; ring
        have hlin : HasDerivAt (fun t => m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ) (m * b 1) 0 := by
          rw [heq]
          have h := ((hasDerivAt_id (0 : ℝ)).const_mul (m * b 1)).const_add
            (m * (b 0 * x 0 + b 1 * x 1) + θ)
          simpa only [mul_one] using h
        have hwc := (hasDerivAt_wave hδ0 hδ1 (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)).comp 0 hlin
        have hwcm : HasDerivAt
            (fun t => (1 / m) * wave δ (m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ))
            ((1 / m) * (wave' δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ) * (m * b 1))) 0 :=
          hwc.const_mul (1 / m)
        have hval : (1 / m) * (wave' δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ) * (m * b 1)) =
            wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1 := by
          rw [(hγ_coords 0).1, (hγ_coords 0).2, add_zero]
          have : m ≠ 0 := ne_of_gt hm
          field_simp
        rwa [hval] at hwcm
      have hprod : HasDerivAt (fun t => testWave m δ a b θ (γ t) i)
          ((cutoff2DPartial m 1 x * ((1 / m) * wave δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)) +
            cutoff2D m (γ 0) * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1)) * a i) 0 :=
        (hc2_deriv.mul hw_deriv).mul_const (a i)
      have hval : (cutoff2DPartial m 1 x * ((1 / m) * wave δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)) +
          cutoff2D m (γ 0) * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1)) * a i =
          a i * (cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1) +
            cutoff2DPartial m 1 x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ))) := by
        rw [hγ0]; ring
      rwa [hval] at hprod
  exact hcomp_i.unique h1d

private lemma jac_testWave_entry_bound {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a b : Fin 2 → ℝ) (θ : ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    |jac (testWave m δ a b θ) x i j| ≤ |a i| * (|b j| + 3) := by
  rw [jac_testWave hm hδ0 hδ1 a b θ x]
  simp only [Matrix.of_apply]
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (a i))
  have hc2_le : |cutoff2D m x| ≤ 1 := by
    unfold cutoff2D
    have b0 := cutoff1D_bounds m (x 0)
    have b1 := cutoff1D_bounds m (x 1)
    rw [abs_of_nonneg (mul_nonneg b0.1 b1.1)]
    nlinarith
  have hw'_le : |wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ)| ≤ 1 :=
    abs_wave'_le_one hδ0 hδ1 _
  have hw_le : |wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ)| ≤ 1 :=
    abs_wave_le_one δ _
  have hcp_le : |cutoff2DPartial m j x| ≤ 3 * m := by
    unfold cutoff2DPartial
    split_ifs
    · rw [abs_mul]
      have b1 := cutoff1D_bounds m (x 1)
      rw [abs_of_nonneg b1.1]
      calc |cutoff1D' m (x 0)| * cutoff1D m (x 1)
          ≤ (3 * m) * 1 := mul_le_mul (abs_cutoff1D'_le hm.le _) b1.2 b1.1 (by positivity)
        _ = 3 * m := mul_one _
    · rw [abs_mul]
      have b0 := cutoff1D_bounds m (x 0)
      rw [abs_of_nonneg b0.1]
      calc cutoff1D m (x 0) * |cutoff1D' m (x 1)|
          ≤ 1 * (3 * m) := mul_le_mul b0.2 (abs_cutoff1D'_le hm.le _) (abs_nonneg _) zero_le_one
        _ = 3 * m := one_mul _
  have hterm1 : |cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b j)| ≤ |b j| := by
    rw [abs_mul, abs_mul]
    calc |cutoff2D m x| * (|wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ)| * |b j|)
        ≤ 1 * (1 * |b j|) := by
          apply mul_le_mul hc2_le
            (mul_le_mul_of_nonneg_right hw'_le (abs_nonneg _)) (by positivity) zero_le_one
      _ = |b j| := by ring
  have hterm2 : |cutoff2DPartial m j x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ))| ≤ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
    calc |cutoff2DPartial m j x| * ((1 / m) * |wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ)|)
        ≤ (3 * m) * ((1 / m) * 1) := by
          apply mul_le_mul hcp_le
            (mul_le_mul_of_nonneg_left hw_le (by positivity)) (by positivity) (by positivity)
      _ = 3 := by field_simp
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private def innerSq (m : ℝ) : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ => Ioo (2 / m) (1 - 2 / m)

private lemma jac_testWave_on_innerSq {m : ℝ} (hm : 5 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a b : Fin 2 → ℝ) (θ : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ innerSq m) :
    jac (testWave m δ a b θ) x =
      wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) • rankOne a b := by
  have hm_pos : 0 < m := by linarith
  have hx0 := hx 0 trivial
  have hx1 := hx 1 trivial
  have hp0 := cutoff1D_plateau hm_pos hx0.1.le hx0.2.le
  have hp1 := cutoff1D_plateau hm_pos hx1.1.le hx1.2.le
  have hc2 : cutoff2D m x = 1 := by simp [cutoff2D, hp0.1, hp1.1]
  have hcp : ∀ j : Fin 2, cutoff2DPartial m j x = 0 := fun j => by
    fin_cases j <;> simp [cutoff2DPartial, hp0.2, hp1.2]
  rw [jac_testWave hm_pos hδ0 hδ1 a b θ x]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, rankOne, smul_eq_mul, hc2, hcp j]
  ring

private lemma continuous_jac_uncurry (A : Mat2) {m : ℝ} (hm : 0 < m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (a b : Fin 2 → ℝ) :
    Continuous (fun p : ℝ × (Fin 2 → ℝ) => A + jac (testWave m δ a b p.1) p.2) := by
  refine continuous_matrix fun i j => ?_
  have heq : (fun p : ℝ × (Fin 2 → ℝ) => (A + jac (testWave m δ a b p.1) p.2) i j) =
      fun p : ℝ × (Fin 2 → ℝ) =>
        A i j + a i * (cutoff2D m p.2 * (wave' δ (m * (b 0 * p.2 0 + b 1 * p.2 1) + p.1) * b j) +
          cutoff2DPartial m j p.2 * ((1 / m) * wave δ (m * (b 0 * p.2 0 + b 1 * p.2 1) + p.1))) := by
    ext p
    rw [Matrix.add_apply, jac_testWave hm hδ0 hδ1 a b p.1 p.2, Matrix.of_apply]
  rw [heq]
  have hc1D : Continuous (cutoff1D m) := (contDiff_cutoff1D m).continuous
  have hc1D' : Continuous (cutoff1D' m) := by
    unfold cutoff1D'
    have hch : Continuous hRamp := contDiff_hRamp.continuous
    have hch' : Continuous hRamp' := by unfold hRamp'; exact continuous_const.max (by continuity)
    exact ((continuous_const.mul (hch'.comp (by continuity))).mul (hch.comp (by continuity))).sub
      ((hch.comp (by continuity)).mul (continuous_const.mul (hch'.comp (by continuity))))
  have hc2 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => cutoff2D m p.2) :=
    (hc1D.comp ((continuous_apply 0).comp continuous_snd)).mul
      (hc1D.comp ((continuous_apply 1).comp continuous_snd))
  have hcp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => cutoff2DPartial m j p.2) := by
    by_cases hj : j = 0
    · simp only [cutoff2DPartial, hj, ↓reduceIte]
      exact (hc1D'.comp ((continuous_apply 0).comp continuous_snd)).mul
        (hc1D.comp ((continuous_apply 1).comp continuous_snd))
    · simp only [cutoff2DPartial, hj, ↓reduceIte]
      exact (hc1D.comp ((continuous_apply 0).comp continuous_snd)).mul
        (hc1D'.comp ((continuous_apply 1).comp continuous_snd))
  have harg : Continuous (fun p : ℝ × (Fin 2 → ℝ) => m * (b 0 * p.2 0 + b 1 * p.2 1) + p.1) :=
    (continuous_const.mul
      ((continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add
       (continuous_const.mul ((continuous_apply 1).comp continuous_snd)))).add continuous_fst
  have hw : Continuous (wave δ) := (contDiff_wave hδ0 hδ1).continuous
  have hw' : Continuous (wave' δ) := continuous_wave' hδ0 hδ1
  exact continuous_const.add (continuous_const.mul
    ((hc2.mul ((hw'.comp harg).mul continuous_const)).add
     (hcp.mul (continuous_const.mul (hw.comp harg)))))

private def testIntegrand (f : Mat2 → ℝ) (A : Mat2) (m δ : ℝ) (a b : Fin 2 → ℝ)
    (θ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  f (A + jac (testWave m δ a b θ) x)

private def phaseAvgIntegrand (f : Mat2 → ℝ) (A : Mat2) (m δ : ℝ) (a b : Fin 2 → ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, testIntegrand f A m δ a b θ x

private lemma phase_avg_wave_step_m {f : Mat2 → ℝ} (hf_cont : Continuous f) (hf_qc : Quasiconvex f)
    (A : Mat2) (a b : Fin 2 → ℝ) {M : ℝ}
    (hf_le_M : ∀ Y : Mat2, (∀ i j, |Y i j - A i j| ≤ |a i| * (|b j| + 3)) → |f Y| ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℝ} (hm5 : 5 ≤ m) :
    f A ≤ (1 - 4 / m) ^ 2 * (∫ θ in (0 : ℝ)..1, f (A + wave' δ θ • rankOne a b)) +
      M * (1 - (1 - 4 / m) ^ 2) := by
  have hm_pos : 0 < m := by linarith
  obtain ⟨I_δ, hI_δ⟩ : ∃ v : ℝ, v = ∫ θ in (0 : ℝ)..1, f (A + wave' δ θ • rankOne a b) :=
    ⟨_, rfl⟩
  rw [← hI_δ]
  have hper_1d : Periodic (fun θ : ℝ => f (A + wave' δ θ • rankOne a b)) 1 := fun θ => by
    simp only [(periodic_wave' δ) θ]
  have hF_cont : Continuous (uncurry (testIntegrand f A m δ a b)) :=
    hf_cont.comp (continuous_jac_uncurry A hm_pos hδ0 hδ1 a b)
  have hF_bound : ∀ θ x, |testIntegrand f A m δ a b θ x| ≤ M := fun θ x => by
    apply hf_le_M
    intro i j
    simpa [Matrix.add_apply] using jac_testWave_entry_bound hm_pos hδ0 hδ1 a b θ x i j
  have hqc_θ : ∀ θ : ℝ, f A ≤ ∫ x in unitSquare, testIntegrand f A m δ a b θ x := fun θ =>
    hf_qc A (testWave m δ a b θ) (contDiff_testWave m hδ0 hδ1 a b θ)
      (tsupport_testWave_subset hm5 δ a b θ)
  have hK_prod : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Set.pi Set.univ fun _ : Fin 2 => Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hint_prod : Integrable (uncurry (testIntegrand f A m δ a b))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict unitSquare)) := by
    rw [Measure.prod_restrict]
    change IntegrableOn (uncurry (testIntegrand f A m δ a b)) (uIoc (0 : ℝ) 1 ×ˢ unitSquare) volume
    refine (hF_cont.continuousOn.integrableOn_compact hK_prod).mono_set ?_
    exact Set.prod_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
      (Set.pi_mono fun _ _ => Ioo_subset_Icc_self)
  have houter_int : IntervalIntegrable
      (fun θ => ∫ x in unitSquare, testIntegrand f A m δ a b θ x) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact hint_prod.integral_prod_left
  have hint_le : f A ≤ ∫ x in unitSquare, phaseAvgIntegrand f A m δ a b x := by
    have hc : ∫ _ in (0 : ℝ)..1, f A = f A := by simp
    have h1 : f A ≤ ∫ θ in (0 : ℝ)..1, ∫ x in unitSquare, testIntegrand f A m δ a b θ x := by
      rw [← hc]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const houter_int
        fun θ _ => hqc_θ θ
    rwa [intervalIntegral_integral_swap hint_prod] at h1
  have hinner_sub : innerSq m ⊆ unitSquare := by
    intro x hx i _
    have hxi := hx i trivial
    have h2m_pos : 0 < 2 / m := by positivity
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hinner_meas : MeasurableSet (innerSq m) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hunit_meas : MeasurableSet unitSquare :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hG_int_unit : IntegrableOn (phaseAvgIntegrand f A m δ a b) unitSquare volume := by
    have hG_eq : phaseAvgIntegrand f A m δ a b =
        fun x => ∫ θ in uIoc (0 : ℝ) 1, uncurry (testIntegrand f A m δ a b) (θ, x) := by
      ext x
      simp only [phaseAvgIntegrand, intervalIntegral.integral_of_le zero_le_one,
        uIoc_of_le zero_le_one, uncurry]
    rw [hG_eq]
    exact hint_prod.integral_prod_right
  have hsplit : ∫ x in unitSquare, phaseAvgIntegrand f A m δ a b x =
      (∫ x in innerSq m, phaseAvgIntegrand f A m δ a b x) +
        ∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x := by
    rw [← setIntegral_union disjoint_sdiff_right (hunit_meas.diff hinner_meas)
      (hG_int_unit.mono_set hinner_sub) (hG_int_unit.mono_set sdiff_subset)]
    rw [union_sdiff_cancel hinner_sub]
  have hG_on_inner : ∀ x ∈ innerSq m, phaseAvgIntegrand f A m δ a b x = I_δ := by
    intro x hx
    rw [hI_δ]
    unfold phaseAvgIntegrand testIntegrand
    have hcongr : ∀ θ : ℝ,
        f (A + jac (testWave m δ a b θ) x) =
          f (A + wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) • rankOne a b) := fun θ => by
      rw [jac_testWave_on_innerSq hm5 hδ0 hδ1 a b θ hx]
    simp_rw [hcongr]
    obtain ⟨c, hc⟩ : ∃ v : ℝ, v = m * (b 0 * x 0 + b 1 * x 1) := ⟨_, rfl⟩
    rw [← hc]
    have hshift : ∫ θ in (0 : ℝ)..1, f (A + wave' δ (c + θ) • rankOne a b) =
        ∫ θ in c + 0..c + 1, f (A + wave' δ θ • rankOne a b) :=
      intervalIntegral.integral_comp_add_left (fun θ => f (A + wave' δ θ • rankOne a b)) c
    rw [hshift, add_zero]
    simpa only [zero_add] using hper_1d.intervalIntegral_add_eq c 0
  have hvol_unit : (volume unitSquare).toReal = 1 := by
    unfold unitSquare
    rw [Real.volume_pi_Ioo_toReal (fun _ => zero_le_one)]
    norm_num
  have h2m_le : 2 / m ≤ 1 - 2 / m := by
    have h4m : 4 / m ≤ 1 := by rw [div_le_one hm_pos]; linarith
    have hsum : 2 / m + 2 / m = 4 / m := by ring
    linarith
  have hvol_inner : (volume (innerSq m)).toReal = (1 - 4 / m) ^ 2 := by
    unfold innerSq
    rw [Real.volume_pi_Ioo_toReal (fun _ => h2m_le)]
    simp only [Fin.prod_univ_two]
    ring
  have hinner_val : ∫ x in innerSq m, phaseAvgIntegrand f A m δ a b x = (1 - 4 / m) ^ 2 * I_δ := by
    rw [setIntegral_congr_fun hinner_meas hG_on_inner, setIntegral_const, smul_eq_mul,
      Measure.real, hvol_inner]
  have hG_bound : ∀ x, |phaseAvgIntegrand f A m δ a b x| ≤ M := by
    intro x
    unfold phaseAvgIntegrand
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
      (f := fun θ => testIntegrand f A m δ a b θ x)
      (fun θ _ => by rw [Real.norm_eq_abs]; exact hF_bound θ x)
    simpa [Real.norm_eq_abs] using h1
  have hvol_unit_fin : volume unitSquare ≠ ⊤ := by
    unfold unitSquare
    rw [Real.volume_pi_Ioo]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hvol_diff : (volume (unitSquare \ innerSq m)).toReal = 1 - (1 - 4 / m) ^ 2 := by
    rw [measure_sdiff hinner_sub hinner_meas.nullMeasurableSet
      (ne_top_of_le_ne_top hvol_unit_fin (measure_mono hinner_sub))]
    rw [ENNReal.toReal_sub_of_le (measure_mono hinner_sub) hvol_unit_fin,
      hvol_unit, hvol_inner]
  have hdiff_le : ∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x ≤
      M * (1 - (1 - 4 / m) ^ 2) := by
    have h1 : ∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x ≤
        ‖∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x‖ := Real.le_norm_self _
    have h2 : ‖∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x‖ ≤
        M * (volume (unitSquare \ innerSq m)).toReal := by
      have hfin : volume (unitSquare \ innerSq m) < ⊤ :=
        lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hvol_unit_fin (measure_mono sdiff_subset))
      simpa only [Measure.real] using
        norm_setIntegral_le_of_norm_le_const hfin
          (fun x _ => by rw [Real.norm_eq_abs]; exact hG_bound x)
    rw [hvol_diff] at h2
    exact h1.trans h2
  linarith [hint_le, hsplit, hinner_val, hdiff_le]

private lemma phase_avg_wave_le {f : Mat2 → ℝ} (hf_cont : Continuous f) (hf_qc : Quasiconvex f)
    (A : Mat2) (a b : Fin 2 → ℝ) {M : ℝ}
    (hf_le_M : ∀ Y : Mat2, (∀ i j, |Y i j - A i j| ≤ |a i| * (|b j| + 3)) → |f Y| ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    f A ≤ ∫ θ in (0 : ℝ)..1, f (A + wave' δ θ • rankOne a b) := by
  obtain ⟨I_δ, hI_δ⟩ : ∃ v : ℝ, v = ∫ θ in (0 : ℝ)..1, f (A + wave' δ θ • rankOne a b) :=
    ⟨_, rfl⟩
  rw [← hI_δ]
  have h_for_m : ∀ k : ℕ,
      f A ≤ (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2 * I_δ +
        M * (1 - (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2) := by
    intro k
    rw [hI_δ]
    exact phase_avg_wave_step_m hf_cont hf_qc A a b hf_le_M hδ0 hδ1
      (by exact_mod_cast Nat.le_add_left 5 k)
  have h4div : Tendsto (fun k : ℕ => 4 / ((k + 5 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => (((k + 5 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 5) |>.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using hinv.const_mul 4
  have hsq_lim : Tendsto (fun k : ℕ => (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2) atTop
        (𝓝 (((1 : ℝ) - 0) ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h4div).pow 2
    simpa only [sub_zero, one_pow] using h1
  have hrhs_lim : Tendsto
      (fun k : ℕ => (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2 * I_δ +
        M * (1 - (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2))
      atTop (𝓝 I_δ) := by
    have : I_δ = 1 * I_δ + M * (1 - 1) := by ring
    nth_rw 2 [this]
    exact (hsq_lim.mul_const I_δ).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hsq_lim))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (Eventually.of_forall h_for_m)

/-- **Morrey Quasiconvexity Implies Rank-One Convexity**: every continuous quasiconvex function
`f : ℝ^{2×2} → ℝ` is rank-one convex. -/
theorem Quasiconvex.rankOneConvex {f : Mat2 → ℝ} (hf_cont : Continuous f) (hf_qc : Quasiconvex f) :
    RankOneConvex f := by
  suffices hmid_mat : ∀ (A : Mat2) (a b : Fin 2 → ℝ),
      f A ≤ (f (A + rankOne a b) + f (A - rankOne a b)) / 2 by
    intro A a b
    refine convexOn_univ_of_midpoint ?_ fun x y => ?_
    · exact hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    · set mid : ℝ := (x + y) / 2
      set hlf : ℝ := (y - x) / 2
      have hmid_pt : A + mid • rankOne a b + rankOne (hlf • a) b = A + y • rankOne a b := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, rankOne, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, mid, hlf]
        ring
      have hmid_mn : A + mid • rankOne a b - rankOne (hlf • a) b = A + x • rankOne a b := by
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, rankOne, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, mid, hlf]
        ring
      have h := hmid_mat (A + mid • rankOne a b) (hlf • a) b
      rw [hmid_pt, hmid_mn] at h
      linarith
  intro A a b
  let boxPi : Set (Fin 2 → Fin 2 → ℝ) :=
    Set.pi Set.univ fun i => Set.pi Set.univ fun j =>
      Icc (A i j - |a i| * (|b j| + 3)) (A i j + |a i| * (|b j| + 3))
  have hboxPi_compact : IsCompact boxPi :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let boxMat : Set Mat2 := Matrix.of '' boxPi
  have hbox_compact : IsCompact boxMat :=
    hboxPi_compact.image (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))
  obtain ⟨M₀, hM₀⟩ := hbox_compact.exists_bound_of_continuousOn hf_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hf_le_M : ∀ Y : Mat2, (∀ i j, |Y i j - A i j| ≤ |a i| * (|b j| + 3)) → |f Y| ≤ M := by
    intro Y hY
    have hmem : Y ∈ boxMat := by
      show Y ∈ Matrix.of '' boxPi
      refine ⟨fun i j => Y i j, ?_, ?_⟩
      · intro i _ j _
        have hb := abs_le.mp (hY i j)
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · ext i j; rfl
    have h0 : |f Y| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ Y hmem
    exact h0.trans (le_max_left _ _)
  let δseq : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ)
  have hδ_pos : ∀ n, 0 < δseq n := fun n => by dsimp [δseq]; positivity
  have hδ_lt1 : ∀ n, δseq n < 1 := fun n => by
    dsimp [δseq]
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < n + 2)
  have hδ_lim : Tendsto δseq atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2) |>.inv_tendsto_atTop
    simpa [δseq, one_div] using hinv
  let H : ℕ → ℝ → ℝ := fun n θ => f (A + wave' (δseq n) θ • rankOne a b)
  have hH_cont : ∀ n, Continuous (H n) := fun n =>
    hf_cont.comp (continuous_const.add ((continuous_wave' (hδ_pos n) (hδ_lt1 n)).smul continuous_const))
  have hH_bound : ∀ n θ, ‖H n θ‖ ≤ M := fun n θ => by
    rw [Real.norm_eq_abs]
    apply hf_le_M
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, rankOne, Matrix.of_apply, smul_eq_mul,
      add_sub_cancel_left]
    have hw := abs_wave'_le_one (hδ_pos n) (hδ_lt1 n) θ
    rw [abs_mul, abs_mul]
    calc |wave' (δseq n) θ| * (|a i| * |b j|)
        ≤ 1 * (|a i| * |b j|) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = |a i| * |b j| := one_mul _
      _ ≤ |a i| * (|b j| + 3) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hwave'_lim_pos : ∀ θ, 0 < Real.sin (2 * Real.pi * θ) →
      Tendsto (fun n => wave' (δseq n) θ) atTop (𝓝 1) := by
    intro θ hsin
    unfold wave'
    have hnum : Tendsto (fun n => (1 - δseq n) * Real.sin (2 * Real.pi * θ)) atTop
        (𝓝 (Real.sin (2 * Real.pi * θ))) := by
      have h1 : Tendsto (fun n => (1 : ℝ) - δseq n) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hδ_lim
      simpa only [sub_zero, one_mul] using h1.mul_const (Real.sin (2 * Real.pi * θ))
    have hden : Tendsto
        (fun n => Real.sqrt (1 - ((1 - δseq n) * Real.cos (2 * Real.pi * θ)) ^ 2)) atTop
        (𝓝 (Real.sin (2 * Real.pi * θ))) := by
      have heq_sin : Real.sqrt (1 - ((1 - 0) * Real.cos (2 * Real.pi * θ)) ^ 2) =
          Real.sin (2 * Real.pi * θ) := by
        have h1 : 1 - ((1 - (0 : ℝ)) * Real.cos (2 * Real.pi * θ)) ^ 2 =
            Real.sin (2 * Real.pi * θ) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)]
        rw [h1, Real.sqrt_sq hsin.le]
      rw [← heq_sin]
      exact (Real.continuous_sqrt.tendsto _).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).mul_const _).pow 2))
    have hlim : Tendsto
        (fun n => (1 - δseq n) * Real.sin (2 * Real.pi * θ) /
          Real.sqrt (1 - ((1 - δseq n) * Real.cos (2 * Real.pi * θ)) ^ 2))
        atTop (𝓝 (Real.sin (2 * Real.pi * θ) / Real.sin (2 * Real.pi * θ))) :=
      hnum.div hden (ne_of_gt hsin)
    rwa [div_self (ne_of_gt hsin)] at hlim
  have hwave'_lim_neg : ∀ θ, Real.sin (2 * Real.pi * θ) < 0 →
      Tendsto (fun n => wave' (δseq n) θ) atTop (𝓝 (-1)) := by
    intro θ hsin
    unfold wave'
    have hnum : Tendsto (fun n => (1 - δseq n) * Real.sin (2 * Real.pi * θ)) atTop
        (𝓝 (Real.sin (2 * Real.pi * θ))) := by
      have h1 : Tendsto (fun n => (1 : ℝ) - δseq n) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hδ_lim
      simpa only [sub_zero, one_mul] using h1.mul_const (Real.sin (2 * Real.pi * θ))
    have hden : Tendsto
        (fun n => Real.sqrt (1 - ((1 - δseq n) * Real.cos (2 * Real.pi * θ)) ^ 2)) atTop
        (𝓝 (-Real.sin (2 * Real.pi * θ))) := by
      have heq_sin : Real.sqrt (1 - ((1 - 0) * Real.cos (2 * Real.pi * θ)) ^ 2) =
          -Real.sin (2 * Real.pi * θ) := by
        have h1 : 1 - ((1 - (0 : ℝ)) * Real.cos (2 * Real.pi * θ)) ^ 2 =
            (-Real.sin (2 * Real.pi * θ)) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)]
        rw [h1, Real.sqrt_sq (by linarith)]
      rw [← heq_sin]
      exact (Real.continuous_sqrt.tendsto _).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).mul_const _).pow 2))
    have hdiv : Real.sin (2 * Real.pi * θ) / (-Real.sin (2 * Real.pi * θ)) = -1 := by
      have hne : Real.sin (2 * Real.pi * θ) ≠ 0 := ne_of_lt hsin
      field_simp
    have hlim : Tendsto
        (fun n => (1 - δseq n) * Real.sin (2 * Real.pi * θ) /
          Real.sqrt (1 - ((1 - δseq n) * Real.cos (2 * Real.pi * θ)) ^ 2))
        atTop (𝓝 (Real.sin (2 * Real.pi * θ) / (-Real.sin (2 * Real.pi * θ)))) :=
      hnum.div hden (ne_of_gt (by linarith))
    rwa [hdiv] at hlim
  have hlim_half1 : Tendsto (fun n => ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), H n θ) atTop
      (𝓝 (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), f (A + rankOne a b))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall fun n => (hH_cont n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun θ _ => hH_bound n θ
    · exact intervalIntegrable_const
    · have hae : ∀ᵐ θ ∂volume, θ ≠ (1 / 2 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with θ hne hmem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
      have hlt : θ < 1 / 2 := lt_of_le_of_ne hmem.2 hne
      have hsin_pos : 0 < Real.sin (2 * Real.pi * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hmem.1])
          (by nlinarith [Real.pi_pos, hlt])
      have hw := hwave'_lim_pos θ hsin_pos
      have heq_add : A + (1 : ℝ) • rankOne a b = A + rankOne a b := by rw [one_smul]
      rw [← heq_add]
      exact (hf_cont.tendsto _).comp
        (tendsto_const_nhds.add (hw.smul_const (rankOne a b)))
  have hlim_half2 : Tendsto (fun n => ∫ θ in (1 / 2 : ℝ)..1, H n θ) atTop
      (𝓝 (∫ _ in (1 / 2 : ℝ)..1, f (A - rankOne a b))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall fun n => (hH_cont n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun θ _ => hH_bound n θ
    · exact intervalIntegrable_const
    · have hae : ∀ᵐ θ ∂volume, θ ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with θ hne hmem
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hmem
      have hlt : θ < 1 := lt_of_le_of_ne hmem.2 hne
      have hsin_neg : Real.sin (2 * Real.pi * θ) < 0 := by
        have hsub : 2 * Real.pi * θ = (2 * Real.pi * θ - Real.pi) + Real.pi := by ring
        rw [hsub, Real.sin_add_pi]
        exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
          (by nlinarith [Real.pi_pos, hmem.1]) (by nlinarith [Real.pi_pos, hlt]))
      have hw := hwave'_lim_neg θ hsin_neg
      have heq_sub : A + (-1 : ℝ) • rankOne a b = A - rankOne a b := by
        ext i j; simp [sub_eq_add_neg]
      rw [← heq_sub]
      exact (hf_cont.tendsto _).comp
        (tendsto_const_nhds.add (hw.smul_const (rankOne a b)))
  have hsplit_n : ∀ n, ∫ θ in (0 : ℝ)..1, H n θ =
      (∫ θ in (0 : ℝ)..(1 / 2 : ℝ), H n θ) + ∫ θ in (1 / 2 : ℝ)..1, H n θ := fun n =>
    (intervalIntegral.integral_add_adjacent_intervals
      ((hH_cont n).intervalIntegrable 0 (1 / 2))
      ((hH_cont n).intervalIntegrable (1 / 2) 1)).symm
  have hlim_full : Tendsto (fun n => ∫ θ in (0 : ℝ)..1, H n θ) atTop
      (𝓝 ((f (A + rankOne a b) + f (A - rankOne a b)) / 2)) := by
    simp_rw [hsplit_n]
    have hval : (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), f (A + rankOne a b)) +
        (∫ _ in (1 / 2 : ℝ)..1, f (A - rankOne a b)) =
        (f (A + rankOne a b) + f (A - rankOne a b)) / 2 := by
      simp [intervalIntegral.integral_const]
      ring
    rw [← hval]
    exact hlim_half1.add hlim_half2
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_full
    (Eventually.of_forall fun n => phase_avg_wave_le hf_cont hf_qc A a b hf_le_M (hδ_pos n) (hδ_lt1 n))

end TruthMines.Results.MorreyAnisotropicDM
