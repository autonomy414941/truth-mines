module

public import TruthMines.Results.StationaryDivergence.Ricci
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two independent invariant phases

At order twice the multiplier order plus two we test an amplitude
which is gauge for both phases. One order lower we test a sum of
gauge amplitudes, first with equal phase scales, then at scales 2:1. -/
@[expose] public noncomputable section
namespace TruthMines.Results.StationaryDivergence

variable {k l u v : Cov}

private theorem factor_gauge {s : Cov} {h : Two}
    (n : pair s s ≠ 0) (hs : symmetric h) (hr : ric s h = 0) :
    ∃ w, h = gauge s w := by
  refine ⟨(pair s s)⁻¹ • waveGauge s h, ?_⟩
  funext i j
  have he := ric_formula s h hs i j
  rw [hr] at he
  simp only [gauge, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at he ⊢
  field_simp
  linarith

private theorem compare_row {w : Cov} (hk : pair k k = 0)
    (hl : pair l l = 0) (hn : pair k l ≠ 0)
    (h : gauge k u = gauge (k+l) w) :
    pair k u = pair l u ∧ (pair l u = 0 → u = 0) := by
  have a := congrArg (row k) h
  have b := congrArg (row l) h
  rw [row_gauge, row_gauge, pair_add, hk, zero_smul, zero_add, zero_add] at a
  rw [row_gauge, row_gauge, pair_add, hl, pair_comm l k, add_zero] at b
  have aa := congrArg (pair k) a
  have ab := congrArg (pair l) a
  have bb := congrArg (pair l) b
  simp only [pair_add, pair_smul, hk, hl, pair_comm l k] at aa ab bb
  have hw : pair k w = 0 := by
    apply (mul_eq_zero.mp (show pair k l * pair k w = 0 by linarith)).resolve_left hn
  rw [hw] at ab
  have hv : pair l w = pair l u := by
    apply mul_left_cancel₀ hn
    linarith
  have hc : pair k u = pair l u := by
    rw [hv] at ab
    apply mul_left_cancel₀ hn
    linarith
  refine ⟨hc, fun hzero => ?_⟩
  rw [hw, hc, hzero, zero_smul, zero_smul, add_zero] at a
  rw [hv, hzero, zero_smul, add_zero, zero_smul, add_zero, ← a] at b
  exact (smul_eq_zero.mp b).resolve_left hn

private theorem split_pure (hk : pair k k = 0) (hl : pair l l = 0)
    (hn : pair k l ≠ 0) (h : ric (k+l) (gauge k u) = 0) :
    pair k u = pair l u ∧ (pair l u = 0 → u = 0) := by
  have n : pair (k+l) (k+l) ≠ 0 := by
    rw [pair_add_left, pair_add, pair_add, hk, hl, pair_comm l k]
    intro e
    exact hn (by linarith)
  obtain ⟨w, hw⟩ := factor_gauge n (gauge_symm k u) h
  exact compare_row hk hl hn hw

/-- Affineness test for the highest-order fibre Hessian. -/
theorem joint_kernel (hk : pair k k = 0) (hl : pair l l = 0)
    (hn : pair k l ≠ 0) {h : Two}
    (a : h = gauge k u) (b : h = gauge l v) (c : ric (k+l) h = 0) :
    h = 0 := by
  have r := congrArg (row l) (a.symm.trans b)
  rw [row_gauge, row_gauge, hl, pair_comm l k, zero_smul, zero_add] at r
  have d := congrArg (pair l) r
  simp only [pair_add, pair_smul, hl, pair_comm l k] at d
  have hu : pair l u = 0 := by
    exact (mul_eq_zero.mp (show pair k l * pair l u = 0 by linarith)).resolve_left hn
  rw [a] at c
  rw [a, (split_pure hk hl hn c).2 hu]
  funext i j
  simp [gauge]

private theorem clean_mix (h : ric (k+l) (gauge k u + gauge l v) = 0) :
    ric (k+l) (gauge k (u-v)) = 0 := by
  have d : gauge k u + gauge l v = gauge k (u-v) + gauge (k+l) v := by
    funext i j
    simp only [gauge, Pi.add_apply, Pi.sub_apply]
    ring
  rwa [d, ric_add, gauge_zero, add_zero] at h

/-- Closedness test for the one-form obtained by symbol division. -/
theorem two_scales (hk : pair k k = 0) (hl : pair l l = 0)
    (hn : pair k l ≠ 0)
    (h : ric (k+l) (gauge k u + gauge l v) = 0)
    (h₂ : ric ((2:ℝ) • k+l) (gauge ((2:ℝ) • k) u + gauge l v) = 0) :
    u = v := by
  have d := split_pure hk hl hn (clean_mix h)
  have hk₂ : pair ((2:ℝ) • k) ((2:ℝ) • k) = 0 := by
    rw [pair_smul_left, pair_smul, hk, mul_zero, mul_zero]
  have hn₂ : pair ((2:ℝ) • k) l ≠ 0 := by
    rw [pair_smul_left]
    exact mul_ne_zero two_ne_zero hn
  have e := (split_pure hk₂ hl hn₂ (clean_mix h₂)).1
  rw [pair_smul_left, d.1] at e
  exact sub_eq_zero.mp (d.2 (by linarith))

end TruthMines.Results.StationaryDivergence
