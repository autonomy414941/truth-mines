module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Vacuum
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Connected
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Lehmann
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Zero-temperature projection at a simple top eigenvalue
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace
open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- Ground-state dominance of the partition function at fixed volume.
The transfer need not have been rescaled to have spectral radius one. -/
theorem relative_trace_tendsto {i : T.Index} (hi : 0 < T.value i)
    (htop : ∀ j, j ≠ i → T.value j < T.value i) :
    Tendsto (fun p : ℕ => T.Z p / T.value i ^ p) atTop (𝓝 1) := by
  classical
  let r (j : T.Index) := T.value j / T.value i
  have hr (j) : 0 ≤ r j := div_nonneg (T.nonneg j) hi.le
  have h₀ : r i = 1 := div_self hi.ne'
  have hlt (j) (hj : j ≠ i) : r j < 1 := (div_lt_one hi).mpr (htop j hj)
  have hs : Summable r := by
    simpa only [r, pow_one] using (T.summable 1 (by decide)).div_const (T.value i)
  have hcon (j : T.Index) : Tendsto (fun n : ℕ => r j ^ n) atTop
      (𝓝 (if j = i then (1 : ℝ) else 0)) := by
    by_cases h : j = i
    · subst j
      simp [h₀]
    · rw [ite_eq_right h]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (hr j) (hlt j h)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ j, ‖r j ^ n‖ ≤ r j := by
    filter_upwards [eventually_ge_atTop 1] with n hn j
    rw [Real.norm_of_nonneg (pow_nonneg (hr j) n)]
    by_cases h : j = i
    · subst j
      simp [h₀]
    simpa only [pow_one] using pow_le_pow_of_le_one (hr j) (hlt j h).le hn
  have hc := tendsto_tsum_of_dominated_convergence (f := fun n j => r j ^ n)
    (g := fun j => if j = i then (1 : ℝ) else 0) hs hcon hb
  simpa only [r, div_pow, tsum_div_const, Z, (hasSum_ite_eq i (1 : ℝ)).tsum_eq] using hc

theorem covariance_zero_le {p w : ℕ} (h : 2*w < p) (A : H →L[ℂ] H) :
    ‖T.covariance p w 0 A‖ ≤ T.Z (p-2*w) / T.Z p * ‖A‖ ^ 2 := by
  have hh : 2*w+0 < p := h
  have hc := T.covariance_eq hh A
  have hnorm : ‖T.covariance p w 0 A‖ ≤ ‖T.pair p w 0 A‖ := by
    rw [covariance, T.pair_eq_norm hh, T.pair_eq_norm hh A] at hc
    apply_fun Complex.re at hc
    simp only [Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_pow] at hc
    exact hc.le.trans (sub_le_self _ (sq_nonneg _))
  refine hnorm.trans (hasSum_le (fun i => ?_) (T.hasSum_diagonal_zero p w h A)
    (((T.powers (p-2*w) (by omega)).div_const (T.Z p)).mul_right (‖A‖ ^ 2)))
  rw [T.diagonal_zero]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg (T.nonneg _) _)
    (T.pos p (by omega)).le)
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [T.basis.orthonormal.1 i, mul_one] using A.le_opNorm (T.basis i)) _

/-- The standard zero-temperature projection formula for any fixed
bounded slab, with no choice of phase for its vacuum vector. -/
theorem mean_tendsto_vacuum {i : T.Index} (hi : 0 < T.value i)
    (htop : ∀ j, j ≠ i → T.value j < T.value i)
    (w : ℕ) (A : H →L[ℂ] H) :
    Tendsto (fun p => T.mean p w A) atTop
      (𝓝 (⟪T.basis i, A (T.basis i)⟫_ℂ / (T.value i : ℂ)^w)) := by
  have hr := T.relative_trace_tendsto hi htop
  have hs : Tendsto (fun p : ℕ => p - 2*w) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+2*w)] with p hp
    omega
  have hu := ((hr.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
    (((hr.comp hs).div (hr.mul_const (T.value i ^ (2*w))) (by positivity)).mul_const
      (‖A‖ ^ 2)))
  rw [sub_self, zero_mul] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by
      simpa only [Real.sqrt_zero] using hu.sqrt)
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (2*w)] with p hp
  have hz := T.pos p (by omega)
  have hx : 0 ≤ T.Z p / T.value i ^ p - 1 := by
    apply sub_nonneg.mpr
    apply (one_le_div (pow_pos hi _)).mpr
    exact term_le_sum (T.powers p (by omega)) (fun j => pow_nonneg (T.nonneg j) p) i
  have hrp : T.Z (p-2*w) / T.value i ^ (p-2*w) /
      (T.Z p / T.value i ^ p * T.value i ^ (2*w)) = T.Z (p-2*w) / T.Z p := by
    have he : T.value i ^ p = T.value i ^ (p-2*w) * T.value i ^ (2*w) := by
      rw [← pow_add, Nat.sub_add_cancel hp.le]
    rw [he]
    field_simp
  apply Real.le_sqrt_of_sq_le
  change _ ≤ (T.Z p / T.value i ^ p - 1) *
    (T.Z (p-2*w) / T.value i ^ (p-2*w) /
    (T.Z p / T.value i ^ p * T.value i ^ (2*w)) * ‖A‖ ^ 2)
  rw [hrp]
  exact (T.vacuum_mean_le hp A i hi).trans
    (mul_le_mul_of_nonneg_left (T.covariance_zero_le hp A) hx)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

