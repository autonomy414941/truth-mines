module

public import Scratch15.Dirichlet
public import Mathlib.Analysis.PSeries

/-! The piecewise linear sum at the actual log-integer frequencies.
Taking a second difference at a single knot recovers a coefficient.
This allows summability to be deduced from the same power bound. -/
@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Topology Set

namespace Projection.Abel

def ramp (a t : ℝ) := max (t-a) 0

def layer (b : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  b n / n * (ramp (Real.log n) t : ℂ)

def polygon (b : ℕ → ℂ) (t : ℝ) := ∑' n, layer b n t

def HasPower (H : ℝ → ℂ) (r : ℕ) (δ C : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧
    ∀ t : ℝ, 0 < t → ‖H t - (r:ℂ)*t^2/2‖ ≤ C*t^((2:ℝ)-δ)

theorem polygon_eq (b : ℕ → ℂ) (t : ℝ) {N : ℕ} (h : Real.exp t < N) :
    polygon b t = ∑ n ∈ Finset.range N, layer b n t := by
  apply tsum_eq_sum
  intro n hn
  have hx : Real.exp t < n :=
    h.trans_le (Nat.cast_le.mpr (le_of_not_gt (mt Finset.mem_range.mpr hn)))
  have hp : 0 < (n:ℝ) := (Real.exp_pos _).trans hx
  have he : t < Real.log n := (Real.lt_log_iff_exp_lt hp).mpr hx
  simp [layer, ramp, max_eq_right (sub_nonpos.mpr he.le)]

theorem continuous_polygon (b : ℕ → ℂ) : Continuous (polygon b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp t)
  have hh : Continuous (fun x => ∑ n ∈ Finset.range N, layer b n x) := by
    unfold layer ramp
    fun_prop
  apply hh.continuousAt.congr
  filter_upwards [Real.continuous_exp.continuousAt.eventually (gt_mem_nhds hN)] with x hx
  exact (polygon_eq b x hx).symm

theorem polygon_zero (b : ℕ → ℂ) {t : ℝ} (ht : t ≤ 0) : polygon b t = 0 := by
  unfold polygon
  rw [← tsum_zero (α := ℂ) (β := ℕ)]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn,layer]
  have hh := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  simp [layer, ramp, max_eq_right (sub_nonpos.mpr (ht.trans hh))]

theorem log_separation {n m : ℕ} (hn : n ≠ 0) (hm : n < m) :
    Real.log n + 1/(2*n:ℝ) ≤ Real.log m := by
  have h : 0 < (n:ℝ) := by positivity
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hs : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  have he := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
  rw [Real.log_div h.ne' (by positivity)] at he
  have ho : 1/(2*n:ℝ) ≤ 1/(n+1:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hh : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by field_simp
  linarith only [he,ho,hh,Real.log_le_log (by positivity) hs]

theorem layer_gap (b : ℕ → ℂ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ n) :
    let x := Real.log n
    let h := 1/(2*n:ℝ)
    layer b m (x+h) + layer b m (x-h) - 2*layer b m x = 0 := by
  dsimp only
  by_cases hm0 : m = 0
  · simp [layer, hm0]
  have h : 0 < 1/(2*n:ℝ) := by positivity
  rcases hm.lt_or_gt with he|he
  · have hf := log_separation hm0 he
    have hs : 1/(2*n:ℝ) ≤ 1/(2*m:ℝ) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he.le) (by norm_num))
    unfold layer ramp
    rw [max_eq_left (by linarith : 0 ≤ Real.log n + 1/(2*n:ℝ) - Real.log m),
      max_eq_left (by linarith : 0 ≤ Real.log n - 1/(2*n:ℝ) - Real.log m),
      max_eq_left (by linarith : 0 ≤ Real.log n - Real.log m)]
    push_cast
    ring
  · have hf := log_separation hn he
    unfold layer ramp
    rw [max_eq_right (by linarith : Real.log n + 1/(2*n:ℝ) - Real.log m ≤ 0),
      max_eq_right (by linarith : Real.log n - 1/(2*n:ℝ) - Real.log m ≤ 0),
      max_eq_right (by linarith : Real.log n - Real.log m ≤ 0)]
    simp

theorem kink (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    let x := Real.log n
    let h := 1/(2*n:ℝ)
    polygon b (x+h) + polygon b (x-h) - 2*polygon b x =
      b n / (2*n^2:ℂ) := by
  intro x h
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (x+h))
  have hlo := (Real.exp_lt_exp.mpr (show x-h < x+h by linarith)).trans hN
  have hmid := (Real.exp_lt_exp.mpr (show x < x+h by linarith)).trans hN
  rw [polygon_eq b _ hN, polygon_eq b _ hlo, polygon_eq b _ hmid, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_eq_single n]
  · change layer b n (x+h) + layer b n (x-h) - 2*layer b n x = _
    unfold layer ramp
    dsimp [x]
    simp only [add_sub_cancel_left, sub_right_comm (Real.log n) h, sub_self, zero_sub,
      max_eq_left hh.le, max_eq_right (neg_nonpos.mpr hh.le), max_self]
    simp [h]
    field_simp
  · intro m _ hm
    exact layer_gap b hn hm
  · intro he
    rw [show x = Real.log n from rfl, Real.exp_log (by positivity)] at hmid
    exact (he (Finset.mem_range.mpr (Nat.cast_lt.mp hmid))).elim

end Projection.Abel
