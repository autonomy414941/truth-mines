module

public import TruthMines.Results.SubWeyl.Shape

/-!
# A partition by unit translates

The window between two nested bumps is supported away from zero.
For absolute value at least one, only nonnegative scales are needed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory
open scoped ContDiff

variable {u : ℝ} (hu : 1 < u)

def gate (hu : 1 < u) : ContDiffBump (0 : ℝ) :=
  ⟨u⁻¹,1,inv_pos.mpr (zero_lt_one.trans hu),inv_lt_one_of_one_lt₀ hu⟩

def band (hu : 1 < u) (x : ℝ) := gate hu x - gate hu (u*x)

def damp (hu : 1 < u) (x : ℝ) := x*deriv (gate hu) x

theorem gate_in {x : ℝ} (hx : |x| ≤ u⁻¹) : gate hu x = 1 :=
  (gate hu).one_of_mem_closedBall (by simpa [Metric.mem_closedBall,gate] using hx)

theorem gate_out {x : ℝ} (hx : 1 ≤ |x|) : gate hu x = 0 :=
  (gate hu).zero_of_le_dist (by simpa [gate] using hx)

theorem gate_scale {x : ℝ} (hx : u⁻¹ ≤ |x|) : gate hu (u*x) = 0 := by
  have hp := zero_lt_one.trans hu
  apply gate_out
  rw [abs_mul,abs_of_pos hp]
  simpa [hp.ne'] using mul_le_mul_of_nonneg_left hx hp.le

theorem band_out {x : ℝ} (hx : 1 ≤ |x|) : band hu x = 0 := by
  rw [band,gate_out hu hx,gate_scale hu ((inv_lt_one_of_one_lt₀ hu).le.trans hx),sub_zero]

theorem band_pair {x : ℝ} (hx : u⁻¹ ≤ |x|) (hx' : |x| ≤ 1) :
    band hu x + band hu (x/u) = 1 := by
  have hp := zero_lt_one.trans hu
  rw [band,band,gate_scale hu hx,gate_in hu (x := x/u) (by
    rw [abs_div,abs_of_pos hp,← one_div]
    exact div_le_div_of_nonneg_right hx' hp.le),mul_div_cancel₀ x hp.ne']
  ring

theorem band_far {x : ℝ} (hx : |x| < u⁻¹) : band hu (x/u) = 0 := by
  have hp := zero_lt_one.trans hu
  rw [band,mul_div_cancel₀ x hp.ne',gate_in hu hx.le,gate_in hu (x := x/u) (by
    rw [abs_div,abs_of_pos hp,← one_div]
    exact div_le_div_of_nonneg_right (hx.le.trans (inv_lt_one_of_one_lt₀ hu).le) hp.le),sub_self]

theorem band_shape : Shape (band hu) := by
  have hb : ContDiff ℝ ∞ (gate hu) := (gate hu).contDiff
  have hc := (gate hu).hasCompactSupport
  have ht : Tendsto (fun x : ℝ => u*x) (𝓝 0) (𝓝 0) := by
    have hm : Continuous (fun x : ℝ => u*x) := continuous_const.mul continuous_id'
    simpa using hm.tendsto 0
  refine ⟨hb.sub (hb.comp (contDiff_const.mul contDiff_id)),
    hc.sub (hc.comp_smul (c := u) (zero_lt_one.trans hu).ne'),notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
  filter_upwards [(gate hu).eventuallyEq_one,ht.eventually (gate hu).eventuallyEq_one] with x hx hy
  exact sub_eq_zero.mpr (hx.trans hy.symm)

theorem damp_shape : Shape (damp hu) := by
  have hb : ContDiff ℝ ∞ (gate hu) := (gate hu).contDiff
  refine ⟨contDiff_id.mul (contDiff_infty_iff_deriv.mp hb).2,
    (gate hu).hasCompactSupport.deriv.mul_left,notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
  filter_upwards [(gate hu).eventuallyEq_one.deriv] with x hx
  change deriv (gate hu) x = deriv (fun _ : ℝ => (1:ℝ)) x at hx
  simp [damp,hx]

theorem band_deriv (x : ℝ) :
    HasDerivAt (fun t => (band hu t:ℂ))
      (↑(deriv (gate hu) x - deriv (gate hu) (u*x)*u)) x := by
  have hb : Differentiable ℝ (gate hu) := (gate hu).contDiff.differentiable (n := ∞) (by simp)
  have ht : HasDerivAt (fun t : ℝ => u*t) u x := by
    simpa using (hasDerivAt_id' x).const_mul u
  exact ((hb x).hasDerivAt.sub ((hb (u*x)).hasDerivAt.comp x ht)).ofReal_comp

theorem band_telescope {y : ℝ} (hy : 1 ≤ |y|) :
    HasSum (fun n : ℕ => band hu (y/u^n)) 1 := by
  have hp := zero_lt_one.trans hu
  have ht := (tendsto_const_nhds (x := y)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hu)
  have hv := ht.eventually (gate hu).eventuallyEq_one
  have he : ∀ n : ℕ, u*(y/u^(n+1)) = y/u^n := by
    intro n
    rw [pow_succ]
    field_simp
  have hs : Summable (fun n : ℕ => band hu (y/u^n)) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hv
    refine summable_of_ne_finset_zero (s := Finset.range (N+1)) ?_
    intro n hn
    simp only [Finset.mem_range,not_lt] at hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact sub_eq_zero.mpr ((hN (k+1) (by omega)).trans
      (by rw [he]; exact (hN k (by omega)).symm))
  apply hs.hasSum_iff_tendsto_nat.mpr
  refine tendsto_const_nhds.congr' ?_
  have hw : Tendsto (fun n : ℕ => u*(y/u^n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := u)).mul ht
  filter_upwards [hw.eventually (gate hu).eventuallyEq_one] with n hn
  let f := fun m : ℕ => gate hu (u*(y/u^m))
  have he' : ∀ i, band hu (y/u^i) = f (i+1)-f i := by
    intro i
    simp only [band,f,he]
  simp only [he']
  rw [Finset.sum_range_sub f]
  simp only [f,pow_zero,div_one,
    gate_scale hu ((inv_lt_one_of_one_lt₀ hu).le.trans hy),sub_zero]
  exact hn.symm


end TruthMines.Results.SubWeyl
