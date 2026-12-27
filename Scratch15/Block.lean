import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A consecutive-interval coefficient identifies the oriented triangular
sum. The two statements below use real tests on individual labels, prior
to Fourier inversion. -/
noncomputable section
set_option autoImplicit false

namespace Projection.Block

open Filter Topology Finset

def lagPair (T l : ℝ) : ℝ := max 0 (min T (2*T-l) - max 0 (T-l))

theorem consecutive (T l : ℝ) (hT : 0 ≤ T) :
    lagPair T l = max (2*T-l) 0 - 2*max (T-l) 0 + max (-l) 0 := by
  unfold lagPair
  grind

theorem contract (R : ℝ → ℝ) {M : ℝ} (hb : ∀ x : ℝ, 1 ≤ x → |R x| ≤ M)
    (he : Tendsto (fun x => 2*R (2*x) - R x) atTop (𝓝 0)) :
    Tendsto R atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have half : 0 < ε / 2 := by linarith
  have step (n : ℕ) : ∀ᶠ x in atTop, |R x| ≤ ε/2 + M*(1/2)^n := by
    induction n with
    | zero =>
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      rw [pow_zero, mul_one]
      linarith only [half, hb x hx]
    | succ n ih =>
      have hdiv : Tendsto (fun x : ℝ => x/2) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      filter_upwards [hdiv.eventually ih, hdiv.eventually
        (Metric.tendsto_nhds.mp he (ε/2) half)] with x h1 h2
      change |R (x/2)| ≤ _ at h1
      change dist (2*R (2*(x/2)) - R (x/2)) 0 < ε/2 at h2
      rw [Real.dist_eq, sub_zero, show 2*(x/2)=x by ring] at h2
      rw [abs_le] at h1
      rw [pow_succ, abs_le]
      constructor <;> linarith [abs_lt.mp h2]
  have h0 : Tendsto (fun n : ℕ => M*((1:ℝ)/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).const_mul M
  obtain ⟨n,hn⟩ := ((tendsto_order.mp h0).2 (ε/2) half).exists
  filter_upwards [step n] with x hx
  rw [Real.dist_eq, sub_zero]
  linarith only [hn,hx]

theorem oriented_limit (H : ℝ → ℝ) {M b : ℝ}
    (hb : ∀ x : ℝ, 1 ≤ x → |2 * H x / x^2 - b| ≤ M)
    (he : Tendsto (fun x => (H (2*x) - 2*H x)/x^2) atTop (𝓝 b)) :
    Tendsto (fun x => 2 * H x / x^2) atTop (𝓝 b) := by
  let R := fun x => 2 * H x / x^2 - b
  have hc : Tendsto (fun x => 2*R (2*x)-R x) atTop (𝓝 0) := by
    refine (show Tendsto (fun x => (H (2*x)-2*H x)/x^2 - b) atTop (𝓝 0) by
      simpa using he.sub_const b).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp [R]
    field_simp
    ring
  simpa [R] using (contract R hb hc).add_const b

/-- Apply with the all-ones test in the ordinary law or with one
rank-one matrix projection in the complex block law. -/
theorem forced_integer (r : ℝ) (hr : 0 ≤ r)
    (hv : ∀ n : ℕ, 0 ≤ ∏ i ∈ range n, (r - (i : ℝ))) :
    ∃ m : ℕ, r = m := by
  let k := ⌊r⌋₊
  have hlow : (k : ℝ) ≤ r := Nat.floor_le hr
  rcases hlow.eq_or_lt with h|h
  · exact ⟨k,h.symm⟩
  have hpos : 0 < ∏ i ∈ range (k+1), (r - (i : ℝ)) := by
    refine prod_pos fun i hi => sub_pos.mpr (lt_of_le_of_lt ?_ h)
    exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
  have hneg : r - ((k+1 : ℕ) : ℝ) < 0 := by
    rw [Nat.cast_succ]
    exact sub_neg.mpr (Nat.lt_floor_add_one r)
  have hh := hv (k+1+1)
  rw [prod_range_succ] at hh
  exact (not_lt.mpr hh (mul_neg_of_pos_of_neg hpos hneg)).elim

end Projection.Block
