module

public import TruthMines.Results.SparseGap.SmallValues
public import TruthMines.Results.SparseGap.Limit

/-!
# An effective error bound for smoothing

Halve the radius k times, then apply the small-value estimate once.
The errors over successive groups of halvings form a geometric series.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Polynomial Finset Real MeasureTheory Filter Core.NumberTheory.MahlerMeasure.LogKernel
open scoped Topology

variable {r x : ℝ} {k : ℕ}

private lemma radius_le (hr : 0 < r) (n : ℕ) :
    0 < r*(1/2)^n ∧ r*(1/2)^n ≤ r :=
  ⟨by positivity, mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))⟩

private lemma half_step {u : ℝ} (hu : 0 < u) (hur : u ≤ r) (x : ℝ) :
    log (u^2+x^2) - log ((u/2)^2+x^2) ≤ 3 * weight r x := by
  have ha : 0 < u^2+x^2 := by positivity
  have hb : 0 < (u/2)^2+x^2 := by positivity
  have hc : 0 < r := hu.trans_le hur
  have hw : weight u x ≤ weight r x := by
    unfold weight
    apply (div_le_div_iff₀ ha (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hur 2) (sq_nonneg x)]
  rw [← log_div ha.ne' hb.ne']
  refine (log_le_sub_one_of_pos (div_pos ha hb)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hw (by norm_num)))
  unfold weight
  field_simp
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg x)]

private lemma group_steps (hr : 0 < r) (x : ℝ) (k : ℕ) :
    |log (r^2 + x^2) - log ((r*(1/2)^k)^2 + x^2)| ≤ 3 * (k : ℝ) * weight r x := by
  have he := log_le_log (by positivity : 0 < (r*(1/2)^k)^2+x^2)
    (add_le_add (pow_le_pow_left₀ (radius_le hr k).1.le (radius_le hr k).2 2) le_rfl)
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  clear he
  induction k with
  | zero => simp
  | succ k ih =>
    have h := half_step (radius_le hr k).1 (radius_le hr k).2 x
    rw [pow_succ (1/2 : ℝ) k,← mul_assoc, mul_one_div,Nat.cast_succ]
    linarith

variable {ι : Type*} {s : Finset ι} {a : ι → ℕ} {c : ι → ℂ} {i : ι}

private lemma step_bound (ha : Set.InjOn a s) (hi : i ∈ s) (hc : 1 ≤ ‖c i‖)
    (hr : 0 < r) (hr' : r ≤ 1) :
    |avg (smooth (r^#s) (wave s a c)) - avg (smooth ((r/2)^#s) (wave s a c))| ≤
      36 * (#s : ℝ)^2 * r := by
  let k := #s
  let f := wave s a c
  let A := smooth (r^k) f
  let B := smooth ((r/2)^k) f
  let w := fun t ↦ weight (r^k) ‖f t‖
  let C := fun t ↦ 3 * (k : ℝ) * w t
  have hf : Continuous f := wave_cont _ _ _
  have hA : Continuous A := smooth_cont (by positivity) hf
  have hB : Continuous B := smooth_cont (by positivity) hf
  have hC : Continuous C := continuous_const.mul (weight_cont (by positivity) hf.norm)
  have he (t : ℝ) : |A t - B t| ≤ C t := by
    have h := group_steps (show 0 < r^k by positivity) ‖f t‖ k
    rw [← mul_pow, mul_one_div] at h
    exact h
  have h1 := (avg_mono hA (hB.add hC) (fun t ↦
    sub_le_iff_le_add'.mp (abs_le.mp (he t)).2)).trans_eq (avg_add hB hC)
  have h2 := (avg_mono hB (hA.add hC) (fun t ↦
    sub_le_iff_le_add'.mp (by linarith [(abs_le.mp (he t)).1] : B t - A t ≤ C t))).trans_eq
    (avg_add hA hC)
  have h3 : avg C ≤ 36 * (k : ℝ)^2 * r := by
    unfold C
    rw [avg_mul]
    exact (mul_le_mul_of_nonneg_left (small_values ha hi hc hr hr')
      (show 0 ≤ 3*(k:ℝ) by positivity)).trans_eq (by unfold k; ring)
  change |avg A - avg B| ≤ 36 * (k : ℝ)^2 * r
  exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem smoothing_error (ha : Set.InjOn a s) (hi : i ∈ s) (hc : 1 ≤ ‖c i‖)
    {P : ℂ[X]} (hp : P ≠ 0) (he : ∀ t, wave s a c t = P.eval (turn t))
    (hr : 0 < r) (hr' : r ≤ 1) :
    |avg (smooth (r^#s) (wave s a c)) - 2*log P.mahlerMeasure| ≤ 72 * (#s : ℝ)^2 * r := by
  let u := fun n : ℕ ↦ r*(1/2)^n
  let F := fun z ↦ avg (smooth (z^#s) (wave s a c))
  have hu (n) : 0 < u n := (radius_le hr n).1
  have huv (n) : u n ≤ 1 := (radius_le hr n).2.trans hr'
  have hu' (n) : u (n+1) = u n / 2 := by unfold u; rw [pow_succ]; ring
  have hsum (n : ℕ) : |F r - F (u n)| ≤ 72 * (#s : ℝ)^2 * (r - u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hh : |F (u n) - F (u (n+1))| ≤ 36 * (#s : ℝ)^2 * u n := by
        rw [hu']
        exact step_bound ha hi hc (hu n) (huv n)
      apply (abs_sub_le (F r) (F (u n)) (F (u (n+1)))).trans
      refine (add_le_add ih hh).trans_eq ?_
      rw [hu']
      ring
  have h0 : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul r
  have hk : 0 < #s := card_pos.mpr ⟨i,hi⟩
  have hl : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (2*log P.mahlerMeasure)) := by
    apply smooth_limit hp he (r := fun n ↦ (u n)^#s)
      (fun n ↦ pow_pos (hu n) _) (fun n ↦ pow_le_one₀ (hu n).le (huv n))
    simpa [zero_pow hk.ne'] using h0.pow #s
  apply le_of_tendsto ((tendsto_const_nhds (x := F r) |>.sub hl).abs)
  exact Eventually.of_forall fun n ↦ (hsum n).trans
    (mul_le_mul_of_nonneg_left (sub_le_self r (hu n).le) (by positivity))


end TruthMines.Results.SparseGap
