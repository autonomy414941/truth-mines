module

public import TruthMines.Results.WilsonElectricTail.Electric

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

open Filter Topology Real

private theorem log_growth (x : ℝ) (hx : 0 ≤ x) : log (x+1) ≤ 2*√x := by
  have h : x+1 ≤ (√x+1)^2 := by nlinarith [sq_sqrt hx, sqrt_nonneg x]
  have u := log_le_log (by positivity) h
  rw [log_pow, Nat.cast_ofNat] at u
  linarith [log_le_sub_one_of_pos (show 0 < √x+1 by positivity)]

private theorem sqrt_ratio :
    Tendsto (fun n : ℕ => √(n : ℝ) / n) atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := by positivity
  rw [div_eq_div_iff (by positivity) hp.ne', one_mul, mul_self_sqrt hp.le]

theorem slope_result : Claim.uniformSlope := by
  intro B b M h
  have hM := (h 0).1.trans_le (h 0).2
  let A := 72*M + M^2/4 + 2
  let C := 12*√M + 32
  let radius := fun n : ℕ => (A+C*√(n:ℝ)) / (n:ℝ)
  have hv : Tendsto radius atTop (𝓝 0) := by
    have hA : Tendsto (fun n : ℕ => A / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [radius, add_div, mul_div_assoc, mul_zero, add_zero] using
      hA.add (sqrt_ratio.const_mul C)
  let y := fun n : ℕ => log ((B n).prob (b n) n) / (n : ℝ) + 2*log n - 2*log (b n)
  have hu : ∀ᶠ n in atTop, 2 - radius n ≤ y n ∧ y n ≤ 2 + radius n := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop M)] with n hn hm
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    obtain ⟨hb,he⟩ := h n
    obtain ⟨hl,hr⟩ := (tail_result (B n) (b n) hb).2.2.2 n hn (he.trans hm)
    have hb2 := pow_le_pow_left₀ hb.le he 2
    have hs := sqrt_le_sqrt (mul_le_mul_of_nonneg_right he hp.le)
    rw [sqrt_mul hM.le] at hs
    have hg := log_growth n hp.le
    dsimp only [y,radius,A,C]
    constructor
    · field_simp
      nlinarith [sqrt_nonneg (n:ℝ), mul_nonneg (sqrt_nonneg M) (sqrt_nonneg (n:ℝ))]
    · field_simp
      nlinarith [sqrt_nonneg (n:ℝ), sq_nonneg M]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hv)
    (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hv)
    (hu.mono fun _ e => e.1) (hu.mono fun _ e => e.2)

end TruthMines.Results.WilsonElectricTail
