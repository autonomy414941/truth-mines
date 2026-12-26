module

public import TruthMines.Results.AbcSpectrum.Uniform
public import TruthMines.Results.AbcSpectrum.Lift

/-!
# Many simultaneous exceptions at every sufficiently large height

One constant can be divided freely between the size of the gain and the
logarithm of the number of triples. The loss from moving all examples
above the square root of the height bound is negligible on this scale.
-/

open Filter Real
open scoped Topology

@[expose] public noncomputable section

namespace TruthMines.Results.AbcSpectrum

private lemma log_small : Tendsto (fun H ↦ log H ^ 2 / √H) atTop (𝓝 0) := by
  have hh := ((isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
    tendsto_sqrt_atTop).const_mul 4
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  simp only [Function.comp_apply, id_eq, log_sqrt hH]
  ring

private lemma choose_scale {r : ℝ} (hr : 0 < r) (hc : coefficient * r^2 < 16) :
    ∃ D d : ℝ, 0 < D ∧ coefficient < 1 / D^2 ∧ 0 < d ∧ d < 2 ∧ r/2 < d*D := by
  have h₀ : coefficient * (r/4)^2 < 1 := by linarith
  have h₁ : Continuous (fun X : ℝ ↦ coefficient * X^2) := by fun_prop
  have h₂ : ∀ᶠ X in 𝓝[>] (r/4), r/4 < X := self_mem_nhdsWithin
  obtain ⟨D,hD,h⟩ := (h₂.and
    ((h₁.continuousWithinAt (s := Set.Ioi (r/4))).eventually
      (eventually_lt_nhds h₀))).exists
  have hp : 0 < D := by linarith
  obtain ⟨d,h₁,h₂⟩ := exists_between (show r/2/D < 2 from
    (div_lt_iff₀ hp).mpr (by linarith))
  exact ⟨D,d,hp,(lt_div_iff₀ (by positivity)).mpr h,
    lt_trans (by positivity) h₁,h₂,(div_lt_iff₀ hp).mp h₁⟩

private lemma budget {r d D : ℝ} (hD : 0 < D) (hd : r/2 < d*D) :
    ∀ᶠ H in atTop, r * (√H / log H) + 2 * log H ≤ d * (D * √H / log (D * √H)) := by
  have hr : Tendsto (fun H ↦ log D / log H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h := (tendsto_const_nhds (x := r) |>.add (log_small.const_mul 2)).mul
    (hr.add_const (1/2))
  rw [mul_zero,add_zero,zero_add,← div_eq_mul_one_div] at h
  filter_upwards [h.eventually (eventually_lt_nhds hd),
    (tendsto_sqrt_atTop.const_mul_atTop hD).eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1] with H hb hX hH
  have hl := log_pos hH
  have h₀ := zero_lt_one.trans hH
  have ht := sqrt_pos.2 h₀
  rw [← mul_div_assoc d, le_div_iff₀ (log_pos hX),
    log_mul hD.ne' ht.ne',log_sqrt h₀.le]
  calc
    _ = (r + 2 * (log H ^ 2 / √H)) * (log D / log H + 1/2) * √H := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hb.le ht.le
    _ = _ := mul_assoc _ _ _

/-- For every sufficiently large log height bound `H`, there are more than
`exp U` primitive triples of log height in `(H/2, H]` gaining a factor
strictly larger than `exp L` over the radical. This holds simultaneously
for every nonnegative split `L+U` of the available budget. -/
theorem height_count_proof {r : ℝ} (hr : 0 < r) (hc : coefficient * r^2 < 16) :
    ∀ᶠ H in atTop, ∀ {L U : ℝ}, 0 ≤ L → 0 ≤ U → L+U ≤ r * (√H / log H) →
      exp U < ((window (H/2) H L).ncard : ℝ) := by
  obtain ⟨D,d,hD,ha,hd,hd',hb⟩ := choose_scale hr hc
  have ht := tendsto_sqrt_atTop.const_mul_atTop hD
  filter_upwards [ht.eventually (scale_count_proof ha hd hd' (by norm_num : (0.5:ℝ) < 1)),
    ht.eventually (eventually_ge_atTop 2), budget hD hb, eventually_gt_atTop 1]
    with H h hX hbud hH L U hL hU hLU
  have hl := log_pos hH
  have hp := zero_lt_one.trans hH
  have h₀ : 1 / D^2 * (D * √H)^2 ≤ H := by
    rw [mul_pow, sq_sqrt hp.le]
    exact le_of_eq (by field_simp)
  have he := h (H := H) (L := L + log H) (U := U + log H) (by positivity)
    (by positivity) h₀ (by linarith)
  rw [exp_add, exp_log hp] at he
  apply lt_of_mul_lt_mul_right _ hp.le
  refine lt_of_lt_of_le he ?_
  calc
    _ ≤ ((window 1 H (L+log H)).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard (by
        rintro t ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
        exact ⟨h₁,h₂,h₃,h₄,lt_of_le_of_lt (by linarith) h₅,h₆⟩)
          (window_finite _ _ _))
    _ ≤ ((⌊H⌋₊ * (window (H/2) H L).ncard : ℕ) : ℝ) := Nat.cast_le.mpr (lift_count _ _)
    _ ≤ _ := by
      rw [Nat.cast_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hp.le) (Nat.cast_nonneg _)

end TruthMines.Results.AbcSpectrum
