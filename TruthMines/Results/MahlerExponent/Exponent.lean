module

public import TruthMines.Results.MahlerExponent.Levels

/-!
# The exact growth exponent of counts at fixed Mahler cap
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter TruthMines.Results.MahlerCount


open Filter Real
open scoped Topology

variable {T : ℝ} {D : ℕ} {a : ℕ → ℕ}

private theorem lower_log (hlow : ∀ D, 2^Nat.sqrt D ≤ a D) (hd : 0 < D) :
    √(D:ℝ) * (log 2 / 2) ≤ log (a D:ℝ) := by
  have hh : √(D:ℝ) ≤ 2*(D.sqrt:ℝ) := by
    have h := (sqrt_le_left (show 0 ≤ (D.sqrt:ℝ)+1 by positivity)).mpr
      (show (D:ℝ) ≤ ((D.sqrt:ℝ)+1)^2 by exact_mod_cast (Nat.lt_succ_sqrt' D).le)
    linarith [show (1:ℝ) ≤ D.sqrt by exact_mod_cast Nat.sqrt_pos.mpr hd]
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^D.sqrt)
    (show (2:ℝ)^D.sqrt ≤ a D by exact_mod_cast hlow D)
  rw [log_pow] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right hh (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

private theorem upper_log (hT : 1 ≤ T) (hlow : ∀ D, 2^Nat.sqrt D ≤ a D)
    (hupp : ∀ D, a D ≤ (upTo D T).ncard) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 2 ≤ D → 1 ≤ log D →
      log (a D:ℝ) ≤ C * √(D:ℝ) * log D := by
  let c := 760*T^3 * √(2*(1+exp 2)*(1+4*log T))
  have ht := zero_lt_one.trans_le hT
  have hl := log_nonneg hT
  have hc : 0 < c := by unfold c; positivity
  refine ⟨3*c, by positivity, ?_⟩
  intro D hd he
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hp : (0:ℝ) < D := by linarith
  have hlog : log (D+2:ℝ) ≤ 2*log D := by
    have hh := log_le_log (by positivity) (show (D+2:ℝ) ≤ (D:ℝ)^2 by nlinarith)
    rwa [log_pow, Nat.cast_ofNat] at hh
  have hcount : (0:ℝ) < a D :=
    Nat.cast_pos.mpr ((pow_pos (by decide : (0:ℕ)<2) _).trans_le (hlow D))
  have hi := log_le_log hcount ((Nat.cast_le.mpr (hupp D)).trans (fixed_cap_upper hT D))
  rw [log_exp] at hi
  have hh : √((D+1:ℝ)*(1+log (D+2:ℝ))) ≤ 3*√(D:ℝ)*log D := by
    have := zero_lt_one.trans_le he
    rw [sqrt_le_left (by positivity), mul_pow, mul_pow, sq_sqrt hp.le]
    have h1 := mul_le_mul (by linarith : (D+1:ℝ) ≤ 2*D)
      (by linarith : 1+log (D+2:ℝ) ≤ 3*log D)
      (by linarith [log_nonneg (by linarith : 1 ≤ (D+2:ℝ))]) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (by nlinarith : 6*log D ≤ 9*(log D)^2) hp.le
    linarith only [h1,h2]
  exact hi.trans ((mul_le_mul_of_nonneg_left hh hc.le).trans_eq (by ring))

private theorem loglog_small :
    Tendsto (fun D : ℕ => log (log D) / log D) atTop (𝓝 0) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_log_atTop.comp h)
  refine he.congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with D hd
  change 0 < log D at hd
  simp only [Function.comp_apply, pow_one, exp_neg, exp_log hd, div_eq_mul_inv]

private theorem sandwich (hT : 1 ≤ T) (hlow : ∀ D, 2^Nat.sqrt D ≤ a D)
    (hupp : ∀ D, a D ≤ (upTo D T).ncard) :
    Tendsto (fun D : ℕ => log (log (a D:ℝ)) / log D) atTop (𝓝 (1/2)) := by
  obtain ⟨C,hC,hu⟩ := upper_log hT hlow hupp
  let c := log 2 / 2
  have hc : 0 < c := div_pos (log_pos (by norm_num)) (by norm_num)
  have hl : Tendsto (fun D : ℕ => log D) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x := (1/2:ℝ))).add (hl.const_div_atTop (log c))
  have h2 := ((tendsto_const_nhds (x := (1/2:ℝ))).add (hl.const_div_atTop (log C))).add loglog_small
  simp only [add_zero] at h1 h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,hl.eventually (eventually_gt_atTop 0)] with D hd he
    have h := log_le_log (mul_pos (sqrt_pos_of_pos (Nat.cast_pos.mpr hd)) hc)
      (lower_log hlow hd)
    rw [log_mul (by positivity) hc.ne', log_sqrt (by positivity)] at h
    change 0 < log D at he
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 2,hl.eventually (eventually_ge_atTop 1)] with D hd he
    change 1 ≤ log D at he
    have he' := zero_lt_one.trans_le he
    have hd' : 0 < D := by omega
    have hh : 0 < log (a D:ℝ) :=
      (mul_pos (sqrt_pos_of_pos (Nat.cast_pos.mpr hd')) hc).trans_le (lower_log hlow hd')
    have h := log_le_log hh (hu D hd he)
    rw [log_mul (by positivity) he'.ne',log_mul hC.ne' (by positivity),
      log_sqrt (by positivity)] at h
    field_simp
    linarith

/-- Every fixed sublevel set, including all signs and multiplicities,
has log cardinality D^(1/2+o(1)) as the degree bound D grows. -/
theorem growth_exponent_proof (T : ℝ) (hT : 1 ≤ T) :
    Tendsto (fun D : ℕ => log (log ((upTo D T).ncard:ℝ)) / log D) atTop (𝓝 (1/2)) :=
  sandwich (a := fun D => (upTo D T).ncard) hT (count_lower hT) (fun _ => le_rfl)

/-- The same exponent holds for degree exactly D and measure exactly m. -/
theorem level_exponent_proof (m : ℕ) (hm : 0 < m) :
    Tendsto (fun D : ℕ => log (log ((level D m).ncard:ℝ)) / log D) atTop (𝓝 (1/2)) :=
  sandwich (a := fun D => (level D m).ncard) (T := m) (by exact_mod_cast hm)
    (fun D => (level_lower hm D).2) (level_upper hm le_rfl)

end TruthMines.Results.MahlerExponent
