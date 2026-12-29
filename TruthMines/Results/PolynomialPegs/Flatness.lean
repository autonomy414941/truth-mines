module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Results.PolynomialPegs.Stretch

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp log)
variable {f r : ℝ → ℝ}

/-- Failure of a flat stretch of fixed length gives an exponential bound
on the entire tail, not merely on a subsequence. -/
theorem geometric_tail (hp : ∀ t, 0 < f t) (ha : Antitone f)
    {T D c : ℝ} (hd : 0 < D) (hc : c < 1)
    (h : ∀ t ≥ T, f (t+D) ≤ c * f t) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ t in atTop, f t ≤ C * exp (-a*t) := by
  have hc' : 0 < c := pos_of_mul_pos_left ((hp _).trans_le (h T le_rfl)) (hp T).le
  let a := -log c / D
  have hb : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hc' hc)) hd
  have he : exp (-a*D) = c := by
    rw [show -a*D = log c by unfold a; field_simp, Real.exp_log hc']
  have hi (n : ℕ) : f (T+n*D) ≤ f T * exp (-a*(n*D)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,mul_add (-a),Real.exp_add,he]
      exact (h _ (le_add_of_nonneg_right (by positivity))).trans
        (by rw [← mul_assoc,mul_comm _ c]; exact mul_le_mul_of_nonneg_left ih hc'.le)
  refine ⟨f T * exp (a*(T+D)),a,mul_pos (hp _) (Real.exp_pos _),hb,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  let n := ⌊(t-T)/D⌋₊
  have h₁ : (n : ℝ)*D ≤ t-T := (le_div_iff₀ hd).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hd.le))
  have h₂ : t-T < ((n:ℝ)+1)*D := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine (ha (show T+n*D ≤ t by linarith)).trans ((hi n).trans ?_)
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (hp T).le
  rw [Real.exp_le_exp]
  linarith [mul_lt_mul_of_pos_left h₂ hb]

theorem flat_of_no_exp (hp : ∀ t, 0 < f t) (ha : Antitone f)
    (hr : ∀ t ≥ 0, r t ^ 2 ≤ f t)
    (hne : ¬∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ t in atTop, r t ≤ C * exp (-a*t))
    (T D c : ℝ) (hd : 0 < D) (hc : c < 1) : ∃ t ≥ T, c * f t < f (t+D) := by
  by_contra! h
  obtain ⟨C,a,hC,ha',hb⟩ := geometric_tail hp ha hd hc h
  refine hne ⟨C+1,a/2,by positivity,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 0] with t ht ht'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (exp _),← Real.exp_add,show -(a/2)*t + -(a/2)*t = -a*t by ring]
  exact ((hr t ht').trans ht).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le)

end TruthMines.PolynomialPegs
