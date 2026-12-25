module

public import TruthMines.Results.Unlinking.Peak
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Quadratic contact with the norm at a maximizing direction

We avoid differentiating a fractional power. The difference of the
integer powers is polynomial on lines and has a double zero. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp Polynomial
namespace TruthMines.Results.Unlinking


private theorem polynomial_contact (p : Polynomial ℝ) (hz : p.eval 0 = 0)
    (hn : ∀ t, 0 ≤ p.eval t) : ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), p.eval t ≤ t^2 * K := by
  have hm : IsLocalMin (fun t => p.eval t) 0 :=
    Filter.Eventually.of_forall fun t => hz.le.trans (hn t)
  have hd := hm.hasDerivAt_eq_zero (p.hasDerivAt 0)
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at hd
  have hdv : X^2 ∣ p := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact (p.coeff_zero_eq_eval_zero).trans hz
    · simpa using hd
  obtain ⟨q, rfl⟩ := hdv
  refine ⟨q.eval 0 + 1, ?_⟩
  filter_upwards [q.continuous.continuousAt.eventually (gt_mem_nhds
    (show q.eval 0 < q.eval 0 + 1 by linarith))] with t ht
  rw [eval_mul, eval_pow, eval_X]
  exact mul_le_mul_of_nonneg_left ht.le (sq_nonneg _)

private theorem root_gap {A B : ℝ} {d : ℕ} (hd : 0 < d) (ha : 1/2 ≤ A)
    (hb : 0 ≤ B) (h : B ≤ A) : (A - B) * (1/2 : ℝ)^(d-1) ≤ A^d - B^d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_sub_one, pow_succ, pow_succ B]
  calc
    _ ≤ (A - B) * A^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha _) (sub_nonneg.mpr h)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h n) hb]

variable {f : V → ℝ} {d : ℕ} {v : V}

/-- Along each transverse line the gauge falls short by at most O(t²). -/
theorem Peak.contact (hv : Peak f d v) (hf : Form f d) (y : V) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖t • y + v‖^2 - gauge d (f v) (f (t • y + v)) ≤ t^2 * K := by
  obtain ⟨p, _, hp⟩ := hf.line y v
  let A : Polynomial ℝ := X^2 * C (‖y‖^2) + C 2 * (X * C ⟪y, v⟫) + C (‖v‖^2)
  have he (t : ℝ) : A.eval t = ‖t • y + v‖^2 := by
    simp [A, norm_add_sq_real, norm_smul, mul_pow, real_inner_smul_left, mul_comm t]
  let q := A^d - (p * C (f v)⁻¹)^2
  have hq (t : ℝ) : q.eval t = (‖t • y + v‖^2)^d - gauge d (f v) (f (t • y + v))^d := by
    rw [gauge_pow hf.pos, hp, div_eq_mul_inv]
    simp [q, he]
  have hz : q.eval 0 = 0 := by
    rw [hq, gauge_pow hf.pos]
    simp [hv.unit, div_self hv.nz]
  have hn (t : ℝ) : 0 ≤ q.eval t := by
    rw [hq]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (gauge_nn _ _ _) (hv.gauge_le hf.pos _) _)
  obtain ⟨K, hK⟩ := polynomial_contact q hz hn
  refine ⟨K / (1/2 : ℝ)^(d-1), ?_⟩
  have h0 : 1/2 < A.eval 0 := by simp [he, hv.unit]; norm_num
  filter_upwards [hK, A.continuous.continuousAt.eventually (lt_mem_nhds h0)] with t ht ha
  change 1/2 < A.eval t at ha
  rw [he] at ha
  rw [hq] at ht
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact (root_gap hf.pos ha.le (gauge_nn _ _ _) (hv.gauge_le hf.pos _)).trans ht

end TruthMines.Results.Unlinking
