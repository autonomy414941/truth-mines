module

public import TruthMines.Results.TwistDivisors.Weights

/-! # Summability and smallness over the full dual group of finite-order characters -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Arch

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open MeasureTheory

lemma integrable_two_add_rpow {r : ℝ} (hr : 1 < r) :
    Integrable (fun t : ℝ => (2 + |t|) ^ (-r)) := by
  have h : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-r)) :=
    integrable_one_add_norm (by simpa using hr)
  have hmeas : Continuous (fun t : ℝ => (2 + |t|) ^ (-r)) :=
    Continuous.rpow_const (by fun_prop) fun t => .inl (by positivity)
  refine h.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (2 + |t|) ^ (-r)), Real.norm_eq_abs]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

def K2 : ℝ := ∫ t : ℝ, (2 + |t|) ^ (-(2 : ℝ))

/-- All slopes are compared with this logarithmic weight. -/
def ℓ (L : ℕ) (i : Twist) (t : ℝ) := Real.log ((i.q : ℝ) * (L + |t|))

def E (L : ℕ) (i : Twist) (t : ℝ) := Real.exp (-(5 / 2) * ℓ L i t)

def mass (L : ℕ) (i : Twist) := ∫ t, E L i t * ℓ L i t ^ 2

lemma ℓ_cont {L : ℕ} (hL : 2 ≤ (L : ℝ)) (i : Twist) : Continuous (ℓ L i) := by
  have := q_pos i
  exact Continuous.log (by fun_prop) fun t => by positivity

lemma ℓ_lower {L : ℕ} (hL : 2 ≤ (L : ℝ)) (i : Twist) (t : ℝ) :
    Real.log L ≤ ℓ L i t := by
  apply Real.log_le_log (by linarith)
  exact le_trans (le_add_of_nonneg_right (abs_nonneg t))
    (le_mul_of_one_le_left (by positivity) (q_one i))

lemma E_half {L : ℕ} (hL : 2 ≤ (L : ℝ)) (i : Twist) (t : ℝ) :
    E L i t ≤ 1 / 2 := by
  have hlog := (Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hL).trans (ℓ_lower hL i t)
  calc
    _ ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith [Real.log_pos (by norm_num : 1 < (2 : ℝ))])
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

def charge (L : ℕ) (i : Twist) := (64 * (L : ℝ) ^ (-(1 / 4 : ℝ))) * (i.q : ℝ) ^ (-(9 / 4 : ℝ))

lemma E_weight {L : ℕ} (hL : 2 ≤ (L : ℝ)) (i : Twist) (t : ℝ) :
    E L i t * ℓ L i t ^ 2 ≤ charge L i * (2 + |t|) ^ (-(2 : ℝ)) := by
  let x := (i.q : ℝ) * (L + |t|)
  have hq := q_pos i
  have hx : 0 < x := by unfold x; positivity
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (q_one i) (by linarith [abs_nonneg t]))
  have he : E L i t = x ^ (-(5 / 2 : ℝ)) := by
    rw [E, Real.rpow_def_of_pos hx, mul_comm]
    rfl
  have hl : ℓ L i t ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hl0 (Real.log_le_rpow_div hx.le
      (by norm_num : (0 : ℝ) < 1 / 8)) 2
    exact h.trans_eq (by
      rw [div_pow, ← Real.rpow_mul_natCast hx.le]
      norm_num; ring)
  rw [he]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  have hY : 0 < (L : ℝ) + |t| := by positivity
  have hy : ((L : ℝ) + |t|) ^ (-(9 / 4 : ℝ)) ≤
      (L : ℝ) ^ (-(1 / 4 : ℝ)) * (2 + |t|) ^ (-(2 : ℝ)) := by
    rw [show -(9 / 4 : ℝ) = -(1 / 4 : ℝ) + -(2 : ℝ) by norm_num, Real.rpow_add hY]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [abs_nonneg t]) (by norm_num))
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
      (by positivity) (by positivity)
  rw [mul_left_comm, ← Real.rpow_add hx, show -(5 / 2 : ℝ) + 1 / 4 = -(9 / 4 : ℝ) by norm_num]
  unfold x charge
  rw [Real.mul_rpow hq.le hY.le]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (by positivity))
    (by norm_num : 0 ≤ (64 : ℝ))).trans_eq (by ring)

lemma E_integrable {L : ℕ} (hL : 2 ≤ (L : ℝ)) (i : Twist) :
    Integrable (fun t => E L i t * ℓ L i t ^ 2) := by
  have hl := ℓ_cont hL i
  have hc : Continuous (fun t => E L i t * ℓ L i t ^ 2) := by unfold E; fun_prop
  refine ((integrable_two_add_rpow (by norm_num : 1 < (2 : ℝ))).const_mul
    (charge L i)).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (show 0 ≤ E L i t * ℓ L i t ^ 2 from
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact E_weight hL i t

lemma mass_nonneg (L : ℕ) (i : Twist) : 0 ≤ mass L i :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

def C (L : ℕ) := 64 * (L : ℝ) ^ (-(1 / 4 : ℝ)) * K2

lemma mass_le {L : ℕ} (hL : 2 ≤ (L : ℝ)) (i : Twist) :
    mass L i ≤ C L * (i.q : ℝ) ^ (-(9 / 4 : ℝ)) := by
  have h := integral_mono (E_integrable hL i)
    ((integrable_two_add_rpow (by norm_num : 1 < (2 : ℝ))).const_mul (charge L i)) (E_weight hL i)
  rw [integral_const_mul] at h
  unfold mass C K2
  exact h.trans_eq (by unfold charge; ring)

lemma mass_sum {L : ℕ} (hL : 2 ≤ (L : ℝ)) : Summable (mass L) :=
  Summable.of_nonneg_of_le (mass_nonneg L) (mass_le hL)
    ((conductor_sum (by norm_num : 2 < (9 / 4 : ℝ))).mul_left _)

lemma mass_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∑' i, mass L i ≤ ε := by
  let Z := ∑' i : Twist, (i.q : ℝ) ^ (-(9 / 4 : ℝ))
  have h : Tendsto (fun L => C L * Z) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [C, Function.comp_def, mul_zero, zero_mul] using
      (((h₁.const_mul 64).mul_const K2).mul_const Z)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    h.eventually (gt_mem_nhds hε)] with L hL hsmall
  refine (Summable.tsum_le_tsum (mass_le hL) (mass_sum hL)
    ((conductor_sum (by norm_num : 2 < (9 / 4 : ℝ))).mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact le_of_lt hsmall

end TruthMines.Results.TwistDivisors.Arch
