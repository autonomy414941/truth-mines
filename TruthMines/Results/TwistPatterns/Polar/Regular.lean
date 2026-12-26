module

public import TruthMines.Results.TwistPatterns.Polar.Path

/-! # Uniform control of the sum of the regular kernel integrals -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Polar

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open scoped Interval

variable [DecidableEq Twist] {CH c : ℝ}
variable (K : Kernel charsP (3 / 4 - 1 / 6) CH) (A : Step c)

def size (i : Twist) (t : ℝ) := Real.log ((i.q : ℝ) * (2 + |t|)) + 1

omit [DecidableEq Twist] in
lemma size_one (i : Twist) (t : ℝ) : 1 ≤ size i t := by
  have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (q_one i)
    (by linarith [abs_nonneg t] : 1 ≤ 2 + |t|))
  exact le_add_of_nonneg_left h

def reg (i : Twist) (z : ℂ) := ∑' j, path (K.H i j) (A.a j) z

lemma path_bound (hCH : 0 ≤ CH) (hc' : c ≤ 1 / 24)
    (i j : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    ‖path (K.H i j) (A.a j) z‖ ≤ (CH * c * size i z.im) * wt j := by
  have hq := q_pos j
  have h0 := q_pos i
  have hlog := Real.log_nonneg (q_one j)
  have hL := size_one i z.im
  have hC : 0 ≤ CH * (size i z.im * (1 + Real.log j.q)) :=
    mul_nonneg hCH (mul_nonneg (by linarith) (by linarith))
  have h (x : ℝ) (hx : x ∈ Ι 0 (-A.a j)) :
      ‖K.H i j (1 + z + x)‖ ≤ CH * (size i z.im * (1 + Real.log j.q)) := by
    have hx' := along_re hz (A.narrow hc' j) (uIoc_subset_uIcc hx)
    refine (le_add_of_nonneg_right (norm_nonneg _)).trans ((K.bound i j (1 + z + x)
      (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hCH))
    change Real.log ((i.q : ℝ) * j.q * (2 + |(1 + z + x).im|)) ≤ _
    rw [show (1 + z + x).im = z.im by simp, mul_right_comm, Real.log_mul
      (by positivity) hq.ne']
    have h1 := mul_le_mul_of_nonneg_right hL hlog
    unfold size at *
    linarith
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [sub_zero, abs_neg] at h2
  unfold wt
  exact h2.trans ((mul_le_mul_of_nonneg_left (A.small j) hC).trans_eq (by ring))

lemma reg_sum (hCH : 0 ≤ CH) (hc' : c ≤ 1 / 24)
    (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    Summable fun j => path (K.H i j) (A.a j) z :=
  Summable.of_norm_bounded (wt_summable.mul_left _) (fun j => path_bound K A hCH hc' i j hz)

lemma reg_le (hCH : 0 ≤ CH) (hc' : c ≤ 1 / 24)
    (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    ‖reg K A i z‖ ≤ CH * c * W * size i z.im := by
  have h := tsum_of_norm_bounded ((wt_summable.mul_left _).hasSum)
    (fun j => path_bound K A hCH hc' i j hz)
  rw [tsum_mul_left] at h
  exact h.trans_eq (by unfold W; ring)

lemma reg_diff (hCH : 0 ≤ CH) (hc : 0 ≤ c) (hc' : c ≤ 1 / 24) (i : Twist) :
    DifferentiableOn ℂ (reg K A i) {z | lo < z.re} := by
  intro z₀ hz₀
  let M := |z₀.im| + 1
  let V := {z : ℂ | lo < z.re} ∩ {z : ℂ | |z.im| < M}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
  have h₀ : z₀ ∈ V := ⟨hz₀, by show |z₀.im| < M; unfold M; linarith⟩
  have hd : DifferentiableOn ℂ (reg K A i) V := by
    refine differentiableOn_tsum_of_summable_norm (wt_summable.mul_left (CH * c * size i M))
      (fun j _ hz => (path_diff (K.holo i j) (A.narrow hc' j)
        (le_of_lt hz.1)).differentiableWithinAt) hV ?_
    intro j z hz
    refine (path_bound K A hCH hc' i j (le_of_lt hz.1)).trans ?_
    have hm : |z.im| ≤ |M| := (le_of_lt hz.2).trans (le_abs_self _)
    have hq := q_pos i
    have hw := wt_nonneg j
    unfold size
    gcongr
  exact (hd.differentiableAt (hV.mem_nhds h₀)).differentiableWithinAt

lemma reg_conj (hc' : c ≤ 1 / 24) (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    conj (reg K A i z) = reg K A (dual i) (conj z) := by
  unfold reg
  rw [conj_tsum]
  refine tsum_congr fun j => ?_
  by_cases hj : dual j = j
  · unfold path
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have h := along_re hz (A.narrow hc' j) hx
    have hK := K.H_bar i j (1 + z + x) (by linarith)
    change K.H (dual i) (dual j) _ = _ at hK
    rw [hj, map_add, map_add, map_one, conj_ofReal] at hK
    exact hK.symm
  · simp [path, A.realOnly j hj]

end TruthMines.Results.TwistPatterns.Polar
